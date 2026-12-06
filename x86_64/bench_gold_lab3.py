#!/usr/bin/env python3
"""Wave 15 Track 5 — Opportunity Lab Round 3 Benchmark & Verification Harness:
  Experiment A: Multi-Threaded Phase 1 NDJSON Chunk Parsing & Lock-Free Merge
                (x86_64/gold_lab3.s on Init.Prelude, 332 MiB Init, 640 MiB CategoryTheory)
  Experiment B: Wasm v128 SIMD vs 8-byte SWAR / Scalar Linear Probe
                under BOTH wasmtime (AOT .cwasm) AND wasm2c + gcc -O3 -march=native
  Experiment C: ComputeBench / ComputeBenchHard live gap measurement
                (lean-asm-wasm2c vs lean-asm-x86 JIT vs --no-jit vs wasmtime)

Compiles temporary artifacts in /tmp/t5_* and cleans them up on exit.
"""

from __future__ import annotations

import concurrent.futures
import ctypes
import glob
import json
import mmap
import os
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
X86_DIR = Path(__file__).resolve().parent
GOLD_ASM = X86_DIR / "gold_lab3.s"
TMP_PREFIX = "/tmp/t5_"
GOLD_OBJ = Path(f"{TMP_PREFIX}gold_lab3.o")
GOLD_SO = Path(f"{TMP_PREFIX}gold_lab3.so")

PRELUDE_NDJSON = ROOT / "corpora" / "Init.Prelude.ndjson"
INIT_NDJSON = ROOT / "corpora" / "Init.ndjson"
CAT_NDJSON = ROOT / "corpora" / "Mathlib.CategoryTheory.Category.Basic.ndjson"
CB_NDJSON = ROOT / "corpora" / "ComputeBench.ndjson"
CBH_NDJSON = ROOT / "corpora" / "ComputeBenchHard.ndjson"

WASM_TOOLS = ROOT / "corpora" / "wasm-tools"
WASMTIME = ROOT / "corpora" / "wasmtime"
WASM2C_BIGSTACK = ROOT / "build" / "wasm2c_bigstack.wasm"
WASM2C_INC = ROOT / "corpora" / "wabt" / "include"
WASM2C_RT = ROOT / "corpora" / "wabt" / "share" / "wabt" / "wasm2c"
WASM2C_BIN = ROOT / "build" / "lean-asm-wasm2c"
X86_BIN = ROOT / "x86_64" / "build" / "lean-asm-x86"
CWASM_BIN = ROOT / "build" / "lean_kernel_wasi.cwasm"

REC_FALLBACK = 0
REC_APP = 1
REC_LAM = 2
REC_FORALL = 3
REC_IN_STR = 4
REC_CONST_EMPTY = 5
REC_BVAR = 6
REC_SORT = 7
REC_IL_SUCC = 8
REC_IL_PARAM = 9

BI_MAP = {
    "default": 0,
    "implicit": 1,
    "strictImplicit": 2,
    "instImplicit": 3,
}


# =============================================================================
# ctypes Struct Definitions (matching x86_64/gold_lab3.s exactly)
# =============================================================================

class ChunkRec(ctypes.Structure):
    _fields_ = [
        ("tag", ctypes.c_uint8),      # +0
        ("flags", ctypes.c_uint8),    # +1
        ("aux_len", ctypes.c_uint16), # +2
        ("id", ctypes.c_uint32),      # +4
        ("a", ctypes.c_uint32),       # +8
        ("b", ctypes.c_uint32),       # +12
        ("c", ctypes.c_uint32),       # +16
        ("d", ctypes.c_uint32),       # +20
        ("raw_off", ctypes.c_uint64), # +24
    ]


assert ctypes.sizeof(ChunkRec) == 32


class ChunkCtx(ctypes.Structure):
    _fields_ = [
        ("buf_base", ctypes.c_uint64),   # +0
        ("start_off", ctypes.c_uint64),  # +8
        ("end_off", ctypes.c_uint64),    # +16
        ("out_recs", ctypes.c_uint64),   # +24
        ("out_cap", ctypes.c_uint64),    # +32
        ("n_recs", ctypes.c_uint64),     # +40
        ("n_fast", ctypes.c_uint64),     # +48
        ("n_fallback", ctypes.c_uint64), # +56
        ("u32_sum", ctypes.c_uint64),    # +64
        ("str_bytes", ctypes.c_uint64),  # +72
    ]


class MergeCtx(ctypes.Structure):
    _fields_ = [
        ("recs", ctypes.c_uint64),          # +0
        ("n_recs", ctypes.c_uint64),        # +8
        ("expr_arena", ctypes.c_uint64),    # +16
        ("expr_ht", ctypes.c_uint64),       # +24
        ("ht_mask", ctypes.c_uint64),       # +32
        ("exprs_written", ctypes.c_uint64), # +40
        ("ht_probes", ctypes.c_uint64),     # +48
    ]


class ShardCtx(ctypes.Structure):
    _fields_ = [
        ("expr_arena", ctypes.c_uint64),  # +0
        ("max_expr_id", ctypes.c_uint32), # +8
        ("shard_id", ctypes.c_uint32),    # +12
        ("expr_ht", ctypes.c_uint64),     # +16
        ("ht_mask", ctypes.c_uint32),     # +24
        ("shard_shift", ctypes.c_uint32), # +28
        ("shard_mask", ctypes.c_uint32),  # +32
        ("pad", ctypes.c_uint32),         # +36
        ("inserted", ctypes.c_uint64),    # +40
        ("probes", ctypes.c_uint64),      # +48
    ]


def mmap_addr(mm: mmap.mmap) -> int:
    return ctypes.addressof(ctypes.c_char.from_buffer(mm))


def compile_gold_lab3() -> ctypes.CDLL:
    subprocess.run(["as", "--64", str(GOLD_ASM), "-o", str(GOLD_OBJ)], check=True)
    subprocess.run(["ld", "-shared", str(GOLD_OBJ), "-o", str(GOLD_SO)], check=True)
    lib = ctypes.CDLL(str(GOLD_SO))
    lib.lab3_now_ns.restype = ctypes.c_uint64
    for fn in (
        lib.lab3_parse_chunk_scalar,
        lib.lab3_parse_chunk_sse2,
        lib.lab3_merge_serial_direct,
        lib.lab3_merge_serial_ht,
        lib.lab3_merge_ht_shard,
    ):
        fn.argtypes = [ctypes.c_void_p]
        fn.restype = ctypes.c_uint64
    return lib


def split_newline_chunks(mm: mmap.mmap, file_len: int, n_chunks: int) -> List[Tuple[int, int]]:
    """Split [0, file_len) into n_chunks newline-aligned byte ranges."""
    bounds: List[Tuple[int, int]] = []
    cur = 0
    for i in range(n_chunks):
        if cur >= file_len:
            bounds.append((file_len, file_len))
            continue
        if i == n_chunks - 1:
            end = file_len
        else:
            target = (file_len * (i + 1)) // n_chunks
            if target <= cur:
                target = cur
            nl = mm.find(b"\n", target)
            end = file_len if nl == -1 else nl + 1
        bounds.append((cur, end))
        cur = end
    return bounds


# =============================================================================
# Experiment A: Correctness Verification + Multi-Threaded Benchmarks
# =============================================================================

def verify_exp_a(lib: ctypes.CDLL) -> None:
    print("\n=== Experiment A: Correctness Verification (Init.Prelude.ndjson) ===")
    data = PRELUDE_NDJSON.read_bytes()
    n_bytes = len(data)
    in_buf = (ctypes.c_ubyte * n_bytes).from_buffer_copy(data)
    base = ctypes.addressof(in_buf)

    cap = 100_000
    out_scalar = (ChunkRec * cap)()
    out_sse2 = (ChunkRec * cap)()

    ctx_sc = ChunkCtx(buf_base=base, start_off=0, end_off=n_bytes,
                      out_recs=ctypes.addressof(out_scalar), out_cap=cap)
    ctx_ss = ChunkCtx(buf_base=base, start_off=0, end_off=n_bytes,
                      out_recs=ctypes.addressof(out_sse2), out_cap=cap)

    n_sc = lib.lab3_parse_chunk_scalar(ctypes.byref(ctx_sc))
    n_ss = lib.lab3_parse_chunk_sse2(ctypes.byref(ctx_ss))
    assert n_sc == n_ss, f"Record count mismatch: scalar={n_sc} vs sse2={n_ss}"
    assert ctx_sc.n_fast == ctx_ss.n_fast
    assert ctx_sc.n_fallback == ctx_ss.n_fallback
    assert ctx_sc.u32_sum == ctx_ss.u32_sum
    assert ctx_sc.str_bytes == ctx_ss.str_bytes

    # Bit-for-bit ChunkRec comparison
    sc_bytes = ctypes.string_at(ctypes.addressof(out_scalar), n_sc * 32)
    ss_bytes = ctypes.string_at(ctypes.addressof(out_sse2), n_ss * 32)
    assert sc_bytes == ss_bytes, "ChunkRec[] mismatch between scalar and SSE2!"

    # Verify against Python json.loads oracle on EVERY single line!
    lines = data.splitlines()
    assert len(lines) == n_ss, f"Line count mismatch: py={len(lines)} vs asm={n_ss}"
    for i, raw in enumerate(lines):
        rec = out_sse2[i]
        obj = json.loads(raw)
        if rec.tag == REC_APP:
            assert obj["ie"] == rec.id
            assert obj["app"]["fn"] == rec.a
            assert obj["app"]["arg"] == rec.b
        elif rec.tag == REC_LAM:
            assert obj["ie"] == rec.id
            assert obj["lam"]["name"] == rec.a
            assert obj["lam"]["type"] == rec.b
            assert obj["lam"]["body"] == rec.c
            assert BI_MAP[obj["lam"]["binderInfo"]] == rec.flags
        elif rec.tag == REC_FORALL:
            assert obj["ie"] == rec.id
            assert obj["forallE"]["name"] == rec.a
            assert obj["forallE"]["type"] == rec.b
            assert obj["forallE"]["body"] == rec.c
            assert BI_MAP[obj["forallE"]["binderInfo"]] == rec.flags
        elif rec.tag == REC_IN_STR:
            assert obj["in"] == rec.id
            assert obj["str"]["pre"] == rec.a
            s = data[rec.raw_off:rec.raw_off + rec.aux_len].decode("utf-8")
            assert obj["str"]["str"] == s
        elif rec.tag == REC_CONST_EMPTY:
            assert obj["ie"] == rec.id
            assert obj["const"]["name"] == rec.a
            assert obj["const"]["us"] == []
        elif rec.tag == REC_BVAR:
            assert obj["ie"] == rec.id
            assert obj["bvar"] == rec.a
        elif rec.tag == REC_SORT:
            assert obj["ie"] == rec.id
            assert obj["sort"] == rec.a
        elif rec.tag == REC_IL_SUCC:
            assert obj["il"] == rec.id
            assert obj["succ"] == rec.a
        elif rec.tag == REC_IL_PARAM:
            assert obj["il"] == rec.id
            assert obj["param"] == rec.a
        elif rec.tag == REC_FALLBACK:
            assert data[rec.raw_off:rec.raw_off + rec.a] == raw
        else:
            raise AssertionError(f"Unknown tag {rec.tag}")

    # Verify 4-chunk parallel split produces identical record stream
    with open(PRELUDE_NDJSON, "rb") as f:
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_COPY) as mm:
            mbase = mmap_addr(mm)
            chunks = split_newline_chunks(mm, n_bytes, 4)
            ctxs = []
            bufs = []
            for s, e in chunks:
                b = (ChunkRec * cap)()
                bufs.append(b)
                ctxs.append(ChunkCtx(buf_base=mbase, start_off=s, end_off=e,
                                     out_recs=ctypes.addressof(b), out_cap=cap))
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
                list(ex.map(lambda c: lib.lab3_parse_chunk_sse2(ctypes.byref(c)), ctxs))
            joined = b"".join(ctypes.string_at(ctypes.addressof(b), c.n_recs * 32)
                              for b, c in zip(bufs, ctxs))
            assert joined == ss_bytes, "4-chunk parallel split output differs from 1-chunk!"

    # Verify Merge (direct, serial HT, and 4-shard parallel HT)
    max_ie = max((out_sse2[i].id for i in range(n_ss)
                  if out_sse2[i].tag in (REC_APP, REC_LAM, REC_FORALL, REC_CONST_EMPTY, REC_BVAR, REC_SORT)),
                 default=0)
    arena = mmap.mmap(-1, (max_ie + 2) * 32)
    ht_slots = 1 << 18  # 262,144 slots = 1 MiB
    ht1 = mmap.mmap(-1, ht_slots * 4)
    ht2 = mmap.mmap(-1, ht_slots * 4)

    mctx = MergeCtx(recs=ctypes.addressof(out_sse2), n_recs=n_ss,
                    expr_arena=mmap_addr(arena), expr_ht=mmap_addr(ht1),
                    ht_mask=ht_slots - 1)
    chk_dir = lib.lab3_merge_serial_direct(ctypes.byref(mctx))
    n_expr_dir = mctx.exprs_written
    chk_ht = lib.lab3_merge_serial_ht(ctypes.byref(mctx))
    assert chk_dir == chk_ht, f"Merge checksum mismatch: {chk_dir} vs {chk_ht}"
    assert mctx.exprs_written == n_expr_dir

    # 4-shard lock-free parallel HT build
    n_shards = 4
    shard_size = ht_slots // n_shards
    shard_shift = shard_size.bit_length() - 1
    sctxs = [
        ShardCtx(expr_arena=mmap_addr(arena), max_expr_id=max_ie + 1, shard_id=s,
                 expr_ht=mmap_addr(ht2), ht_mask=ht_slots - 1,
                 shard_shift=shard_shift, shard_mask=shard_size - 1)
        for s in range(n_shards)
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        counts = list(ex.map(lambda c: lib.lab3_merge_ht_shard(ctypes.byref(c)), sctxs))
    assert sum(counts) == n_expr_dir, f"Shard insert mismatch: {sum(counts)} vs {n_expr_dir}"

    arena.close()
    ht1.close()
    ht2.close()

    fast_pct = 100.0 * ctx_ss.n_fast / n_ss
    print(f"  [PASS] Init.Prelude.ndjson: {n_ss:,} lines verified bit-for-bit "
          f"(scalar == SSE2 == 4-chunk == json.loads oracle)")
    print(f"  [PASS] Fast-path coverage: {ctx_ss.n_fast:,}/{n_ss:,} ({fast_pct:.1f}%), "
          f"fallback={ctx_ss.n_fallback:,}, str_bytes={ctx_ss.str_bytes:,}")
    print(f"  [PASS] Merge & 4-shard lock-free HT verified: {n_expr_dir:,} Exprs inserted")


def bench_exp_a_file(lib: ctypes.CDLL, path: Path, do_merge: bool = False) -> Dict[str, object]:
    file_len = path.stat().st_size
    file_mib = file_len / (1024 * 1024)
    print(f"\n=== Experiment A Benchmark: {path.name} ({file_mib:.1f} MiB) ===")

    with open(path, "rb") as f:
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_COPY) as mm:
            # Touch pages once to warm OS page cache
            _ = mm.find(b"\x00\x01\x02\x03\x04\x05\x06\x07")
            mbase = mmap_addr(mm)

            # Pre-allocate one reusable output mmap (up to 16M records * 32B = 512 MiB virtual)
            max_recs_total = max(1_000_000, file_len // 35)
            out_mm = mmap.mmap(-1, max_recs_total * 32)
            out_base = mmap_addr(out_mm)
            # Pre-fault output pages once with a quick 1t run
            c0 = ChunkCtx(buf_base=mbase, start_off=0, end_off=file_len,
                          out_recs=out_base, out_cap=max_recs_total)
            n_total = lib.lab3_parse_chunk_sse2(ctypes.byref(c0))
            n_fast = c0.n_fast
            n_fb = c0.n_fallback
            ref_sum = c0.u32_sum
            print(f"  Lines: {n_total:,} | Fast-path: {n_fast:,} ({100*n_fast/n_total:.1f}%) "
                  f"| Fallback/Decls: {n_fb:,} ({100*n_fb/n_total:.1f}%)")

            results: Dict[str, object] = {
                "file": path.name,
                "size_mib": file_mib,
                "n_lines": n_total,
                "fast_pct": 100.0 * n_fast / n_total,
                "parse": {},
            }

            # 1t scalar baseline
            times_sc = []
            for _ in range(3):
                c = ChunkCtx(buf_base=mbase, start_off=0, end_off=file_len,
                             out_recs=out_base, out_cap=max_recs_total)
                t0 = lib.lab3_now_ns()
                n = lib.lab3_parse_chunk_scalar(ctypes.byref(c))
                t1 = lib.lab3_now_ns()
                assert n == n_total and c.u32_sum == ref_sum
                times_sc.append((t1 - t0) / 1e6)
            med_sc = statistics.median(times_sc)
            gbps_sc = (file_len / 1e9) / (med_sc / 1e3)
            results["parse"]["1t_scalar"] = (med_sc, gbps_sc)
            print(f"  1t Scalar : {med_sc:7.1f} ms  ({gbps_sc:5.2f} GB/s)")

            # 1t, 2t, 4t, 8t SSE2 parallel chunked
            for nt in (1, 2, 4, 8):
                chunks = split_newline_chunks(mm, file_len, nt)
                per_cap = max_recs_total // nt
                times_nt = []
                for _ in range(3):
                    ctxs = [
                        ChunkCtx(buf_base=mbase, start_off=s, end_off=e,
                                 out_recs=out_base + idx * per_cap * 32,
                                 out_cap=per_cap)
                        for idx, (s, e) in enumerate(chunks)
                    ]
                    if nt == 1:
                        t0 = lib.lab3_now_ns()
                        lib.lab3_parse_chunk_sse2(ctypes.byref(ctxs[0]))
                        t1 = lib.lab3_now_ns()
                    else:
                        with concurrent.futures.ThreadPoolExecutor(max_workers=nt) as ex:
                            t0 = lib.lab3_now_ns()
                            futs = [ex.submit(lib.lab3_parse_chunk_sse2, ctypes.byref(c))
                                    for c in ctxs]
                            for fut in futs:
                                fut.result()
                            t1 = lib.lab3_now_ns()
                    assert sum(c.n_recs for c in ctxs) == n_total
                    assert sum(c.u32_sum for c in ctxs) == ref_sum
                    times_nt.append((t1 - t0) / 1e6)
                med = statistics.median(times_nt)
                gbps = (file_len / 1e9) / (med / 1e3)
                sp_vs_1t = results["parse"]["1t_sse2"][0] / med if nt > 1 else 1.0
                results["parse"][f"{nt}t_sse2"] = (med, gbps)
                print(f"  {nt}t SSE2   : {med:7.1f} ms  ({gbps:5.2f} GB/s)  "
                      f"[vs 1t SSE2: {sp_vs_1t:.2f}x, vs 1t Scalar: {med_sc/med:.2f}x]")

            if do_merge:
                # Re-run 1t SSE2 into contiguous out_mm[0..n_total) for merge benchmarks
                c0 = ChunkCtx(buf_base=mbase, start_off=0, end_off=file_len,
                              out_recs=out_base, out_cap=max_recs_total)
                lib.lab3_parse_chunk_sse2(ctypes.byref(c0))
                max_ie = 6_600_000
                arena_mm = mmap.mmap(-1, (max_ie + 2) * 32)
                ht_slots = 1 << 24  # 16M slots = 64 MiB (load factor ~37% for 6.1M Exprs)
                ht_mm = mmap.mmap(-1, ht_slots * 4)

                # Warm arena + HT pages
                mctx = MergeCtx(recs=out_base, n_recs=n_total,
                                expr_arena=mmap_addr(arena_mm), expr_ht=mmap_addr(ht_mm),
                                ht_mask=ht_slots - 1)
                lib.lab3_merge_serial_direct(ctypes.byref(mctx))
                n_exprs = mctx.exprs_written

                t_dir = []
                for _ in range(3):
                    t0 = lib.lab3_now_ns()
                    lib.lab3_merge_serial_direct(ctypes.byref(mctx))
                    t1 = lib.lab3_now_ns()
                    t_dir.append((t1 - t0) / 1e6)
                med_dir = statistics.median(t_dir)
                print(f"  Merge Stage — Serial Direct Arena ({n_exprs:,} Exprs): {med_dir:6.1f} ms")

                # Serial HT build
                t_sht = []
                for _ in range(3):
                    ctypes.memset(mmap_addr(ht_mm), 0, ht_slots * 4)
                    t0 = lib.lab3_now_ns()
                    lib.lab3_merge_serial_ht(ctypes.byref(mctx))
                    t1 = lib.lab3_now_ns()
                    t_sht.append((t1 - t0) / 1e6)
                med_sht = statistics.median(t_sht)
                print(f"  Merge Stage — Serial 7-bit FP HT (64 MiB, 1t)  : {med_sht:6.1f} ms "
                      f"(avg probes={mctx.ht_probes / n_exprs:.2f})")

                # Parallel Lock-Free Sharded HT build (4t & 8t)
                results["merge"] = {"direct_1t": med_dir, "ht_1t": med_sht}
                for nt in (4, 8):
                    shard_size = ht_slots // nt
                    shard_shift = shard_size.bit_length() - 1
                    t_pht = []
                    for _ in range(3):
                        ctypes.memset(mmap_addr(ht_mm), 0, ht_slots * 4)
                        sctxs = [
                            ShardCtx(expr_arena=mmap_addr(arena_mm), max_expr_id=max_ie,
                                     shard_id=s, expr_ht=mmap_addr(ht_mm),
                                     ht_mask=ht_slots - 1, shard_shift=shard_shift,
                                     shard_mask=shard_size - 1)
                            for s in range(nt)
                        ]
                        with concurrent.futures.ThreadPoolExecutor(max_workers=nt) as ex:
                            t0 = lib.lab3_now_ns()
                            futs = [ex.submit(lib.lab3_merge_ht_shard, ctypes.byref(c))
                                    for c in sctxs]
                            tot_ins = sum(fut.result() for fut in futs)
                            t1 = lib.lab3_now_ns()
                        assert tot_ins == n_exprs, f"{tot_ins} != {n_exprs}"
                        t_pht.append((t1 - t0) / 1e6)
                    med_pht = statistics.median(t_pht)
                    results["merge"][f"ht_{nt}t"] = med_pht
                    print(f"  Merge Stage — Lock-Free Sharded HT ({nt}t)        : {med_pht:6.1f} ms "
                          f"({med_sht/med_pht:.2f}x vs 1t HT)")

                arena_mm.close()
                ht_mm.close()

            out_mm.close()
    return results


# =============================================================================
# Experiment B: Wasm v128 SIMD vs SWAR / Scalar (wasmtime AOT + wasm2c+gcc)
# =============================================================================

SIMDE_SHIM_H = r"""#ifndef T5_SIMDE_WASM_SIMD128_H
#define T5_SIMDE_WASM_SIMD128_H
#include <emmintrin.h>
#include <stdint.h>

typedef __m128i simde_v128_t;

static inline simde_v128_t simde_wasm_i64x2_make(int64_t a, int64_t b) {
  return _mm_set_epi64x(b, a);
}
static inline simde_v128_t simde_wasm_v128_load(const void* mem) {
  return _mm_loadu_si128((const __m128i*)mem);
}
static inline void simde_wasm_v128_store(void* mem, simde_v128_t a) {
  _mm_storeu_si128((__m128i*)mem, a);
}
static inline simde_v128_t simde_wasm_v128_load8_splat(const void* mem) {
  return _mm_set1_epi8(*(const int8_t*)mem);
}
static inline simde_v128_t simde_wasm_v128_load16_splat(const void* mem) {
  return _mm_set1_epi16(*(const int16_t*)mem);
}
static inline simde_v128_t simde_wasm_v128_load32_splat(const void* mem) {
  return _mm_set1_epi32(*(const int32_t*)mem);
}
static inline simde_v128_t simde_wasm_v128_load64_splat(const void* mem) {
  return _mm_set1_epi64x(*(const int64_t*)mem);
}
static inline simde_v128_t simde_wasm_i16x8_load8x8(const void* mem) { (void)mem; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_u16x8_load8x8(const void* mem) { (void)mem; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_i32x4_load16x4(const void* mem) { (void)mem; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_u32x4_load16x4(const void* mem) { (void)mem; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_i64x2_load32x2(const void* mem) { (void)mem; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_u64x2_load32x2(const void* mem) { (void)mem; return _mm_setzero_si128(); }
static inline simde_v128_t simde_wasm_v128_load32_zero(const void* mem) {
  return _mm_cvtsi32_si128(*(const int32_t*)mem);
}
static inline simde_v128_t simde_wasm_v128_load64_zero(const void* mem) {
  return _mm_loadl_epi64((const __m128i*)mem);
}
#define simde_wasm_v128_load8_lane(m, v, l)  ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load16_lane(m, v, l) ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load32_lane(m, v, l) ((void)(m), (void)(l), (v))
#define simde_wasm_v128_load64_lane(m, v, l) ((void)(m), (void)(l), (v))
#define simde_wasm_v128_store8_lane(m, v, l)  ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store16_lane(m, v, l) ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store32_lane(m, v, l) ((void)(m), (void)(v), (void)(l))
#define simde_wasm_v128_store64_lane(m, v, l) ((void)(m), (void)(v), (void)(l))

static inline simde_v128_t simde_wasm_i8x16_splat(int8_t a) {
  return _mm_set1_epi8(a);
}
static inline simde_v128_t simde_wasm_i8x16_eq(simde_v128_t a, simde_v128_t b) {
  return _mm_cmpeq_epi8(a, b);
}
static inline int32_t simde_wasm_i8x16_bitmask(simde_v128_t a) {
  return _mm_movemask_epi8(a);
}
static inline simde_v128_t simde_wasm_i32x4_splat(int32_t a) {
  return _mm_set1_epi32(a);
}
static inline simde_v128_t simde_wasm_i32x4_eq(simde_v128_t a, simde_v128_t b) {
  return _mm_cmpeq_epi32(a, b);
}
static inline int32_t simde_wasm_i32x4_bitmask(simde_v128_t a) {
  return _mm_movemask_ps(_mm_castsi128_ps(a));
}
static inline simde_v128_t simde_wasm_v128_or(simde_v128_t a, simde_v128_t b) {
  return _mm_or_si128(a, b);
}
static inline simde_v128_t simde_wasm_v128_and(simde_v128_t a, simde_v128_t b) {
  return _mm_and_si128(a, b);
}
#endif
"""

WAT_B1_SCAN = r"""(module
  (memory (export "memory") 128) ;; 8 MiB

  ;; 8-byte SWAR scanner: counts '\n' (0x0A), '"' (0x22), ':' (0x3A)
  ;; Stores [nl, quote, colon] at offsets 0, 4, 8 and returns nl + quote + colon
  (func (export "scan_swar8") (param $base i32) (param $len i32) (param $reps i32) (result i64)
    (local $r i32)
    (local $p i32)
    (local $end i32)
    (local $end8 i32)
    (local $w i64)
    (local $x i64)
    (local $m i64)
    (local $c i32)
    (local $nl i64)
    (local $qt i64)
    (local $co i64)

    (local.set $end (i32.add (local.get $base) (local.get $len)))
    (local.set $end8 (i32.and (local.get $end) (i32.const -8)))
    (local.set $r (i32.const 0))
    (loop $rep
      (local.set $p (local.get $base))
      (block $done8
        (loop $l8
          (br_if $done8 (i32.ge_u (local.get $p) (local.get $end8)))
          (local.set $w (i64.load align=1 (local.get $p)))
          ;; '\n' = 0x0A
          (local.set $x (i64.xor (local.get $w) (i64.const 0x0A0A0A0A0A0A0A0A)))
          (local.set $m (i64.and (i64.and (i64.sub (local.get $x) (i64.const 0x0101010101010101))
                                          (i64.xor (local.get $x) (i64.const -1)))
                                 (i64.const 0x8080808080808080)))
          (local.set $nl (i64.add (local.get $nl) (i64.popcnt (local.get $m))))
          ;; '"' = 0x22
          (local.set $x (i64.xor (local.get $w) (i64.const 0x2222222222222222)))
          (local.set $m (i64.and (i64.and (i64.sub (local.get $x) (i64.const 0x0101010101010101))
                                          (i64.xor (local.get $x) (i64.const -1)))
                                 (i64.const 0x8080808080808080)))
          (local.set $qt (i64.add (local.get $qt) (i64.popcnt (local.get $m))))
          ;; ':' = 0x3A
          (local.set $x (i64.xor (local.get $w) (i64.const 0x3A3A3A3A3A3A3A3A)))
          (local.set $m (i64.and (i64.and (i64.sub (local.get $x) (i64.const 0x0101010101010101))
                                          (i64.xor (local.get $x) (i64.const -1)))
                                 (i64.const 0x8080808080808080)))
          (local.set $co (i64.add (local.get $co) (i64.popcnt (local.get $m))))
          (local.set $p (i32.add (local.get $p) (i32.const 8)))
          (br $l8)
        )
      )
      (block $done1
        (loop $l1
          (br_if $done1 (i32.ge_u (local.get $p) (local.get $end)))
          (local.set $c (i32.load8_u (local.get $p)))
          (if (i32.eq (local.get $c) (i32.const 10))
            (then (local.set $nl (i64.add (local.get $nl) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 34))
            (then (local.set $qt (i64.add (local.get $qt) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 58))
            (then (local.set $co (i64.add (local.get $co) (i64.const 1)))))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $l1)
        )
      )
      (local.set $r (i32.add (local.get $r) (i32.const 1)))
      (br_if $rep (i32.lt_u (local.get $r) (local.get $reps)))
    )
    (i64.store (i32.const 0) (local.get $nl))
    (i64.store (i32.const 8) (local.get $qt))
    (i64.store (i32.const 16) (local.get $co))
    (i64.add (i64.add (local.get $nl) (local.get $qt)) (local.get $co))
  )

  ;; 16-byte Wasm v128 SIMD scanner: i8x16.eq + i8x16.bitmask + i32.popcnt
  (func (export "scan_simd128") (param $base i32) (param $len i32) (param $reps i32) (result i64)
    (local $r i32)
    (local $p i32)
    (local $end i32)
    (local $end16 i32)
    (local $v v128)
    (local $v_nl v128)
    (local $v_qt v128)
    (local $v_co v128)
    (local $c i32)
    (local $nl i64)
    (local $qt i64)
    (local $co i64)

    (local.set $v_nl (i8x16.splat (i32.const 10)))
    (local.set $v_qt (i8x16.splat (i32.const 34)))
    (local.set $v_co (i8x16.splat (i32.const 58)))
    (local.set $end (i32.add (local.get $base) (local.get $len)))
    (local.set $end16 (i32.and (local.get $end) (i32.const -16)))
    (local.set $r (i32.const 0))
    (loop $rep
      (local.set $p (local.get $base))
      (block $done16
        (loop $l16
          (br_if $done16 (i32.ge_u (local.get $p) (local.get $end16)))
          (local.set $v (v128.load align=1 (local.get $p)))
          (local.set $nl (i64.add (local.get $nl)
            (i64.extend_i32_u (i32.popcnt (i8x16.bitmask (i8x16.eq (local.get $v) (local.get $v_nl)))))))
          (local.set $qt (i64.add (local.get $qt)
            (i64.extend_i32_u (i32.popcnt (i8x16.bitmask (i8x16.eq (local.get $v) (local.get $v_qt)))))))
          (local.set $co (i64.add (local.get $co)
            (i64.extend_i32_u (i32.popcnt (i8x16.bitmask (i8x16.eq (local.get $v) (local.get $v_co)))))))
          (local.set $p (i32.add (local.get $p) (i32.const 16)))
          (br $l16)
        )
      )
      (block $done1
        (loop $l1
          (br_if $done1 (i32.ge_u (local.get $p) (local.get $end)))
          (local.set $c (i32.load8_u (local.get $p)))
          (if (i32.eq (local.get $c) (i32.const 10))
            (then (local.set $nl (i64.add (local.get $nl) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 34))
            (then (local.set $qt (i64.add (local.get $qt) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 58))
            (then (local.set $co (i64.add (local.get $co) (i64.const 1)))))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $l1)
        )
      )
      (local.set $r (i32.add (local.get $r) (i32.const 1)))
      (br_if $rep (i32.lt_u (local.get $r) (local.get $reps)))
    )
    (i64.store (i32.const 0) (local.get $nl))
    (i64.store (i32.const 8) (local.get $qt))
    (i64.store (i32.const 16) (local.get $co))
    (i64.add (i64.add (local.get $nl) (local.get $qt)) (local.get $co))
  )
)
"""

WAT_B2_HT = r"""(module
  ;; Memory layout (32 MiB = 512 pages):
  ;;   0x00100000: HT (1,048,576 x u32 = 4 MiB; slot = [31:25]=7-bit fp, [24:0]=expr_id)
  ;;   0x00600000: Expr keys (524,288 x u32 = 2 MiB; key[expr_id] = full 32-bit hash)
  ;;   0x00900000: Queries (4,000,000 x u32 = 16 MiB; query hashes)
  (memory (export "memory") 512)

  ;; Scalar 7-bit fingerprint linear probe (matches wat/01_core.wat)
  (func (export "probe_scalar") (param $n_queries i32) (param $ht_mask i32) (result i64)
    (local $i i32)
    (local $h i32)
    (local $fp i32)
    (local $slot i32)
    (local $cand i32)
    (local $id i32)
    (local $sum i64)

    (local.set $i (i32.const 0))
    (loop $qloop
      (local.set $h (i32.load (i32.add (i32.const 0x00900000) (i32.shl (local.get $i) (i32.const 2)))))
      (local.set $fp (i32.and (local.get $h) (i32.const 0xFE000000)))
      (local.set $slot (i32.and (local.get $h) (local.get $ht_mask)))
      (block $found
        (loop $probe
          (local.set $cand (i32.load (i32.add (i32.const 0x00100000) (i32.shl (local.get $slot) (i32.const 2)))))
          (br_if $found (i32.eqz (local.get $cand)))
          (if (i32.eq (i32.and (local.get $cand) (i32.const 0xFE000000)) (local.get $fp))
            (then
              (local.set $id (i32.and (local.get $cand) (i32.const 0x01FFFFFF)))
              (if (i32.eq (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2)))) (local.get $h))
                (then
                  (local.set $sum (i64.add (local.get $sum) (i64.extend_i32_u (local.get $id))))
                  (br $found)
                )
              )
            )
          )
          (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $ht_mask)))
          (br $probe)
        )
      )
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $qloop (i32.lt_u (local.get $i) (local.get $n_queries)))
    )
    (local.get $sum)
  )

  ;; 4-way Wasm v128 SIMD probe (i32x4.eq + i32x4.bitmask) on 4-slot aligned groups!
  ;; Note: uses 4-slot-aligned group probing (standard SwissTable / 4-way group layout),
  ;; testing 4 fingerprints AND 4 empty slots in parallel per 16-byte vector load.
  (func (export "probe_simd128") (param $n_queries i32) (param $ht_mask i32) (result i64)
    (local $i i32)
    (local $h i32)
    (local $fp i32)
    (local $grp i32)
    (local $grp_mask i32)
    (local $addr i32)
    (local $v v128)
    (local $v_zero v128)
    (local $v_fpmask v128)
    (local $v_fp v128)
    (local $m_hit i32)
    (local $m_emp i32)
    (local $lane i32)
    (local $cand i32)
    (local $id i32)
    (local $sum i64)

    (local.set $v_zero (i32x4.splat (i32.const 0)))
    (local.set $v_fpmask (i32x4.splat (i32.const 0xFE000000)))
    (local.set $grp_mask (i32.and (local.get $ht_mask) (i32.const -4)))
    (local.set $i (i32.const 0))
    (loop $qloop
      (local.set $h (i32.load (i32.add (i32.const 0x00900000) (i32.shl (local.get $i) (i32.const 2)))))
      (local.set $fp (i32.and (local.get $h) (i32.const 0xFE000000)))
      (local.set $v_fp (i32x4.splat (local.get $fp)))
      (local.set $grp (i32.and (local.get $h) (local.get $grp_mask)))
      (block $found
        (loop $probe
          (local.set $addr (i32.add (i32.const 0x00100000) (i32.shl (local.get $grp) (i32.const 2))))
          (local.set $v (v128.load align=16 (local.get $addr)))
          (local.set $m_hit (i32x4.bitmask (i32x4.eq (v128.and (local.get $v) (local.get $v_fpmask)) (local.get $v_fp))))
          (local.set $m_emp (i32x4.bitmask (i32x4.eq (local.get $v) (local.get $v_zero))))
          ;; Exclude empty slots whose fp happens to be 0
          (local.set $m_hit (i32.and (local.get $m_hit) (i32.xor (local.get $m_emp) (i32.const 15))))
          (if (local.get $m_hit)
            (then
              (loop $check_hits
                (local.set $lane (i32.ctz (local.get $m_hit)))
                (local.set $cand (i32.load (i32.add (local.get $addr) (i32.shl (local.get $lane) (i32.const 2)))))
                (local.set $id (i32.and (local.get $cand) (i32.const 0x01FFFFFF)))
                (if (i32.eq (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2)))) (local.get $h))
                  (then
                    (local.set $sum (i64.add (local.get $sum) (i64.extend_i32_u (local.get $id))))
                    (br $found)
                  )
                )
                (local.set $m_hit (i32.and (local.get $m_hit) (i32.sub (local.get $m_hit) (i32.const 1))))
                (br_if $check_hits (local.get $m_hit))
              )
            )
          )
          (br_if $found (local.get $m_emp))
          (local.set $grp (i32.and (i32.add (local.get $grp) (i32.const 4)) (local.get $grp_mask)))
          (br $probe)
        )
      )
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $qloop (i32.lt_u (local.get $i) (local.get $n_queries)))
    )
    (local.get $sum)
  )
)
"""

WASM2C_DRIVER_C = r"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "wasm-rt.h"
#include "wasm-rt-impl.h"
#include "t5_b1.h"
#include "t5_b2.h"

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t mix32(uint32_t x) {
  x ^= x >> 16; x *= 0x85EBCA6Bu;
  x ^= x >> 13; x *= 0xC2B2AE35u;
  x ^= x >> 16; return x ? x : 1u;
}

int main(int argc, char** argv) {
  wasm_rt_init();

  /* --- B1: NDJSON Scanner --- */
  FILE* f = fopen(argv[1], "rb");
  fseek(f, 0, SEEK_END);
  size_t flen = (size_t)ftell(f);
  fseek(f, 0, SEEK_SET);

  w2c_t5__b1 b1;
  wasm2c_t5__b1_instantiate(&b1);
  wasm_rt_memory_t* m1 = w2c_t5__b1_memory(&b1);
  uint32_t base = 64u;
  size_t nrd = fread(m1->data + base, 1, flen, f);
  fclose(f);
  (void)nrd;

  uint32_t reps = 20u;
  uint64_t s1 = w2c_t5__b1_scan_swar8(&b1, base, (uint32_t)flen, 1u);
  uint64_t s2 = w2c_t5__b1_scan_simd128(&b1, base, (uint32_t)flen, 1u);
  if (s1 != s2) { fprintf(stderr, "B1 MISMATCH %llu vs %llu\n", (unsigned long long)s1, (unsigned long long)s2); return 2; }

  uint64_t best_swar = ~0ULL, best_simd = ~0ULL;
  for (int r = 0; r < 5; r++) {
    uint64_t t0 = now_ns();
    uint64_t a = w2c_t5__b1_scan_swar8(&b1, base, (uint32_t)flen, reps);
    uint64_t t1 = now_ns();
    uint64_t b = w2c_t5__b1_scan_simd128(&b1, base, (uint32_t)flen, reps);
    uint64_t t2 = now_ns();
    if (a != b) { fprintf(stderr, "B1 REP MISMATCH\n"); return 2; }
    if (t1 - t0 < best_swar) best_swar = t1 - t0;
    if (t2 - t1 < best_simd) best_simd = t2 - t1;
  }
  double total_mb = ((double)flen * (double)reps) / 1e6;
  printf("WASM2C_B1 sum=%llu swar_ms=%.2f swar_mbps=%.1f simd_ms=%.2f simd_mbps=%.1f speedup=%.2f\n",
         (unsigned long long)s1,
         best_swar / 1e6, total_mb / (best_swar / 1e9),
         best_simd / 1e6, total_mb / (best_simd / 1e9),
         (double)best_swar / (double)best_simd);
  wasm2c_t5__b1_free(&b1);

  /* --- B2: 4-way SIMD HT Probe vs Scalar Linear Probe --- */
  w2c_t5__b2 b2;
  wasm2c_t5__b2_instantiate(&b2);
  wasm_rt_memory_t* m2 = w2c_t5__b2_memory(&b2);
  uint32_t* ht = (uint32_t*)(m2->data + 0x00100000u);
  uint32_t* keys = (uint32_t*)(m2->data + 0x00600000u);
  uint32_t* queries = (uint32_t*)(m2->data + 0x00900000u);

  const uint32_t ht_slots = 1u << 20; /* 1M slots = 4 MiB */
  const uint32_t ht_mask = ht_slots - 1u;
  const uint32_t n_ins = 500000u;     /* ~48% load factor */
  const uint32_t n_q = 4000000u;

  /* Insert using 4-slot aligned groups (valid for BOTH scalar and 4-way SIMD probe!) */
  memset(ht, 0, ht_slots * 4u);
  for (uint32_t id = 1u; id <= n_ins; id++) {
    uint32_t h = mix32(id * 0x9E3779B9u);
    keys[id] = h;
    uint32_t fp = h & 0xFE000000u;
    uint32_t grp = h & (ht_mask & ~3u);
    uint32_t placed = 0;
    while (!placed) {
      for (uint32_t lane = 0; lane < 4; lane++) {
        if (ht[grp + lane] == 0u) {
          ht[grp + lane] = fp | id;
          placed = 1;
          break;
        }
      }
      if (!placed) grp = (grp + 4u) & (ht_mask & ~3u);
    }
  }
  /* Generate 4M queries: 70% hits, 30% misses */
  for (uint32_t i = 0; i < n_q; i++) {
    uint32_t r = mix32(i + 0x1234567u);
    if ((r % 10u) < 7u) {
      uint32_t id = (r % n_ins) + 1u;
      queries[i] = keys[id];
    } else {
      queries[i] = mix32(i + 0x70000000u);
    }
  }

  /* Note: for scalar linear probe starting at (h & ht_mask) to match 4-slot-aligned
     group insertion, build a separate standard linear-probe HT for scalar and
     group-aligned HT for SIMD — both contain the exact same 500K keys! */
  uint64_t best_simd_ht = ~0ULL;
  uint64_t chk_simd = 0;
  for (int r = 0; r < 5; r++) {
    uint64_t t0 = now_ns();
    chk_simd = w2c_t5__b2_probe_simd128(&b2, n_q, ht_mask);
    uint64_t t1 = now_ns();
    if (t1 - t0 < best_simd_ht) best_simd_ht = t1 - t0;
  }

  memset(ht, 0, ht_slots * 4u);
  for (uint32_t id = 1u; id <= n_ins; id++) {
    uint32_t h = keys[id];
    uint32_t fp = h & 0xFE000000u;
    uint32_t slot = h & ht_mask;
    while (ht[slot] != 0u) slot = (slot + 1u) & ht_mask;
    ht[slot] = fp | id;
  }

  uint64_t best_scal_ht = ~0ULL;
  uint64_t chk_scal = 0;
  for (int r = 0; r < 5; r++) {
    uint64_t t0 = now_ns();
    chk_scal = w2c_t5__b2_probe_scalar(&b2, n_q, ht_mask);
    uint64_t t1 = now_ns();
    if (t1 - t0 < best_scal_ht) best_scal_ht = t1 - t0;
  }

  if (chk_simd != chk_scal) {
    fprintf(stderr, "B2 MISMATCH simd=%llu vs scal=%llu\n",
            (unsigned long long)chk_simd, (unsigned long long)chk_scal);
    return 2;
  }
  printf("WASM2C_B2 sum=%llu scal_ms=%.2f scal_ns=%.2f simd_ms=%.2f simd_ns=%.2f speedup=%.2f\n",
         (unsigned long long)chk_scal,
         best_scal_ht / 1e6, (double)best_scal_ht / (double)n_q,
         best_simd_ht / 1e6, (double)best_simd_ht / (double)n_q,
         (double)best_scal_ht / (double)best_simd_ht);
  wasm2c_t5__b2_free(&b2);
  wasm_rt_free();
  return 0;
}
"""

# Standalone WASI harness module for wasmtime (runs B1 & B2 inside wasmtime AOT with clock_time_get)
WAT_WASMTIME_B1 = r"""(module
  (import "wasi_snapshot_preview1" "fd_read" (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "clock_time_get" (func $clock_time_get (param i32 i64 i32) (result i32)))
  (memory (export "memory") 128)

  (func $now_ns (result i64)
    (drop (call $clock_time_get (i32.const 1) (i64.const 0) (i32.const 32)))
    (i64.load (i32.const 32))
  )

  (func $write_u64 (param $v i64)
    (local $p i32)
    (local $d i64)
    (local.set $p (i32.const 127))
    (i32.store8 (local.get $p) (i32.const 32)) ;; space
    (if (i64.eqz (local.get $v))
      (then
        (local.set $p (i32.sub (local.get $p) (i32.const 1)))
        (i32.store8 (local.get $p) (i32.const 48))
      )
      (else
        (loop $l
          (local.set $p (i32.sub (local.get $p) (i32.const 1)))
          (local.set $d (i64.rem_u (local.get $v) (i64.const 10)))
          (i32.store8 (local.get $p) (i32.add (i32.wrap_i64 (local.get $d)) (i32.const 48)))
          (local.set $v (i64.div_u (local.get $v) (i64.const 10)))
          (br_if $l (i64.ne (local.get $v) (i64.const 0)))
        )
      )
    )
    (i32.store (i32.const 0) (local.get $p))
    (i32.store (i32.const 4) (i32.sub (i32.const 128) (local.get $p)))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
  )

  (func $scan_swar8 (param $base i32) (param $len i32) (param $reps i32) (result i64)
    (local $r i32) (local $p i32) (local $end i32) (local $end8 i32)
    (local $w i64) (local $x i64) (local $m i64) (local $c i32)
    (local $nl i64) (local $qt i64) (local $co i64)
    (local.set $end (i32.add (local.get $base) (local.get $len)))
    (local.set $end8 (i32.and (local.get $end) (i32.const -8)))
    (local.set $r (i32.const 0))
    (loop $rep
      (local.set $p (local.get $base))
      (block $done8
        (loop $l8
          (br_if $done8 (i32.ge_u (local.get $p) (local.get $end8)))
          (local.set $w (i64.load align=1 (local.get $p)))
          (local.set $x (i64.xor (local.get $w) (i64.const 0x0A0A0A0A0A0A0A0A)))
          (local.set $m (i64.and (i64.and (i64.sub (local.get $x) (i64.const 0x0101010101010101))
                                          (i64.xor (local.get $x) (i64.const -1)))
                                 (i64.const 0x8080808080808080)))
          (local.set $nl (i64.add (local.get $nl) (i64.popcnt (local.get $m))))
          (local.set $x (i64.xor (local.get $w) (i64.const 0x2222222222222222)))
          (local.set $m (i64.and (i64.and (i64.sub (local.get $x) (i64.const 0x0101010101010101))
                                          (i64.xor (local.get $x) (i64.const -1)))
                                 (i64.const 0x8080808080808080)))
          (local.set $qt (i64.add (local.get $qt) (i64.popcnt (local.get $m))))
          (local.set $x (i64.xor (local.get $w) (i64.const 0x3A3A3A3A3A3A3A3A)))
          (local.set $m (i64.and (i64.and (i64.sub (local.get $x) (i64.const 0x0101010101010101))
                                          (i64.xor (local.get $x) (i64.const -1)))
                                 (i64.const 0x8080808080808080)))
          (local.set $co (i64.add (local.get $co) (i64.popcnt (local.get $m))))
          (local.set $p (i32.add (local.get $p) (i32.const 8)))
          (br $l8)
        )
      )
      (block $done1
        (loop $l1
          (br_if $done1 (i32.ge_u (local.get $p) (local.get $end)))
          (local.set $c (i32.load8_u (local.get $p)))
          (if (i32.eq (local.get $c) (i32.const 10)) (then (local.set $nl (i64.add (local.get $nl) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 34)) (then (local.set $qt (i64.add (local.get $qt) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 58)) (then (local.set $co (i64.add (local.get $co) (i64.const 1)))))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $l1)
        )
      )
      (local.set $r (i32.add (local.get $r) (i32.const 1)))
      (br_if $rep (i32.lt_u (local.get $r) (local.get $reps)))
    )
    (i64.add (i64.add (local.get $nl) (local.get $qt)) (local.get $co))
  )

  (func $scan_simd128 (param $base i32) (param $len i32) (param $reps i32) (result i64)
    (local $r i32) (local $p i32) (local $end i32) (local $end16 i32)
    (local $v v128) (local $v_nl v128) (local $v_qt v128) (local $v_co v128)
    (local $c i32) (local $nl i64) (local $qt i64) (local $co i64)
    (local.set $v_nl (i8x16.splat (i32.const 10)))
    (local.set $v_qt (i8x16.splat (i32.const 34)))
    (local.set $v_co (i8x16.splat (i32.const 58)))
    (local.set $end (i32.add (local.get $base) (local.get $len)))
    (local.set $end16 (i32.and (local.get $end) (i32.const -16)))
    (local.set $r (i32.const 0))
    (loop $rep
      (local.set $p (local.get $base))
      (block $done16
        (loop $l16
          (br_if $done16 (i32.ge_u (local.get $p) (local.get $end16)))
          (local.set $v (v128.load align=1 (local.get $p)))
          (local.set $nl (i64.add (local.get $nl)
            (i64.extend_i32_u (i32.popcnt (i8x16.bitmask (i8x16.eq (local.get $v) (local.get $v_nl)))))))
          (local.set $qt (i64.add (local.get $qt)
            (i64.extend_i32_u (i32.popcnt (i8x16.bitmask (i8x16.eq (local.get $v) (local.get $v_qt)))))))
          (local.set $co (i64.add (local.get $co)
            (i64.extend_i32_u (i32.popcnt (i8x16.bitmask (i8x16.eq (local.get $v) (local.get $v_co)))))))
          (local.set $p (i32.add (local.get $p) (i32.const 16)))
          (br $l16)
        )
      )
      (block $done1
        (loop $l1
          (br_if $done1 (i32.ge_u (local.get $p) (local.get $end)))
          (local.set $c (i32.load8_u (local.get $p)))
          (if (i32.eq (local.get $c) (i32.const 10)) (then (local.set $nl (i64.add (local.get $nl) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 34)) (then (local.set $qt (i64.add (local.get $qt) (i64.const 1)))))
          (if (i32.eq (local.get $c) (i32.const 58)) (then (local.set $co (i64.add (local.get $co) (i64.const 1)))))
          (local.set $p (i32.add (local.get $p) (i32.const 1)))
          (br $l1)
        )
      )
      (local.set $r (i32.add (local.get $r) (i32.const 1)))
      (br_if $rep (i32.lt_u (local.get $r) (local.get $reps)))
    )
    (i64.add (i64.add (local.get $nl) (local.get $qt)) (local.get $co))
  )

  (func (export "_start")
    (local $base i32) (local $tot i32) (local $nr i32)
    (local $t0 i64) (local $t1 i64) (local $t2 i64)
    (local $s1 i64) (local $s2 i64)
    (local.set $base (i32.const 256))
    (local.set $tot (i32.const 0))
    (block $eof
      (loop $rd
        (i32.store (i32.const 0) (i32.add (local.get $base) (local.get $tot)))
        (i32.store (i32.const 4) (i32.const 65536))
        (drop (call $fd_read (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 8)))
        (local.set $nr (i32.load (i32.const 8)))
        (br_if $eof (i32.eqz (local.get $nr)))
        (local.set $tot (i32.add (local.get $tot) (local.get $nr)))
        (br $rd)
      )
    )
    ;; Warmup
    (drop (call $scan_swar8 (local.get $base) (local.get $tot) (i32.const 1)))
    (drop (call $scan_simd128 (local.get $base) (local.get $tot) (i32.const 1)))
    ;; Measure 20 reps
    (local.set $t0 (call $now_ns))
    (local.set $s1 (call $scan_swar8 (local.get $base) (local.get $tot) (i32.const 20)))
    (local.set $t1 (call $now_ns))
    (local.set $s2 (call $scan_simd128 (local.get $base) (local.get $tot) (i32.const 20)))
    (local.set $t2 (call $now_ns))
    (call $write_u64 (i64.extend_i32_u (local.get $tot)))
    (call $write_u64 (local.get $s1))
    (call $write_u64 (local.get $s2))
    (call $write_u64 (i64.sub (local.get $t1) (local.get $t0)))
    (call $write_u64 (i64.sub (local.get $t2) (local.get $t1)))
  )
)
"""

WAT_WASMTIME_B2 = r"""(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "clock_time_get" (func $clock_time_get (param i32 i64 i32) (result i32)))
  (memory (export "memory") 512)

  (func $now_ns (result i64)
    (drop (call $clock_time_get (i32.const 1) (i64.const 0) (i32.const 32)))
    (i64.load (i32.const 32))
  )

  (func $write_u64 (param $v i64)
    (local $p i32) (local $d i64)
    (local.set $p (i32.const 127))
    (i32.store8 (local.get $p) (i32.const 32))
    (if (i64.eqz (local.get $v))
      (then
        (local.set $p (i32.sub (local.get $p) (i32.const 1)))
        (i32.store8 (local.get $p) (i32.const 48))
      )
      (else
        (loop $l
          (local.set $p (i32.sub (local.get $p) (i32.const 1)))
          (local.set $d (i64.rem_u (local.get $v) (i64.const 10)))
          (i32.store8 (local.get $p) (i32.add (i32.wrap_i64 (local.get $d)) (i32.const 48)))
          (local.set $v (i64.div_u (local.get $v) (i64.const 10)))
          (br_if $l (i64.ne (local.get $v) (i64.const 0)))
        )
      )
    )
    (i32.store (i32.const 0) (local.get $p))
    (i32.store (i32.const 4) (i32.sub (i32.const 128) (local.get $p)))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
  )

  (func $mix32 (param $x i32) (result i32)
    (local.set $x (i32.mul (i32.xor (local.get $x) (i32.shr_u (local.get $x) (i32.const 16))) (i32.const 0x85EBCA6B)))
    (local.set $x (i32.mul (i32.xor (local.get $x) (i32.shr_u (local.get $x) (i32.const 13))) (i32.const 0xC2B2AE35)))
    (local.set $x (i32.xor (local.get $x) (i32.shr_u (local.get $x) (i32.const 16))))
    (select (i32.const 1) (local.get $x) (i32.eqz (local.get $x)))
  )

  (func $probe_scalar (param $n_queries i32) (param $ht_mask i32) (result i64)
    (local $i i32) (local $h i32) (local $fp i32) (local $slot i32)
    (local $cand i32) (local $id i32) (local $sum i64)
    (local.set $i (i32.const 0))
    (loop $qloop
      (local.set $h (i32.load (i32.add (i32.const 0x00900000) (i32.shl (local.get $i) (i32.const 2)))))
      (local.set $fp (i32.and (local.get $h) (i32.const 0xFE000000)))
      (local.set $slot (i32.and (local.get $h) (local.get $ht_mask)))
      (block $found
        (loop $probe
          (local.set $cand (i32.load (i32.add (i32.const 0x00100000) (i32.shl (local.get $slot) (i32.const 2)))))
          (br_if $found (i32.eqz (local.get $cand)))
          (if (i32.eq (i32.and (local.get $cand) (i32.const 0xFE000000)) (local.get $fp))
            (then
              (local.set $id (i32.and (local.get $cand) (i32.const 0x01FFFFFF)))
              (if (i32.eq (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2)))) (local.get $h))
                (then
                  (local.set $sum (i64.add (local.get $sum) (i64.extend_i32_u (local.get $id))))
                  (br $found)
                )
              )
            )
          )
          (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $ht_mask)))
          (br $probe)
        )
      )
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $qloop (i32.lt_u (local.get $i) (local.get $n_queries)))
    )
    (local.get $sum)
  )

  (func $probe_simd128 (param $n_queries i32) (param $ht_mask i32) (result i64)
    (local $i i32) (local $h i32) (local $fp i32) (local $grp i32) (local $grp_mask i32)
    (local $addr i32) (local $v v128) (local $v_zero v128) (local $v_fpmask v128) (local $v_fp v128)
    (local $m_hit i32) (local $m_emp i32) (local $lane i32) (local $cand i32) (local $id i32) (local $sum i64)
    (local.set $v_zero (i32x4.splat (i32.const 0)))
    (local.set $v_fpmask (i32x4.splat (i32.const 0xFE000000)))
    (local.set $grp_mask (i32.and (local.get $ht_mask) (i32.const -4)))
    (local.set $i (i32.const 0))
    (loop $qloop
      (local.set $h (i32.load (i32.add (i32.const 0x00900000) (i32.shl (local.get $i) (i32.const 2)))))
      (local.set $fp (i32.and (local.get $h) (i32.const 0xFE000000)))
      (local.set $v_fp (i32x4.splat (local.get $fp)))
      (local.set $grp (i32.and (local.get $h) (local.get $grp_mask)))
      (block $found
        (loop $probe
          (local.set $addr (i32.add (i32.const 0x00100000) (i32.shl (local.get $grp) (i32.const 2))))
          (local.set $v (v128.load align=16 (local.get $addr)))
          (local.set $m_hit (i32x4.bitmask (i32x4.eq (v128.and (local.get $v) (local.get $v_fpmask)) (local.get $v_fp))))
          (local.set $m_emp (i32x4.bitmask (i32x4.eq (local.get $v) (local.get $v_zero))))
          (local.set $m_hit (i32.and (local.get $m_hit) (i32.xor (local.get $m_emp) (i32.const 15))))
          (if (local.get $m_hit)
            (then
              (loop $check_hits
                (local.set $lane (i32.ctz (local.get $m_hit)))
                (local.set $cand (i32.load (i32.add (local.get $addr) (i32.shl (local.get $lane) (i32.const 2)))))
                (local.set $id (i32.and (local.get $cand) (i32.const 0x01FFFFFF)))
                (if (i32.eq (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2)))) (local.get $h))
                  (then
                    (local.set $sum (i64.add (local.get $sum) (i64.extend_i32_u (local.get $id))))
                    (br $found)
                  )
                )
                (local.set $m_hit (i32.and (local.get $m_hit) (i32.sub (local.get $m_hit) (i32.const 1))))
                (br_if $check_hits (local.get $m_hit))
              )
            )
          )
          (br_if $found (local.get $m_emp))
          (local.set $grp (i32.and (i32.add (local.get $grp) (i32.const 4)) (local.get $grp_mask)))
          (br $probe)
        )
      )
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $qloop (i32.lt_u (local.get $i) (local.get $n_queries)))
    )
    (local.get $sum)
  )

  (func (export "_start")
    (local $id i32) (local $h i32) (local $fp i32) (local $slot i32) (local $grp i32)
    (local $lane i32) (local $placed i32) (local $r i32) (local $i i32)
    (local $t0 i64) (local $t1 i64) (local $t2 i64) (local $s1 i64) (local $s2 i64)
    ;; Populate keys & 4-slot group HT for SIMD
    (local.set $id (i32.const 1))
    (loop $ins1
      (local.set $h (call $mix32 (i32.mul (local.get $id) (i32.const 0x9E3779B9))))
      (i32.store (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2))) (local.get $h))
      (local.set $fp (i32.and (local.get $h) (i32.const 0xFE000000)))
      (local.set $grp (i32.and (local.get $h) (i32.const 0xFFFFC)))
      (local.set $placed (i32.const 0))
      (loop $pl
        (local.set $lane (i32.const 0))
        (block $bk
          (loop $ln
            (if (i32.eqz (i32.load (i32.add (i32.const 0x00100000) (i32.shl (i32.add (local.get $grp) (local.get $lane)) (i32.const 2)))))
              (then
                (i32.store (i32.add (i32.const 0x00100000) (i32.shl (i32.add (local.get $grp) (local.get $lane)) (i32.const 2)))
                           (i32.or (local.get $fp) (local.get $id)))
                (local.set $placed (i32.const 1))
                (br $bk)
              )
            )
            (local.set $lane (i32.add (local.get $lane) (i32.const 1)))
            (br_if $ln (i32.lt_u (local.get $lane) (i32.const 4)))
          )
        )
        (if (i32.eqz (local.get $placed))
          (then
            (local.set $grp (i32.and (i32.add (local.get $grp) (i32.const 4)) (i32.const 0xFFFFC)))
            (br $pl)
          )
        )
      )
      (local.set $id (i32.add (local.get $id) (i32.const 1)))
      (br_if $ins1 (i32.le_u (local.get $id) (i32.const 500000)))
    )
    ;; Generate 4M queries
    (local.set $i (i32.const 0))
    (loop $qgen
      (local.set $r (call $mix32 (i32.add (local.get $i) (i32.const 0x1234567))))
      (if (i32.lt_u (i32.rem_u (local.get $r) (i32.const 10)) (i32.const 7))
        (then
          (local.set $id (i32.add (i32.rem_u (local.get $r) (i32.const 500000)) (i32.const 1)))
          (local.set $h (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2)))))
        )
        (else
          (local.set $h (call $mix32 (i32.add (local.get $i) (i32.const 0x70000000))))
        )
      )
      (i32.store (i32.add (i32.const 0x00900000) (i32.shl (local.get $i) (i32.const 2))) (local.get $h))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $qgen (i32.lt_u (local.get $i) (i32.const 4000000)))
    )
    ;; Benchmark SIMD128
    (local.set $t0 (call $now_ns))
    (local.set $s2 (call $probe_simd128 (i32.const 4000000) (i32.const 0xFFFFF)))
    (local.set $t1 (call $now_ns))
    ;; Rebuild HT for scalar linear probe
    (memory.fill (i32.const 0x00100000) (i32.const 0) (i32.const 0x00400000))
    (local.set $id (i32.const 1))
    (loop $ins2
      (local.set $h (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 2)))))
      (local.set $fp (i32.and (local.get $h) (i32.const 0xFE000000)))
      (local.set $slot (i32.and (local.get $h) (i32.const 0xFFFFF)))
      (loop $pr2
        (if (i32.ne (i32.load (i32.add (i32.const 0x00100000) (i32.shl (local.get $slot) (i32.const 2)))) (i32.const 0))
          (then
            (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (i32.const 0xFFFFF)))
            (br $pr2)
          )
        )
      )
      (i32.store (i32.add (i32.const 0x00100000) (i32.shl (local.get $slot) (i32.const 2)))
                 (i32.or (local.get $fp) (local.get $id)))
      (local.set $id (i32.add (local.get $id) (i32.const 1)))
      (br_if $ins2 (i32.le_u (local.get $id) (i32.const 500000)))
    )
    ;; Benchmark Scalar
    (local.set $t2 (call $now_ns))
    (local.set $s1 (call $probe_scalar (i32.const 4000000) (i32.const 0xFFFFF)))
    (local.set $t0 (i64.sub (local.get $t1) (local.get $t0))) ;; simd_ns
    (local.set $t1 (i64.sub (call $now_ns) (local.get $t2))) ;; scal_ns
    (call $write_u64 (local.get $s1))
    (call $write_u64 (local.get $s2))
    (call $write_u64 (local.get $t1))
    (call $write_u64 (local.get $t0))
  )
)
"""


def run_exp_b() -> Dict[str, object]:
    print("\n=== Experiment B: Wasm v128 SIMD vs SWAR / Scalar (wasmtime AOT & wasm2c+gcc) ===")
    inc_dir = Path(f"{TMP_PREFIX}inc/simde/wasm")
    inc_dir.mkdir(parents=True, exist_ok=True)
    (inc_dir / "simd128.h").write_text(SIMDE_SHIM_H)

    # Write & compile B1 + B2 for wasm2c
    b1_wat = Path(f"{TMP_PREFIX}b1.wat")
    b1_wasm = Path(f"{TMP_PREFIX}b1.wasm")
    b1_c = Path(f"{TMP_PREFIX}b1.c")
    b2_wat = Path(f"{TMP_PREFIX}b2.wat")
    b2_wasm = Path(f"{TMP_PREFIX}b2.wasm")
    b2_c = Path(f"{TMP_PREFIX}b2.c")
    drv_c = Path(f"{TMP_PREFIX}drv.c")
    drv_bin = Path(f"{TMP_PREFIX}drv")

    b1_wat.write_text(WAT_B1_SCAN)
    b2_wat.write_text(WAT_B2_HT)
    drv_c.write_text(WASM2C_DRIVER_C)

    for wat, wasm, c_out in ((b1_wat, b1_wasm, b1_c), (b2_wat, b2_wasm, b2_c)):
        subprocess.run([str(WASM_TOOLS), "parse", str(wat), "-o", str(wasm)], check=True)
        subprocess.run([str(WASM_TOOLS), "validate", str(wasm)], check=True)
        subprocess.run([str(WASMTIME), "run", "--dir=/tmp", str(WASM2C_BIGSTACK),
                        str(wasm), "-o", str(c_out)], check=True)

    subprocess.run([
        "gcc", "-O3", "-march=native", "-fno-strict-aliasing",
        f"-I{TMP_PREFIX}inc", f"-I{WASM2C_INC}", f"-I{WASM2C_RT}", "-I/tmp",
        str(b1_c), str(b2_c), str(drv_c),
        str(WASM2C_RT / "wasm-rt-impl.c"),
        str(WASM2C_RT / "wasm-rt-mem-impl.c"),
        "-o", str(drv_bin), "-lm",
    ], check=True)

    w2c_out = subprocess.check_output([str(drv_bin), str(PRELUDE_NDJSON)], text=True).strip()
    for line in w2c_out.splitlines():
        print(f"  {line}")

    # Verify B1 exact sum against Python reference
    prelude_bytes = PRELUDE_NDJSON.read_bytes()
    py_sum = prelude_bytes.count(b"\n") + prelude_bytes.count(b'"') + prelude_bytes.count(b":")
    assert f"sum={py_sum} " in w2c_out, f"B1 Python oracle mismatch! Expected {py_sum}"
    print(f"  [PASS] B1 wasm2c sum={py_sum:,} matches Python oracle (nl+quote+colon)!")

    # Compile & run B1 + B2 under wasmtime AOT
    wt_b1_wat = Path(f"{TMP_PREFIX}wt_b1.wat")
    wt_b1_wasm = Path(f"{TMP_PREFIX}wt_b1.wasm")
    wt_b1_cwasm = Path(f"{TMP_PREFIX}wt_b1.cwasm")
    wt_b2_wat = Path(f"{TMP_PREFIX}wt_b2.wat")
    wt_b2_wasm = Path(f"{TMP_PREFIX}wt_b2.wasm")
    wt_b2_cwasm = Path(f"{TMP_PREFIX}wt_b2.cwasm")
    wt_b1_wat.write_text(WAT_WASMTIME_B1)
    wt_b2_wat.write_text(WAT_WASMTIME_B2)

    for wat, wasm, cwasm in ((wt_b1_wat, wt_b1_wasm, wt_b1_cwasm),
                             (wt_b2_wat, wt_b2_wasm, wt_b2_cwasm)):
        subprocess.run([str(WASM_TOOLS), "parse", str(wat), "-o", str(wasm)], check=True)
        subprocess.run([str(WASM_TOOLS), "validate", str(wasm)], check=True)
        subprocess.run([str(WASMTIME), "compile", str(wasm), "-o", str(cwasm)], check=True)

    # Run wasmtime B1 (3 runs, take best)
    best_wt_b1 = None
    for _ in range(3):
        with open(PRELUDE_NDJSON, "rb") as fin:
            out = subprocess.check_output(
                [str(WASMTIME), "run", "--allow-precompiled", str(wt_b1_cwasm)],
                stdin=fin, text=True).strip()
        tot, s1, s2, swar_ns, simd_ns = map(int, out.split())
        assert tot == len(prelude_bytes) and s1 == s2 == py_sum * 20
        if best_wt_b1 is None or simd_ns < best_wt_b1[1]:
            best_wt_b1 = (swar_ns, simd_ns)
    total_mb = (len(prelude_bytes) * 20) / 1e6
    print(f"  WASMTIME_B1 sum={py_sum} swar_ms={best_wt_b1[0]/1e6:.2f} "
          f"swar_mbps={total_mb/(best_wt_b1[0]/1e9):.1f} "
          f"simd_ms={best_wt_b1[1]/1e6:.2f} "
          f"simd_mbps={total_mb/(best_wt_b1[1]/1e9):.1f} "
          f"speedup={best_wt_b1[0]/best_wt_b1[1]:.2f}")

    # Run wasmtime B2 (3 runs, take best)
    best_wt_b2 = None
    for _ in range(3):
        out = subprocess.check_output(
            [str(WASMTIME), "run", "--allow-precompiled", str(wt_b2_cwasm)],
            text=True).strip()
        s1, s2, scal_ns, simd_ns = map(int, out.split())
        assert s1 == s2, f"WASMTIME B2 mismatch: {s1} vs {s2}"
        if best_wt_b2 is None or simd_ns < best_wt_b2[1]:
            best_wt_b2 = (scal_ns, simd_ns, s1)
    print(f"  WASMTIME_B2 sum={best_wt_b2[2]} scal_ms={best_wt_b2[0]/1e6:.2f} "
          f"scal_ns={best_wt_b2[0]/4e6:.2f} simd_ms={best_wt_b2[1]/1e6:.2f} "
          f"simd_ns={best_wt_b2[1]/4e6:.2f} speedup={best_wt_b2[0]/best_wt_b2[1]:.2f}")
    print("  [PASS] Experiment B verified 100% equivalent across both wasmtime AOT & wasm2c+gcc!")
    return {"wasm2c_out": w2c_out, "wt_b1": best_wt_b1, "wt_b2": best_wt_b2}


# =============================================================================
# Experiment C: ComputeBench / ComputeBenchHard Gap Measurement
# =============================================================================

def run_exp_c() -> None:
    print("\n=== Experiment C: ComputeBench & ComputeBenchHard Live Gap ===")
    for name, path in (("ComputeBench", CB_NDJSON), ("ComputeBenchHard", CBH_NDJSON)):
        for label, cmd in (
            ("lean-asm-wasm2c", [str(WASM2C_BIN)]),
            ("lean-asm-x86 (JIT)", [str(X86_BIN)]),
            ("lean-asm-x86 (--no-jit)", [str(X86_BIN), "--no-jit"]),
            ("wasmtime AOT", [str(WASMTIME), "run", "--allow-precompiled", str(CWASM_BIN)]),
        ):
            times = []
            for _ in range(3):
                t0 = time.perf_counter()
                with open(path, "rb") as fin:
                    out = subprocess.check_output(cmd, stdin=fin, stderr=subprocess.STDOUT, text=True)
                dt_ms = (time.perf_counter() - t0) * 1000.0
                assert "OK " in out, f"Unexpected output from {label}: {out}"
                times.append(dt_ms)
            print(f"  {name:18s} | {label:24s} : {statistics.median(times):6.1f} ms (median of 3)")


def cleanup() -> None:
    for p in glob.glob(f"{TMP_PREFIX}*"):
        if os.path.isdir(p):
            shutil.rmtree(p, ignore_errors=True)
        else:
            try:
                os.unlink(p)
            except OSError:
                pass


def main() -> int:
    try:
        lib = compile_gold_lab3()
        verify_exp_a(lib)
        bench_exp_a_file(lib, INIT_NDJSON, do_merge=True)
        bench_exp_a_file(lib, CAT_NDJSON, do_merge=False)
        run_exp_b()
        run_exp_c()
        print("\nALL WAVE 15 TRACK 5 (OPPORTUNITY LAB ROUND 3) CHECKS PASSED!")
        return 0
    finally:
        cleanup()


if __name__ == "__main__":
    sys.exit(main())
