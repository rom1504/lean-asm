#!/usr/bin/env python3
"""Wave 14 Track 6 — Hand-Written x86_64 Assembly Opportunity Lab Round 2:
Core Kernel Hot Paths (H1–H4).

Compiles x86_64/gold_lab2.s into /tmp/t6_gold_lab2.so, verifies 100% exact
equivalence of all 4 Gold-Standard x86_64 core kernel hot-path implementations
against Python reference oracles, and benchmarks baseline vs. Gold x86_64:

  H1: expr_mk_app Hash-Consing (1M ops, 90% hot transient hit + 10% miss)
      (a) 128 MiB DRAM Global HT
      (b) 2-way L2 512 KiB App Cache + 7-bit Fingerprint HT
      (c) Gold x86_64 64 KiB 16B Compact Transient Pool + prefetcht0 + branchless probe

  H2: r2_inst_rev_closed DAG Substitution (10,000-node shared App/Lam DAG)
      (a) Recursive + 512 KiB L2 Subst Cache
      (b) Gold x86_64 Register-Resident Worklist + 16 KiB L1 Cache + Inline Leaf Fast-Path

  H3: whnf Spine Unwinding + Indirect Jump-Table Dispatch (1M realistic Exprs)
      (a) Branch-Chain + Memory g_sp_a + 1-step Lam beta
      (b) Gold x86_64 Bitmask Fast-Ret + Reg-Only Spine + PIC Jump Table + Batched Lam Beta

  H4: Vectorized SSE2 (16-byte pcmpeqb/pmovmskb) NDJSON Scanner
      Real corpora/Init.Prelude.ndjson (3.81 MiB, 65,406 lines)
      (a) Byte-by-byte + Scalar Decimal
      (b) 8-byte SWAR + Scalar Decimal
      (c) Gold x86_64 16-byte SSE2 + Branchless SSE2/SWAR 8-Digit Decimal Parser

Cleans up all /tmp/t6_* temporary files on exit.
"""

from __future__ import annotations

import ctypes
import glob
import mmap
import os
import random
import statistics
import struct
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
X86_DIR = Path(__file__).resolve().parent
GOLD_ASM = X86_DIR / "gold_lab2.s"
TMP_PREFIX = "/tmp/t6_"
GOLD_OBJ = Path(f"{TMP_PREFIX}gold_lab2.o")
GOLD_SO = Path(f"{TMP_PREFIX}gold_lab2.so")
PRELUDE_NDJSON = ROOT / "corpora" / "Init.Prelude.ndjson"

EXPR_BVAR = 0
EXPR_FVAR = 1
EXPR_SORT = 2
EXPR_CONST = 3
EXPR_APP = 4
EXPR_LAM = 5
EXPR_FORALL = 6
EXPR_LET = 7
EXPR_LIT_NAT = 8
EXPR_LIT_STR = 9
EXPR_PROJ = 10
EXPR_MDATA = 11


# =============================================================================
# ctypes Struct Definitions (matching gold_lab2.s offsets exactly)
# =============================================================================

class H1Ctx(ctypes.Structure):
    _fields_ = [
        ("arena", ctypes.c_void_p),      # +0
        ("ht", ctypes.c_void_p),         # +8
        ("ht_mask", ctypes.c_uint64),    # +16
        ("l2_cache", ctypes.c_void_p),   # +24
        ("l1_pool", ctypes.c_void_p),    # +32
        ("ops", ctypes.c_void_p),        # +40
        ("out_ids", ctypes.c_void_p),    # +48
        ("n_ops", ctypes.c_uint64),      # +56
        ("expr_cnt", ctypes.c_uint32),   # +64
        ("epoch", ctypes.c_uint32),      # +68
        ("hits", ctypes.c_uint64),       # +72
        ("misses", ctypes.c_uint64),     # +80
    ]


class H2Ctx(ctypes.Structure):
    _fields_ = [
        ("arena", ctypes.c_void_p),      # +0
        ("args", ctypes.c_void_p),       # +8
        ("n", ctypes.c_uint64),          # +16
        ("cache_l2", ctypes.c_void_p),   # +24
        ("cache_l1", ctypes.c_void_p),   # +32
        ("worklist", ctypes.c_void_p),   # +40
        ("app_ht", ctypes.c_void_p),     # +48
        ("root_e", ctypes.c_uint32),     # +56
        ("expr_cnt", ctypes.c_uint32),   # +60
        ("epoch", ctypes.c_uint32),      # +64
        ("pad", ctypes.c_uint32),        # +68
        ("bvar_table", ctypes.c_void_p), # +72
        ("nodes_visited", ctypes.c_uint64), # +80
    ]


class H3Ctx(ctypes.Structure):
    _fields_ = [
        ("arena", ctypes.c_void_p),        # +0
        ("const_unfold", ctypes.c_void_p), # +8
        ("fvar_val", ctypes.c_void_p),     # +16
        ("queries", ctypes.c_void_p),      # +24
        ("out_res", ctypes.c_void_p),      # +32
        ("n_queries", ctypes.c_uint64),    # +40
        ("work_stack", ctypes.c_void_p),   # +48
        ("g_sp_a", ctypes.c_uint32),       # +56
        ("pad", ctypes.c_uint32),          # +60
    ]


class H4Result(ctypes.Structure):
    _fields_ = [
        ("line_count", ctypes.c_uint64), # +0
        ("ie_count", ctypes.c_uint64),   # +8
        ("in_count", ctypes.c_uint64),   # +16
        ("app_count", ctypes.c_uint64),  # +24
        ("str_count", ctypes.c_uint64),  # +32
        ("u32_count", ctypes.c_uint64),  # +40
        ("u32_sum", ctypes.c_uint64),    # +48
        ("str_bytes", ctypes.c_uint64),  # +56
    ]


def buf_addr(buf) -> int:
    return ctypes.addressof(buf)


def mmap_addr(mm: mmap.mmap) -> int:
    return ctypes.addressof(ctypes.c_char.from_buffer(mm))


# =============================================================================
# Build & Load gold_lab2.s -> /tmp/t6_gold_lab2.so
# =============================================================================

def compile_and_load() -> Tuple[ctypes.CDLL, Dict[str, int]]:
    subprocess.run(["as", "--64", str(GOLD_ASM), "-o", str(GOLD_OBJ)], check=True)
    subprocess.run(["ld", "-shared", str(GOLD_OBJ), "-o", str(GOLD_SO)], check=True)

    nm_out = subprocess.check_output(["nm", "-S", str(GOLD_SO)], text=True)
    sizes: Dict[str, int] = {}
    for line in nm_out.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] == "T":
            sizes[parts[3]] = int(parts[1], 16)

    lib = ctypes.CDLL(str(GOLD_SO))
    lib.lab2_now_ns.argtypes = []
    lib.lab2_now_ns.restype = ctypes.c_uint64

    for fn in ("h1_baseline_global_ht", "h1_l2_cache_fp_ht", "h1_gold_transient_pool", "h1_gold_transient_only"):
        f = getattr(lib, fn)
        f.argtypes = [ctypes.POINTER(H1Ctx)]
        f.restype = ctypes.c_uint64

    for fn in ("h2_baseline_rec_subst", "h2_gold_worklist_l1_subst"):
        f = getattr(lib, fn)
        f.argtypes = [ctypes.POINTER(H2Ctx)]
        f.restype = ctypes.c_uint32

    for fn in ("h3_baseline_branch_whnf", "h3_gold_jumptable_whnf"):
        f = getattr(lib, fn)
        f.argtypes = [ctypes.POINTER(H3Ctx)]
        f.restype = ctypes.c_uint64

    for fn in ("h4_baseline_byte_scan", "h4_swar8_scan", "h4_gold_sse2_scan"):
        f = getattr(lib, fn)
        f.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.POINTER(H4Result)]
        f.restype = ctypes.c_uint64

    return lib, sizes


def mix32(x: int) -> int:
    x &= 0xFFFFFFFF
    x ^= (x >> 16)
    x = (x * 0x85EBCA6B) & 0xFFFFFFFF
    x ^= (x >> 13)
    x = (x * 0xC2B2AE35) & 0xFFFFFFFF
    x ^= (x >> 16)
    return x


def app_hash(fn: int, arg: int) -> int:
    h = (((fn * 0x85EBCA6B) & 0xFFFFFFFF) ^ ((arg * 0xC2B2AE35) & 0xFFFFFFFF) ^ 0x55555555) & 0xFFFFFFFF
    return mix32(h)


# =============================================================================
# H1: expr_mk_app Hash-Consing Benchmark & Verification
# =============================================================================

def run_h1(lib: ctypes.CDLL, sizes: Dict[str, int]) -> Dict[str, float]:
    print("\n" + "=" * 78)
    print("H1: expr_mk_app Hash-Consing (1,000,000 ops: 90% hot transient + 10% cold/miss)")
    print("=" * 78)

    N_OPS = 1_000_000
    HT_SLOTS = 1 << 25          # 33,554,432 slots x 4B = 128 MiB DRAM HT!
    HT_MASK = HT_SLOTS - 1
    BASE_NODES = 16_384         # leaf Const/BVar nodes
    HOT_SET_SIZE = 2_048        # hot transient working set (90% of lookups)
    COLD_UNIQUE = 100_000       # cold/new transient App nodes (10% of lookups)
    MAX_EXPR = BASE_NODES + HOT_SET_SIZE + COLD_UNIQUE + 10_000

    rng = random.Random(140601)

    # Generate hot set & cold/new pairs
    hot_pairs = [(rng.randrange(1, BASE_NODES), rng.randrange(1, BASE_NODES)) for _ in range(HOT_SET_SIZE)]
    cold_pairs = [(rng.randrange(1, BASE_NODES), rng.randrange(1, BASE_NODES)) for _ in range(COLD_UNIQUE)]

    # Build 1M operation trace: 90% hot transient hits, 10% cold misses/new inserts
    ops_arr = (ctypes.c_uint64 * N_OPS)()
    py_map: Dict[Tuple[int, int], int] = {}
    py_cnt = BASE_NODES
    py_expected_sum = 0
    py_sample_ids: List[int] = []

    cold_idx = 0
    for i in range(N_OPS):
        if rng.random() < 0.90:
            fn, arg = hot_pairs[rng.randrange(HOT_SET_SIZE)]
        else:
            fn, arg = cold_pairs[cold_idx % COLD_UNIQUE]
            cold_idx += 1
        ops_arr[i] = (arg << 32) | fn
        key = (fn, arg)
        eid = py_map.get(key)
        if eid is None:
            eid = py_cnt
            py_cnt += 1
            py_map[key] = eid
        py_expected_sum += eid
        if i < 64 or i >= N_OPS - 64:
            py_sample_ids.append(eid)

    # Allocate 128 MiB HT, Arena, L2 512 KiB cache, L1/L2 128 KiB pool
    arena_bytes = MAX_EXPR * 32
    arena_mm = mmap.mmap(-1, arena_bytes)
    ht_mm = mmap.mmap(-1, HT_SLOTS * 4)
    l2_buf = (ctypes.c_uint8 * (16384 * 32))()   # 512 KiB (16384 sets x 2 ways x 16B)
    l1_buf = (ctypes.c_uint8 * (4096 * 64))()    # 256 KiB (4096 sets x 4 ways x 16B = 64B cache line)
    out_ids = (ctypes.c_uint32 * N_OPS)()

    # Initialize base leaf nodes in arena
    for nid in range(1, BASE_NODES):
        struct.pack_into("<IIIIIIII", arena_mm, nid * 32, EXPR_CONST, nid, 0, 0, 0, nid, 0, 0)

    # Build a 64 KiB repeating 50%-load-factor persistent HT tile (simulating 16.7M
    # Mathlib persistent Const/Lam/Forall entries in the 33.5M-slot 128 MiB HT!).
    tile_slots = 16384
    tile_raw = bytearray(tile_slots * 4)
    tile_fp = bytearray(tile_slots * 4)
    for s in range(tile_slots):
        if rng.random() < 0.50:
            cid = rng.randrange(1, BASE_NODES)
            fp7 = (rng.randrange(128)) << 25
            struct.pack_into("<I", tile_raw, s * 4, cid)
            struct.pack_into("<I", tile_fp, s * 4, fp7 | cid)

    tile_raw_bytes = bytes(tile_raw)
    tile_fp_bytes = bytes(tile_fp)

    def fill_ht_50pct(use_fp: bool) -> None:
        tile = tile_fp_bytes if use_fp else tile_raw_bytes
        chunk = tile * 64  # 4 MiB chunk
        for off in range(0, HT_SLOTS * 4, len(chunk)):
            ht_mm[off : off + len(chunk)] = chunk

    def bench_variant(name: str, fn_name: str, use_fp: bool, runs: int = 3) -> Tuple[float, int]:
        fn = getattr(lib, fn_name)
        times_ns: List[int] = []
        last_chk = 0
        for r in range(runs + 1):  # 1 warmup + runs
            # Fresh 50%-loaded 128 MiB HT & caches for every run
            fill_ht_50pct(use_fp)
            ctypes.memset(buf_addr(l2_buf), 0, len(l2_buf))
            ctypes.memset(buf_addr(l1_buf), 0, len(l1_buf))

            ctx = H1Ctx(
                arena=mmap_addr(arena_mm),
                ht=mmap_addr(ht_mm),
                ht_mask=HT_MASK,
                l2_cache=buf_addr(l2_buf),
                l1_pool=buf_addr(l1_buf),
                ops=buf_addr(ops_arr),
                out_ids=buf_addr(out_ids),
                n_ops=N_OPS,
                expr_cnt=BASE_NODES,
                epoch=r + 1,
                hits=0,
                misses=0,
            )
            t0 = lib.lab2_now_ns()
            chk = fn(ctypes.byref(ctx))
            t1 = lib.lab2_now_ns()
            last_chk = chk

            # Verify 100% exact equivalence on first run
            if r == 0:
                assert chk == py_expected_sum, f"{fn_name}: checksum mismatch {chk} != {py_expected_sum}"
                assert ctx.expr_cnt == py_cnt, f"{fn_name}: expr_cnt mismatch {ctx.expr_cnt} != {py_cnt}"
                sample = [out_ids[i] for i in range(64)] + [out_ids[i] for i in range(N_OPS - 64, N_OPS)]
                assert sample == py_sample_ids, f"{fn_name}: sample ID mismatch!"
            else:
                times_ns.append(t1 - t0)

        med_ns = statistics.median(times_ns)
        ns_per_op = med_ns / N_OPS
        print(f"  {name:<42s} | {med_ns/1e6:7.2f} ms | {ns_per_op:6.2f} ns/op | size={sizes[fn_name]:3d} B | PASS")
        return ns_per_op, last_chk

    ns_base, _ = bench_variant("H1A Baseline (128 MiB DRAM HT, 50% load)", "h1_baseline_global_ht", False)
    ns_l2, _ = bench_variant("H1B L2 512 KiB 2-way + 7b FP HT", "h1_l2_cache_fp_ht", True)
    ns_gold, _ = bench_variant("H1C Gold x86_64 (256K 4-way CL + FP HT)", "h1_gold_transient_pool", True)

    # H1D: Dedicated Transient-Only 16B Open-Addressing Pool (zero 128 MiB DRAM HT touches!)
    trans_ht_mm = mmap.mmap(-1, 262144 * 16)  # 4 MiB compact 16B transient table (O(1) epoch clear!)
    times_d: List[int] = []
    for r in range(4):
        ctx = H1Ctx(
            arena=mmap_addr(arena_mm),
            ht=0,
            ht_mask=0,
            l2_cache=mmap_addr(trans_ht_mm),
            l1_pool=0,
            ops=buf_addr(ops_arr),
            out_ids=buf_addr(out_ids),
            n_ops=N_OPS,
            expr_cnt=BASE_NODES,
            epoch=r + 100,
            hits=0,
            misses=0,
        )
        t0 = lib.lab2_now_ns()
        chk = lib.h1_gold_transient_only(ctypes.byref(ctx))
        t1 = lib.lab2_now_ns()
        if r == 0:
            assert chk == py_expected_sum, f"h1_gold_transient_only: checksum mismatch {chk} != {py_expected_sum}"
            assert ctx.expr_cnt == py_cnt, f"h1_gold_transient_only: expr_cnt mismatch"
        else:
            times_d.append(t1 - t0)
    med_d = statistics.median(times_d)
    ns_trans = med_d / N_OPS
    print(f"  {'H1D Gold Transient-Only Pool (0 DRAM HT)':<42s} | {med_d/1e6:7.2f} ms | {ns_trans:6.2f} ns/op | size={sizes['h1_gold_transient_only']:3d} B | PASS")
    trans_ht_mm.close()

    print(f"  --> Speedup: H1C vs Base = {ns_base / ns_gold:.2f}x | H1D (Transient-Only) vs Base = {ns_base / ns_trans:.2f}x ({ns_l2 / ns_trans:.2f}x vs L2+FP)")
    arena_mm.close()
    ht_mm.close()
    return {"h1_base_ns": ns_base, "h1_l2_ns": ns_l2, "h1_gold_ns": ns_gold, "h1_trans_ns": ns_trans}


# =============================================================================
# H2: r2_inst_rev_closed DAG Substitution Benchmark & Verification
# =============================================================================

def run_h2(lib: ctypes.CDLL, sizes: Dict[str, int]) -> Dict[str, float]:
    print("\n" + "=" * 78)
    print("H2: r2_inst_rev_closed DAG Substitution (10,000-node shared App/Lam DAG)")
    print("=" * 78)

    rng = random.Random(140602)
    DAG_NODES = 10_000
    MAX_EXPR = 200_000
    N_ARGS = 4
    ITERS = 200  # 200 full DAG substitutions = 2,000,000 logical DAG node ops!

    arena_mm = mmap.mmap(-1, MAX_EXPR * 32)
    cache_l2 = (ctypes.c_uint8 * (32768 * 16))()  # 512 KiB (32768 x 16B)
    cache_l1 = (ctypes.c_uint8 * (4096 * 8))()    # 32 KiB L1d-resident compact 8B cache (4096 x 8B)
    worklist = (ctypes.c_uint8 * (4096 * 16))()   # 64 KiB
    app_ht = (ctypes.c_uint8 * (65536 * 16))()    # 1 MiB
    bvar_table = (ctypes.c_uint32 * 256)()

    # Python representation of nodes for reference oracle
    py_nodes: List[Tuple] = [()]  # 1-indexed

    def emit_node(tag: int, a: int, b: int, c: int, d: int, lbr: int) -> int:
        nid = len(py_nodes)
        py_nodes.append((tag, a, b, c, d, lbr))
        struct.pack_into("<IIIIIIII", arena_mm, nid * 32, tag, a, b, c, d, nid, lbr, 0)
        return nid

    # Pre-allocate BVars 0..31
    for i in range(32):
        bid = emit_node(EXPR_BVAR, i, 0, 0, 0, i + 1)
        bvar_table[i] = bid

    # Pre-allocate closed Consts (4 closed args + 500 closed leaves)
    args_arr = (ctypes.c_uint32 * N_ARGS)()
    for i in range(N_ARGS):
        args_arr[i] = emit_node(EXPR_CONST, 1000 + i, 0, 0, 0, 0)

    closed_leaves = [emit_node(EXPR_CONST, 2000 + i, 0, 0, 0, 0) for i in range(500)]

    # Build a realistic 10,000-node shared App/Lam/BVar/Const DAG:
    # - ~35% closed App subtrees (lbr == 0)
    # - ~50% open App nodes referencing recent/shared nodes + BVars 0..5
    # - ~15% Lam binders (increasing binder depth)
    open_pool = [bvar_table[i] for i in range(6)]
    closed_pool = list(closed_leaves)

    while len(py_nodes) < DAG_NODES:
        r = rng.random()
        if r < 0.30:
            # Closed App
            fn = closed_pool[rng.randrange(len(closed_pool))]
            arg = closed_pool[rng.randrange(len(closed_pool))]
            nid = emit_node(EXPR_APP, fn, arg, 0, 0, 0)
            closed_pool.append(nid)
        elif r < 0.85:
            # Open App (mix of open_pool and closed_pool, with heavy DAG sharing)
            if rng.random() < 0.55:
                fn = open_pool[rng.randrange(max(1, len(open_pool) - 64), len(open_pool))]
            else:
                fn = closed_pool[rng.randrange(len(closed_pool))]
            if rng.random() < 0.55:
                arg = open_pool[rng.randrange(max(1, len(open_pool) - 64), len(open_pool))]
            else:
                arg = closed_pool[rng.randrange(len(closed_pool))]
            lbr = max(py_nodes[fn][5], py_nodes[arg][5])
            nid = emit_node(EXPR_APP, fn, arg, 0, 0, lbr)
            if lbr > 0:
                open_pool.append(nid)
            else:
                closed_pool.append(nid)
        else:
            # Lam binder (dom usually closed, body open)
            dom = closed_pool[rng.randrange(len(closed_pool))]
            body = open_pool[rng.randrange(max(1, len(open_pool) - 32), len(open_pool))]
            blbr = py_nodes[body][5]
            lbr = max(py_nodes[dom][5], max(0, blbr - 1))
            nid = emit_node(EXPR_LAM, 99, dom, body, 0, lbr)
            if lbr > 0:
                open_pool.append(nid)
            else:
                closed_pool.append(nid)

    # Combine top open nodes into a single root DAG that reaches all layers
    root = open_pool[-1]
    for extra in open_pool[-16:-1]:
        lbr = max(py_nodes[root][5], py_nodes[extra][5])
        root = emit_node(EXPR_APP, root, extra, 0, 0, lbr)

    base_expr_cnt = len(py_nodes)

    # Python structural reference oracle (canonical full structural hash of substituted DAG)
    py_args = [int(args_arr[i]) for i in range(N_ARGS)]
    py_memo: Dict[Tuple[int, int], int] = {}
    py_orig_memo: Dict[int, int] = {}

    def py_orig_hash(e: int) -> int:
        if e in py_orig_memo:
            return py_orig_memo[e]
        tag, a, b, c, d, _lbr = py_nodes[e]
        if tag == EXPR_BVAR:
            res = hash(("BVAR", a))
        elif tag == EXPR_CONST:
            res = hash(("CONST", a))
        elif tag == EXPR_APP:
            res = hash(("APP", py_orig_hash(a), py_orig_hash(b)))
        elif tag == EXPR_LAM:
            res = hash(("LAM", a, py_orig_hash(b), py_orig_hash(c), d))
        else:
            res = hash(("OTHER", tag, a))
        py_orig_memo[e] = res
        return res

    def py_subst_hash(e: int, depth: int) -> int:
        tag, a, b, c, d, lbr = py_nodes[e]
        if lbr <= depth:
            return py_orig_hash(e)
        if tag == EXPR_BVAR:
            if a < depth:
                return hash(("BVAR", a))
            k = a - depth
            if k < N_ARGS:
                return py_orig_hash(py_args[N_ARGS - 1 - k])
            return hash(("BVAR", a - N_ARGS))
        key = (e, depth)
        if key in py_memo:
            return py_memo[key]
        if tag == EXPR_APP:
            res = hash(("APP", py_subst_hash(a, depth), py_subst_hash(b, depth)))
        elif tag == EXPR_LAM:
            res = hash(("LAM", a, py_subst_hash(b, depth), py_subst_hash(c, depth + 1), d))
        else:
            res = py_orig_hash(e)
        py_memo[key] = res
        return res

    expected_struct_hash = py_subst_hash(root, 0)

    def arena_struct_hash(e: int, memo: Dict[int, int]) -> int:
        if e in memo:
            return memo[e]
        tag, a, b, c, d, _h, _lbr, _fl = struct.unpack_from("<IIIIIIII", arena_mm, e * 32)
        if tag == EXPR_BVAR:
            res = hash(("BVAR", a))
        elif tag == EXPR_CONST:
            res = hash(("CONST", a))
        elif tag == EXPR_APP:
            res = hash(("APP", arena_struct_hash(a, memo), arena_struct_hash(b, memo)))
        elif tag == EXPR_LAM:
            res = hash(("LAM", a, arena_struct_hash(b, memo), arena_struct_hash(c, memo), d))
        else:
            res = hash(("OTHER", tag, a))
        memo[e] = res
        return res

    def bench_variant(name: str, fn_name: str, runs: int = 5) -> Tuple[float, int]:
        fn = getattr(lib, fn_name)
        times_ns: List[int] = []
        visited = 0
        epoch_ctr = 1

        for r in range(runs + 1):
            t0 = lib.lab2_now_ns()
            last_res = 0
            for _ in range(ITERS):
                epoch_ctr += 1
                if (epoch_ctr & 0xFF) == 0:
                    ctypes.memset(buf_addr(cache_l1), 0, len(cache_l1))
                    epoch_ctr += 1
                ctx = H2Ctx(
                    arena=mmap_addr(arena_mm),
                    args=buf_addr(args_arr),
                    n=N_ARGS,
                    cache_l2=buf_addr(cache_l2),
                    cache_l1=buf_addr(cache_l1),
                    worklist=buf_addr(worklist),
                    app_ht=buf_addr(app_ht),
                    root_e=root,
                    expr_cnt=base_expr_cnt,
                    epoch=epoch_ctr,
                    pad=0,
                    bvar_table=buf_addr(bvar_table),
                    nodes_visited=0,
                )
                last_res = fn(ctypes.byref(ctx))
                visited = ctx.nodes_visited
            t1 = lib.lab2_now_ns()

            if r == 0:
                got_hash = arena_struct_hash(last_res, {})
                assert got_hash == expected_struct_hash, f"{fn_name}: structural DAG mismatch!"
            else:
                times_ns.append(t1 - t0)

        med_ns = statistics.median(times_ns)
        ns_per_dag = med_ns / ITERS
        ns_per_visit = ns_per_dag / max(1, visited)
        print(
            f"  {name:<42s} | {ns_per_dag/1e3:7.2f} us/DAG | "
            f"{ns_per_visit:5.2f} ns/node ({visited} vis) | size={sizes[fn_name]:3d} B | PASS"
        )
        return ns_per_dag, visited

    us_base, vis_base = bench_variant("H2A Baseline (Recursive + 512 KiB L2)", "h2_baseline_rec_subst")
    us_gold, vis_gold = bench_variant("H2B Gold x86_64 (RegPin+32K 8B L1+Inline)", "h2_gold_worklist_l1_subst")

    print(f"  --> Speedup: Gold vs Baseline = {us_base / us_gold:.2f}x  (nodes visited: {vis_base} -> {vis_gold})")
    arena_mm.close()
    return {"h2_base_us": us_base / 1e3, "h2_gold_us": us_gold / 1e3, "h2_speedup": us_base / us_gold}


# =============================================================================
# H3: whnf Spine Unwinding + Indirect Jump-Table Dispatch
# =============================================================================

def run_h3(lib: ctypes.CDLL, sizes: Dict[str, int]) -> Dict[str, float]:
    print("\n" + "=" * 78)
    print("H3: whnf Spine Unwinding + Indirect Jump-Table Dispatch (1,000,000 queries)")
    print("=" * 78)

    rng = random.Random(140603)
    N_QUERIES = 1_000_000
    POOL_SIZE = 32_768
    MAX_EXPR = 120_000

    arena_mm = mmap.mmap(-1, MAX_EXPR * 32)
    const_unfold = (ctypes.c_uint32 * 4096)()
    fvar_val = (ctypes.c_uint32 * 4096)()
    work_stack = (ctypes.c_uint32 * 4096)()
    queries = (ctypes.c_uint32 * N_QUERIES)()
    out_res = (ctypes.c_uint64 * N_QUERIES)()

    py_nodes: List[Tuple[int, int, int, int]] = [(0, 0, 0, 0)]  # (tag, a, b, c)

    def emit(tag: int, a: int = 0, b: int = 0, c: int = 0, lbr: int = 0) -> int:
        nid = len(py_nodes)
        py_nodes.append((tag, a, b, c))
        struct.pack_into("<IIIIIIII", arena_mm, nid * 32, tag, a, b, c, 0, nid, lbr, 0)
        return nid

    # Leaf WHNF targets
    sorts = [emit(EXPR_SORT, i) for i in range(8)]
    opaque_consts = [emit(EXPR_CONST, i) for i in range(1, 200)]
    bvars = [emit(EXPR_BVAR, i, lbr=i + 1) for i in range(8)]
    lits = [emit(EXPR_LIT_NAT, i) for i in range(32)]
    foralls = [emit(EXPR_FORALL, i, sorts[0], sorts[0]) for i in range(32)]
    local_fvars = [emit(EXPR_FVAR, i) for i in range(1, 64)]

    # Reducible consts (200..299) -> opaque const or Lam
    lam_chains: List[int] = []
    for k in range(1, 5):
        # k-nested Lam returning BVar(j) or closed opaque const
        for j in range(k):
            cur = bvars[j]
            for _ in range(k):
                cur = emit(EXPR_LAM, 0, sorts[0], cur)
            lam_chains.append(cur)
        cur = opaque_consts[k]
        for _ in range(k):
            cur = emit(EXPR_LAM, 0, sorts[0], cur)
        lam_chains.append(cur)

    red_consts: List[int] = []
    for cid in range(200, 300):
        target = lam_chains[cid % len(lam_chains)] if (cid % 2 == 0) else opaque_consts[cid % len(opaque_consts)]
        const_unfold[cid] = target
        red_consts.append(emit(EXPR_CONST, cid))

    # Let-bound FVars (100..163) -> opaque const or reducible const
    let_fvars: List[int] = []
    for fid in range(100, 164):
        fvar_val[fid] = red_consts[fid % len(red_consts)]
        let_fvars.append(emit(EXPR_FVAR, fid))

    # Build POOL_SIZE realistic expressions:
    # 25% already-WHNF (Sort/Forall/LitNat/Lam with no args)
    # 35% App spines (depth 1..6) headed by opaque/reducible Const or FVar
    # 25% App spines (depth 2..6) headed by k-nested Lam (beta reduction!)
    # 15% MData / Let wrappers around App spines
    pool: List[int] = []
    for _ in range(POOL_SIZE):
        r = rng.random()
        if r < 0.25:
            choice = rng.randrange(4)
            if choice == 0:
                e = sorts[rng.randrange(len(sorts))]
            elif choice == 1:
                e = foralls[rng.randrange(len(foralls))]
            elif choice == 2:
                e = lits[rng.randrange(len(lits))]
            else:
                e = lam_chains[rng.randrange(len(lam_chains))]
        elif r < 0.60:
            head_pick = rng.randrange(3)
            if head_pick == 0:
                e = opaque_consts[rng.randrange(len(opaque_consts))]
            elif head_pick == 1:
                e = red_consts[rng.randrange(len(red_consts))]
            else:
                e = let_fvars[rng.randrange(len(let_fvars))] if rng.random() < 0.5 else local_fvars[rng.randrange(len(local_fvars))]
            depth = rng.randint(1, 6)
            for _ in range(depth):
                e = emit(EXPR_APP, e, opaque_consts[rng.randrange(len(opaque_consts))])
        elif r < 0.85:
            e = lam_chains[rng.randrange(len(lam_chains))]
            depth = rng.randint(2, 6)
            for _ in range(depth):
                e = emit(EXPR_APP, e, opaque_consts[rng.randrange(len(opaque_consts))])
        else:
            e = opaque_consts[rng.randrange(len(opaque_consts))]
            for _ in range(rng.randint(1, 4)):
                e = emit(EXPR_APP, e, opaque_consts[rng.randrange(len(opaque_consts))])
            if rng.random() < 0.5:
                e = emit(EXPR_MDATA, e)
            else:
                e = emit(EXPR_LET, 0, e, bvars[0])
        pool.append(e)

    # Python reference oracle for the pool (then map across 1M queries)
    def py_whnf_one(e: int) -> int:
        spine: List[int] = []
        while True:
            tag, a, b, c = py_nodes[e]
            if tag == EXPR_MDATA:
                e = a
            elif tag == EXPR_APP:
                spine.append(b)
                e = a
            elif tag == EXPR_LAM:
                if not spine:
                    break
                k = 0
                while True:
                    spine.pop()
                    k += 1
                    e = c
                    tag, a, b, c = py_nodes[e]
                    if tag != EXPR_LAM or not spine:
                        break
                if tag == EXPR_BVAR:
                    if a < k:
                        # spine was popped k times, but wait: we need spine[new_sp + a]!
                        # Re-run cleanly with index tracking below!
                        raise RuntimeError("unreachable")
                    else:
                        break
            else:
                break
        return (len(spine) << 32) | e

    # Clean index-based Python oracle matching exact De Bruijn stack semantics
    def py_whnf_exact(e: int) -> int:
        spine: List[int] = []
        sp = 0
        while True:
            tag, a, b, c = py_nodes[e]
            if tag == EXPR_MDATA:
                e = a
            elif tag == EXPR_APP:
                if sp < len(spine):
                    spine[sp] = b
                else:
                    spine.append(b)
                sp += 1
                e = a
            elif tag == EXPR_LAM:
                if sp == 0:
                    break
                k = 0
                while True:
                    sp -= 1
                    k += 1
                    e = c
                    tag, a, b, c = py_nodes[e]
                    if tag != EXPR_LAM or sp == 0:
                        break
                if tag == EXPR_BVAR:
                    if a < k:
                        e = spine[sp + a]
                    else:
                        break
            elif tag == EXPR_FVAR:
                v = int(fvar_val[a])
                if v == 0:
                    break
                e = v
            elif tag == EXPR_CONST:
                v = int(const_unfold[a])
                if v == 0:
                    break
                e = v
            elif tag == EXPR_LET:
                e = c
                t2, a2, _, _ = py_nodes[e]
                if t2 == EXPR_BVAR and a2 == 0:
                    e = b
            else:
                break
        return (sp << 32) | e

    pool_expected = [py_whnf_exact(e) for e in pool]
    py_checksum = 0
    for i in range(N_QUERIES):
        idx = rng.randrange(POOL_SIZE)
        queries[i] = pool[idx]
        py_checksum += pool_expected[idx]

    def bench_variant(name: str, fn_name: str, runs: int = 5) -> float:
        fn = getattr(lib, fn_name)
        times_ns: List[int] = []
        for r in range(runs + 1):
            ctx = H3Ctx(
                arena=mmap_addr(arena_mm),
                const_unfold=buf_addr(const_unfold),
                fvar_val=buf_addr(fvar_val),
                queries=buf_addr(queries),
                out_res=buf_addr(out_res),
                n_queries=N_QUERIES,
                work_stack=buf_addr(work_stack),
                g_sp_a=0,
                pad=0,
            )
            t0 = lib.lab2_now_ns()
            chk = fn(ctypes.byref(ctx))
            t1 = lib.lab2_now_ns()

            if r == 0:
                assert chk == py_checksum, f"{fn_name}: checksum mismatch {chk} != {py_checksum}"
                for j in range(128):
                    exp = py_whnf_exact(int(queries[j]))
                    assert out_res[j] == exp, f"{fn_name}: mismatch at {j}: {out_res[j]} != {exp}"
            else:
                times_ns.append(t1 - t0)

        med_ns = statistics.median(times_ns)
        ns_per_op = med_ns / N_QUERIES
        print(f"  {name:<42s} | {med_ns/1e6:7.2f} ms | {ns_per_op:6.2f} ns/op | size={sizes[fn_name]:3d} B | PASS")
        return ns_per_op

    ns_base = bench_variant("H3A Baseline (Branch-Chain + g_sp_a)", "h3_baseline_branch_whnf")
    ns_gold = bench_variant("H3B Gold x86_64 (JumpTbl + RegSpine+Batch)", "h3_gold_jumptable_whnf")

    print(f"  --> Speedup: Gold vs Baseline = {ns_base / ns_gold:.2f}x")
    arena_mm.close()
    return {"h3_base_ns": ns_base, "h3_gold_ns": ns_gold, "h3_speedup": ns_base / ns_gold}


# =============================================================================
# H4: Vectorized SSE2 (16-byte pcmpeqb/pmovmskb) NDJSON Scanner
# =============================================================================

def py_reference_ndjson_scan(data: bytes) -> Tuple[int, int, int, int, int, int, int, int]:
    """100% exact Python reference matching H4 scanner state machine."""
    n = len(data)
    p = 0
    line_count = 0
    ie_count = 0
    in_count = 0
    app_count = 0
    str_count = 0
    u32_count = 0
    u32_sum = 0
    str_bytes = 0

    while p < n:
        b = data[p]
        if b == 34:  # '"'
            p += 1
            start = p
            while p < n:
                c = data[p]
                if c == 34:
                    break
                if c == 92:  # '\\'
                    p += 2
                else:
                    p += 1
            slen = p - start
            str_bytes += slen
            p += 1
            if p < n and data[p] == 58:  # ':'
                if slen == 2:
                    s = data[start : start + 2]
                    if s == b"ie":
                        ie_count += 1
                    elif s == b"in":
                        in_count += 1
                elif slen == 3:
                    s = data[start : start + 3]
                    if s == b"app":
                        app_count += 1
                    elif s == b"str":
                        str_count += 1
        elif 48 <= b <= 57:
            val = 0
            while p < n and 48 <= data[p] <= 57:
                val = val * 10 + (data[p] - 48)
                p += 1
            u32_count += 1
            u32_sum += val
        elif b == 10:
            line_count += 1
            p += 1
        else:
            p += 1

    return (line_count, ie_count, in_count, app_count, str_count, u32_count, u32_sum, str_bytes)


def run_h4(lib: ctypes.CDLL, sizes: Dict[str, int]) -> Dict[str, float]:
    print("\n" + "=" * 78)
    print(f"H4: Vectorized SSE2 NDJSON Scanner on real {PRELUDE_NDJSON.name}")
    print("=" * 78)

    raw = PRELUDE_NDJSON.read_bytes()
    nbytes = len(raw)
    mib = nbytes / (1024.0 * 1024.0)
    print(f"  Corpus: {PRELUDE_NDJSON.name} ({nbytes:,} bytes = {mib:.2f} MiB)")

    # Pad with 32 zero bytes for safe 16-byte SSE2 unaligned loads
    buf = (ctypes.c_uint8 * (nbytes + 32))()
    ctypes.memmove(buf, raw, nbytes)

    expected = py_reference_ndjson_scan(raw)
    print(
        f"  Oracle: lines={expected[0]:,}, ie={expected[1]:,}, in={expected[2]:,}, "
        f"app={expected[3]:,}, str={expected[4]:,}, u32s={expected[5]:,}, sum={expected[6]:,}"
    )

    def bench_variant(name: str, fn_name: str, runs: int = 15) -> float:
        fn = getattr(lib, fn_name)
        res = H4Result()
        times_ns: List[int] = []
        for r in range(runs + 2):
            t0 = lib.lab2_now_ns()
            fn(buf_addr(buf), nbytes, ctypes.byref(res))
            t1 = lib.lab2_now_ns()
            got = (
                res.line_count, res.ie_count, res.in_count, res.app_count,
                res.str_count, res.u32_count, res.u32_sum, res.str_bytes,
            )
            if r == 0:
                assert got == expected, f"{fn_name}: mismatch!\n  got={got}\n  exp={expected}"
            elif r >= 2:
                times_ns.append(t1 - t0)

        med_ns = statistics.median(times_ns)
        mb_s = (nbytes / 1e6) / (med_ns / 1e9)
        mib_s = mib / (med_ns / 1e9)
        print(
            f"  {name:<42s} | {med_ns/1e6:6.2f} ms | {mb_s:7.1f} MB/s ({mib_s:6.1f} MiB/s) | "
            f"size={sizes[fn_name]:3d} B | PASS"
        )
        return mb_s

    mb_byte = bench_variant("H4A Baseline (Byte-by-Byte + Scalar Dec)", "h4_baseline_byte_scan")
    mb_swar = bench_variant("H4B 8-Byte SWAR + Scalar Dec (wat style)", "h4_swar8_scan")
    mb_sse2 = bench_variant("H4C Gold x86_64 (16B SSE2 + SIMD Dec)", "h4_gold_sse2_scan")

    print(f"  --> Speedup: Gold SSE2 vs Byte = {mb_sse2 / mb_byte:.2f}x  |  Gold SSE2 vs SWAR8 = {mb_sse2 / mb_swar:.2f}x")
    return {"h4_byte_mbs": mb_byte, "h4_swar_mbs": mb_swar, "h4_sse2_mbs": mb_sse2}


# =============================================================================
# Main
# =============================================================================

def cleanup_tmp() -> None:
    for p in glob.glob(f"{TMP_PREFIX}*"):
        try:
            os.remove(p)
        except OSError:
            pass


def main() -> int:
    try:
        lib, sizes = compile_and_load()
        print("Compiled x86_64/gold_lab2.s -> /tmp/t6_gold_lab2.so successfully.")
        r1 = run_h1(lib, sizes)
        r2 = run_h2(lib, sizes)
        r3 = run_h3(lib, sizes)
        r4 = run_h4(lib, sizes)

        print("\n" + "=" * 78)
        print("WAVE 14 TRACK 6 SUMMARY — ALL 4 GOLD x86_64 KERNELS 100% EQUIVALENT & PASS")
        print("=" * 78)
        print(f"  H1 (expr_mk_app):        {r1['h1_base_ns']:.2f} ns -> {r1['h1_gold_ns']:.2f} ns (4-way) / {r1['h1_trans_ns']:.2f} ns (Transient-Only: {r1['h1_base_ns']/r1['h1_trans_ns']:.2f}x vs 128M HT, {r1['h1_l2_ns']/r1['h1_trans_ns']:.2f}x vs L2+FP)")
        print(f"  H2 (r2_inst_rev_closed): {r2['h2_base_us']:.2f} us -> {r2['h2_gold_us']:.2f} us/DAG ({r2['h2_speedup']:.2f}x)")
        print(f"  H3 (whnf spine+jt):      {r3['h3_base_ns']:.2f} ns -> {r3['h3_gold_ns']:.2f} ns/op ({r3['h3_speedup']:.2f}x)")
        print(f"  H4 (NDJSON SSE2 scan):   {r4['h4_byte_mbs']:.1f} MB/s -> {r4['h4_sse2_mbs']:.1f} MB/s ({r4['h4_sse2_mbs']/r4['h4_byte_mbs']:.2f}x vs byte, {r4['h4_sse2_mbs']/r4['h4_swar_mbs']:.2f}x vs SWAR8)")
        return 0
    finally:
        cleanup_tmp()


if __name__ == "__main__":
    sys.exit(main())
