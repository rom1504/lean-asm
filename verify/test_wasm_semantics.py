#!/usr/bin/env python3
"""
Independent Differential Validation of Lean 4 `Wasm.TypedEval` against `wasmtime`.

Compiles 35+ diverse WAT test functions via `wasm-tools parse`, PLUS extracts 6 real
functions directly from `build/lean_kernel_wasi.wasm`, executes every function under
both `wasmtime` (independent official Wasm runtime) and Lean 4 `Wasm.typedExecRaw`
/ `Wasm.typedExecFunc`, and asserts 100% bit-for-bit equality of:
  - return values (i32 and i64),
  - trap vs. normal termination, and
  - linear memory bytes.
"""

from __future__ import annotations

import os
import shutil
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

import wasmtime

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))


def find_tool(name: str, extra_candidates: List[str]) -> str:
    for cand in extra_candidates:
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    found = shutil.which(name)
    if found:
        return found
    raise FileNotFoundError(f"Could not locate required tool `{name}`")


def find_wasm_tools() -> str:
    return find_tool(
        "wasm-tools",
        [
            os.path.join(REPO_ROOT, "corpora", "wasm-tools"),
            "/home/ai/lean_asm_kernel/corpora/wasm-tools",
        ],
    )


def find_lake() -> str:
    env_lake = os.environ.get("LAKE")
    if env_lake:
        return env_lake
    return find_tool(
        "lake",
        [os.path.expanduser("~/.elan/bin/lake"), "/home/ai/.elan/bin/lake"],
    )


def find_kernel_wasm() -> str:
    candidates = [
        os.path.join(REPO_ROOT, "build", "lean_kernel_wasi.wasm"),
        "/home/ai/lean_asm_kernel/build/lean_kernel_wasi.wasm",
    ]
    for c in candidates:
        if os.path.isfile(c):
            return c
    raise FileNotFoundError("Could not find build/lean_kernel_wasi.wasm")


# ---------------------------------------------------------------------------
# Minimal Wasm binary parser & builder (LEB128 + sections)
# ---------------------------------------------------------------------------

def read_uleb(buf: bytes, pos: int) -> Tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def encode_uleb(val: int) -> bytes:
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        if val:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def encode_section(sec_id: int, payload: bytes) -> bytes:
    return bytes([sec_id]) + encode_uleb(len(payload)) + payload


@dataclass
class ParsedWasm:
    types: List[Tuple[List[str], List[str]]]
    num_imports: int
    func_type_indices: List[int]
    code_bodies: List[bytes]
    exports: Dict[str, Tuple[int, int]]  # name -> (kind, idx)
    func_names: Dict[str, int]           # name -> func_idx (incl. imports)
    table_elems: Dict[int, int]          # slot -> func_idx


VALTYPE_MAP = {0x7F: "i32", 0x7E: "i64", 0x7D: "f32", 0x7C: "f64"}
VALTYPE_BYTE = {"i32": 0x7F, "i64": 0x7E}


def parse_wasm_module(data: bytes) -> ParsedWasm:
    assert data[:4] == b"\x00asm", "invalid wasm magic"
    pos = 8
    types: List[Tuple[List[str], List[str]]] = []
    num_imports = 0
    func_type_indices: List[int] = []
    code_bodies: List[bytes] = []
    exports: Dict[str, Tuple[int, int]] = {}
    func_names: Dict[str, int] = {}
    table_elems: Dict[int, int] = {}

    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        sec_len, pos = read_uleb(data, pos)
        end = pos + sec_len

        if sec_id == 1:  # Type section
            cnt, p = read_uleb(data, pos)
            for _ in range(cnt):
                assert data[p] == 0x60
                p += 1
                np, p = read_uleb(data, p)
                ps = [VALTYPE_MAP[data[p + i]] for i in range(np)]
                p += np
                nr, p = read_uleb(data, p)
                rs = [VALTYPE_MAP[data[p + i]] for i in range(nr)]
                p += nr
                types.append((ps, rs))
        elif sec_id == 2:  # Import section
            cnt, p = read_uleb(data, pos)
            for _ in range(cnt):
                ml, p = read_uleb(data, p)
                p += ml
                nl, p = read_uleb(data, p)
                p += nl
                kind = data[p]
                p += 1
                if kind == 0:
                    _, p = read_uleb(data, p)
                    num_imports += 1
                elif kind == 1:
                    p += 1
                    fl = data[p]
                    p += 1
                    _, p = read_uleb(data, p)
                    if fl & 1:
                        _, p = read_uleb(data, p)
                elif kind == 2:
                    fl = data[p]
                    p += 1
                    _, p = read_uleb(data, p)
                    if fl & 1:
                        _, p = read_uleb(data, p)
                elif kind == 3:
                    p += 2
        elif sec_id == 3:  # Function section
            cnt, p = read_uleb(data, pos)
            for _ in range(cnt):
                tidx, p = read_uleb(data, p)
                func_type_indices.append(tidx)
        elif sec_id == 7:  # Export section
            cnt, p = read_uleb(data, pos)
            for _ in range(cnt):
                nl, p = read_uleb(data, p)
                name = data[p : p + nl].decode("utf-8")
                p += nl
                kind = data[p]
                p += 1
                idx, p = read_uleb(data, p)
                exports[name] = (kind, idx)
        elif sec_id == 9:  # Element section (active i32.const offset segments)
            cnt, p = read_uleb(data, pos)
            for _ in range(cnt):
                flags, p = read_uleb(data, p)
                if flags == 0:
                    assert data[p] == 0x41  # i32.const
                    p += 1
                    # decode signed LEB (non-negative offset)
                    off, p = read_uleb(data, p)
                    assert data[p] == 0x0B  # end
                    p += 1
                    nfuncs, p = read_uleb(data, p)
                    for i in range(nfuncs):
                        fidx, p = read_uleb(data, p)
                        table_elems[off + i] = fidx
                else:
                    break
        elif sec_id == 10:  # Code section
            cnt, p = read_uleb(data, pos)
            for _ in range(cnt):
                blen, p = read_uleb(data, p)
                code_bodies.append(data[p : p + blen])
                p += blen
        elif sec_id == 0:  # Custom section ("name")
            nl, p = read_uleb(data, pos)
            cname = data[p : p + nl].decode("utf-8", errors="ignore")
            p += nl
            if cname == "name":
                while p < end:
                    sub_id = data[p]
                    p += 1
                    sub_len, p = read_uleb(data, p)
                    sub_end = p + sub_len
                    if sub_id == 1:  # function names
                        ncnt, sp = read_uleb(data, p)
                        for _ in range(ncnt):
                            fidx, sp = read_uleb(data, sp)
                            fnl, sp = read_uleb(data, sp)
                            fname = data[sp : sp + fnl].decode("utf-8")
                            sp += fnl
                            func_names[fname] = fidx
                    p = sub_end
        pos = end

    return ParsedWasm(
        types=types,
        num_imports=num_imports,
        func_type_indices=func_type_indices,
        code_bodies=code_bodies,
        exports=exports,
        func_names=func_names,
        table_elems=table_elems,
    )


def build_single_func_wasm(
    param_types: List[str],
    result_types: List[str],
    body_bytes: bytes,
    mem_pages: int = 1,
) -> bytes:
    """Wrap raw function body bytes into a standalone valid Wasm32 module."""
    out = bytearray(b"\x00asm\x01\x00\x00\x00")
    # Type section: 1 func type
    tp = bytearray(b"\x01\x60")
    tp += encode_uleb(len(param_types)) + bytes(VALTYPE_BYTE[t] for t in param_types)
    tp += encode_uleb(len(result_types)) + bytes(VALTYPE_BYTE[t] for t in result_types)
    out += encode_section(1, bytes(tp))
    # Function section: 1 func of type 0
    out += encode_section(3, b"\x01\x00")
    # Memory section: 1 memory with min = mem_pages
    out += encode_section(5, b"\x01\x00" + encode_uleb(mem_pages))
    # Export section: export "f" (func 0) and "memory" (mem 0)
    exp = bytearray(b"\x02")
    exp += b"\x01f\x00\x00"
    exp += b"\x06memory\x02\x00"
    out += encode_section(7, bytes(exp))
    # Code section: 1 body
    code = b"\x01" + encode_uleb(len(body_bytes)) + body_bytes
    out += encode_section(10, code)
    return bytes(out)


def compile_wat(wasm_tools: str, wat_src: str) -> bytes:
    proc = subprocess.run(
        [wasm_tools, "parse", "-"],
        input=wat_src.encode("utf-8"),
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"wasm-tools parse failed:\n{proc.stderr.decode()}\nWAT:\n{wat_src}")
    return proc.stdout


# ---------------------------------------------------------------------------
# Test Case Specification
# ---------------------------------------------------------------------------

@dataclass
class ValSpec:
    ty: str   # "i32" or "i64"
    val: int  # unsigned bit pattern (0..2^32-1 or 0..2^64-1)

    def to_signed(self) -> int:
        if self.ty == "i32":
            return self.val - (1 << 32) if self.val >= (1 << 31) else self.val
        return self.val - (1 << 64) if self.val >= (1 << 63) else self.val

    def to_lean(self) -> str:
        return f"(.{self.ty} {self.val})"


@dataclass
class TestCase:
    name: str
    wat: Optional[str]                        # WAT source (None if raw kernel func)
    export_name: str                          # exported function name to invoke
    args: List[ValSpec]
    init_mem: Dict[int, bytes] = field(default_factory=dict)  # addr -> bytes
    check_mem: Optional[Tuple[int, int]] = None               # (addr, len) to compare
    expect_trap: bool = False
    raw_wasm_bytes: Optional[bytes] = None    # pre-built wasm module (for real kernel funcs)
    mem_size_bytes: int = 65536               # ByteMem size in Lean


def run_wasmtime(wasm_bytes: bytes, tc: TestCase) -> Tuple[bool, List[Tuple[str, int]], bytes]:
    """Execute a test case under `wasmtime`, returning (trapped, results, checked_mem)."""
    engine = wasmtime.Engine()
    store = wasmtime.Store(engine)
    module = wasmtime.Module(engine, wasm_bytes)
    instance = wasmtime.Instance(store, module, [])
    exports = instance.exports(store)

    mem = exports.get("memory")
    if mem is not None and tc.init_mem:
        for addr, data in tc.init_mem.items():
            mem.write(store, data, addr)

    func = exports[tc.export_name]
    w_args = [a.to_signed() for a in tc.args]
    res_types = [str(r) for r in func.type(store).results]

    try:
        raw_res = func(store, *w_args)
    except wasmtime.Trap:
        return True, [], b""

    if not res_types:
        vals: List[Tuple[str, int]] = []
    elif len(res_types) == 1:
        ty = res_types[0]
        mask = (1 << 32) - 1 if ty == "i32" else (1 << 64) - 1
        vals = [(ty, int(raw_res) & mask)]
    else:
        vals = []
        for ty, rv in zip(res_types, raw_res):
            mask = (1 << 32) - 1 if ty == "i32" else (1 << 64) - 1
            vals.append((ty, int(rv) & mask))

    checked = b""
    if mem is not None and tc.check_mem is not None:
        addr, length = tc.check_mem
        checked = bytes(mem.read(store, addr, addr + length))

    return False, vals, checked


def build_test_cases(kernel_wasm_path: str) -> List[TestCase]:
    tests: List[TestCase] = []

    # ------------------------------------------------------------------
    # 1. i32 arithmetic, bitwise, shift, div, rem, comparisons & traps
    # ------------------------------------------------------------------
    tests.append(TestCase(
        name="i32_arith_wrap",
        wat="""(module
          (func (export "f") (param i32 i32) (result i32)
            (i32.mul (i32.add (local.get 0) (i32.const 1))
                     (i32.sub (local.get 1) (i32.const 5)))))""",
        export_name="f",
        args=[ValSpec("i32", 0xFFFFFFFF), ValSpec("i32", 2)],
    ))
    tests.append(TestCase(
        name="i32_mul_high",
        wat="""(module
          (func (export "f") (param i32 i32) (result i32)
            (i32.add (i32.mul (local.get 0) (local.get 1)) (i32.const 7))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80000001), ValSpec("i32", 3)],
    ))
    tests.append(TestCase(
        name="i32_div_s_neg",
        wat="""(module
          (func (export "f") (param i32 i32) (result i32)
            (i32.add (i32.mul (i32.div_s (local.get 0) (local.get 1)) (i32.const 100))
                     (i32.rem_s (local.get 0) (local.get 1)))))""",
        export_name="f",
        args=[ValSpec("i32", 0xFFFFFFF9), ValSpec("i32", 2)],  # -7 / 2 = -3, -7 % 2 = -1
    ))
    tests.append(TestCase(
        name="i32_rem_s_intmin_neg1",
        wat="""(module
          (func (export "f") (param i32 i32) (result i32)
            (i32.rem_s (local.get 0) (local.get 1))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80000000), ValSpec("i32", 0xFFFFFFFF)],
    ))
    tests.append(TestCase(
        name="i32_div_rem_u",
        wat="""(module
          (func (export "f") (param i32 i32) (result i32)
            (i32.xor (i32.div_u (local.get 0) (local.get 1))
                     (i32.rem_u (local.get 0) (local.get 1)))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80000005), ValSpec("i32", 3)],
    ))
    tests.append(TestCase(
        name="i32_shifts_ge32",
        wat="""(module
          (func (export "f") (param i32) (result i32)
            (i32.xor
              (i32.xor (i32.shl (local.get 0) (i32.const 33))
                       (i32.shr_s (local.get 0) (i32.const 35)))
              (i32.shr_u (local.get 0) (i32.const 64)))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80000005)],
    ))
    tests.append(TestCase(
        name="i32_bitwise_clz_ctz_rot",
        wat="""(module
          (func (export "f") (param i32) (result i32)
            (i32.add
              (i32.add (i32.clz (local.get 0)) (i32.ctz (local.get 0)))
              (i32.xor (i32.rotl (local.get 0) (i32.const 37))
                       (i32.rotr (local.get 0) (i32.const 3))))))""",
        export_name="f",
        args=[ValSpec("i32", 0x00F01230)],
    ))
    tests.append(TestCase(
        name="i32_cmp_signed_unsigned",
        wat="""(module
          (func (export "f") (param i32 i32) (result i32)
            (i32.or
              (i32.shl (i32.lt_s (local.get 0) (local.get 1)) (i32.const 0))
              (i32.or
                (i32.shl (i32.lt_u (local.get 0) (local.get 1)) (i32.const 1))
                (i32.or
                  (i32.shl (i32.gt_s (local.get 0) (local.get 1)) (i32.const 2))
                  (i32.or
                    (i32.shl (i32.gt_u (local.get 0) (local.get 1)) (i32.const 3))
                    (i32.or
                      (i32.shl (i32.le_s (local.get 0) (local.get 1)) (i32.const 4))
                      (i32.shl (i32.ge_u (local.get 0) (local.get 1)) (i32.const 5)))))))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80000000), ValSpec("i32", 0x7FFFFFFF)],
    ))
    tests.append(TestCase(
        name="i32_trap_div_zero",
        wat="""(module (func (export "f") (param i32) (result i32) (i32.div_s (local.get 0) (i32.const 0))))""",
        export_name="f",
        args=[ValSpec("i32", 42)],
        expect_trap=True,
    ))
    tests.append(TestCase(
        name="i32_trap_div_overflow",
        wat="""(module (func (export "f") (param i32 i32) (result i32) (i32.div_s (local.get 0) (local.get 1))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80000000), ValSpec("i32", 0xFFFFFFFF)],
        expect_trap=True,
    ))

    # ------------------------------------------------------------------
    # 2. i64 locals, stack (drop, select), arith, shift, cmp, conv, mem
    # ------------------------------------------------------------------
    tests.append(TestCase(
        name="i64_locals_get_set_tee",
        wat="""(module
          (func (export "f") (param i64 i32) (result i64)
            (local $a i64)
            (local $b i32)
            (local $c i64)
            (local.set $a (i64.add (local.get 0) (i64.const 100)))
            (local.set $b (i32.add (local.get 1) (i32.const 3)))
            (i64.add
              (local.tee $c (i64.mul (local.get $a) (i64.extend_i32_u (local.get $b))))
              (local.get $c))))""",
        export_name="f",
        args=[ValSpec("i64", 0x0000000100000005), ValSpec("i32", 4)],
    ))
    tests.append(TestCase(
        name="i64_stack_drop_select",
        wat="""(module
          (func (export "f") (param i64 i64 i32) (result i64)
            (i64.const 0xDEADBEEFCAFEBABE)
            (drop)
            (select (local.get 0) (local.get 1) (local.get 2))))""",
        export_name="f",
        args=[ValSpec("i64", 0x1122334455667788), ValSpec("i64", 0x99AABBCCDDEEFF00), ValSpec("i32", 0)],
    ))
    tests.append(TestCase(
        name="i64_arith_wrap",
        wat="""(module
          (func (export "f") (param i64 i64) (result i64)
            (i64.mul (i64.add (local.get 0) (i64.const 1))
                     (i64.sub (local.get 1) (i64.const 3)))))""",
        export_name="f",
        args=[ValSpec("i64", 0xFFFFFFFFFFFFFFFF), ValSpec("i64", 1)],
    ))
    tests.append(TestCase(
        name="i64_div_rem_signed_unsigned",
        wat="""(module
          (func (export "f") (param i64 i64) (result i64)
            (i64.xor
              (i64.add (i64.div_s (local.get 0) (local.get 1))
                       (i64.rem_s (local.get 0) (local.get 1)))
              (i64.add (i64.div_u (local.get 0) (local.get 1))
                       (i64.rem_u (local.get 0) (local.get 1))))))""",
        export_name="f",
        args=[ValSpec("i64", 0xFFFFFFFFFFFFFFE5), ValSpec("i64", 5)],
    ))
    tests.append(TestCase(
        name="i64_shifts_ge64",
        wat="""(module
          (func (export "f") (param i64) (result i64)
            (i64.xor
              (i64.xor (i64.shl (local.get 0) (i64.const 67))
                       (i64.shr_s (local.get 0) (i64.const 68)))
              (i64.shr_u (local.get 0) (i64.const 128)))))""",
        export_name="f",
        args=[ValSpec("i64", 0x8000000012345678)],
    ))
    tests.append(TestCase(
        name="i64_cmp_all",
        wat="""(module
          (func (export "f") (param i64 i64) (result i32)
            (i32.or (i32.shl (i64.eqz (local.get 0)) (i32.const 0))
            (i32.or (i32.shl (i64.eq  (local.get 0) (local.get 1)) (i32.const 1))
            (i32.or (i32.shl (i64.ne  (local.get 0) (local.get 1)) (i32.const 2))
            (i32.or (i32.shl (i64.lt_s (local.get 0) (local.get 1)) (i32.const 3))
            (i32.or (i32.shl (i64.lt_u (local.get 0) (local.get 1)) (i32.const 4))
            (i32.or (i32.shl (i64.gt_s (local.get 0) (local.get 1)) (i32.const 5))
                    (i32.shl (i64.ge_u (local.get 0) (local.get 1)) (i32.const 6))))))))))""",
        export_name="f",
        args=[ValSpec("i64", 0x8000000000000000), ValSpec("i64", 0x7FFFFFFFFFFFFFFF)],
    ))
    tests.append(TestCase(
        name="i64_conversions",
        wat="""(module
          (func (export "f") (param i32) (result i64)
            (local $x i64)
            (local.set $x (i64.extend_i32_s (local.get 0)))
            (i64.xor
              (local.get $x)
              (i64.extend_i32_u (i32.wrap_i64 (i64.shr_u (local.get $x) (i64.const 16)))))))""",
        export_name="f",
        args=[ValSpec("i32", 0x80001234)],
    ))
    tests.append(TestCase(
        name="i64_load_store_and_aliasing",
        wat="""(module
          (memory (export "memory") 1)
          (func (export "f") (param i64) (result i64)
            (i64.store offset=8 (i32.const 16) (local.get 0))
            (i32.store8 (i32.const 25) (i32.const 0xAA))
            (i32.store16 (i32.const 28) (i32.const 0xBEEF))
            (i64.add
              (i64.load (i32.const 24))
              (i64.extend_i32_s (i32.load8_s (i32.const 25))))))""",
        export_name="f",
        args=[ValSpec("i64", 0x0123456789ABCDEF)],
        check_mem=(16, 24),
    ))
    tests.append(TestCase(
        name="i32_load16_s_u",
        wat="""(module
          (memory (export "memory") 1)
          (func (export "f") (result i32)
            (i32.store16 (i32.const 4) (i32.const 0x8001))
            (i32.xor (i32.load16_s (i32.const 4)) (i32.load16_u (i32.const 4)))))""",
        export_name="f",
        args=[],
        check_mem=(0, 8),
    ))

    # ------------------------------------------------------------------
    # 3. Structured control flow: block/loop/if/else/br/br_if/br_table/return
    # ------------------------------------------------------------------
    tests.append(TestCase(
        name="ctrl_block_br_unwind_i32",
        wat="""(module
          (func (export "f") (param i32) (result i32)
            (i32.add
              (i32.const 10)
              (block (result i32)
                (i32.const 999)
                (i32.const 888)
                (i32.mul (local.get 0) (i32.const 3))
                (br 0)))))""",
        export_name="f",
        args=[ValSpec("i32", 7)],
    ))
    tests.append(TestCase(
        name="ctrl_block_br_unwind_i64",
        wat="""(module
          (func (export "f") (param i64) (result i64)
            (i64.add
              (i64.const 5)
              (block (result i64)
                (i32.const 123)
                (i64.const 456)
                (i64.add (local.get 0) (i64.const 1000))
                (br 0)))))""",
        export_name="f",
        args=[ValSpec("i64", 0x100000000)],
    ))
    tests.append(TestCase(
        name="ctrl_nested_loop_sum",
        wat="""(module
          (func (export "f") (param $n i32) (result i32)
            (local $sum i32)
            (local $i i32)
            (block $exit
              (loop $cont
                (br_if $exit (i32.gt_u (local.get $i) (local.get $n)))
                (local.set $sum (i32.add (local.get $sum) (local.get $i)))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $cont)))
            (local.get $sum)))""",
        export_name="f",
        args=[ValSpec("i32", 20)],
    ))
    tests.append(TestCase(
        name="ctrl_loop_br_unwind",
        wat="""(module
          (func (export "f") (param $n i32) (result i32)
            (local $acc i32)
            (i32.const 1000)
            (loop
              (if (i32.gt_u (local.get $n) (i32.const 0))
                (then
                  (local.set $acc (i32.add (local.get $acc) (local.get $n)))
                  (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                  (i32.const 777)
                  (br 1))))
            (i32.add (local.get $acc))))""",
        export_name="f",
        args=[ValSpec("i32", 5)],
    ))
    tests.append(TestCase(
        name="ctrl_if_else_val_i64",
        wat="""(module
          (func (export "f") (param i32 i64) (result i64)
            (if (result i64) (local.get 0)
              (then (i64.add (local.get 1) (i64.const 11)))
              (else (i64.sub (local.get 1) (i64.const 22))))))""",
        export_name="f",
        args=[ValSpec("i32", 0), ValSpec("i64", 100)],
    ))
    for idx_val, tag in [(0, "0"), (1, "1"), (2, "2"), (99, "oob")]:
        tests.append(TestCase(
            name=f"ctrl_br_table_{tag}",
            wat="""(module
              (func (export "f") (param i32) (result i32)
                (block $dflt
                  (block $b2
                    (block $b1
                      (block $b0
                        (br_table $b0 $b1 $b2 $dflt (local.get 0)))
                      (return (i32.const 10)))
                    (return (i32.const 20)))
                  (return (i32.const 30)))
                (i32.const 99)))""",
            export_name="f",
            args=[ValSpec("i32", idx_val)],
        ))
    tests.append(TestCase(
        name="ctrl_early_return",
        wat="""(module
          (func (export "f") (param i32) (result i32)
            (block
              (if (i32.eq (local.get 0) (i32.const 5))
                (then (return (i32.const 555)))))
            (i32.const 111)))""",
        export_name="f",
        args=[ValSpec("i32", 5)],
    ))

    # ------------------------------------------------------------------
    # 4. memory.fill & memory.copy (disjoint + overlapping fwd & bwd)
    # ------------------------------------------------------------------
    tests.append(TestCase(
        name="mem_fill_basic",
        wat="""(module
          (memory (export "memory") 1)
          (func (export "f") (result i32)
            (memory.fill (i32.const 10) (i32.const 0x5A) (i32.const 12))
            (i32.load (i32.const 10))))""",
        export_name="f",
        args=[],
        check_mem=(0, 32),
    ))
    tests.append(TestCase(
        name="mem_copy_disjoint",
        wat="""(module
          (memory (export "memory") 1)
          (func (export "f") (result i32)
            (memory.copy (i32.const 32) (i32.const 0) (i32.const 10))
            (i32.load (i32.const 32))))""",
        export_name="f",
        args=[],
        init_mem={0: bytes(range(1, 17))},
        check_mem=(0, 48),
    ))
    tests.append(TestCase(
        name="mem_copy_overlap_fwd",
        wat="""(module
          (memory (export "memory") 1)
          (func (export "f") (result i32)
            (memory.copy (i32.const 4) (i32.const 0) (i32.const 10))
            (i32.load (i32.const 8))))""",
        export_name="f",
        args=[],
        init_mem={0: bytes(range(0x10, 0x20))},
        check_mem=(0, 20),
    ))
    tests.append(TestCase(
        name="mem_copy_overlap_bwd",
        wat="""(module
          (memory (export "memory") 1)
          (func (export "f") (result i32)
            (memory.copy (i32.const 0) (i32.const 4) (i32.const 10))
            (i32.load (i32.const 0))))""",
        export_name="f",
        args=[],
        init_mem={0: bytes(range(0x10, 0x20))},
        check_mem=(0, 20),
    ))

    # ------------------------------------------------------------------
    # 5. Direct call & indirect call_indirect (valid + signature mismatch)
    # ------------------------------------------------------------------
    tests.append(TestCase(
        name="call_recursive_fact",
        wat="""(module
          (func $fact (export "f") (param $n i32) (result i32)
            (if (result i32) (i32.le_u (local.get $n) (i32.const 1))
              (then (i32.const 1))
              (else (i32.mul (local.get $n) (call $fact (i32.sub (local.get $n) (i32.const 1))))))))""",
        export_name="f",
        args=[ValSpec("i32", 6)],
    ))
    tests.append(TestCase(
        name="call_direct_i64_helper",
        wat="""(module
          (func $mix (param i64 i32) (result i64)
            (i64.xor (i64.shl (local.get 0) (i64.extend_i32_u (local.get 1))) (local.get 0)))
          (func (export "f") (param i64) (result i64)
            (call $mix (call $mix (local.get 0) (i32.const 7)) (i32.const 3))))""",
        export_name="f",
        args=[ValSpec("i64", 0x0123456789ABCDEF)],
    ))
    for slot, tag in [(0, "add"), (1, "mul"), (2, "sub")]:
        tests.append(TestCase(
            name=f"call_indirect_{tag}",
            wat="""(module
              (type $bin (func (param i32 i32) (result i32)))
              (func $f_add (type $bin) (i32.add (local.get 0) (local.get 1)))
              (func $f_mul (type $bin) (i32.mul (local.get 0) (local.get 1)))
              (func $f_sub (type $bin) (i32.sub (local.get 0) (local.get 1)))
              (table 4 funcref)
              (elem (i32.const 0) $f_add $f_mul $f_sub)
              (func (export "f") (param i32 i32 i32) (result i32)
                (call_indirect (type $bin) (local.get 0) (local.get 1) (local.get 2))))""",
            export_name="f",
            args=[ValSpec("i32", 17), ValSpec("i32", 5), ValSpec("i32", slot)],
        ))
    tests.append(TestCase(
        name="call_indirect_sig_mismatch_trap",
        wat="""(module
          (type $bin (func (param i32 i32) (result i32)))
          (type $un  (func (param i32) (result i32)))
          (func $f_inc (type $un) (i32.add (local.get 0) (i32.const 1)))
          (table 2 funcref)
          (elem (i32.const 0) $f_inc)
          (func (export "f") (param i32 i32) (result i32)
            (call_indirect (type $bin) (local.get 0) (local.get 1) (i32.const 0))))""",
        export_name="f",
        args=[ValSpec("i32", 10), ValSpec("i32", 20)],
        expect_trap=True,
    ))

    # ------------------------------------------------------------------
    # 6. Real functions extracted directly from build/lean_kernel_wasi.wasm
    # ------------------------------------------------------------------
    with open(kernel_wasm_path, "rb") as f:
        kdata = f.read()
    kparsed = parse_wasm_module(kdata)

    def add_kernel_func(
        fname: str,
        test_name: str,
        args: List[ValSpec],
        init_mem: Optional[Dict[int, bytes]] = None,
        check_mem: Optional[Tuple[int, int]] = None,
        mem_pages: int = 1,
    ) -> None:
        assert fname in kparsed.func_names, f"Function ${fname} not found in {kernel_wasm_path}"
        fidx = kparsed.func_names[fname]
        local_idx = fidx - kparsed.num_imports
        tidx = kparsed.func_type_indices[local_idx]
        ps, rs = kparsed.types[tidx]
        body = kparsed.code_bodies[local_idx]
        standalone = build_single_func_wasm(ps, rs, body, mem_pages=mem_pages)
        tests.append(TestCase(
            name=f"kernel_{test_name}",
            wat=None,
            export_name="f",
            args=args,
            init_mem=init_mem or {},
            check_mem=check_mem,
            raw_wasm_bytes=standalone,
            mem_size_bytes=mem_pages * 65536,
        ))

    add_kernel_func("hash_mix", "hash_mix", [ValSpec("i32", 0x9E3779B9), ValSpec("i32", 42)])
    add_kernel_func("u32_max", "u32_max_a_lt_b", [ValSpec("i32", 17), ValSpec("i32", 0x80000005)])
    add_kernel_func("u32_max", "u32_max_a_gt_b", [ValSpec("i32", 0xFFFFFFFF), ValSpec("i32", 123)])
    add_kernel_func(
        "set_error",
        "set_error_first",
        [ValSpec("i32", 7), ValSpec("i32", 0x1234), ValSpec("i32", 0x5678)],
        init_mem={0: struct.pack("<III", 0, 0, 0)},
        check_mem=(0, 12),
    )
    add_kernel_func(
        "set_error",
        "set_error_preserve_existing",
        [ValSpec("i32", 9), ValSpec("i32", 0xAAAA), ValSpec("i32", 0xBBBB)],
        init_mem={0: struct.pack("<III", 3, 0x1111, 0x2222)},
        check_mem=(0, 12),
    )
    add_kernel_func("level_is_zero", "level_is_zero_0", [ValSpec("i32", 0)])
    add_kernel_func("level_is_zero", "level_is_zero_5", [ValSpec("i32", 5)])
    add_kernel_func("chk_decl_addr", "chk_decl_addr", [ValSpec("i32", 19)])
    # $chk_expr_tag loads from 0x06800000 + (e << 5); use mem_pages covering 0x06800000 + 4096
    expr_addr = 0x06800000 + (3 << 5)
    add_kernel_func(
        "chk_expr_tag",
        "chk_expr_tag",
        [ValSpec("i32", 3)],
        init_mem={expr_addr: struct.pack("<I", 5)},
        mem_pages=(expr_addr // 65536) + 2,
    )

    return tests


# ---------------------------------------------------------------------------
# Lean 4 Harness Generator & Runner
# ---------------------------------------------------------------------------

def bytes_to_lean_list(bs: bytes) -> str:
    return "[" + ", ".join(str(b) for b in bs) + "]"


def generate_lean_harness(compiled_cases: List[Tuple[TestCase, ParsedWasm]]) -> str:
    lines: List[str] = [
        "import Wasm.TypedEval",
        "open Wasm",
        "",
        "private def fmtVal : Val → String",
        "  | .i32 v => s!\"i32:{v.toNat}\"",
        "  | .i64 v => s!\"i64:{v.toNat}\"",
        "",
        "private def mkInitMem (sz : Nat) (writes : List (Nat × List UInt8)) : ByteMem :=",
        "  let r0 : UInt32 → UInt8 := fun _ => 0",
        "  let r := writes.foldl (fun acc (base, bs) =>",
        "    fun a =>",
        "      if base ≤ a.toNat ∧ a.toNat < base + bs.length then",
        "        bs.getD (a.toNat - base) 0",
        "      else acc a) r0",
        "  { sizeBytes := sz, read8 := r }",
        "",
        "private def readSlice (m : ByteMem) (addr len : Nat) : String :=",
        "  let bs := (List.range len).map fun i => (m.read8 (UInt32.ofNat (addr + i))).toNat",
        "  String.intercalate \",\" (bs.map toString)",
        "",
        "def runAll : IO Unit := do",
    ]

    for idx, (tc, pw) in enumerate(compiled_cases):
        kind, exp_fidx = pw.exports[tc.export_name]
        assert kind == 0, f"Export {tc.export_name} is not a function"
        # Build TypedModuleEnv for this test case
        func_cases: List[str] = []
        for local_i, body in enumerate(pw.code_bodies):
            fidx = pw.num_imports + local_i
            ps, rs = pw.types[pw.func_type_indices[local_i]]
            ps_str = "[" + ", ".join(f".{t}" for t in ps) + "]"
            rs_str = "[" + ", ".join(f".{t}" for t in rs) + "]"
            func_cases.append(
                f"    | {fidx} => some {{ sig := {{ paramTypes := {ps_str}, resultTypes := {rs_str} }}, "
                f"rawBytes := {bytes_to_lean_list(body)} }}"
            )
        funcs_fn = "fun f => match f with\n" + "\n".join(func_cases) + "\n    | _ => none"

        if pw.table_elems:
            tcases = "\n".join(f"    | {slot} => some {fi}" for slot, fi in sorted(pw.table_elems.items()))
            table_fn = "fun s => match s with\n" + tcases + "\n    | _ => none"
        else:
            table_fn = "fun _ => none"

        if pw.types:
            tycases = []
            for ti, (ps, rs) in enumerate(pw.types):
                ps_str = "[" + ", ".join(f".{t}" for t in ps) + "]"
                rs_str = "[" + ", ".join(f".{t}" for t in rs) + "]"
                tycases.append(f"    | {ti} => some {{ paramTypes := {ps_str}, resultTypes := {rs_str} }}")
            types_fn = "fun t => match t with\n" + "\n".join(tycases) + "\n    | _ => none"
        else:
            types_fn = "fun _ => none"

        writes_str = "[" + ", ".join(
            f"({addr}, {bytes_to_lean_list(bs)})" for addr, bs in sorted(tc.init_mem.items())
        ) + "]"
        args_str = "[" + ", ".join(a.to_lean() for a in tc.args) + "]"

        exp_body = pw.code_bodies[exp_fidx - pw.num_imports]
        lines.append(f"  do -- test {idx}: {tc.name}")
        lines.append(f"    let env : TypedModuleEnv := {{")
        lines.append(f"      funcs := {funcs_fn},")
        lines.append(f"      table := {table_fn},")
        lines.append(f"      types := {types_fn}")
        lines.append(f"    }}")
        lines.append(f"    let mem0 := mkInitMem {tc.mem_size_bytes} {writes_str}")
        lines.append(f"    match typedExecRaw env 2000 {bytes_to_lean_list(exp_body)} {args_str} (fun _ => .i32 0) mem0 with")
        lines.append(f"    | none => IO.println \"RESULT|{tc.name}|TRAP||\"")
        if tc.check_mem is not None:
            caddr, clen = tc.check_mem
            lines.append(
                f"    | some (vs, _, m') => IO.println s!\"RESULT|{tc.name}|OK|"
                f"{{String.intercalate \",\" (vs.reverse.map fmtVal)}}|{{readSlice m' {caddr} {clen}}}\""
            )
        else:
            lines.append(
                f"    | some (vs, _, _) => IO.println s!\"RESULT|{tc.name}|OK|"
                f"{{String.intercalate \",\" (vs.reverse.map fmtVal)}}|\""
            )

    lines.append("")
    lines.append("#eval runAll")
    return "\n".join(lines) + "\n"


def main() -> int:
    wasm_tools = find_wasm_tools()
    lake = find_lake()
    kernel_wasm = find_kernel_wasm()

    tests = build_test_cases(kernel_wasm)
    print(f"=== Differential Wasm32 Semantics Validation ({len(tests)} tests: wasmtime vs Lean TypedEval) ===")

    compiled_cases: List[Tuple[TestCase, ParsedWasm]] = []
    wt_results: Dict[str, Tuple[bool, List[Tuple[str, int]], bytes]] = {}

    for tc in tests:
        wasm_bytes = tc.raw_wasm_bytes if tc.raw_wasm_bytes is not None else compile_wat(wasm_tools, tc.wat or "")
        pw = parse_wasm_module(wasm_bytes)
        compiled_cases.append((tc, pw))
        wt_results[tc.name] = run_wasmtime(wasm_bytes, tc)

    lean_src = generate_lean_harness(compiled_cases)
    with tempfile.TemporaryDirectory() as tmpdir:
        harness_path = os.path.join(tmpdir, "DiffHarness.lean")
        with open(harness_path, "w", encoding="utf-8") as f:
            f.write(lean_src)

        proc = subprocess.run(
            [lake, "env", "lean", harness_path],
            cwd=VERIFY_DIR,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            print("ERROR: Lean harness failed!", file=sys.stderr)
            print(proc.stdout, file=sys.stderr)
            print(proc.stderr, file=sys.stderr)
            return 1

    lean_results: Dict[str, Tuple[bool, List[Tuple[str, int]], bytes]] = {}
    for line in proc.stdout.splitlines():
        if not line.startswith("RESULT|"):
            continue
        parts = line.split("|")
        name, status, vals_s, mem_s = parts[1], parts[2], parts[3], parts[4]
        if status == "TRAP":
            lean_results[name] = (True, [], b"")
        else:
            vals: List[Tuple[str, int]] = []
            if vals_s:
                for tok in vals_s.split(","):
                    ty, num = tok.split(":")
                    vals.append((ty, int(num)))
            mem_b = bytes(int(x) for x in mem_s.split(",")) if mem_s else b""
            lean_results[name] = (False, vals, mem_b)

    divergences = 0
    for tc in tests:
        wt_trap, wt_vals, wt_mem = wt_results[tc.name]
        if tc.name not in lean_results:
            print(f"FAIL {tc.name}: missing Lean result")
            divergences += 1
            continue
        ln_trap, ln_vals, ln_mem = lean_results[tc.name]

        ok = (wt_trap == ln_trap) and (wt_vals == ln_vals) and (wt_mem == ln_mem)
        if tc.expect_trap and not wt_trap:
            print(f"FAIL {tc.name}: expected trap but wasmtime succeeded with {wt_vals}")
            divergences += 1
        elif not ok:
            print(f"DIVERGENCE {tc.name}:")
            print(f"  wasmtime: trap={wt_trap} vals={wt_vals} mem={wt_mem.hex()}")
            print(f"  lean:     trap={ln_trap} vals={ln_vals} mem={ln_mem.hex()}")
            divergences += 1
        else:
            detail = "TRAP" if wt_trap else f"vals={wt_vals}" + (f" mem={len(wt_mem)}B" if wt_mem else "")
            print(f"  PASS {tc.name:36s} {detail}")

    print(f"\nSummary: {len(tests) - divergences}/{len(tests)} passed, {divergences} divergences.")
    return 0 if divergences == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
