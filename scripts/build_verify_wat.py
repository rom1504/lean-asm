#!/usr/bin/env python3
"""
Assemble `build/lean_kernel_verify.wat` (`VERIFY_PROFILE=1`) from the canonical `wat/*.wat`
sources with ONLY optimization-only constructs cleanly replaced by scalar / no-op fallbacks:

  1. Exclude `wat/07_nbe.wat` and `wat/08_vm.wat` (0 NbE, 0 VM-Nat).
  2. In `wat/02_reduce.wat`:
     - Remove `(type $ty_r2_hook_nbe ...)`, `(type $ty_r2_hook_vm ...)`,
       `(table $t_r2_hooks 2 funcref)`, and `(elem (table $t_r2_hooks) ...)`
       (keeping `$r2_hook_nbe_noop` and `$r2_hook_vm_noop` so all function indices in
       `00_header`..`05_ndjson` remain identical to `lean_kernel_wasi.wasm`).
     - Replace the 3 `call_indirect` hook sites with direct scalar fallback constants
       (`0` for VM-Nat fallback, `-1` for NbE fallback).
  3. In `wat/01_core.wat`:
     - Replace `$expr_ht_probe_intern_simd` and `$expr_ht_probe_app_simd` with pure
       scalar linear-probing loops (0 `v128`).
     - Replace `(i64.le_u (i64.extend_i32_u (local.get $sh)) (i64.clz (local.get $v1)))`
       in `$nat_shift_left` with `(i64.eqz (i64.shr_u (local.get $v1) (i64.sub (i64.const 64) (i64.extend_i32_u (local.get $sh)))))`
       (0 `i64.clz`; exact since `0 < sh < 64` at that point).
  4. In `wat/05_ndjson.wat`:
     - Remove the `v128` SIMD fast-path blocks and `v128` locals from `$ndj_skip_ws`,
       `$ndj_read_string`, and `$ndj_skip_value`, falling straight through to their
       existing scalar byte loops (0 `v128`).
     - Replace `i64.ctz` in `$ndj_read_key` with pure `i32.ctz` on the low/high 32-bit
       halves (0 `i64.ctz`).
     - Replace `(i32.shl (memory.size) (i32.const 16))` in `$ndj_process_line` with
       `(i32.const 0x80000000)` (fixed 32,768 pages = 2,048 MiB from `00_header.wat`;
       0 `memory.size`).

Usage:
  python3 scripts/build_verify_wat.py [-o build/lean_kernel_verify.wat]
"""

import argparse
import os
import re
import sys

WAT_VERIFY_FILES = [
    "wat/00_header.wat",
    "wat/01_core.wat",
    "wat/02_reduce.wat",
    "wat/03_checker.wat",
    "wat/04_io.wat",
    "wat/05_ndjson.wat",
    "wat/09_par.wat",
    "wat/06_wasi.wat",
]

WASI_HEADER = """(module
  (import "wasi_snapshot_preview1" "fd_read" (func $wasi_fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $wasi_fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "clock_time_get" (func $wasi_clock_time_get (param i32 i64 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $wasi_proc_exit (param i32)))
"""

SCALAR_EXPR_HT_PROBE_INTERN = """  ;; VERIFY_PROFILE=1 scalar Expr HT collision probe helper (generic Expr node).
  ;; Probing starts at $slot (after slot-0 collision) in HT at $ht_base with $mask.
  ;; Returns: ExprId (>0, bit31=0) on HIT; (0x80000000 | empty_ht_off) on MISS.
  (func $expr_ht_probe_intern_simd
    (param $ht_base i32) (param $mask i32) (param $htag i32) (param $slot i32)
    (param $tag i32) (param $a i32) (param $b i32) (param $c i32) (param $d i32) (param $h i32)
    (result i32)
    (local $ht_off i32)
    (local $raw i32)
    (local $cur i32)
    (local $steps i32)
    (local $orig_slot i32)
    (local.set $orig_slot (local.get $slot))
    (local.set $steps (i32.const 0))
    (loop $probe
      (local.set $ht_off (i32.shl (local.get $slot) (i32.const 2)))
      (local.set $raw (i32.load (i32.add (local.get $ht_base) (local.get $ht_off))))
      (if (i32.eqz (local.get $raw))
        (then (return (i32.or (i32.const 0x80000000) (local.get $ht_off))))
      )
      (if (i32.eq (i32.and (local.get $raw) (i32.const 0xFC000000)) (local.get $htag))
        (then
          (local.set $cur (i32.and (local.get $raw) (i32.const 0x03FFFFFF)))
          (if (call $expr_node_eq (local.get $cur) (local.get $tag) (local.get $a) (local.get $b) (local.get $c) (local.get $d) (local.get $h))
            (then (return (local.get $cur)))
          )
        )
      )
      (local.set $steps (i32.add (local.get $steps) (i32.const 1)))
      (if (i32.ge_u (local.get $steps) (i32.const 96))
        (then
          ;; Transient Expr HT saturated at max 2M slots: wipe & reset to 0% load (100% sound: Expr Arena intact)
          (if (i32.and
                (i32.eq (local.get $ht_base) (i32.const 0x35400000))
                (i32.eq (local.get $mask) (i32.const 0x1FFFFF)))
            (then
              (memory.fill (i32.const 0x35400000) (i32.const 0) (i32.const 0x00800000))
              (return (i32.or (i32.const 0x80000000) (i32.shl (local.get $orig_slot) (i32.const 2))))
            )
          )
        )
      )
      (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $mask)))
      (br $probe)
    )
    (i32.const 0x80000000)
  )"""

SCALAR_EXPR_HT_PROBE_APP = """  ;; VERIFY_PROFILE=1 scalar Expr HT collision probe helper (App(fn, arg) specialized).
  ;; Returns: ExprId (>0, bit31=0) on HIT; (0x80000000 | empty_ht_off) on MISS.
  (func $expr_ht_probe_app_simd
    (param $ht_base i32) (param $mask i32) (param $htag i32) (param $pair i64) (param $slot i32)
    (result i32)
    (local $ht_off i32)
    (local $raw i32)
    (local $cur i32)
    (local $eoff i32)
    (local $steps i32)
    (local $orig_slot i32)
    (local.set $orig_slot (local.get $slot))
    (local.set $steps (i32.const 0))
    (loop $probe
      (local.set $ht_off (i32.shl (local.get $slot) (i32.const 2)))
      (local.set $raw (i32.load (i32.add (local.get $ht_base) (local.get $ht_off))))
      (if (i32.eqz (local.get $raw))
        (then (return (i32.or (i32.const 0x80000000) (local.get $ht_off))))
      )
      (if (i32.eq (i32.and (local.get $raw) (i32.const 0xFC000000)) (local.get $htag))
        (then
          (local.set $cur (i32.and (local.get $raw) (i32.const 0x03FFFFFF)))
          (local.set $eoff (i32.shl (local.get $cur) (i32.const 5)))
          (if (i32.and
                (i32.eq (i32.load offset=0x06800000 (local.get $eoff)) (i32.const 4))
                (i64.eq (i64.load offset=0x06800004 align=4 (local.get $eoff)) (local.get $pair)))
            (then (return (local.get $cur)))
          )
        )
      )
      (local.set $steps (i32.add (local.get $steps) (i32.const 1)))
      (if (i32.ge_u (local.get $steps) (i32.const 96))
        (then
          ;; Transient Expr HT saturated at max 2M slots: wipe & reset to 0% load (100% sound: Expr Arena intact)
          (if (i32.and
                (i32.eq (local.get $ht_base) (i32.const 0x35400000))
                (i32.eq (local.get $mask) (i32.const 0x1FFFFF)))
            (then
              (memory.fill (i32.const 0x35400000) (i32.const 0) (i32.const 0x00800000))
              (return (i32.or (i32.const 0x80000000) (i32.shl (local.get $orig_slot) (i32.const 2))))
            )
          )
        )
      )
      (local.set $slot (i32.and (i32.add (local.get $slot) (i32.const 1)) (local.get $mask)))
      (br $probe)
    )
    (i32.const 0x80000000)
  )"""


def replace_exact(src: str, old: str, new: str, label: str) -> str:
    cnt = src.count(old)
    if cnt != 1:
        raise ValueError(f"Expected exactly 1 match for {label}, found {cnt}")
    return src.replace(old, new, 1)


def replace_func(src: str, func_name: str, replacement: str) -> str:
    """Replace an entire top-level `(func $func_name ...)` block using balanced parentheses."""
    marker = f"  (func ${func_name}"
    start = src.find(marker)
    if start == -1:
        raise ValueError(f"Function ${func_name} not found")
    # Walk back to include preceding doc comments on contiguous lines if desired: keep comments outside.
    depth = 0
    i = start
    in_line_comment = False
    in_string = False
    while i < len(src):
        ch = src[i]
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
        elif in_string:
            if ch == "\\":
                i += 1
            elif ch == '"':
                in_string = False
        else:
            if ch == ";" and i + 1 < len(src) and src[i + 1] == ";":
                in_line_comment = True
                i += 1
            elif ch == '"':
                in_string = True
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return src[:start] + replacement + src[i + 1 :]
        i += 1
    raise ValueError(f"Unbalanced parentheses while replacing ${func_name}")


def transform_01_core(src: str) -> str:
    src = replace_func(src, "expr_ht_probe_intern_simd", SCALAR_EXPR_HT_PROBE_INTERN)
    src = replace_func(src, "expr_ht_probe_app_simd", SCALAR_EXPR_HT_PROBE_APP)
    src = replace_exact(
        src,
        "(i64.le_u (i64.extend_i32_u (local.get $sh)) (i64.clz (local.get $v1)))",
        "(i64.eqz (i64.shr_u (local.get $v1) (i64.sub (i64.const 64) (i64.extend_i32_u (local.get $sh)))))",
        "$nat_shift_left i64.clz",
    )
    return src


def transform_02_reduce(src: str) -> str:
    # Remove indirect hook table and elem segment (keep noop funcs to preserve function indices)
    src = replace_exact(
        src,
        """  (type $ty_r2_hook_nbe (func (param i32 i32) (result i32)))
  (type $ty_r2_hook_vm  (func (param i32) (result i32)))
  (table $t_r2_hooks 2 funcref)
  (func $r2_hook_nbe_noop (param i32 i32) (result i32) (i32.const -1))
  (func $r2_hook_vm_noop  (param i32) (result i32) (i32.const 0))
  (elem (table $t_r2_hooks) (i32.const 0) func $r2_hook_nbe_noop $r2_hook_vm_noop)""",
        """  ;; VERIFY_PROFILE=1: indirect hook table removed; noop funcs retained for index stability
  (func $r2_hook_nbe_noop (param i32 i32) (result i32) (i32.const -1))
  (func $r2_hook_vm_noop  (param i32) (result i32) (i32.const 0))""",
        "02_reduce hook table",
    )
    # Replace VM-Nat call_indirect with direct fallback 0
    src = replace_exact(
        src,
        """                          (local.set $tmp
                            (call_indirect $t_r2_hooks (type $ty_r2_hook_vm) (local.get $tmp) (i32.const 1)))""",
        """                          (local.set $tmp (i32.const 0))""",
        "02_reduce vm call_indirect",
    )
    # Replace NbE call_indirect in $r2_is_def_eq_core with direct fallback -1
    src = replace_exact(
        src,
        """                (local.set $res
                  (call_indirect $t_r2_hooks (type $ty_r2_hook_nbe) (local.get $a) (local.get $b) (i32.const 0)))""",
        """                (local.set $res (i32.const -1))""",
        "02_reduce nbe core call_indirect",
    )
    # Replace NbE call_indirect in $r2_is_def_eq_cached with direct fallback -1
    src = replace_exact(
        src,
        """            (local.set $res
              (call_indirect $t_r2_hooks (type $ty_r2_hook_nbe) (local.get $e1) (local.get $e2) (i32.const 0)))""",
        """            (local.set $res (i32.const -1))""",
        "02_reduce nbe cached call_indirect",
    )
    return src


def transform_05_ndjson(src: str) -> str:
    # 1. $ndj_skip_ws: strip v128 locals and SIMD block, keeping the scalar loop
    src = replace_exact(
        src,
        """    (local $m i32)
    (local $v v128)
    (local $v_sp v128)
    (local $v_nl v128)
    (local $v_tb v128)
    (local $v_cr v128)""",
        """    ;; VERIFY_PROFILE=1: scalar whitespace skip (0 v128)""",
        "$ndj_skip_ws locals",
    )
    src = replace_exact(
        src,
        """    ;; 16-byte v128 SIMD whitespace skip when >= 16 bytes remain and next byte is <= 0x20
    (if (i32.and (i32.le_u (i32.add (local.get $p) (i32.const 16)) (local.get $e))
                 (i32.le_u (i32.load8_u (local.get $p)) (i32.const 32)))
      (then
        (local.set $v_sp (i8x16.splat (i32.const 32)))
        (local.set $v_nl (i8x16.splat (i32.const 10)))
        (local.set $v_tb (i8x16.splat (i32.const 9)))
        (local.set $v_cr (i8x16.splat (i32.const 13)))
        (block $ws_simd_done
          (loop $ws_simd
            (br_if $ws_simd_done (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
            (local.set $v (v128.load align=1 (local.get $p)))
            (local.set $m
              (i32.xor
                (i8x16.bitmask
                  (v128.or
                    (v128.or (i8x16.eq (local.get $v) (local.get $v_sp))
                             (i8x16.eq (local.get $v) (local.get $v_nl)))
                    (v128.or (i8x16.eq (local.get $v) (local.get $v_tb))
                             (i8x16.eq (local.get $v) (local.get $v_cr)))))
                (i32.const 0xFFFF)))
            (if (i32.eqz (local.get $m))
              (then
                (local.set $p (i32.add (local.get $p) (i32.const 16)))
                (br $ws_simd)
              )
            )
            (global.set $g_ndj_pos (i32.add (local.get $p) (i32.ctz (local.get $m))))
            (return)
          )
        )
      )
    )""",
        """    ;; VERIFY_PROFILE=1: fall through directly to scalar whitespace loop""",
        "$ndj_skip_ws SIMD block",
    )

    # 2. $ndj_read_string: strip v128 locals and SIMD block, keeping the scalar $fast loop
    src = replace_exact(
        src,
        """    (local $m i32)
    (local $v v128)
    (local $v_qt v128)
    (local $v_bs v128)
    (local $v_ctl v128)

    (local.set $p (global.get $g_ndj_pos))""",
        """    ;; VERIFY_PROFILE=1: scalar string scan (0 v128)
    (local.set $p (global.get $g_ndj_pos))""",
        "$ndj_read_string locals",
    )
    src = replace_exact(
        src,
        """      (if (i32.le_u (i32.add (local.get $p) (i32.const 16)) (local.get $e))
        (then
          (local.set $v_qt (i8x16.splat (i32.const 34)))
          (local.set $v_bs (i8x16.splat (i32.const 92)))
          (local.set $v_ctl (i8x16.splat (i32.const 31)))
          (block $simd_done
            (loop $simd
              (br_if $simd_done (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
              (local.set $v (v128.load align=1 (local.get $p)))
              (local.set $m
                (i8x16.bitmask
                  (v128.or
                    (v128.or
                      (i8x16.eq (local.get $v) (local.get $v_qt))
                      (i8x16.eq (local.get $v) (local.get $v_bs)))
                    (i8x16.le_u (local.get $v) (local.get $v_ctl)))))
              (if (i32.eqz (local.get $m))
                (then
                  (local.set $p (i32.add (local.get $p) (i32.const 16)))
                  (br $simd)
                )
              )
              (local.set $p (i32.add (local.get $p) (i32.ctz (local.get $m))))
              (br $simd_done)
            )
          )
        )
      )""",
        """      ;; VERIFY_PROFILE=1: fall through directly to scalar byte scan""",
        "$ndj_read_string SIMD block",
    )

    # 3. $ndj_skip_value: strip v128 locals, splats, and SIMD block, keeping the scalar loop
    src = replace_exact(
        src,
        """    (local $m i32)
    (local $v v128)
    (local $v_qt v128)
    (local $v_bs v128)
    (local $v_ctl v128)
    (if (i32.gt_u (local.get $depth) (i32.const 64))""",
        """    (local $m i32)
    ;; VERIFY_PROFILE=1: scalar string skip (0 v128)
    (if (i32.gt_u (local.get $depth) (i32.const 64))""",
        "$ndj_skip_value locals",
    )
    src = replace_exact(
        src,
        """        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (local.set $v_qt (i8x16.splat (i32.const 34)))
        (local.set $v_bs (i8x16.splat (i32.const 92)))
        (local.set $v_ctl (i8x16.splat (i32.const 31)))
        (loop $s
          ;; 16-byte v128 SIMD scan for '"'(0x22), '\\'(0x5C), or control char < 0x20
          (block $simd_tail
            (loop $simd
              (br_if $simd_tail (i32.gt_u (i32.add (local.get $p) (i32.const 16)) (local.get $e)))
              (local.set $v (v128.load align=1 (local.get $p)))
              (local.set $m
                (i8x16.bitmask
                  (v128.or
                    (v128.or
                      (i8x16.eq (local.get $v) (local.get $v_qt))
                      (i8x16.eq (local.get $v) (local.get $v_bs)))
                    (i8x16.le_u (local.get $v) (local.get $v_ctl)))))
              (if (i32.eqz (local.get $m))
                (then
                  (local.set $p (i32.add (local.get $p) (i32.const 16)))
                  (br $simd)
                )
              )
              (local.set $p (i32.add (local.get $p) (i32.ctz (local.get $m))))
              (br $simd_tail)
            )
          )""",
        """        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (loop $s""",
        "$ndj_skip_value SIMD block",
    )

    # 4. $ndj_read_key: replace i64.ctz with i32.ctz on low/high 32-bit halves
    src = replace_exact(
        src,
        "(local.set $n (i32.wrap_i64 (i64.shr_u (i64.ctz (local.get $m)) (i64.const 3))))",
        """(if (i32.wrap_i64 (local.get $m))
                      (then (local.set $n (i32.shr_u (i32.ctz (i32.wrap_i64 (local.get $m))) (i32.const 3))))
                      (else (local.set $n (i32.add (i32.const 4) (i32.shr_u (i32.ctz (i32.wrap_i64 (i64.shr_u (local.get $m) (i64.const 32)))) (i32.const 3)))))
                    )""",
        "$ndj_read_key i64.ctz",
    )

    # 5. $ndj_process_line: replace memory.size with fixed 0x80000000 (32,768 pages = 2,048 MiB)
    src = replace_exact(
        src,
        "(local.set $mem_bytes (i32.shl (memory.size) (i32.const 16)))",
        "(local.set $mem_bytes (i32.const 0x80000000))",
        "$ndj_process_line memory.size",
    )
    return src


TRANSFORMS = {
    "wat/01_core.wat": transform_01_core,
    "wat/02_reduce.wat": transform_02_reduce,
    "wat/05_ndjson.wat": transform_05_ndjson,
}


def strip_wat_comments(wat: str) -> str:
    return "\n".join(line.split(";;", 1)[0] for line in wat.splitlines())


def build_verify_wat(out_path: str) -> None:
    parts = [WASI_HEADER]
    for path in WAT_VERIFY_FILES:
        with open(path, "r", encoding="utf-8") as f:
            src = f.read()
        if path in TRANSFORMS:
            src = TRANSFORMS[path](src)
        parts.append(src)
    parts.append("\n)\n")
    full_wat = "".join(parts)

    # Sanity-check that ZERO forbidden constructs remain in non-comment WAT code.
    code_only = strip_wat_comments(full_wat)
    forbidden = [
        ("v128", r"\bv128\b"),
        ("i8x16", r"\bi8x16\."),
        ("i32x4", r"\bi32x4\."),
        ("i64.clz", r"\bi64\.clz\b"),
        ("i64.ctz", r"\bi64\.ctz\b"),
        ("memory.size", r"\bmemory\.size\b"),
        ("call_indirect", r"\bcall_indirect\b"),
        ("(table ", r"\(table\b"),
        ("(elem ", r"\(elem\b"),
    ]
    for name, pat in forbidden:
        m = re.search(pat, code_only)
        if m:
            raise AssertionError(f"Forbidden construct '{name}' still present in generated WAT!")

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(full_wat)


def main() -> int:
    parser = argparse.ArgumentParser(description="Build VERIFY_PROFILE=1 Wasm WAT from wat/*.wat")
    parser.add_argument("-o", "--output", default="build/lean_kernel_verify.wat")
    args = parser.parse_args()
    build_verify_wat(args.output)
    return 0


if __name__ == "__main__":
    sys.exit(main())
