#!/usr/bin/env python3
"""Standalone unit tests for Track 2 (wat/02_reduce.wat)."""

from pathlib import Path
import struct
import sys
import wasmtime

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from harness.build import assemble

# Minimal self-contained WAT stubs for Track 1 & Track 3 so Track 2 can be
# compiled, validated, and exhaustively tested independently.
STUBS_WAT = r"""
  ;; ===========================================================================
  ;; Minimal Track 1 & Track 3 stubs for Track 2 unit tests
  ;; ===========================================================================
  (func $stub_name_mk_str (param $parent i32) (param $str_off i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (global.get $g_name_cnt))
    (global.set $g_name_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (i32.const 1)) ;; tag = Str
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $parent))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $str_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $id))
    (local.get $id)
  )

  ;; Levels: 0 = Zero, 1 = Succ(0), 2 = Succ(1), ... or Param
  (func $stub_level_mk_succ (param $l i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (global.get $g_level_cnt))
    (global.set $g_level_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (i32.const 1)) ;; Succ
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $l))
    (local.get $id)
  )

  (func $stub_level_mk_param (param $name i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (global.get $g_level_cnt))
    (global.set $g_level_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (i32.const 4)) ;; Param
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (local.get $id)
  )

  (func $level_is_zero (param $l i32) (result i32)
    (i32.eqz (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4)))))
  )

  (func $level_is_equiv (param $l1 i32) (param $l2 i32) (result i32)
    (local $a1 i32)
    (local $a2 i32)
    (local $t1 i32)
    (local $t2 i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (local.set $a1 (i32.add (i32.const 0x00600000) (i32.shl (local.get $l1) (i32.const 4))))
    (local.set $a2 (i32.add (i32.const 0x00600000) (i32.shl (local.get $l2) (i32.const 4))))
    (local.set $t1 (i32.load (local.get $a1)))
    (local.set $t2 (i32.load (local.get $a2)))
    (if (i32.ne (local.get $t1) (local.get $t2)) (then (return (i32.const 0))))
    (if (i32.eq (local.get $t1) (i32.const 0)) (then (return (i32.const 1))))
    (if (i32.eq (local.get $t1) (i32.const 1)) ;; Succ
      (then (return (call $level_is_equiv (i32.load (i32.add (local.get $a1) (i32.const 4))) (i32.load (i32.add (local.get $a2) (i32.const 4))))))
    )
    (if (i32.eq (local.get $t1) (i32.const 4)) ;; Param
      (then (return (i32.eq (i32.load (i32.add (local.get $a1) (i32.const 4))) (i32.load (i32.add (local.get $a2) (i32.const 4))))))
    )
    (i32.const 0)
  )

  (func $stub_level_subst (param $l i32) (param $p_off i32) (param $a_off i32) (param $len i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (local $i i32)
    (local $nm i32)
    (if (i32.eqz (local.get $len)) (then (return (local.get $l))))
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    (if (i32.eq (local.get $tag) (i32.const 1)) ;; Succ
      (then (return (call $stub_level_mk_succ (call $stub_level_subst (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 4)) ;; Param
      (then
        (local.set $nm (i32.load (i32.add (local.get $addr) (i32.const 4))))
        (local.set $i (i32.const 0))
        (block $done
          (loop $lp
            (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
            (if (i32.eq (i32.load (i32.add (local.get $p_off) (i32.shl (local.get $i) (i32.const 2)))) (local.get $nm))
              (then (return (i32.load (i32.add (local.get $a_off) (i32.shl (local.get $i) (i32.const 2))))))
            )
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp)
          )
        )
      )
    )
    (local.get $l)
  )

  ;; Simple bump-allocating Expr constructors for tests
  (func $stub_expr_alloc (param $tag i32) (param $a i32) (param $b i32) (param $c i32) (param $d i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (global.get $g_expr_cnt))
    (global.set $g_expr_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x00A00000) (i32.shl (local.get $id) (i32.const 5))))
    (i32.store (local.get $addr) (local.get $tag))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $a))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $b))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (local.get $c))
    (i32.store (i32.add (local.get $addr) (i32.const 16)) (local.get $d))
    (local.get $id)
  )

  (func $expr_mk_bvar (param $idx i32) (result i32)
    (call $stub_expr_alloc (i32.const 0) (local.get $idx) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_fvar (param $fvar i32) (result i32)
    (call $stub_expr_alloc (i32.const 1) (local.get $fvar) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_sort (param $lvl i32) (result i32)
    (call $stub_expr_alloc (i32.const 2) (local.get $lvl) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_const (param $name i32) (param $lo i32) (param $ll i32) (result i32)
    (call $stub_expr_alloc (i32.const 3) (local.get $name) (local.get $lo) (local.get $ll) (i32.const 0))
  )
  (func $expr_mk_app (param $fn i32) (param $arg i32) (result i32)
    (call $stub_expr_alloc (i32.const 4) (local.get $fn) (local.get $arg) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_lam (param $name i32) (param $dom i32) (param $body i32) (param $bi i32) (result i32)
    (call $stub_expr_alloc (i32.const 5) (local.get $name) (local.get $dom) (local.get $body) (local.get $bi))
  )
  (func $expr_mk_forall (param $name i32) (param $dom i32) (param $body i32) (param $bi i32) (result i32)
    (call $stub_expr_alloc (i32.const 6) (local.get $name) (local.get $dom) (local.get $body) (local.get $bi))
  )
  (func $expr_mk_let (param $name i32) (param $ty i32) (param $val i32) (param $body i32) (result i32)
    (call $stub_expr_alloc (i32.const 7) (local.get $name) (local.get $ty) (local.get $val) (local.get $body))
  )
  (func $expr_mk_lit_nat (param $lo i32) (param $hi i32) (result i32)
    (call $stub_expr_alloc (i32.const 8) (local.get $lo) (local.get $hi) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_lit_str (param $off i32) (result i32)
    (call $stub_expr_alloc (i32.const 9) (local.get $off) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_proj (param $sn i32) (param $idx i32) (param $se i32) (result i32)
    (call $stub_expr_alloc (i32.const 10) (local.get $sn) (local.get $idx) (local.get $se) (i32.const 0))
  )
  (func $expr_mk_mdata (param $inner i32) (result i32)
    (call $stub_expr_alloc (i32.const 11) (local.get $inner) (i32.const 0) (i32.const 0) (i32.const 0))
  )

  ;; Recursive instantiate1_at stub (sufficient for unit tests)
  (func $stub_inst_at (param $e i32) (param $subst i32) (param $depth i32) (result i32)
    (local $t i32)
    (local $idx i32)
    (local.set $t (call $r2_expr_tag (local.get $e)))
    (if (i32.eq (local.get $t) (i32.const 0)) ;; BVar
      (then
        (local.set $idx (call $r2_expr_a (local.get $e)))
        (if (i32.eq (local.get $idx) (local.get $depth))
          (then (return (local.get $subst)))
        )
        (if (i32.gt_u (local.get $idx) (local.get $depth))
          (then (return (call $expr_mk_bvar (i32.sub (local.get $idx) (i32.const 1)))))
        )
        (return (local.get $e))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 4)) ;; App
      (then
        (return
          (call $expr_mk_app
            (call $stub_inst_at (call $r2_expr_a (local.get $e)) (local.get $subst) (local.get $depth))
            (call $stub_inst_at (call $r2_expr_b (local.get $e)) (local.get $subst) (local.get $depth))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 5)) ;; Lam
      (then
        (return
          (call $expr_mk_lam
            (call $r2_expr_a (local.get $e))
            (call $stub_inst_at (call $r2_expr_b (local.get $e)) (local.get $subst) (local.get $depth))
            (call $stub_inst_at (call $r2_expr_c (local.get $e)) (local.get $subst) (i32.add (local.get $depth) (i32.const 1)))
            (call $r2_expr_d (local.get $e))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 6)) ;; ForallE
      (then
        (return
          (call $expr_mk_forall
            (call $r2_expr_a (local.get $e))
            (call $stub_inst_at (call $r2_expr_b (local.get $e)) (local.get $subst) (local.get $depth))
            (call $stub_inst_at (call $r2_expr_c (local.get $e)) (local.get $subst) (i32.add (local.get $depth) (i32.const 1)))
            (call $r2_expr_d (local.get $e))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 7)) ;; LetE
      (then
        (return
          (call $expr_mk_let
            (call $r2_expr_a (local.get $e))
            (call $stub_inst_at (call $r2_expr_b (local.get $e)) (local.get $subst) (local.get $depth))
            (call $stub_inst_at (call $r2_expr_c (local.get $e)) (local.get $subst) (local.get $depth))
            (call $stub_inst_at (call $r2_expr_d (local.get $e)) (local.get $subst) (i32.add (local.get $depth) (i32.const 1)))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 10)) ;; Proj
      (then
        (return
          (call $expr_mk_proj
            (call $r2_expr_a (local.get $e))
            (call $r2_expr_b (local.get $e))
            (call $stub_inst_at (call $r2_expr_c (local.get $e)) (local.get $subst) (local.get $depth))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 11)) ;; MData
      (then
        (return (call $expr_mk_mdata (call $stub_inst_at (call $r2_expr_a (local.get $e)) (local.get $subst) (local.get $depth))))
      )
    )
    (local.get $e)
  )

  (func $expr_instantiate1 (param $e i32) (param $subst i32) (result i32)
    (call $stub_inst_at (local.get $e) (local.get $subst) (i32.const 0))
  )

  (func $expr_subst_levels (param $e i32) (param $p_off i32) (param $a_off i32) (param $len i32) (result i32)
    (local $t i32)
    (local $n_off i32)
    (local $ll i32)
    (local $lo i32)
    (local $i i32)
    (if (i32.eqz (local.get $len)) (then (return (local.get $e))))
    (local.set $t (call $r2_expr_tag (local.get $e)))
    (if (i32.eq (local.get $t) (i32.const 2)) ;; Sort
      (then
        (return (call $expr_mk_sort (call $stub_level_subst (call $r2_expr_a (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 3)) ;; Const
      (then
        (local.set $ll (call $r2_expr_c (local.get $e)))
        (if (i32.eqz (local.get $ll)) (then (return (local.get $e))))
        (local.set $lo (call $r2_expr_b (local.get $e)))
        (local.set $n_off (call $aux_alloc (local.get $ll)))
        (local.set $i (i32.const 0))
        (block $done
          (loop $lp
            (br_if $done (i32.ge_u (local.get $i) (local.get $ll)))
            (i32.store
              (i32.add (local.get $n_off) (i32.shl (local.get $i) (i32.const 2)))
              (call $stub_level_subst
                (i32.load (i32.add (local.get $lo) (i32.shl (local.get $i) (i32.const 2))))
                (local.get $p_off) (local.get $a_off) (local.get $len)))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp)
          )
        )
        (return (call $expr_mk_const (call $r2_expr_a (local.get $e)) (local.get $n_off) (local.get $ll)))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 4)) ;; App
      (then
        (return
          (call $expr_mk_app
            (call $expr_subst_levels (call $r2_expr_a (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
            (call $expr_subst_levels (call $r2_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 5)) ;; Lam
      (then
        (return
          (call $expr_mk_lam
            (call $r2_expr_a (local.get $e))
            (call $expr_subst_levels (call $r2_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
            (call $expr_subst_levels (call $r2_expr_c (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
            (call $r2_expr_d (local.get $e))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 6)) ;; ForallE
      (then
        (return
          (call $expr_mk_forall
            (call $r2_expr_a (local.get $e))
            (call $expr_subst_levels (call $r2_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
            (call $expr_subst_levels (call $r2_expr_c (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
            (call $r2_expr_d (local.get $e))))
      )
    )
    (local.get $e)
  )

  ;; Track 3 stubs: linear scan env_find over Decl Arena, plus simple infer_type
  (func $env_find (param $name i32) (result i32)
    (local $i i32)
    (local $cnt i32)
    (local $addr i32)
    (local.set $cnt (global.get $g_decl_cnt))
    (local.set $i (i32.const 1))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $cnt)))
        (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $i) (i32.const 6))))
        (if (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $name))
          (then (return (local.get $i)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 0)
  )

  ;; Minimal infer_type stub:
  ;;   Sort(u) -> Sort(Succ u)
  ;;   FVar(id) -> lctx_get_type(id)
  ;;   Const(name, lvls) -> subst_levels(decl.type, decl.lparams, lvls)
  ;;   App(fn, arg) -> if whnf(infer_type(fn)) is ForallE(_, _, body, _) -> instantiate1(body, arg)
  ;;   otherwise -> 0
  (func $infer_type (param $e i32) (result i32)
    (local $t i32)
    (local $d i32)
    (local $fn_ty i32)
    (local.set $t (call $r2_expr_tag (local.get $e)))
    (if (i32.eq (local.get $t) (i32.const 2)) ;; Sort
      (then (return (call $expr_mk_sort (call $stub_level_mk_succ (call $r2_expr_a (local.get $e))))))
    )
    (if (i32.eq (local.get $t) (i32.const 1)) ;; FVar
      (then (return (call $lctx_get_type (call $r2_expr_a (local.get $e)))))
    )
    (if (i32.eq (local.get $t) (i32.const 3)) ;; Const
      (then
        (local.set $d (call $env_find (call $r2_expr_a (local.get $e))))
        (if (i32.eqz (local.get $d)) (then (return (i32.const 0))))
        (return
          (call $expr_subst_levels
            (i32.load (i32.add (i32.const 0x02000010) (i32.shl (local.get $d) (i32.const 6))))
            (call $r2_decl_lparams_off (local.get $d))
            (call $r2_expr_b (local.get $e))
            (call $r2_expr_c (local.get $e))))
      )
    )
    (if (i32.eq (local.get $t) (i32.const 4)) ;; App
      (then
        (local.set $fn_ty (call $infer_type (call $r2_expr_a (local.get $e))))
        (if (i32.eqz (local.get $fn_ty)) (then (return (i32.const 0))))
        (local.set $fn_ty (call $whnf (local.get $fn_ty)))
        (if (i32.eq (call $r2_expr_tag (local.get $fn_ty)) (i32.const 6)) ;; ForallE
          (then (return (call $expr_instantiate1 (call $r2_expr_c (local.get $fn_ty)) (call $r2_expr_b (local.get $e)))))
        )
      )
    )
    (i32.const 0)
  )

  ;; Helper to allocate a Decl slot and return its DeclId
  (func $stub_alloc_decl (result i32)
    (local $id i32)
    (local.set $id (global.get $g_decl_cnt))
    (global.set $g_decl_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.get $id)
  )

  (func $get_sp_a (result i32) (global.get $g_sp_a))
  (func $get_lctx_sp (result i32) (global.get $g_lctx_sp))

  ;; Exports for Python test harness
  (export "kernel_init" (func $kernel_init))
  (export "check_canaries" (func $check_canaries))
  (export "get_error" (func $get_error))
  (export "aux_alloc" (func $aux_alloc))
  (export "str_intern" (func $str_intern))
  (export "bump_cache_epoch" (func $bump_cache_epoch))
  (export "lctx_push" (func $lctx_push))
  (export "lctx_pop" (func $lctx_pop))
  (export "name_mk_str" (func $stub_name_mk_str))
  (export "level_mk_succ" (func $stub_level_mk_succ))
  (export "level_mk_param" (func $stub_level_mk_param))
  (export "expr_mk_bvar" (func $expr_mk_bvar))
  (export "expr_mk_fvar" (func $expr_mk_fvar))
  (export "expr_mk_sort" (func $expr_mk_sort))
  (export "expr_mk_const" (func $expr_mk_const))
  (export "expr_mk_app" (func $expr_mk_app))
  (export "expr_mk_lam" (func $expr_mk_lam))
  (export "expr_mk_forall" (func $expr_mk_forall))
  (export "expr_mk_let" (func $expr_mk_let))
  (export "expr_mk_lit_nat" (func $expr_mk_lit_nat))
  (export "expr_mk_lit_str" (func $expr_mk_lit_str))
  (export "expr_mk_proj" (func $expr_mk_proj))
  (export "expr_mk_mdata" (func $expr_mk_mdata))
  (export "alloc_decl" (func $stub_alloc_decl))
  (export "get_sp_a" (func $get_sp_a))
  (export "get_lctx_sp" (func $get_lctx_sp))
  (export "whnf_core" (func $whnf_core))
  (export "whnf" (func $whnf))
  (export "is_prop" (func $is_prop))
  (export "is_def_eq" (func $is_def_eq))
"""


class KernelHarness:
  def __init__(self):
    wasm_bytes, _ = assemble(
        files=["00_header.wat", "02_reduce.wat"],
        extra_wat=STUBS_WAT,
    )
    self.engine = wasmtime.Engine()
    self.module = wasmtime.Module(self.engine, wasm_bytes)
    self.store = wasmtime.Store(self.engine)
    self.instance = wasmtime.Instance(self.store, self.module, [])
    self.exp = self.instance.exports(self.store)
    self.mem = self.exp["memory"]
    self.call("kernel_init")

  def call(self, name, *args):
    return self.exp[name](self.store, *args)

  def write_u32(self, addr, val):
    self.mem.write(self.store, struct.pack("<I", val & 0xFFFFFFFF), addr)

  def read_u32(self, addr):
    return struct.unpack("<I", self.mem.read(self.store, addr, addr + 4))[0]

  def intern_str(self, s: str) -> int:
    b = s.encode("utf-8")
    scratch = 0x03000000
    self.mem.write(self.store, b, scratch)
    return self.call("str_intern", scratch, len(b))

  def mk_name(self, dotted: str) -> int:
    cur = 0
    for part in dotted.split("."):
      cur = self.call("name_mk_str", cur, self.intern_str(part))
    return cur

  def alloc_u32s(self, vals) -> int:
    if not vals:
      return 0
    off = self.call("aux_alloc", len(vals))
    for i, v in enumerate(vals):
      self.write_u32(off + i * 4, v)
    return off

  def add_decl(
      self,
      kind,
      name,
      ty=0,
      val=0,
      hints=0,
      lparams=(),
      extra1=0,
      extra2=0,
      extra3=0,
      extra4=0,
      extra5=0,
      extra6=0,
  ) -> int:
    did = self.call("alloc_decl")
    addr = 0x02000000 + (did << 6)
    lp_off = self.alloc_u32s(lparams)
    fields = [
        kind,
        name,
        lp_off,
        len(lparams),
        ty,
        val,
        hints,
        extra1,
        extra2,
        extra3,
        extra4,
        extra5,
        extra6,
    ]
    for i, v in enumerate(fields):
      self.write_u32(addr + i * 4, v)
    return did

  def apps(self, fn, *args):
    cur = fn
    for a in args:
      cur = self.call("expr_mk_app", cur, a)
    return cur

  def expr_tag(self, e):
    return self.read_u32(0x00A00000 + (e << 5))

  def expr_a(self, e):
    return self.read_u32(0x00A00000 + (e << 5) + 4)

  def expr_b(self, e):
    return self.read_u32(0x00A00000 + (e << 5) + 8)

  def assert_clean(self):
    assert self.call("get_sp_a") == 0x02A00000, "Work Stack A leaked!"
    assert self.call("get_lctx_sp") == 0, "lctx_sp leaked!"
    assert self.call("get_error") == 0, f"Unexpected error: {self.call('get_error')}"
    assert self.call("check_canaries") == 1, "Canary corrupted!"


def test_mdata_beta_zeta():
  k = KernelHarness()
  sort0 = k.call("expr_mk_sort", 0)
  b0 = k.call("expr_mk_bvar", 0)
  b1 = k.call("expr_mk_bvar", 1)
  c_a = k.call("expr_mk_const", k.mk_name("a"), 0, 0)
  c_b = k.call("expr_mk_const", k.mk_name("b"), 0, 0)

  # MData stripping
  md = k.call("expr_mk_mdata", k.call("expr_mk_mdata", c_a))
  assert k.call("whnf_core", md) == c_a

  # Beta: (λ x, x) a -> a
  lam_id = k.call("expr_mk_lam", 0, sort0, b0, 0)
  assert k.call("whnf_core", k.apps(lam_id, c_a)) == c_a

  # Multi-arg Beta: (λ x y, x) a b -> a; (λ x y, y) a b -> b
  lam_fst = k.call("expr_mk_lam", 0, sort0, k.call("expr_mk_lam", 0, sort0, b1, 0), 0)
  lam_snd = k.call("expr_mk_lam", 0, sort0, k.call("expr_mk_lam", 0, sort0, b0, 0), 0)
  assert k.call("whnf_core", k.apps(lam_fst, c_a, c_b)) == c_a
  assert k.call("whnf_core", k.apps(lam_snd, c_a, c_b)) == c_b

  # Zeta: let x := a in (λ y, x) b -> a
  let_e = k.call("expr_mk_let", 0, sort0, c_a, k.apps(k.call("expr_mk_lam", 0, sort0, b1, 0), c_b))
  assert k.call("whnf_core", let_e) == c_a

  # Local let FVar in lctx
  fv_id = k.call("lctx_push", 0, sort0, c_b, 0)
  fv_e = k.call("expr_mk_fvar", fv_id)
  assert k.call("whnf_core", fv_e) == c_b
  k.call("lctx_pop")

  # Deep app spine (1000 args) iterative unwinding
  cur = c_a
  for _ in range(1000):
    cur = k.call("expr_mk_app", cur, c_b)
  assert k.call("whnf_core", cur) == cur

  k.assert_clean()
  print("PASS: test_mdata_beta_zeta")


def test_delta_and_levels():
  k = KernelHarness()
  u_name = k.mk_name("u")
  u_lvl = k.call("level_mk_param", u_name)
  lvl1 = k.call("level_mk_succ", 0)
  lvl2 = k.call("level_mk_succ", lvl1)

  # Def polySort.{u} := Sort u (hints = 1)
  n_poly = k.mk_name("polySort")
  k.add_decl(
      kind=2,
      name=n_poly,
      ty=k.call("expr_mk_sort", k.call("level_mk_succ", u_lvl)),
      val=k.call("expr_mk_sort", u_lvl),
      hints=1,
      lparams=[u_name],
  )
  # Opaque Def opq := Sort 0 (hints = 0)
  n_opq = k.mk_name("opq")
  k.add_decl(kind=2, name=n_opq, ty=k.call("expr_mk_sort", lvl1), val=k.call("expr_mk_sort", 0), hints=0)

  e_poly_1 = k.call("expr_mk_const", n_poly, k.alloc_u32s([lvl1]), 1)
  e_poly_2 = k.call("expr_mk_const", n_poly, k.alloc_u32s([lvl2]), 1)
  e_opq = k.call("expr_mk_const", n_opq, 0, 0)

  # whnf_core does NOT unfold Def
  assert k.call("whnf_core", e_poly_1) == e_poly_1
  # whnf DOES unfold polySort.{1} -> Sort 1
  w1 = k.call("whnf", e_poly_1)
  assert k.expr_tag(w1) == 2 and k.expr_a(w1) == lvl1
  # Opaque def (hints=0) is NOT unfolded by whnf
  assert k.call("whnf", e_opq) == e_opq

  # is_def_eq checks level equivalence
  assert k.call("is_def_eq", e_poly_1, k.call("expr_mk_sort", lvl1)) == 1
  assert k.call("is_def_eq", e_poly_1, e_poly_2) == 0

  # Lazy delta: same Def with equal args succeeds without unfolding, and higher height unfolds first
  n_low = k.mk_name("low")
  n_high = k.mk_name("high")
  c_x = k.call("expr_mk_const", k.mk_name("x"), 0, 0)
  c_low = k.call("expr_mk_const", n_low, 0, 0)
  c_high = k.call("expr_mk_const", n_high, 0, 0)
  k.add_decl(kind=2, name=n_low, val=c_x, hints=1)
  k.add_decl(kind=2, name=n_high, val=c_low, hints=5)
  assert k.call("is_def_eq", c_high, c_low) == 1
  assert k.call("is_def_eq", c_low, c_high) == 1

  # Repeat is_def_eq hits cache
  hits_before = k.read_u32(0x20)
  assert k.call("is_def_eq", c_high, c_low) == 1
  hits_after = k.read_u32(0x20)
  assert hits_after == hits_before + 1

  k.assert_clean()
  print("PASS: test_delta_and_levels")


def test_proj():
  k = KernelHarness()
  n_prod = k.mk_name("Prod")
  n_mk = k.mk_name("Prod.mk")
  # Register Prod.mk as Ctor (kind=7) of Prod (value=n_prod), num_params=2 (extra1), num_fields=2 (extra2)
  k.add_decl(kind=7, name=n_mk, val=n_prod, hints=0, extra1=2, extra2=2)

  c_A = k.call("expr_mk_const", k.mk_name("A"), 0, 0)
  c_B = k.call("expr_mk_const", k.mk_name("B"), 0, 0)
  c_a = k.call("expr_mk_const", k.mk_name("a"), 0, 0)
  c_b = k.call("expr_mk_const", k.mk_name("b"), 0, 0)
  c_mk = k.call("expr_mk_const", n_mk, 0, 0)

  pair = k.apps(c_mk, c_A, c_B, c_a, c_b)
  p0 = k.call("expr_mk_proj", n_prod, 0, pair)
  p1 = k.call("expr_mk_proj", n_prod, 1, pair)
  assert k.call("whnf_core", p0) == c_a
  assert k.call("whnf_core", p1) == c_b

  # Stuck projection on non-constructor
  c_unk = k.call("expr_mk_const", k.mk_name("unk"), 0, 0)
  p_stuck = k.call("expr_mk_proj", n_prod, 0, c_unk)
  assert k.call("whnf_core", p_stuck) == p_stuck
  assert k.call("is_def_eq", p_stuck, k.call("expr_mk_proj", n_prod, 0, c_unk)) == 1
  assert k.call("is_def_eq", p_stuck, k.call("expr_mk_proj", n_prod, 1, c_unk)) == 0

  k.assert_clean()
  print("PASS: test_proj")


def test_recursor_nat_and_lit():
  k = KernelHarness()
  n_nat = k.mk_name("Nat")
  n_zero = k.mk_name("Nat.zero")
  n_succ = k.mk_name("Nat.succ")
  n_rec = k.mk_name("Nat.rec")

  c_nat = k.call("expr_mk_const", n_nat, 0, 0)
  c_zero = k.call("expr_mk_const", n_zero, 0, 0)
  c_succ = k.call("expr_mk_const", n_succ, 0, 0)
  c_rec = k.call("expr_mk_const", n_rec, 0, 0)
  b0 = k.call("expr_mk_bvar", 0)
  b1 = k.call("expr_mk_bvar", 1)
  b2 = k.call("expr_mk_bvar", 2)
  b3 = k.call("expr_mk_bvar", 3)

  # Nat.rec rules:
  #   params=0, motives=1, minors=2, indices=0
  #   Rule 0 (Nat.zero, 0 fields): λ motive z s, z   -> BVar(1)
  rhs_zero = k.call(
      "expr_mk_lam", 0, c_nat,
      k.call("expr_mk_lam", 0, c_nat,
             k.call("expr_mk_lam", 0, c_nat, b1, 0), 0), 0
  )
  #   Rule 1 (Nat.succ, 1 field): λ motive z s n, s n (Nat.rec motive z s n)
  rec_call = k.apps(c_rec, b3, b2, b1, b0)
  rhs_succ = k.call(
      "expr_mk_lam", 0, c_nat,
      k.call("expr_mk_lam", 0, c_nat,
             k.call("expr_mk_lam", 0, c_nat,
                    k.call("expr_mk_lam", 0, c_nat, k.apps(b1, b0, rec_call), 0), 0), 0), 0
  )
  rules_off = k.alloc_u32s([
      n_zero, 0, rhs_zero,
      n_succ, 1, rhs_succ,
  ])
  k.add_decl(
      kind=8,
      name=n_rec,
      val=n_nat,
      hints=0,   # num_params
      extra1=0,  # num_indices
      extra2=1,  # num_motives
      extra3=2,  # num_minors
      extra4=rules_off,
      extra5=2,  # num_rules
      extra6=0,  # k_rule
  )

  # Define add x y := Nat.rec (λ _, Nat) x (λ _ ih, Nat.succ ih) y
  motive = k.call("expr_mk_lam", 0, c_nat, c_nat, 0)
  step = k.call("expr_mk_lam", 0, c_nat, k.call("expr_mk_lam", 0, c_nat, k.apps(c_succ, b0), 0), 0)
  lit0 = k.call("expr_mk_lit_nat", 0, 0)
  lit2 = k.call("expr_mk_lit_nat", 2, 0)
  lit3 = k.call("expr_mk_lit_nat", 3, 0)
  lit5 = k.call("expr_mk_lit_nat", 5, 0)

  # Nat.rec motive 2 step 3  =def=  5
  add_2_3 = k.apps(c_rec, motive, lit2, step, lit3)
  assert k.call("is_def_eq", add_2_3, lit5) == 1
  assert k.call("is_def_eq", add_2_3, lit3) == 0

  # Nat.rec motive 2 step (Nat.succ (Nat.succ Nat.zero)) =def= 4
  two_ctor = k.apps(c_succ, k.apps(c_succ, c_zero))
  assert k.call("is_def_eq", lit0, c_zero) == 1
  assert k.call("is_def_eq", lit2, two_ctor) == 1
  assert k.call("is_def_eq", k.apps(c_rec, motive, lit3, step, two_ctor), lit5) == 1

  k.assert_clean()
  print("PASS: test_recursor_nat_and_lit")


def test_k_rule_and_proof_irrel():
  k = KernelHarness()
  prop = k.call("expr_mk_sort", 0)
  type0 = k.call("expr_mk_sort", k.call("level_mk_succ", 0))

  # True : Prop, True.intro : True, True.rec (k_rule = 1)
  n_true = k.mk_name("True")
  n_intro = k.mk_name("True.intro")
  n_trec = k.mk_name("True.rec")
  k.add_decl(kind=6, name=n_true, ty=prop)
  c_true = k.call("expr_mk_const", n_true, 0, 0)
  k.add_decl(kind=7, name=n_intro, ty=c_true, val=n_true)

  rules_off = k.alloc_u32s([n_intro, 0, k.call("expr_mk_bvar", 0)])
  k.add_decl(
      kind=8,
      name=n_trec,
      val=n_true,
      hints=0,   # num_params
      extra1=0,  # num_indices
      extra2=1,  # num_motives
      extra3=1,  # num_minors
      extra4=rules_off,
      extra5=1,
      extra6=1,  # k_rule = 1
  )

  # is_prop(True) == 1, is_prop(Type 0) == 0
  assert k.call("is_prop", c_true) == 1
  assert k.call("is_prop", type0) == 0

  # Proof irrelevance: h1 : True, h2 : True -> is_def_eq(h1, h2) == 1
  n_h1 = k.mk_name("h1")
  n_h2 = k.mk_name("h2")
  k.add_decl(kind=1, name=n_h1, ty=c_true)
  k.add_decl(kind=1, name=n_h2, ty=c_true)
  c_h1 = k.call("expr_mk_const", n_h1, 0, 0)
  c_h2 = k.call("expr_mk_const", n_h2, 0, 0)
  assert k.call("is_def_eq", c_h1, c_h2) == 1

  # Non-Prop axioms are NOT proof-irrelevant
  n_nat = k.mk_name("Nat")
  k.add_decl(kind=6, name=n_nat, ty=type0)
  c_nat = k.call("expr_mk_const", n_nat, 0, 0)
  n_x1 = k.mk_name("x1")
  n_x2 = k.mk_name("x2")
  k.add_decl(kind=1, name=n_x1, ty=c_nat)
  k.add_decl(kind=1, name=n_x2, ty=c_nat)
  assert k.call("is_def_eq", k.call("expr_mk_const", n_x1, 0, 0), k.call("expr_mk_const", n_x2, 0, 0)) == 0

  # K-like reduction: True.rec motive minor h1 -> minor (even though h1 is an axiom, not True.intro!)
  c_trec = k.call("expr_mk_const", n_trec, 0, 0)
  c_motive = k.call("expr_mk_const", k.mk_name("M"), 0, 0)
  c_minor = k.call("expr_mk_const", k.mk_name("m"), 0, 0)
  assert k.call("whnf_core", k.apps(c_trec, c_motive, c_minor, c_h1)) == c_minor

  k.assert_clean()
  print("PASS: test_k_rule_and_proof_irrel")


def test_quot_eta_alpha_str():
  k = KernelHarness()
  sort0 = k.call("expr_mk_sort", 0)
  b0 = k.call("expr_mk_bvar", 0)

  # Quot.lift α r β f h (Quot.mk α r a) -> f a
  n_qlift = k.mk_name("Quot.lift")
  n_qmk = k.mk_name("Quot.mk")
  k.add_decl(kind=5, name=n_qlift)
  k.add_decl(kind=5, name=n_qmk)
  c_qlift = k.call("expr_mk_const", n_qlift, 0, 0)
  c_qmk = k.call("expr_mk_const", n_qmk, 0, 0)

  c_a = k.call("expr_mk_const", k.mk_name("a"), 0, 0)
  c_r = k.call("expr_mk_const", k.mk_name("r"), 0, 0)
  c_b = k.call("expr_mk_const", k.mk_name("b"), 0, 0)
  c_f = k.call("expr_mk_const", k.mk_name("f"), 0, 0)
  c_h = k.call("expr_mk_const", k.mk_name("h"), 0, 0)
  c_x = k.call("expr_mk_const", k.mk_name("x"), 0, 0)
  c_extra = k.call("expr_mk_const", k.mk_name("extra"), 0, 0)

  q_expr = k.apps(c_qlift, c_a, c_r, c_b, c_f, c_h, k.apps(c_qmk, c_a, c_r, c_x), c_extra)
  assert k.call("is_def_eq", q_expr, k.apps(c_f, c_x, c_extra)) == 1

  # Eta expansion: (λ x, f x) =def= f  and  f =def= (λ x, f x)
  eta_f = k.call("expr_mk_lam", k.mk_name("x"), sort0, k.apps(c_f, b0), 0)
  assert k.call("is_def_eq", eta_f, c_f) == 1
  assert k.call("is_def_eq", c_f, eta_f) == 1

  # Alpha equivalence of Lam and ForallE (different binder names)
  fa1 = k.call("expr_mk_forall", k.mk_name("x"), sort0, b0, 0)
  fa2 = k.call("expr_mk_forall", k.mk_name("y"), sort0, b0, 0)
  fa3 = k.call("expr_mk_forall", k.mk_name("y"), k.call("expr_mk_sort", k.call("level_mk_succ", 0)), b0, 0)
  assert k.call("is_def_eq", fa1, fa2) == 1
  assert k.call("is_def_eq", fa1, fa3) == 0

  # LitStr at different String Arena offsets with identical content
  s1 = k.call("expr_mk_lit_str", k.intern_str("hello lean"))
  s2 = k.call("expr_mk_lit_str", k.intern_str("hello lean"))
  s3 = k.call("expr_mk_lit_str", k.intern_str("hello wasm"))
  assert k.call("is_def_eq", s1, s2) == 1
  assert k.call("is_def_eq", s1, s3) == 0

  k.assert_clean()
  print("PASS: test_quot_eta_alpha_str")


def main():
  test_mdata_beta_zeta()
  test_delta_and_levels()
  test_proj()
  test_recursor_nat_and_lit()
  test_k_rule_and_proof_irrel()
  test_quot_eta_alpha_str()
  print("ALL TRACK 2 TESTS PASSED!")


if __name__ == "__main__":
  main()
