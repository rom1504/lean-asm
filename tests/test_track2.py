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
  (func $name_mk_str (param $parent i32) (param $str_off i32) (result i32)
    (local $i i32)
    (local $cnt i32)
    (local $id i32)
    (local $addr i32)
    ;; Deduplicate against existing names so interned names match canonical NameIds
    (local.set $cnt (global.get $g_name_cnt))
    (local.set $i (i32.const 1))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $cnt)))
        (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $i) (i32.const 4))))
        (if (i32.and
              (i32.eq (i32.load (local.get $addr)) (i32.const 1))
              (i32.and
                (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $parent))
                (call $r2_str_eq (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $str_off))))
          (then (return (local.get $i)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (local.set $id (local.get $cnt))
    (global.set $g_name_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x02000000) (i32.shl (local.get $id) (i32.const 4))))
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
    (local.set $addr (i32.add (i32.const 0x05000000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (i32.const 1)) ;; Succ
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $l))
    (local.get $id)
  )

  (func $stub_level_mk_param (param $name i32) (result i32)
    (local $id i32)
    (local $addr i32)
    (local.set $id (global.get $g_level_cnt))
    (global.set $g_level_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x05000000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (i32.const 4)) ;; Param
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $name))
    (local.get $id)
  )

  (func $level_is_zero (param $l i32) (result i32)
    (i32.eqz (i32.load (i32.add (i32.const 0x05000000) (i32.shl (local.get $l) (i32.const 4)))))
  )

  (func $level_is_equiv (param $l1 i32) (param $l2 i32) (result i32)
    (local $a1 i32)
    (local $a2 i32)
    (local $t1 i32)
    (local $t2 i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (local.set $a1 (i32.add (i32.const 0x05000000) (i32.shl (local.get $l1) (i32.const 4))))
    (local.set $a2 (i32.add (i32.const 0x05000000) (i32.shl (local.get $l2) (i32.const 4))))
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
    (local.set $addr (i32.add (i32.const 0x05000000) (i32.shl (local.get $l) (i32.const 4))))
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
    (local.set $addr (i32.add (i32.const 0x06800000) (i32.shl (local.get $id) (i32.const 5))))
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
        (local.set $addr (i32.add (i32.const 0x32800000) (i32.shl (local.get $i) (i32.const 6))))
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
            (i32.load (i32.add (i32.const 0x32800010) (i32.shl (local.get $d) (i32.const 6))))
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

  ;; Minimal Track 1 $nat_* stubs (64-bit i64 arithmetic for standalone Track 2 tests)
  (func $stub_nat_u64 (param $e i32) (result i64)
    (i64.or
      (i64.extend_i32_u (call $r2_expr_a (local.get $e)))
      (i64.shl (i64.extend_i32_u (call $r2_expr_b (local.get $e))) (i64.const 32)))
  )
  (func $stub_nat_from_u64 (param $v i64) (result i32)
    (call $expr_mk_lit_nat
      (i32.wrap_i64 (local.get $v))
      (i32.wrap_i64 (i64.shr_u (local.get $v) (i64.const 32))))
  )
  (func $nat_is_zero (param $e i32) (result i32)
    (i64.eqz (call $stub_nat_u64 (local.get $e)))
  )
  (func $nat_succ (param $e i32) (result i32)
    (call $stub_nat_from_u64 (i64.add (call $stub_nat_u64 (local.get $e)) (i64.const 1)))
  )
  (func $nat_pred (param $e i32) (result i32)
    (local $v i64)
    (local.set $v (call $stub_nat_u64 (local.get $e)))
    (if (i64.eqz (local.get $v)) (then (return (call $expr_mk_lit_nat (i32.const 0) (i32.const 0)))))
    (call $stub_nat_from_u64 (i64.sub (local.get $v) (i64.const 1)))
  )
  (func $nat_add (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.add (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
  )
  (func $nat_sub (param $e1 i32) (param $e2 i32) (result i32)
    (local $a i64) (local $b i64)
    (local.set $a (call $stub_nat_u64 (local.get $e1)))
    (local.set $b (call $stub_nat_u64 (local.get $e2)))
    (if (i64.le_u (local.get $a) (local.get $b))
      (then (return (call $expr_mk_lit_nat (i32.const 0) (i32.const 0))))
    )
    (call $stub_nat_from_u64 (i64.sub (local.get $a) (local.get $b)))
  )
  (func $nat_mul (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.mul (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
  )
  (func $nat_div (param $e1 i32) (param $e2 i32) (result i32)
    (local $b i64)
    (local.set $b (call $stub_nat_u64 (local.get $e2)))
    (if (i64.eqz (local.get $b)) (then (return (call $expr_mk_lit_nat (i32.const 0) (i32.const 0)))))
    (call $stub_nat_from_u64 (i64.div_u (call $stub_nat_u64 (local.get $e1)) (local.get $b)))
  )
  (func $nat_mod (param $e1 i32) (param $e2 i32) (result i32)
    (local $a i64) (local $b i64)
    (local.set $a (call $stub_nat_u64 (local.get $e1)))
    (local.set $b (call $stub_nat_u64 (local.get $e2)))
    (if (i64.eqz (local.get $b)) (then (return (local.get $e1))))
    (call $stub_nat_from_u64 (i64.rem_u (local.get $a) (local.get $b)))
  )
  (func $nat_pow (param $e1 i32) (param $e2 i32) (result i32)
    (local $base i64) (local $exp i64) (local $acc i64)
    (local.set $base (call $stub_nat_u64 (local.get $e1)))
    (local.set $exp (call $stub_nat_u64 (local.get $e2)))
    (if (i64.gt_u (local.get $exp) (i64.const 65536)) (then (return (i32.const 0))))
    (local.set $acc (i64.const 1))
    (block $done
      (loop $lp
        (br_if $done (i64.eqz (local.get $exp)))
        (if (i64.ne (i64.and (local.get $exp) (i64.const 1)) (i64.const 0))
          (then (local.set $acc (i64.mul (local.get $acc) (local.get $base))))
        )
        (local.set $base (i64.mul (local.get $base) (local.get $base)))
        (local.set $exp (i64.shr_u (local.get $exp) (i64.const 1)))
        (br $lp)
      )
    )
    (call $stub_nat_from_u64 (local.get $acc))
  )
  (func $nat_gcd (param $e1 i32) (param $e2 i32) (result i32)
    (local $a i64) (local $b i64) (local $t i64)
    (local.set $a (call $stub_nat_u64 (local.get $e1)))
    (local.set $b (call $stub_nat_u64 (local.get $e2)))
    (block $done
      (loop $lp
        (br_if $done (i64.eqz (local.get $b)))
        (local.set $t (i64.rem_u (local.get $a) (local.get $b)))
        (local.set $a (local.get $b))
        (local.set $b (local.get $t))
        (br $lp)
      )
    )
    (call $stub_nat_from_u64 (local.get $a))
  )
  (func $nat_beq (param $e1 i32) (param $e2 i32) (result i32)
    (i64.eq (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2)))
  )
  (func $nat_ble (param $e1 i32) (param $e2 i32) (result i32)
    (i64.le_u (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2)))
  )
  (func $nat_land (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.and (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
  )
  (func $nat_lor (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.or (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
  )
  (func $nat_xor (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.xor (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
  )
  (func $nat_shift_left (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.shl (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
  )
  (func $nat_shift_right (param $e1 i32) (param $e2 i32) (result i32)
    (call $stub_nat_from_u64 (i64.shr_u (call $stub_nat_u64 (local.get $e1)) (call $stub_nat_u64 (local.get $e2))))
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
  (export "name_mk_str" (func $name_mk_str))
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
    scratch = 0x40C00000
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
    addr = 0x32800000 + (did << 6)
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
    return self.read_u32(0x06800000 + (e << 5))

  def expr_a(self, e):
    return self.read_u32(0x06800000 + (e << 5) + 4)

  def expr_b(self, e):
    return self.read_u32(0x06800000 + (e << 5) + 8)

  def assert_clean(self):
    assert self.call("get_sp_a") == 0x3A000000, "Work Stack A leaked!"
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


def test_nat_fast_paths():
  k = KernelHarness()

  def lit(n):
    return k.call("expr_mk_lit_nat", n & 0xFFFFFFFF, (n >> 32) & 0xFFFFFFFF)

  def lit_val(e):
    assert k.expr_tag(e) == 8, f"expected LitNat (8), got tag {k.expr_tag(e)}"
    return k.expr_a(e) | (k.expr_b(e) << 32)

  c_zero = k.call("expr_mk_const", k.mk_name("Nat.zero"), 0, 0)
  c_succ = k.call("expr_mk_const", k.mk_name("Nat.succ"), 0, 0)
  c_pred = k.call("expr_mk_const", k.mk_name("Nat.pred"), 0, 0)
  c_add = k.call("expr_mk_const", k.mk_name("Nat.add"), 0, 0)
  c_sub = k.call("expr_mk_const", k.mk_name("Nat.sub"), 0, 0)
  c_mul = k.call("expr_mk_const", k.mk_name("Nat.mul"), 0, 0)
  c_div = k.call("expr_mk_const", k.mk_name("Nat.div"), 0, 0)
  c_mod = k.call("expr_mk_const", k.mk_name("Nat.mod"), 0, 0)
  c_pow = k.call("expr_mk_const", k.mk_name("Nat.pow"), 0, 0)
  c_gcd = k.call("expr_mk_const", k.mk_name("Nat.gcd"), 0, 0)
  c_beq = k.call("expr_mk_const", k.mk_name("Nat.beq"), 0, 0)
  c_ble = k.call("expr_mk_const", k.mk_name("Nat.ble"), 0, 0)
  c_land = k.call("expr_mk_const", k.mk_name("Nat.land"), 0, 0)
  c_lor = k.call("expr_mk_const", k.mk_name("Nat.lor"), 0, 0)
  c_xor = k.call("expr_mk_const", k.mk_name("Nat.xor"), 0, 0)
  c_shl = k.call("expr_mk_const", k.mk_name("Nat.shiftLeft"), 0, 0)
  c_shr = k.call("expr_mk_const", k.mk_name("Nat.shiftRight"), 0, 0)
  c_true = k.call("expr_mk_const", k.mk_name("Bool.true"), 0, 0)
  c_false = k.call("expr_mk_const", k.mk_name("Bool.false"), 0, 0)

  # Unary
  assert lit_val(k.call("whnf", k.apps(c_succ, c_zero))) == 1
  assert lit_val(k.call("whnf", k.apps(c_succ, lit(41)))) == 42
  assert lit_val(k.call("whnf", k.apps(c_pred, lit(0)))) == 0
  assert lit_val(k.call("whnf", k.apps(c_pred, lit(10)))) == 9

  # Binary arithmetic
  assert lit_val(k.call("whnf", k.apps(c_add, lit(123), lit(456)))) == 579
  assert lit_val(k.call("whnf", k.apps(c_add, k.apps(c_succ, c_zero), lit(99)))) == 100
  assert lit_val(k.call("whnf", k.apps(c_sub, lit(100), lit(37)))) == 63
  assert lit_val(k.call("whnf", k.apps(c_sub, lit(5), lit(20)))) == 0
  assert lit_val(k.call("whnf", k.apps(c_mul, lit(12345), lit(6789)))) == 12345 * 6789
  assert lit_val(k.call("whnf", k.apps(c_div, lit(100), lit(7)))) == 14
  assert lit_val(k.call("whnf", k.apps(c_div, lit(100), lit(0)))) == 0
  assert lit_val(k.call("whnf", k.apps(c_mod, lit(100), lit(7)))) == 2
  assert lit_val(k.call("whnf", k.apps(c_mod, lit(100), lit(0)))) == 100
  assert lit_val(k.call("whnf", k.apps(c_pow, lit(2), lit(20)))) == (1 << 20)
  assert lit_val(k.call("whnf", k.apps(c_gcd, lit(48), lit(18)))) == 6

  # Bitwise
  assert lit_val(k.call("whnf", k.apps(c_land, lit(0xF0), lit(0x3C)))) == 0x30
  assert lit_val(k.call("whnf", k.apps(c_lor, lit(0xF0), lit(0x0F)))) == 0xFF
  assert lit_val(k.call("whnf", k.apps(c_xor, lit(0xAA), lit(0xFF)))) == 0x55
  assert lit_val(k.call("whnf", k.apps(c_shl, lit(3), lit(4)))) == 48
  assert lit_val(k.call("whnf", k.apps(c_shr, lit(48), lit(4)))) == 3

  # Predicates -> Bool.true / Bool.false
  assert k.call("is_def_eq", k.apps(c_beq, lit(42), lit(42)), c_true) == 1
  assert k.call("is_def_eq", k.apps(c_beq, lit(42), lit(43)), c_false) == 1
  assert k.call("is_def_eq", k.apps(c_ble, lit(10), lit(10)), c_true) == 1
  assert k.call("is_def_eq", k.apps(c_ble, lit(9), lit(10)), c_true) == 1
  assert k.call("is_def_eq", k.apps(c_ble, lit(11), lit(10)), c_false) == 1

  # Nested expression: (2 + 3) * (10 - 4) == 30
  nested = k.apps(c_mul, k.apps(c_add, lit(2), lit(3)), k.apps(c_sub, lit(10), lit(4)))
  assert k.call("is_def_eq", nested, lit(30)) == 1

  # Non-concrete argument stays stuck
  c_x = k.call("expr_mk_const", k.mk_name("x"), 0, 0)
  stuck = k.apps(c_add, c_x, lit(1))
  assert k.call("whnf", stuck) == stuck

  k.assert_clean()
  print("PASS: test_nat_fast_paths")


def test_struct_eta():
  k = KernelHarness()
  type0 = k.call("expr_mk_sort", k.call("level_mk_succ", 0))

  # Register Prod as 1-ctor non-recursive inductive (num_params=2, num_ctors=1, flags=0)
  n_prod = k.mk_name("Prod")
  n_mk = k.mk_name("Prod.mk")
  k.add_decl(kind=6, name=n_prod, ty=type0, hints=2, extra1=0, extra2=1, extra4=0)
  k.add_decl(kind=7, name=n_mk, val=n_prod, hints=0, extra1=2, extra2=2)

  c_prod = k.call("expr_mk_const", n_prod, 0, 0)
  c_mk = k.call("expr_mk_const", n_mk, 0, 0)
  c_A = k.call("expr_mk_const", k.mk_name("A"), 0, 0)
  c_B = k.call("expr_mk_const", k.mk_name("B"), 0, 0)
  prod_AB = k.apps(c_prod, c_A, c_B)

  # Axiom p : Prod A B
  n_p = k.mk_name("p")
  k.add_decl(kind=1, name=n_p, ty=prod_AB)
  c_p = k.call("expr_mk_const", n_p, 0, 0)

  p0 = k.call("expr_mk_proj", n_prod, 0, c_p)
  p1 = k.call("expr_mk_proj", n_prod, 1, c_p)
  eta_p = k.apps(c_mk, c_A, c_B, p0, p1)

  # Prod.mk A B (Proj 0 p) (Proj 1 p) ≡ p (both directions)
  assert k.call("is_def_eq", eta_p, c_p) == 1
  assert k.call("is_def_eq", c_p, eta_p) == 1

  # Prod.mk A B a b ≡ p when a ≡ p.1, b ≡ p.2 (via Defs)
  n_a = k.mk_name("a_def")
  n_b = k.mk_name("b_def")
  k.add_decl(kind=2, name=n_a, ty=c_A, val=p0, hints=1)
  k.add_decl(kind=2, name=n_b, ty=c_B, val=p1, hints=1)
  c_a = k.call("expr_mk_const", n_a, 0, 0)
  c_b = k.call("expr_mk_const", n_b, 0, 0)
  assert k.call("is_def_eq", k.apps(c_mk, c_A, c_B, c_a, c_b), c_p) == 1
  assert k.call("is_def_eq", c_p, k.apps(c_mk, c_A, c_B, c_a, c_b)) == 1

  # Negative: Prod.mk A B a a ≢ p (field 1 doesn't match)
  assert k.call("is_def_eq", k.apps(c_mk, c_A, c_B, c_a, c_a), c_p) == 0

  # Negative: recursive 1-ctor inductive (flags = 1) must NOT apply structure eta
  n_rec_ind = k.mk_name("RecBox")
  n_rec_mk = k.mk_name("RecBox.mk")
  k.add_decl(kind=6, name=n_rec_ind, ty=type0, hints=0, extra1=0, extra2=1, extra4=1)
  k.add_decl(kind=7, name=n_rec_mk, val=n_rec_ind, hints=0, extra1=0, extra2=1)
  c_rec_ind = k.call("expr_mk_const", n_rec_ind, 0, 0)
  c_rec_mk = k.call("expr_mk_const", n_rec_mk, 0, 0)
  n_rb = k.mk_name("rb")
  k.add_decl(kind=1, name=n_rb, ty=c_rec_ind)
  c_rb = k.call("expr_mk_const", n_rb, 0, 0)
  rb_eta = k.apps(c_rec_mk, k.call("expr_mk_proj", n_rec_ind, 0, c_rb))
  assert k.call("is_def_eq", rb_eta, c_rb) == 0

  # Zero-field structure eta: Unit.unit ≡ u for u : Unit
  n_unit = k.mk_name("Unit")
  n_unit_mk = k.mk_name("Unit.unit")
  k.add_decl(kind=6, name=n_unit, ty=type0, hints=0, extra1=0, extra2=1, extra4=0)
  k.add_decl(kind=7, name=n_unit_mk, val=n_unit, hints=0, extra1=0, extra2=0)
  c_unit = k.call("expr_mk_const", n_unit, 0, 0)
  c_unit_mk = k.call("expr_mk_const", n_unit_mk, 0, 0)
  n_u = k.mk_name("u")
  k.add_decl(kind=1, name=n_u, ty=c_unit)
  c_u = k.call("expr_mk_const", n_u, 0, 0)
  assert k.call("is_def_eq", c_unit_mk, c_u) == 1
  assert k.call("is_def_eq", c_u, c_unit_mk) == 1

  k.assert_clean()
  print("PASS: test_struct_eta")


def test_string_lit_reduction():
  k = KernelHarness()
  n_str = k.mk_name("String")
  n_str_mk = k.mk_name("String.mk")
  n_str_rec = k.mk_name("String.rec")
  n_list_cons = k.mk_name("List.cons")
  n_list_nil = k.mk_name("List.nil")
  n_char = k.mk_name("Char")
  n_char_ofnat = k.mk_name("Char.ofNat")

  lvl0_off = k.alloc_u32s([0])
  c_char = k.call("expr_mk_const", n_char, 0, 0)
  c_ofnat = k.call("expr_mk_const", n_char_ofnat, 0, 0)
  c_nil = k.apps(k.call("expr_mk_const", n_list_nil, lvl0_off, 1), c_char)
  c_cons = k.apps(k.call("expr_mk_const", n_list_cons, lvl0_off, 1), c_char)
  c_str_mk = k.call("expr_mk_const", n_str_mk, 0, 0)

  s_hi = k.call("expr_mk_lit_str", k.intern_str("hi"))
  s_empty = k.call("expr_mk_lit_str", k.intern_str(""))

  # Expected: List.cons.{0} Char (Char.ofNat 104) (List.cons.{0} Char (Char.ofNat 105) (List.nil.{0} Char))
  ch_h = k.apps(c_ofnat, k.call("expr_mk_lit_nat", ord("h"), 0))
  ch_i = k.apps(c_ofnat, k.call("expr_mk_lit_nat", ord("i"), 0))
  expected_hi_list = k.apps(c_cons, ch_h, k.apps(c_cons, ch_i, c_nil))

  # Proj(String, 0, "hi") reduces to expected_hi_list
  proj_hi = k.call("expr_mk_proj", n_str, 0, s_hi)
  assert k.call("is_def_eq", k.call("whnf_core", proj_hi), expected_hi_list) == 1

  # Proj(String, 0, "") reduces to List.nil.{0} Char
  proj_empty = k.call("expr_mk_proj", n_str, 0, s_empty)
  assert k.call("is_def_eq", k.call("whnf_core", proj_empty), c_nil) == 1

  # LitStr "hi" ≡ String.mk expected_hi_list
  assert k.call("is_def_eq", s_hi, k.apps(c_str_mk, expected_hi_list)) == 1
  assert k.call("is_def_eq", k.apps(c_str_mk, expected_hi_list), s_hi) == 1

  # String.rec on "hi": String.rec motive minor "hi" -> minor expected_hi_list
  b0 = k.call("expr_mk_bvar", 0)
  b1 = k.call("expr_mk_bvar", 1)
  sort0 = k.call("expr_mk_sort", 0)
  # Rule for String.mk (1 field): λ motive minor data, minor data
  rhs_str_mk = k.call(
      "expr_mk_lam", 0, sort0,
      k.call("expr_mk_lam", 0, sort0,
             k.call("expr_mk_lam", 0, sort0, k.apps(b1, b0), 0), 0), 0
  )
  rules_off = k.alloc_u32s([n_str_mk, 1, rhs_str_mk])
  k.add_decl(
      kind=8, name=n_str_rec, val=n_str,
      hints=0, extra1=0, extra2=1, extra3=1,
      extra4=rules_off, extra5=1, extra6=0,
  )
  c_str_rec = k.call("expr_mk_const", n_str_rec, 0, 0)
  c_motive = k.call("expr_mk_const", k.mk_name("M"), 0, 0)
  c_minor = k.call("expr_mk_const", k.mk_name("f"), 0, 0)
  rec_app = k.apps(c_str_rec, c_motive, c_minor, s_hi)
  assert k.call("is_def_eq", rec_app, k.apps(c_minor, expected_hi_list)) == 1

  k.assert_clean()
  print("PASS: test_string_lit_reduction")


def test_2way_cache():
  k = KernelHarness()

  def defeq_set(e1, e2):
    h = (((e1 * 0x9E3779B1) & 0xFFFFFFFF) ^ ((e2 * 0x85EBCA6B) & 0xFFFFFFFF)) & 0xFFFFFFFF
    return (h ^ (h >> 16)) & 0xFFFF

  def whnf_set(e):
    h = (e * 0x9E3779B1) & 0xFFFFFFFF
    return (h ^ (h >> 16)) & 0xFFFF

  # Create a pool of distinct Consts to find colliding pairs for both caches
  consts = [k.call("expr_mk_const", k.mk_name(f"c{i}"), 0, 0) for i in range(400)]

  # 1. IsDefEq 2-way collision test: find two distinct pairs mapping to the exact same set
  seen = {}
  pair1 = pair2 = None
  for i in range(len(consts)):
    for j in range(i + 1, len(consts)):
      s = defeq_set(consts[i], consts[j])
      if s in seen:
        pair1 = seen[s]
        pair2 = (consts[i], consts[j])
        break
      seen[s] = (consts[i], consts[j])
    if pair2 is not None:
      break
  assert pair1 is not None and pair2 is not None

  # Populate Way 0 and Way 1 in the same set
  assert k.call("is_def_eq", pair1[0], pair1[1]) == 0
  assert k.call("is_def_eq", pair2[0], pair2[1]) == 0

  # Alternating lookups must BOTH hit the 2-way cache (no conflict eviction!)
  hits_before = k.read_u32(0x20)
  for _ in range(5):
    assert k.call("is_def_eq", pair1[0], pair1[1]) == 0
    assert k.call("is_def_eq", pair2[0], pair2[1]) == 0
  hits_after = k.read_u32(0x20)
  assert hits_after == hits_before + 10, f"Expected 10 2-way hits, got {hits_after - hits_before}"

  # 2. WHNF 2-way collision test: find two distinct reducible Defs mapping to the same WHNF set
  c_target = k.call("expr_mk_const", k.mk_name("target"), 0, 0)
  seen_whnf = {}
  id1 = id2 = None
  cand = c_target + 1
  while id2 is None:
    s = whnf_set(cand)
    if s in seen_whnf:
      id1, id2 = seen_whnf[s], cand
    else:
      seen_whnf[s] = cand
      cand += 1

  cur_id = c_target
  while cur_id + 1 < id1:
    cur_id = k.call("expr_mk_bvar", 0)
  nm1 = k.mk_name("d_way0")
  k.add_decl(kind=2, name=nm1, val=c_target, hints=1)
  w1 = k.call("expr_mk_const", nm1, 0, 0)
  target_set = whnf_set(w1)

  cur_id = w1
  while cur_id + 1 < id2:
    cur_id = k.call("expr_mk_bvar", 0)
  nm2 = k.mk_name("d_way1")
  k.add_decl(kind=2, name=nm2, val=c_target, hints=1)
  w2 = k.call("expr_mk_const", nm2, 0, 0)
  assert whnf_set(w2) == target_set and w2 != w1

  assert k.call("whnf", w1) == c_target
  assert k.call("whnf", w2) == c_target
  steps_before = k.read_u32(0x18)
  for _ in range(5):
    assert k.call("whnf", w1) == c_target
    assert k.call("whnf", w2) == c_target
  steps_after = k.read_u32(0x18)
  assert steps_after == steps_before, f"Expected 0 extra whnf_steps on 2-way cache hit, got {steps_after - steps_before}"

  assert k.call("check_canaries") == 1
  k.assert_clean()
  print("PASS: test_2way_cache")


def test_lean4_conformance():
  k = KernelHarness()
  prop = k.call("expr_mk_sort", 0)
  lvl1 = k.call("level_mk_succ", 0)
  type0 = k.call("expr_mk_sort", lvl1)
  b0 = k.call("expr_mk_bvar", 0)
  b1 = k.call("expr_mk_bvar", 1)
  b2 = k.call("expr_mk_bvar", 2)
  b3 = k.call("expr_mk_bvar", 3)
  b4 = k.call("expr_mk_bvar", 4)
  b5 = k.call("expr_mk_bvar", 5)

  # 1. Eq.rec K-like reduction on opaque FVar h : Eq A a b
  n_eq = k.mk_name("Eq")
  n_refl = k.mk_name("Eq.refl")
  n_eq_rec = k.mk_name("Eq.rec")
  c_eq = k.call("expr_mk_const", n_eq, 0, 0)
  c_refl = k.call("expr_mk_const", n_refl, 0, 0)
  c_eq_rec = k.call("expr_mk_const", n_eq_rec, 0, 0)

  # Eq : ∀ (A : Type) (a b : A), Prop
  eq_ty = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, b0,
             k.call("expr_mk_forall", 0, b1, prop, 0), 0), 0
  )
  # Eq.refl : ∀ (A : Type) (a : A), Eq A a a
  refl_ty = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, b0, k.apps(c_eq, b1, b0, b0), 0), 0
  )
  k.add_decl(kind=6, name=n_eq, ty=eq_ty, hints=2, extra1=1, extra2=1, extra4=0)
  k.add_decl(kind=7, name=n_refl, ty=refl_ty, val=n_eq, hints=0, extra1=2, extra2=0)
  # Eq.rec: params=2 (A, a), indices=1 (b), motives=1, minors=1, k_rule=1
  eq_rules = k.alloc_u32s([n_refl, 0, b0])
  k.add_decl(
      kind=8, name=n_eq_rec, val=n_eq,
      hints=2, extra1=1, extra2=1, extra3=1,
      extra4=eq_rules, extra5=1, extra6=1,
  )

  n_A = k.mk_name("A_ty")
  k.add_decl(kind=1, name=n_A, ty=type0)
  c_A = k.call("expr_mk_const", n_A, 0, 0)
  n_x = k.mk_name("x_val")
  n_y = k.mk_name("y_val")
  k.add_decl(kind=1, name=n_x, ty=c_A)
  k.add_decl(kind=1, name=n_y, ty=c_A)
  c_x = k.call("expr_mk_const", n_x, 0, 0)
  c_y = k.call("expr_mk_const", n_y, 0, 0)
  # Def x_alias := x_val (def-eq to x_val)
  n_xa = k.mk_name("x_alias")
  k.add_decl(kind=2, name=n_xa, ty=c_A, val=c_x, hints=1)
  c_xa = k.call("expr_mk_const", n_xa, 0, 0)

  c_motive = k.call("expr_mk_const", k.mk_name("M_eq"), 0, 0)
  c_minor = k.call("expr_mk_const", k.mk_name("m_eq"), 0, 0)

  # Opaque FVar h_eq : Eq A x_val x_alias -> x_val ≡ x_alias, so Eq.rec reduces to minor!
  fv_eq = k.call("lctx_push", 0, k.apps(c_eq, c_A, c_x, c_xa), 0, 0)
  e_fv_eq = k.call("expr_mk_fvar", fv_eq)
  assert k.call("whnf_core", k.apps(c_eq_rec, c_A, c_x, c_motive, c_minor, c_xa, e_fv_eq)) == c_minor
  k.call("lctx_pop")

  # Opaque FVar h_neq : Eq A x_val y_val -> x_val ≢ y_val, so Eq.rec MUST stay stuck!
  fv_neq = k.call("lctx_push", 0, k.apps(c_eq, c_A, c_x, c_y), 0, 0)
  e_fv_neq = k.call("expr_mk_fvar", fv_neq)
  stuck_eq = k.apps(c_eq_rec, c_A, c_x, c_motive, c_minor, c_y, e_fv_neq)
  assert k.call("whnf_core", stuck_eq) == stuck_eq
  k.call("lctx_pop")

  # 2. Quot.ind reduction: Quot.ind α r β f (Quot.mk α r x) extra -> f x extra
  n_qind = k.mk_name("Quot.ind")
  n_qmk = k.mk_name("Quot.mk")
  k.add_decl(kind=5, name=n_qind)
  k.add_decl(kind=5, name=n_qmk)
  c_qind = k.call("expr_mk_const", n_qind, 0, 0)
  c_qmk = k.call("expr_mk_const", n_qmk, 0, 0)
  c_r = k.call("expr_mk_const", k.mk_name("r_rel"), 0, 0)
  c_f = k.call("expr_mk_const", k.mk_name("f_ind"), 0, 0)
  c_extra = k.call("expr_mk_const", k.mk_name("extra_ind"), 0, 0)
  qind_app = k.apps(c_qind, c_A, c_r, c_motive, c_f, k.apps(c_qmk, c_A, c_r, c_x), c_extra)
  assert k.call("is_def_eq", qind_app, k.apps(c_f, c_x, c_extra)) == 1

  # 3. Structure Eta inside Recursor (Prod.rec on opaque FVar p : Prod A A, PUnit.rec on opaque FVar u : PUnit)
  n_prod = k.mk_name("Prod")
  n_pmk = k.mk_name("Prod.mk")
  n_prec = k.mk_name("Prod.rec")
  c_prod = k.call("expr_mk_const", n_prod, 0, 0)
  c_prec = k.call("expr_mk_const", n_prec, 0, 0)
  prod_ty = k.call("expr_mk_forall", 0, type0, k.call("expr_mk_forall", 0, type0, type0, 0), 0)
  prod_ctors = k.alloc_u32s([n_pmk])
  k.add_decl(kind=6, name=n_prod, ty=prod_ty, hints=2, extra1=0, extra2=1, extra3=prod_ctors, extra4=0)
  k.add_decl(kind=7, name=n_pmk, val=n_prod, hints=0, extra1=2, extra2=2)
  # Prod.rec rhs: λ A B motive minor fst snd, minor fst snd  (minor=b2, fst=b1, snd=b0)
  rhs_prod = k.call(
      "expr_mk_lam", 0, type0,
      k.call("expr_mk_lam", 0, type0,
             k.call("expr_mk_lam", 0, type0,
                    k.call("expr_mk_lam", 0, type0,
                           k.call("expr_mk_lam", 0, type0,
                                  k.call("expr_mk_lam", 0, type0, k.apps(b2, b1, b0), 0), 0), 0), 0), 0), 0
  )
  prod_rules = k.alloc_u32s([n_pmk, 2, rhs_prod])
  k.add_decl(kind=8, name=n_prec, val=n_prod, hints=2, extra1=0, extra2=1, extra3=1, extra4=prod_rules, extra5=1, extra6=0)

  fv_p = k.call("lctx_push", 0, k.apps(c_prod, c_A, c_A), 0, 0)
  e_fv_p = k.call("expr_mk_fvar", fv_p)
  prec_app = k.apps(c_prec, c_A, c_A, c_motive, c_f, e_fv_p)
  expected_prec = k.apps(
      c_f,
      k.call("expr_mk_proj", n_prod, 0, e_fv_p),
      k.call("expr_mk_proj", n_prod, 1, e_fv_p),
  )
  assert k.call("is_def_eq", prec_app, expected_prec) == 1
  k.call("lctx_pop")

  # 4. 0-field Structure Eta (PUnit): two opaque FVars u1, u2 : PUnit are def-eq, and PUnit.rec reduces!
  n_punit = k.mk_name("PUnit")
  n_punit_mk = k.mk_name("PUnit.unit")
  n_punit_rec = k.mk_name("PUnit.rec")
  c_punit = k.call("expr_mk_const", n_punit, 0, 0)
  c_punit_rec = k.call("expr_mk_const", n_punit_rec, 0, 0)
  punit_ctors = k.alloc_u32s([n_punit_mk])
  k.add_decl(kind=6, name=n_punit, ty=type0, hints=0, extra1=0, extra2=1, extra3=punit_ctors, extra4=0)
  k.add_decl(kind=7, name=n_punit_mk, ty=c_punit, val=n_punit, hints=0, extra1=0, extra2=0)
  # PUnit.rec rhs: λ motive minor, minor
  rhs_punit = k.call("expr_mk_lam", 0, type0, k.call("expr_mk_lam", 0, type0, b0, 0), 0)
  punit_rules = k.alloc_u32s([n_punit_mk, 0, rhs_punit])
  k.add_decl(kind=8, name=n_punit_rec, val=n_punit, hints=0, extra1=0, extra2=1, extra3=1, extra4=punit_rules, extra5=1, extra6=0)

  fv_u1 = k.call("lctx_push", 0, c_punit, 0, 0)
  fv_u2 = k.call("lctx_push", 0, c_punit, 0, 0)
  e_u1 = k.call("expr_mk_fvar", fv_u1)
  e_u2 = k.call("expr_mk_fvar", fv_u2)
  # Two distinct FVars of type PUnit are def-eq by unit-like eta!
  assert k.call("is_def_eq", e_u1, e_u2) == 1
  # PUnit.rec motive minor u1 -> minor!
  assert k.call("whnf_core", k.apps(c_punit_rec, c_motive, c_minor, e_u1)) == c_minor
  # Negative: u1 : PUnit ≢ x : A_ty
  assert k.call("is_def_eq", e_u1, c_x) == 0
  k.call("lctx_pop")
  k.call("lctx_pop")

  # 5. Lazy delta fallback when optimistic structural arg comparison fails
  # Def const_x := λ (_ : A), x_val
  n_cx = k.mk_name("const_x")
  k.add_decl(kind=2, name=n_cx, val=k.call("expr_mk_lam", 0, c_A, c_x, 0), hints=2)
  c_cx = k.call("expr_mk_const", n_cx, 0, 0)
  # const_x x_val ≡ const_x y_val even though x_val ≢ y_val!
  assert k.call("is_def_eq", k.apps(c_cx, c_x), k.apps(c_cx, c_y)) == 1

  k.assert_clean()
  print("PASS: test_lean4_conformance")


def test_wave6_conformance():
  k = KernelHarness()

  # 1. Level Succ distribution over Max on both sides:
  #    succ(max(succ(u), max(succ(w), max(succ(0), max(u, w))))) ≡ succ(succ(max(u, w)))
  def mk_lvl(tag, a=0, b=0):
    lid = k.read_u32(0x05000000)  # unused
    # Allocate directly via Level Arena bump (stub uses g_level_cnt)
    return k.call("st_lvl_mk", tag, a, b)

  # Build Sort(succ(max(succ(u), succ(w)))) vs Sort(succ(succ(max(u, w)))) via Level Arena
  # Write Param(u)=1, Param(w)=2, Succ(0)=3, Succ(u)=4, Succ(w)=5, Max(u,w)=6,
  # Succ(Max(u,w))=7, Succ(Succ(Max(u,w)))=8, Max(Succ(u),Succ(w))=9,
  # Max(Succ(0), Max(u,w))=10, Max(Max(Succ(u),Succ(w)), Max(Succ(0), Max(u,w)))=11,
  # Succ(11)=12
  def write_lvl(lid, tag, a, b):
    addr = 0x05000000 + (lid << 4)
    k.write_u32(addr, tag)
    k.write_u32(addr + 4, a)
    k.write_u32(addr + 8, b)

  u_name = k.mk_name("u")
  w_name = k.mk_name("w")
  write_lvl(1, 4, u_name, 0)  # u
  write_lvl(2, 4, w_name, 0)  # w
  write_lvl(3, 1, 0, 0)       # succ(0)
  write_lvl(4, 1, 1, 0)       # succ(u)
  write_lvl(5, 1, 2, 0)       # succ(w)
  write_lvl(6, 2, 1, 2)       # max(u, w)
  write_lvl(7, 1, 6, 0)       # succ(max(u, w))
  write_lvl(8, 1, 7, 0)       # succ(succ(max(u, w)))
  write_lvl(9, 2, 4, 5)       # max(succ(u), succ(w))
  write_lvl(10, 2, 3, 6)      # max(succ(0), max(u, w))
  write_lvl(11, 2, 9, 10)     # max(max(succ(u), succ(w)), max(succ(0), max(u, w)))
  write_lvl(12, 1, 11, 0)     # succ(max(...))

  s_lhs = k.call("expr_mk_sort", 12)
  s_rhs = k.call("expr_mk_sort", 8)
  assert k.call("is_def_eq", s_lhs, s_rhs) == 1
  assert k.call("is_def_eq", s_rhs, s_lhs) == 1
  # Negative: succ(succ(max(u, w))) != succ(max(u, w))
  s_bad = k.call("expr_mk_sort", 7)
  assert k.call("is_def_eq", s_lhs, s_bad) == 0

  # 2. Deep Nat.add chain (depth 1200) must reduce iteratively without stack overflow
  c_add = k.call("expr_mk_const", k.mk_name("Nat.add"), 0, 0)
  lit1 = k.call("expr_mk_lit_nat", 1, 0)
  cur = k.call("expr_mk_lit_nat", 0, 0)
  for _ in range(1200):
    cur = k.apps(c_add, cur, lit1)
  res = k.call("whnf", cur)
  assert k.expr_tag(res) == 8 and k.expr_a(res) == 1200

  # 3. Deep ForallE telescope (20 binders) with dependent BVars
  s0 = k.call("expr_mk_sort", 0)
  b0 = k.call("expr_mk_bvar", 0)
  b1 = k.call("expr_mk_bvar", 1)
  t1 = b0
  t2 = b0
  for i in range(20):
    dom = s0 if i == 0 else b0
    t1 = k.call("expr_mk_forall", k.mk_name(f"x{i}"), dom, t1, 0)
    t2 = k.call("expr_mk_forall", k.mk_name(f"y{i}"), dom, t2, 0)
  assert k.call("is_def_eq", t1, t2) == 1

  k.assert_clean()
  print("PASS: test_wave6_conformance")


def test_expr_mark_reclaim():
  """Verify $expr_mark + $expr_reclaim backward-shift deletion in wat/01_core.wat."""
  extra_exports = r"""
  (export "kernel_init"    (func $kernel_init))
  (export "check_canaries" (func $check_canaries))
  (export "get_error"      (func $get_error))
  (export "expr_mk_bvar"   (func $expr_mk_bvar))
  (export "expr_mk_sort"   (func $expr_mk_sort))
  (export "expr_mk_app"    (func $expr_mk_app))
  (export "expr_mk_lit_nat" (func $expr_mk_lit_nat))
  (export "expr_mk_lam"    (func $expr_mk_lam))
  """
  wasm_bytes, _ = assemble(
      files=["00_header.wat", "01_core.wat"],
      extra_wat=extra_exports,
  )
  engine = wasmtime.Engine()
  store = wasmtime.Store(engine)
  module = wasmtime.Module(engine, wasm_bytes)
  inst = wasmtime.Instance(store, module, [])
  ex = inst.exports(store)

  ex["kernel_init"](store)
  assert ex["check_canaries"](store) == 1

  # 1. Intern a base set of 400 Exprs
  s0 = ex["expr_mk_sort"](store, 0)
  base_exprs = [s0]
  for i in range(1, 200):
    base_exprs.append(ex["expr_mk_lit_nat"](store, i, 0))
  cur = s0
  for i in range(200):
    cur = ex["expr_mk_app"](store, cur, base_exprs[i])
    base_exprs.append(cur)

  mark = ex["expr_mark"](store)
  assert mark == len(base_exprs) + 1

  # 2. Intern 5,000 transient Exprs (heavy hash collisions + probing chains)
  t = s0
  for i in range(5000):
    lit = ex["expr_mk_lit_nat"](store, 100000 + i, 0)
    t = ex["expr_mk_app"](store, t, lit)
  assert ex["expr_mark"](store) > mark + 5000

  # 3. Reclaim transient Exprs back to mark
  ex["expr_reclaim"](store, mark)
  assert ex["expr_mark"](store) == mark
  assert ex["check_canaries"](store) == 1

  # 4. Re-interning ALL base Exprs must hit existing IDs without allocating any new IDs
  assert ex["expr_mk_sort"](store, 0) == s0
  for i in range(1, 200):
    assert ex["expr_mk_lit_nat"](store, i, 0) == base_exprs[i]
  cur2 = s0
  for i in range(200):
    cur2 = ex["expr_mk_app"](store, cur2, base_exprs[i])
    assert cur2 == base_exprs[200 + i]
  assert ex["expr_mark"](store) == mark

  # 5. Interning fresh Exprs after reclaim allocates cleanly starting at mark
  fresh0 = ex["expr_mk_lit_nat"](store, 999999, 0)
  assert fresh0 == mark
  assert ex["expr_mk_lit_nat"](store, 999999, 0) == fresh0
  # Reclaim again (including idempotent reclaim when cnt == mark)
  ex["expr_reclaim"](store, mark)
  ex["expr_reclaim"](store, mark)
  assert ex["expr_mark"](store) == mark
  assert ex["get_error"](store) == 0
  assert ex["check_canaries"](store) == 1
  print("PASS: test_expr_mark_reclaim")


def test_deep_iterative_whnf():
  """Verify 3,000-deep nested Proj and Rec major-premise chains reduce without Wasm stack overflow."""
  k = KernelHarness()

  # 1. 3,000-deep nested Proj(Pair, 0, Proj(Pair, 0, ... (Pair.mk x y)))
  pair_name = k.mk_name("Pair")
  pair_mk = k.mk_name("Pair.mk")
  k.add_decl(kind=7, name=pair_mk, val=pair_name, hints=0, extra1=0, extra2=2)
  c_mk = k.call("expr_mk_const", pair_mk, 0, 0)
  leaf = k.call("expr_mk_lit_nat", 42, 0)
  zero = k.call("expr_mk_lit_nat", 0, 0)

  depth = 3000
  s = k.apps(c_mk, leaf, zero)
  for _ in range(depth - 1):
    s = k.apps(c_mk, s, zero)
  proj_chain = s
  for _ in range(depth):
    proj_chain = k.call("expr_mk_proj", pair_name, 0, proj_chain)

  res = k.call("whnf", proj_chain)
  assert res == leaf, f"expected leaf {leaf}, got {res}"

  # 2. 3,000-deep nested Rec major-premise chain:
  #    Nat.rec(m, 0, λ n => 0, Nat.rec(m, 0, λ n => 0, ... (1)))
  nat_rec = k.mk_name("Nat.rec")
  nat_zero = k.mk_name("Nat.zero")
  nat_succ = k.mk_name("Nat.succ")
  nat_name = k.mk_name("Nat")
  b0 = k.call("expr_mk_bvar", 0)
  b1 = k.call("expr_mk_bvar", 1)
  s0 = k.call("expr_mk_sort", 0)
  def mk_lam(body):
    return k.call("expr_mk_lam", 0, s0, body, 0)
  # Rule for Nat.zero: λ m z s => z  (BVar 1)
  rhs_zero = mk_lam(mk_lam(mk_lam(b1)))
  # Rule for Nat.succ: λ m z s n => s n
  rhs_succ = mk_lam(mk_lam(mk_lam(mk_lam(k.apps(b1, b0)))))
  rules_off = k.alloc_u32s([
      nat_zero, 0, rhs_zero,
      nat_succ, 1, rhs_succ,
  ])
  k.add_decl(
      kind=8,
      name=nat_rec,
      val=nat_name,
      hints=0,       # num_params
      extra1=0,      # num_indices
      extra2=1,      # num_motives
      extra3=2,      # num_minors
      extra4=rules_off,
      extra5=2,      # num_rules
      extra6=0,
  )
  c_rec = k.call("expr_mk_const", nat_rec, 0, 0)
  motive = mk_lam(s0)
  minor_succ = mk_lam(zero)
  cur = k.call("expr_mk_lit_nat", 1, 0)
  for _ in range(depth):
    cur = k.apps(c_rec, motive, zero, minor_succ, cur)

  res2 = k.call("whnf", cur)
  assert k.expr_tag(res2) == 8 and k.expr_a(res2) == 0

  k.assert_clean()
  print("PASS: test_deep_iterative_whnf")


def main():
  test_mdata_beta_zeta()
  test_delta_and_levels()
  test_proj()
  test_recursor_nat_and_lit()
  test_k_rule_and_proof_irrel()
  test_quot_eta_alpha_str()
  test_nat_fast_paths()
  test_struct_eta()
  test_string_lit_reduction()
  test_2way_cache()
  test_lean4_conformance()
  test_wave6_conformance()
  test_expr_mark_reclaim()
  test_deep_iterative_whnf()
  print("ALL TRACK 2 TESTS PASSED!")


if __name__ == "__main__":
  main()
