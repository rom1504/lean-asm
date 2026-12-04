#!/usr/bin/env python3
"""Standalone unit tests for Track 3 (wat/03_checker.wat) with minimal Track 1/2 stubs."""

import struct
import sys
from pathlib import Path
import wasmtime

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from harness.build import assemble

STUBS_AND_EXPORTS = r"""
  ;; ===========================================================================
  ;; Minimal Track 1 & Track 2 stubs for standalone Track 3 testing
  ;; ===========================================================================

  ;; --- Names (linear dedup in Name Arena 0x00200000, 16B/node) ---
  (func $st_str_eq (param $a i32) (param $b i32) (result i32)
    (local $la i32)
    (local $lb i32)
    (local $i i32)
    (if (i32.eq (local.get $a) (local.get $b)) (then (return (i32.const 1))))
    (local.set $la (i32.load (local.get $a)))
    (local.set $lb (i32.load (local.get $b)))
    (if (i32.ne (local.get $la) (local.get $lb)) (then (return (i32.const 0))))
    (local.set $i (i32.const 0))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $la)))
        (if (i32.ne
              (i32.load8_u (i32.add (i32.add (local.get $a) (i32.const 4)) (local.get $i)))
              (i32.load8_u (i32.add (i32.add (local.get $b) (i32.const 4)) (local.get $i))))
          (then (return (i32.const 0)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (i32.const 1)
  )

  (func $name_mk_str (param $parent i32) (param $str_off i32) (result i32)
    (local $i i32)
    (local $cnt i32)
    (local $addr i32)
    (local $id i32)
    (local.set $cnt (global.get $g_name_cnt))
    (local.set $i (i32.const 1))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $cnt)))
        (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $i) (i32.const 4))))
        (if (i32.and
              (i32.eq (i32.load (local.get $addr)) (i32.const 1))
              (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $parent)))
          (then
            (if (call $st_str_eq (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $str_off))
              (then (return (local.get $i)))
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (local.set $id (local.get $cnt))
    (global.set $g_name_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x00200000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (i32.const 1))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $parent))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $str_off))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (i32.mul (i32.add (local.get $id) (i32.const 17)) (i32.const 0x9E3779B1)))
    (local.get $id)
  )

  ;; --- Levels (linear dedup in Level Arena 0x00600000, 16B/node) ---
  (func $st_lvl_mk (param $tag i32) (param $a i32) (param $b i32) (result i32)
    (local $i i32)
    (local $cnt i32)
    (local $addr i32)
    (local $id i32)
    (if (i32.eqz (local.get $tag)) (then (return (i32.const 0))))
    (local.set $cnt (global.get $g_level_cnt))
    (local.set $i (i32.const 1))
    (block $done
      (loop $lp
        (br_if $done (i32.ge_u (local.get $i) (local.get $cnt)))
        (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $i) (i32.const 4))))
        (if (i32.and
              (i32.and
                (i32.eq (i32.load (local.get $addr)) (local.get $tag))
                (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $a)))
              (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $b)))
          (then (return (local.get $i)))
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $lp)
      )
    )
    (local.set $id (local.get $cnt))
    (global.set $g_level_cnt (i32.add (local.get $id) (i32.const 1)))
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $id) (i32.const 4))))
    (i32.store (local.get $addr) (local.get $tag))
    (i32.store (i32.add (local.get $addr) (i32.const 4)) (local.get $a))
    (i32.store (i32.add (local.get $addr) (i32.const 8)) (local.get $b))
    (i32.store (i32.add (local.get $addr) (i32.const 12)) (i32.mul (local.get $id) (i32.const 0x85EBCA6B)))
    (local.get $id)
  )

  (func $level_mk_succ (param $l i32) (result i32)
    (call $st_lvl_mk (i32.const 1) (local.get $l) (i32.const 0))
  )

  (func $level_mk_max (param $l1 i32) (param $l2 i32) (result i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (local.get $l1))))
    (if (call $level_is_geq (local.get $l1) (local.get $l2)) (then (return (local.get $l1))))
    (if (call $level_is_geq (local.get $l2) (local.get $l1)) (then (return (local.get $l2))))
    (call $st_lvl_mk (i32.const 2) (local.get $l1) (local.get $l2))
  )

  (func $level_mk_imax (param $l1 i32) (param $l2 i32) (result i32)
    (if (call $level_is_zero (local.get $l2)) (then (return (i32.const 0))))
    (if (call $level_is_nonzero (local.get $l2)) (then (return (call $level_mk_max (local.get $l1) (local.get $l2)))))
    (if (call $level_is_zero (local.get $l1)) (then (return (local.get $l2))))
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (local.get $l1))))
    (call $st_lvl_mk (i32.const 3) (local.get $l1) (local.get $l2))
  )

  (func $level_mk_param (param $name i32) (result i32)
    (call $st_lvl_mk (i32.const 4) (local.get $name) (i32.const 0))
  )

  (func $level_is_zero (param $l i32) (result i32)
    (i32.eqz (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4)))))
  )

  (func $level_is_nonzero (param $l i32) (result i32)
    (local $tag i32)
    (local.set $tag (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4)))))
    (if (i32.eq (local.get $tag) (i32.const 1)) (then (return (i32.const 1))))
    (i32.const 0)
  )

  (func $st_lvl_depth (param $l i32) (result i32)
    (local $d i32)
    (local $cur i32)
    (local.set $d (i32.const 0))
    (local.set $cur (local.get $l))
    (block $done
      (loop $lp
        (br_if $done (i32.ne (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $cur) (i32.const 4)))) (i32.const 1)))
        (local.set $d (i32.add (local.get $d) (i32.const 1)))
        (local.set $cur (i32.load (i32.add (i32.const 0x00600004) (i32.shl (local.get $cur) (i32.const 4)))))
        (br $lp)
      )
    )
    (local.get $d)
  )

  (func $st_lvl_base (param $l i32) (result i32)
    (local $cur i32)
    (local.set $cur (local.get $l))
    (block $done
      (loop $lp
        (br_if $done (i32.ne (i32.load (i32.add (i32.const 0x00600000) (i32.shl (local.get $cur) (i32.const 4)))) (i32.const 1)))
        (local.set $cur (i32.load (i32.add (i32.const 0x00600004) (i32.shl (local.get $cur) (i32.const 4)))))
        (br $lp)
      )
    )
    (local.get $cur)
  )

  (func $level_is_geq (param $l1 i32) (param $l2 i32) (result i32)
    (local $b1 i32)
    (local $b2 i32)
    (local $d1 i32)
    (local $d2 i32)
    (if (i32.eq (local.get $l1) (local.get $l2)) (then (return (i32.const 1))))
    (if (call $level_is_zero (local.get $l2)) (then (return (i32.const 1))))
    (local.set $b1 (call $st_lvl_base (local.get $l1)))
    (local.set $b2 (call $st_lvl_base (local.get $l2)))
    (local.set $d1 (call $st_lvl_depth (local.get $l1)))
    (local.set $d2 (call $st_lvl_depth (local.get $l2)))
    (if (i32.or (i32.eq (local.get $b1) (local.get $b2)) (i32.eqz (local.get $b2)))
      (then (return (i32.ge_u (local.get $d1) (local.get $d2))))
    )
    (i32.const 0)
  )

  (func $level_is_equiv (param $l1 i32) (param $l2 i32) (result i32)
    (i32.and (call $level_is_geq (local.get $l1) (local.get $l2)) (call $level_is_geq (local.get $l2) (local.get $l1)))
  )

  (func $level_subst (param $l i32) (param $p_off i32) (param $a_off i32) (param $len i32) (result i32)
    (local $addr i32)
    (local $tag i32)
    (local $i i32)
    (local.set $addr (i32.add (i32.const 0x00600000) (i32.shl (local.get $l) (i32.const 4))))
    (local.set $tag (i32.load (local.get $addr)))
    (if (i32.eqz (local.get $tag)) (then (return (i32.const 0))))
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then (return (call $level_mk_succ (call $level_subst (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then (return (call $level_mk_max
        (call $level_subst (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $level_subst (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then (return (call $level_mk_imax
        (call $level_subst (i32.load (i32.add (local.get $addr) (i32.const 4))) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $level_subst (i32.load (i32.add (local.get $addr) (i32.const 8))) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then
        (local.set $i (i32.const 0))
        (block $done
          (loop $lp
            (br_if $done (i32.ge_u (local.get $i) (local.get $len)))
            (if (i32.eq (i32.load (i32.add (local.get $addr) (i32.const 4))) (i32.load (i32.add (local.get $p_off) (i32.shl (local.get $i) (i32.const 2)))))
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

  ;; --- Exprs (bump-allocated in Expr Arena 0x00A00000, 32B/node) ---
  (func $st_max_u (param $x i32) (param $y i32) (result i32)
    (select (local.get $x) (local.get $y) (i32.ge_u (local.get $x) (local.get $y)))
  )
  (func $st_dec_bvar (param $r i32) (result i32)
    (select (i32.sub (local.get $r) (i32.const 1)) (i32.const 0) (i32.gt_u (local.get $r) (i32.const 0)))
  )
  (func $st_expr_alloc (param $tag i32) (param $a i32) (param $b i32) (param $c i32) (param $d i32) (param $lbr i32) (param $flags i32) (result i32)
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
    (i32.store (i32.add (local.get $addr) (i32.const 20)) (i32.mul (local.get $id) (i32.const 0x9E3779B1)))
    (i32.store (i32.add (local.get $addr) (i32.const 24)) (local.get $lbr))
    (i32.store (i32.add (local.get $addr) (i32.const 28)) (local.get $flags))
    (local.get $id)
  )

  (func $expr_mk_bvar (param $idx i32) (result i32)
    (call $st_expr_alloc (i32.const 0) (local.get $idx) (i32.const 0) (i32.const 0) (i32.const 0) (i32.add (local.get $idx) (i32.const 1)) (i32.const 0))
  )
  (func $expr_mk_fvar (param $fv i32) (result i32)
    (call $st_expr_alloc (i32.const 1) (local.get $fv) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 1))
  )
  (func $expr_mk_sort (param $lvl i32) (result i32)
    (call $st_expr_alloc (i32.const 2) (local.get $lvl) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_const (param $name i32) (param $lo i32) (param $ll i32) (result i32)
    (call $st_expr_alloc (i32.const 3) (local.get $name) (local.get $lo) (local.get $ll) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_app (param $fn i32) (param $arg i32) (result i32)
    (call $st_expr_alloc (i32.const 4) (local.get $fn) (local.get $arg) (i32.const 0) (i32.const 0)
      (call $st_max_u (call $chk_expr_loose_bvar (local.get $fn)) (call $chk_expr_loose_bvar (local.get $arg)))
      (i32.or (call $chk_expr_flags (local.get $fn)) (call $chk_expr_flags (local.get $arg))))
  )
  (func $expr_mk_lam (param $name i32) (param $dom i32) (param $body i32) (param $binfo i32) (result i32)
    (call $st_expr_alloc (i32.const 5) (local.get $name) (local.get $dom) (local.get $body) (local.get $binfo)
      (call $st_max_u (call $chk_expr_loose_bvar (local.get $dom)) (call $st_dec_bvar (call $chk_expr_loose_bvar (local.get $body))))
      (i32.or (call $chk_expr_flags (local.get $dom)) (call $chk_expr_flags (local.get $body))))
  )
  (func $expr_mk_forall (param $name i32) (param $dom i32) (param $body i32) (param $binfo i32) (result i32)
    (call $st_expr_alloc (i32.const 6) (local.get $name) (local.get $dom) (local.get $body) (local.get $binfo)
      (call $st_max_u (call $chk_expr_loose_bvar (local.get $dom)) (call $st_dec_bvar (call $chk_expr_loose_bvar (local.get $body))))
      (i32.or (call $chk_expr_flags (local.get $dom)) (call $chk_expr_flags (local.get $body))))
  )
  (func $expr_mk_let (param $name i32) (param $ty i32) (param $val i32) (param $body i32) (result i32)
    (call $st_expr_alloc (i32.const 7) (local.get $name) (local.get $ty) (local.get $val) (local.get $body)
      (call $st_max_u
        (call $st_max_u (call $chk_expr_loose_bvar (local.get $ty)) (call $chk_expr_loose_bvar (local.get $val)))
        (call $st_dec_bvar (call $chk_expr_loose_bvar (local.get $body))))
      (i32.or (i32.or (call $chk_expr_flags (local.get $ty)) (call $chk_expr_flags (local.get $val))) (call $chk_expr_flags (local.get $body))))
  )
  (func $expr_mk_lit_nat (param $lo i32) (param $hi i32) (result i32)
    (call $st_expr_alloc (i32.const 8) (local.get $lo) (local.get $hi) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_lit_str (param $s i32) (result i32)
    (call $st_expr_alloc (i32.const 9) (local.get $s) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0))
  )
  (func $expr_mk_proj (param $sn i32) (param $idx i32) (param $e i32) (result i32)
    (call $st_expr_alloc (i32.const 10) (local.get $sn) (local.get $idx) (local.get $e) (i32.const 0)
      (call $chk_expr_loose_bvar (local.get $e)) (call $chk_expr_flags (local.get $e)))
  )
  (func $expr_mk_mdata (param $inner i32) (result i32)
    (call $st_expr_alloc (i32.const 11) (local.get $inner) (i32.const 0) (i32.const 0) (i32.const 0)
      (call $chk_expr_loose_bvar (local.get $inner)) (call $chk_expr_flags (local.get $inner)))
  )

  ;; --- Expr lift, instantiate1, abstract1, subst_levels ---
  (func $expr_lift_bvars (param $e i32) (param $start i32) (param $delta i32) (result i32)
    (local $tag i32)
    (if (i32.or (i32.eqz (local.get $delta)) (i32.le_u (call $chk_expr_loose_bvar (local.get $e)) (local.get $start)))
      (then (return (local.get $e)))
    )
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    (if (i32.eq (local.get $tag) (i32.const 0))
      (then (return (call $expr_mk_bvar (i32.add (call $chk_expr_a (local.get $e)) (local.get $delta)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then (return (call $expr_mk_app
        (call $expr_lift_bvars (call $chk_expr_a (local.get $e)) (local.get $start) (local.get $delta))
        (call $expr_lift_bvars (call $chk_expr_b (local.get $e)) (local.get $start) (local.get $delta)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then (return (call $expr_mk_lam (call $chk_expr_a (local.get $e))
        (call $expr_lift_bvars (call $chk_expr_b (local.get $e)) (local.get $start) (local.get $delta))
        (call $expr_lift_bvars (call $chk_expr_c (local.get $e)) (i32.add (local.get $start) (i32.const 1)) (local.get $delta))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 6))
      (then (return (call $expr_mk_forall (call $chk_expr_a (local.get $e))
        (call $expr_lift_bvars (call $chk_expr_b (local.get $e)) (local.get $start) (local.get $delta))
        (call $expr_lift_bvars (call $chk_expr_c (local.get $e)) (i32.add (local.get $start) (i32.const 1)) (local.get $delta))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then (return (call $expr_mk_let (call $chk_expr_a (local.get $e))
        (call $expr_lift_bvars (call $chk_expr_b (local.get $e)) (local.get $start) (local.get $delta))
        (call $expr_lift_bvars (call $chk_expr_c (local.get $e)) (local.get $start) (local.get $delta))
        (call $expr_lift_bvars (call $chk_expr_d (local.get $e)) (i32.add (local.get $start) (i32.const 1)) (local.get $delta)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then (return (call $expr_mk_proj (call $chk_expr_a (local.get $e)) (call $chk_expr_b (local.get $e))
        (call $expr_lift_bvars (call $chk_expr_c (local.get $e)) (local.get $start) (local.get $delta)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then (return (call $expr_mk_mdata (call $expr_lift_bvars (call $chk_expr_a (local.get $e)) (local.get $start) (local.get $delta)))))
    )
    (local.get $e)
  )

  (func $st_inst1_aux (param $e i32) (param $subst i32) (param $depth i32) (result i32)
    (local $tag i32)
    (local $idx i32)
    (if (i32.le_u (call $chk_expr_loose_bvar (local.get $e)) (local.get $depth))
      (then (return (local.get $e)))
    )
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    (if (i32.eq (local.get $tag) (i32.const 0))
      (then
        (local.set $idx (call $chk_expr_a (local.get $e)))
        (if (i32.eq (local.get $idx) (local.get $depth))
          (then (return (call $expr_lift_bvars (local.get $subst) (i32.const 0) (local.get $depth))))
        )
        (if (i32.gt_u (local.get $idx) (local.get $depth))
          (then (return (call $expr_mk_bvar (i32.sub (local.get $idx) (i32.const 1)))))
        )
        (return (local.get $e))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then (return (call $expr_mk_app
        (call $st_inst1_aux (call $chk_expr_a (local.get $e)) (local.get $subst) (local.get $depth))
        (call $st_inst1_aux (call $chk_expr_b (local.get $e)) (local.get $subst) (local.get $depth)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then (return (call $expr_mk_lam (call $chk_expr_a (local.get $e))
        (call $st_inst1_aux (call $chk_expr_b (local.get $e)) (local.get $subst) (local.get $depth))
        (call $st_inst1_aux (call $chk_expr_c (local.get $e)) (local.get $subst) (i32.add (local.get $depth) (i32.const 1)))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 6))
      (then (return (call $expr_mk_forall (call $chk_expr_a (local.get $e))
        (call $st_inst1_aux (call $chk_expr_b (local.get $e)) (local.get $subst) (local.get $depth))
        (call $st_inst1_aux (call $chk_expr_c (local.get $e)) (local.get $subst) (i32.add (local.get $depth) (i32.const 1)))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then (return (call $expr_mk_let (call $chk_expr_a (local.get $e))
        (call $st_inst1_aux (call $chk_expr_b (local.get $e)) (local.get $subst) (local.get $depth))
        (call $st_inst1_aux (call $chk_expr_c (local.get $e)) (local.get $subst) (local.get $depth))
        (call $st_inst1_aux (call $chk_expr_d (local.get $e)) (local.get $subst) (i32.add (local.get $depth) (i32.const 1))))))
    )
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then (return (call $expr_mk_proj (call $chk_expr_a (local.get $e)) (call $chk_expr_b (local.get $e))
        (call $st_inst1_aux (call $chk_expr_c (local.get $e)) (local.get $subst) (local.get $depth)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then (return (call $expr_mk_mdata (call $st_inst1_aux (call $chk_expr_a (local.get $e)) (local.get $subst) (local.get $depth)))))
    )
    (local.get $e)
  )

  (func $expr_instantiate1 (param $e i32) (param $subst i32) (result i32)
    (call $st_inst1_aux (local.get $e) (local.get $subst) (i32.const 0))
  )

  (func $st_inst_rev_aux (param $e i32) (param $args_ptr i32) (param $n i32) (param $depth i32) (result i32)
    (local $tag i32)
    (local $idx i32)
    (local $k i32)
    (local $subst i32)
    (if (i32.or (i32.eqz (local.get $n)) (i32.le_u (call $chk_expr_loose_bvar (local.get $e)) (local.get $depth)))
      (then (return (local.get $e)))
    )
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    (if (i32.eq (local.get $tag) (i32.const 0))
      (then
        (local.set $idx (call $chk_expr_a (local.get $e)))
        (if (i32.lt_u (local.get $idx) (local.get $depth)) (then (return (local.get $e))))
        (local.set $k (i32.sub (local.get $idx) (local.get $depth)))
        (if (i32.lt_u (local.get $k) (local.get $n))
          (then
            (local.set $subst
              (i32.load
                (i32.add (local.get $args_ptr)
                  (i32.shl (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $k)) (i32.const 2)))))
            (return (call $expr_lift_bvars (local.get $subst) (i32.const 0) (local.get $depth)))
          )
        )
        (return (call $expr_mk_bvar (i32.sub (local.get $idx) (local.get $n))))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then (return (call $expr_mk_app
        (call $st_inst_rev_aux (call $chk_expr_a (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth))
        (call $st_inst_rev_aux (call $chk_expr_b (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then (return (call $expr_mk_lam (call $chk_expr_a (local.get $e))
        (call $st_inst_rev_aux (call $chk_expr_b (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth))
        (call $st_inst_rev_aux (call $chk_expr_c (local.get $e)) (local.get $args_ptr) (local.get $n) (i32.add (local.get $depth) (i32.const 1)))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 6))
      (then (return (call $expr_mk_forall (call $chk_expr_a (local.get $e))
        (call $st_inst_rev_aux (call $chk_expr_b (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth))
        (call $st_inst_rev_aux (call $chk_expr_c (local.get $e)) (local.get $args_ptr) (local.get $n) (i32.add (local.get $depth) (i32.const 1)))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then (return (call $expr_mk_let (call $chk_expr_a (local.get $e))
        (call $st_inst_rev_aux (call $chk_expr_b (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth))
        (call $st_inst_rev_aux (call $chk_expr_c (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth))
        (call $st_inst_rev_aux (call $chk_expr_d (local.get $e)) (local.get $args_ptr) (local.get $n) (i32.add (local.get $depth) (i32.const 1))))))
    )
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then (return (call $expr_mk_proj (call $chk_expr_a (local.get $e)) (call $chk_expr_b (local.get $e))
        (call $st_inst_rev_aux (call $chk_expr_c (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then (return (call $expr_mk_mdata (call $st_inst_rev_aux (call $chk_expr_a (local.get $e)) (local.get $args_ptr) (local.get $n) (local.get $depth)))))
    )
    (local.get $e)
  )

  (func $expr_instantiate_rev (param $e i32) (param $args_ptr i32) (param $n i32) (result i32)
    (call $st_inst_rev_aux (local.get $e) (local.get $args_ptr) (local.get $n) (i32.const 0))
  )

  (func $st_abs1_aux (param $e i32) (param $fv i32) (param $depth i32) (result i32)
    (local $tag i32)
    (local $idx i32)
    ;; O(1) fast path: no FVars and no loose BVars >= depth
    (if (i32.and
          (i32.eqz (i32.and (call $chk_expr_flags (local.get $e)) (i32.const 1)))
          (i32.le_u (call $chk_expr_loose_bvar (local.get $e)) (local.get $depth)))
      (then (return (local.get $e)))
    )
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    (if (i32.eq (local.get $tag) (i32.const 0))
      (then
        (local.set $idx (call $chk_expr_a (local.get $e)))
        (if (i32.ge_u (local.get $idx) (local.get $depth))
          (then (return (call $expr_mk_bvar (i32.add (local.get $idx) (i32.const 1)))))
        )
        (return (local.get $e))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 1))
      (then
        (if (i32.eq (call $chk_expr_a (local.get $e)) (local.get $fv))
          (then (return (call $expr_mk_bvar (local.get $depth))))
        )
        (return (local.get $e))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then (return (call $expr_mk_app
        (call $st_abs1_aux (call $chk_expr_a (local.get $e)) (local.get $fv) (local.get $depth))
        (call $st_abs1_aux (call $chk_expr_b (local.get $e)) (local.get $fv) (local.get $depth)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then (return (call $expr_mk_lam (call $chk_expr_a (local.get $e))
        (call $st_abs1_aux (call $chk_expr_b (local.get $e)) (local.get $fv) (local.get $depth))
        (call $st_abs1_aux (call $chk_expr_c (local.get $e)) (local.get $fv) (i32.add (local.get $depth) (i32.const 1)))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 6))
      (then (return (call $expr_mk_forall (call $chk_expr_a (local.get $e))
        (call $st_abs1_aux (call $chk_expr_b (local.get $e)) (local.get $fv) (local.get $depth))
        (call $st_abs1_aux (call $chk_expr_c (local.get $e)) (local.get $fv) (i32.add (local.get $depth) (i32.const 1)))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then (return (call $expr_mk_let (call $chk_expr_a (local.get $e))
        (call $st_abs1_aux (call $chk_expr_b (local.get $e)) (local.get $fv) (local.get $depth))
        (call $st_abs1_aux (call $chk_expr_c (local.get $e)) (local.get $fv) (local.get $depth))
        (call $st_abs1_aux (call $chk_expr_d (local.get $e)) (local.get $fv) (i32.add (local.get $depth) (i32.const 1))))))
    )
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then (return (call $expr_mk_proj (call $chk_expr_a (local.get $e)) (call $chk_expr_b (local.get $e))
        (call $st_abs1_aux (call $chk_expr_c (local.get $e)) (local.get $fv) (local.get $depth)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then (return (call $expr_mk_mdata (call $st_abs1_aux (call $chk_expr_a (local.get $e)) (local.get $fv) (local.get $depth)))))
    )
    (local.get $e)
  )

  (func $expr_abstract1 (param $e i32) (param $fv i32) (result i32)
    (call $st_abs1_aux (local.get $e) (local.get $fv) (i32.const 0))
  )

  (func $expr_subst_levels (param $e i32) (param $p_off i32) (param $a_off i32) (param $len i32) (result i32)
    (local $tag i32)
    (local $n i32)
    (local $new_lvls i32)
    (local $i i32)
    (if (i32.eqz (local.get $len)) (then (return (local.get $e))))
    (local.set $tag (call $chk_expr_tag (local.get $e)))
    (if (i32.eq (local.get $tag) (i32.const 2))
      (then (return (call $expr_mk_sort (call $level_subst (call $chk_expr_a (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 3))
      (then
        (local.set $n (call $chk_expr_c (local.get $e)))
        (if (i32.eqz (local.get $n)) (then (return (local.get $e))))
        (local.set $new_lvls (call $aux_alloc (local.get $n)))
        (local.set $i (i32.const 0))
        (block $done
          (loop $lp
            (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
            (i32.store
              (i32.add (local.get $new_lvls) (i32.shl (local.get $i) (i32.const 2)))
              (call $level_subst
                (i32.load (i32.add (call $chk_expr_b (local.get $e)) (i32.shl (local.get $i) (i32.const 2))))
                (local.get $p_off) (local.get $a_off) (local.get $len)))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp)
          )
        )
        (return (call $expr_mk_const (call $chk_expr_a (local.get $e)) (local.get $new_lvls) (local.get $n)))
      )
    )
    (if (i32.eq (local.get $tag) (i32.const 4))
      (then (return (call $expr_mk_app
        (call $expr_subst_levels (call $chk_expr_a (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $expr_subst_levels (call $chk_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 5))
      (then (return (call $expr_mk_lam (call $chk_expr_a (local.get $e))
        (call $expr_subst_levels (call $chk_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $expr_subst_levels (call $chk_expr_c (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 6))
      (then (return (call $expr_mk_forall (call $chk_expr_a (local.get $e))
        (call $expr_subst_levels (call $chk_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $expr_subst_levels (call $chk_expr_c (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $chk_expr_d (local.get $e)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 7))
      (then (return (call $expr_mk_let (call $chk_expr_a (local.get $e))
        (call $expr_subst_levels (call $chk_expr_b (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $expr_subst_levels (call $chk_expr_c (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len))
        (call $expr_subst_levels (call $chk_expr_d (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 10))
      (then (return (call $expr_mk_proj (call $chk_expr_a (local.get $e)) (call $chk_expr_b (local.get $e))
        (call $expr_subst_levels (call $chk_expr_c (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (if (i32.eq (local.get $tag) (i32.const 11))
      (then (return (call $expr_mk_mdata (call $expr_subst_levels (call $chk_expr_a (local.get $e)) (local.get $p_off) (local.get $a_off) (local.get $len)))))
    )
    (local.get $e)
  )

  ;; --- Minimal Track 2 stubs: $whnf, $is_def_eq, $is_prop ---
  (func $whnf (param $e i32) (result i32)
    (local $cur i32)
    (local $tag i32)
    (local $fn i32)
    (local $d i32)
    (local $daddr i32)
    (local $val i32)
    (local.set $cur (local.get $e))
    (block $done
      (loop $lp
        (local.set $tag (call $chk_expr_tag (local.get $cur)))
        ;; MData
        (if (i32.eq (local.get $tag) (i32.const 11))
          (then (local.set $cur (call $chk_expr_a (local.get $cur))) (br $lp))
        )
        ;; LetE -> zeta
        (if (i32.eq (local.get $tag) (i32.const 7))
          (then
            (local.set $cur (call $expr_instantiate1 (call $chk_expr_d (local.get $cur)) (call $chk_expr_c (local.get $cur))))
            (br $lp)
          )
        )
        ;; FVar with let-value -> zeta
        (if (i32.eq (local.get $tag) (i32.const 1))
          (then
            (local.set $val (call $lctx_get_val (call $chk_expr_a (local.get $cur))))
            (if (local.get $val)
              (then (local.set $cur (local.get $val)) (br $lp))
            )
          )
        )
        ;; Const Def -> delta
        (if (i32.eq (local.get $tag) (i32.const 3))
          (then
            (local.set $d (call $env_find (call $chk_expr_a (local.get $cur))))
            (if (local.get $d)
              (then
                (local.set $daddr (call $chk_decl_addr (local.get $d)))
                (if (i32.eq (i32.load (local.get $daddr)) (i32.const 2))
                  (then
                    (local.set $cur
                      (call $expr_subst_levels
                        (i32.load (i32.add (local.get $daddr) (i32.const 20)))
                        (i32.load (i32.add (local.get $daddr) (i32.const 8)))
                        (call $chk_expr_b (local.get $cur))
                        (call $chk_expr_c (local.get $cur))))
                    (br $lp)
                  )
                )
              )
            )
          )
        )
        ;; App -> beta
        (if (i32.eq (local.get $tag) (i32.const 4))
          (then
            (local.set $fn (call $whnf (call $chk_expr_a (local.get $cur))))
            (if (i32.eq (call $chk_expr_tag (local.get $fn)) (i32.const 5))
              (then
                (local.set $cur (call $expr_instantiate1 (call $chk_expr_c (local.get $fn)) (call $chk_expr_b (local.get $cur))))
                (br $lp)
              )
            )
          )
        )
        (br $done)
      )
    )
    (local.get $cur)
  )

  (func $is_def_eq (param $e1 i32) (param $e2 i32) (result i32)
    (local $w1 i32)
    (local $w2 i32)
    (local $t1 i32)
    (local $t2 i32)
    (local $i i32)
    (local $n i32)
    (local $fv i32)
    (if (i32.eq (local.get $e1) (local.get $e2)) (then (return (i32.const 1))))
    (local.set $w1 (call $whnf (local.get $e1)))
    (local.set $w2 (call $whnf (local.get $e2)))
    (if (i32.eq (local.get $w1) (local.get $w2)) (then (return (i32.const 1))))
    (local.set $t1 (call $chk_expr_tag (local.get $w1)))
    (local.set $t2 (call $chk_expr_tag (local.get $w2)))
    (if (i32.ne (local.get $t1) (local.get $t2)) (then (return (i32.const 0))))
    (if (i32.or (i32.eq (local.get $t1) (i32.const 0)) (i32.eq (local.get $t1) (i32.const 1)))
      (then (return (i32.eq (call $chk_expr_a (local.get $w1)) (call $chk_expr_a (local.get $w2)))))
    )
    (if (i32.eq (local.get $t1) (i32.const 2))
      (then (return (call $level_is_equiv (call $chk_expr_a (local.get $w1)) (call $chk_expr_a (local.get $w2)))))
    )
    (if (i32.eq (local.get $t1) (i32.const 3))
      (then
        (if (i32.ne (call $chk_expr_a (local.get $w1)) (call $chk_expr_a (local.get $w2))) (then (return (i32.const 0))))
        (local.set $n (call $chk_expr_c (local.get $w1)))
        (if (i32.ne (local.get $n) (call $chk_expr_c (local.get $w2))) (then (return (i32.const 0))))
        (local.set $i (i32.const 0))
        (block $ok
          (loop $lp
            (br_if $ok (i32.ge_u (local.get $i) (local.get $n)))
            (if (i32.eqz (call $level_is_equiv
                  (i32.load (i32.add (call $chk_expr_b (local.get $w1)) (i32.shl (local.get $i) (i32.const 2))))
                  (i32.load (i32.add (call $chk_expr_b (local.get $w2)) (i32.shl (local.get $i) (i32.const 2))))))
              (then (return (i32.const 0)))
            )
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $lp)
          )
        )
        (return (i32.const 1))
      )
    )
    (if (i32.eq (local.get $t1) (i32.const 4))
      (then (return (i32.and
        (call $is_def_eq (call $chk_expr_a (local.get $w1)) (call $chk_expr_a (local.get $w2)))
        (call $is_def_eq (call $chk_expr_b (local.get $w1)) (call $chk_expr_b (local.get $w2))))))
    )
    (if (i32.or (i32.eq (local.get $t1) (i32.const 5)) (i32.eq (local.get $t1) (i32.const 6)))
      (then
        (if (i32.eqz (call $is_def_eq (call $chk_expr_b (local.get $w1)) (call $chk_expr_b (local.get $w2))))
          (then (return (i32.const 0)))
        )
        (local.set $fv (call $lctx_push (i32.const 0) (call $chk_expr_b (local.get $w1)) (i32.const 0) (i32.const 0)))
        (local.set $i (call $is_def_eq
          (call $expr_instantiate1 (call $chk_expr_c (local.get $w1)) (call $expr_mk_fvar (local.get $fv)))
          (call $expr_instantiate1 (call $chk_expr_c (local.get $w2)) (call $expr_mk_fvar (local.get $fv)))))
        (call $lctx_pop)
        (return (local.get $i))
      )
    )
    (i32.const 0)
  )

  (func $is_prop (param $e i32) (result i32)
    (call $chk_is_prop_type (local.get $e))
  )

  ;; --- Exports for unit testing ---
  (export "kernel_init" (func $kernel_init))
  (export "check_canaries" (func $check_canaries))
  (export "get_error" (func $get_error))
  (export "clear_error" (func $clear_error))
  (export "aux_alloc" (func $aux_alloc))
  (export "str_intern" (func $str_intern))
  (export "lctx_push" (func $lctx_push))
  (export "lctx_pop" (func $lctx_pop))

  (export "name_mk_str" (func $name_mk_str))
  (export "level_mk_succ" (func $level_mk_succ))
  (export "level_mk_max" (func $level_mk_max))
  (export "level_mk_imax" (func $level_mk_imax))
  (export "level_mk_param" (func $level_mk_param))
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
  (export "is_def_eq" (func $is_def_eq))

  (export "env_find" (func $env_find))
  (export "env_insert" (func $env_insert))
  (export "ensure_sort" (func $ensure_sort))
  (export "infer_type" (func $infer_type))
  (export "add_axiom" (func $add_axiom))
  (export "add_def" (func $add_def))
  (export "add_thm" (func $add_thm))
  (export "add_opaque" (func $add_opaque))
  (export "add_quot" (func $add_quot))
  (export "add_inductive" (func $add_inductive))
  (export "add_mutual_inductive" (func $add_mutual_inductive))
"""


class KernelHarness:
  def __init__(self):
    wasm_bytes, _ = assemble(
        files=["00_header.wat", "03_checker.wat"],
        extra_wat=STUBS_AND_EXPORTS,
    )
    self.engine = wasmtime.Engine()
    self.store = wasmtime.Store(self.engine)
    self.module = wasmtime.Module(self.engine, wasm_bytes)
    self.instance = wasmtime.Instance(self.store, self.module, [])
    self.ex = self.instance.exports(self.store)
    self.mem = self.ex["memory"]
    self.ex["kernel_init"](self.store)

  def call(self, name, *args):
    return self.ex[name](self.store, *args)

  def read_u32(self, addr):
    return struct.unpack_from("<I", self.mem.read(self.store, addr, addr + 4))[0]

  def write_u32(self, addr, val):
    self.mem.write(self.store, struct.pack("<I", val), addr)

  def mk_name(self, dotted: str) -> int:
    parent = 0
    for part in dotted.split("."):
      raw = part.encode("utf-8")
      buf = 0x03000000
      self.mem.write(self.store, raw, buf)
      str_off = self.call("str_intern", buf, len(raw))
      parent = self.call("name_mk_str", parent, str_off)
    return parent

  def mk_aux_u32s(self, vals):
    if not vals:
      return 0
    off = self.call("aux_alloc", len(vals))
    for i, v in enumerate(vals):
      self.write_u32(off + i * 4, v)
    return off

  def decl_field(self, decl_id, byte_off):
    return self.read_u32(0x02000000 + (decl_id << 6) + byte_off)

  def expr_field(self, expr_id, byte_off):
    return self.read_u32(0x00A00000 + (expr_id << 5) + byte_off)

  def assert_canaries(self):
    assert self.call("check_canaries") == 1, "Canaries corrupted!"


def test_env_and_sort():
  k = KernelHarness()
  n_a = k.mk_name("A")
  assert k.call("env_find", n_a) == 0

  # ensure_sort on Sort(0), Sort(1), and non-sort
  prop = k.call("expr_mk_sort", 0)
  type0 = k.call("expr_mk_sort", k.call("level_mk_succ", 0))
  assert k.call("ensure_sort", prop) == 0
  assert k.call("ensure_sort", type0) == 1

  # ensure_sort on beta-redex ((λ x : Type => x) Prop) -> Sort(0)
  lam_id = k.call("expr_mk_lam", 0, type0, k.call("expr_mk_bvar", 0), 0)
  app_prop = k.call("expr_mk_app", lam_id, prop)
  assert k.call("ensure_sort", app_prop) == 0

  # Non-sort fails with ERR_NOT_A_SORT (5)
  c_a = k.call("expr_mk_const", n_a, 0, 0)
  assert k.call("ensure_sort", c_a) == -1
  assert k.call("get_error") == 5
  k.call("clear_error")
  k.assert_canaries()
  print("PASS: test_env_and_sort")


def test_infer_type_core():
  k = KernelHarness()
  l0 = 0
  l1 = k.call("level_mk_succ", l0)
  l2 = k.call("level_mk_succ", l1)
  prop = k.call("expr_mk_sort", l0)
  type0 = k.call("expr_mk_sort", l1)
  type1 = k.call("expr_mk_sort", l2)

  # Loose BVar -> ERR_LOOSE_BVAR (7)
  assert k.call("infer_type", k.call("expr_mk_bvar", 0)) == 0
  assert k.call("get_error") == 7
  k.call("clear_error")

  # Sort(0) : Sort(1), Sort(1) : Sort(2)
  assert k.call("is_def_eq", k.call("infer_type", prop), type0) == 1
  assert k.call("is_def_eq", k.call("infer_type", type0), type1) == 1

  # InferType cache hit check
  hits_before = k.read_u32(0x28)
  assert k.call("is_def_eq", k.call("infer_type", prop), type0) == 1
  hits_after = k.read_u32(0x28)
  assert hits_after == hits_before + 1, f"Expected cache hit, got {hits_before} -> {hits_after}"

  # ForallE: (A : Type) -> Prop : Type 1 (since Prop : Type 0)
  fa_pred = k.call("expr_mk_forall", 0, type0, prop, 0)
  assert k.call("is_def_eq", k.call("infer_type", fa_pred), type1) == 1

  # ForallE: ∀ (P : Prop), P : Prop (impredicative: imax(1, 0) = 0)
  fa_prop = k.call("expr_mk_forall", 0, prop, k.call("expr_mk_bvar", 0), 0)
  assert k.call("is_def_eq", k.call("infer_type", fa_prop), prop) == 1

  # ForallE: (A : Type) -> Type : Type 1 (predicative: imax(2, 2) = 2)
  fa_type = k.call("expr_mk_forall", 0, type0, type0, 0)
  assert k.call("is_def_eq", k.call("infer_type", fa_type), type1) == 1

  # Lam: λ (A : Prop) (x : A) => x : ∀ (A : Prop), A → A
  lam_poly = k.call(
      "expr_mk_lam", 0, prop,
      k.call("expr_mk_lam", 0, k.call("expr_mk_bvar", 0), k.call("expr_mk_bvar", 0), 0),
      0,
  )
  expected_ty = k.call(
      "expr_mk_forall", 0, prop,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0), k.call("expr_mk_bvar", 1), 0),
      0,
  )
  assert k.call("is_def_eq", k.call("infer_type", lam_poly), expected_ty) == 1

  # App well-typed: (λ x : Type => x) Prop : Type
  id_type = k.call("expr_mk_lam", 0, type0, k.call("expr_mk_bvar", 0), 0)
  app_ok = k.call("expr_mk_app", id_type, prop)
  assert k.call("is_def_eq", k.call("infer_type", app_ok), type0) == 1

  # App non-function -> ERR_NOT_A_FUNCTION (4)
  assert k.call("infer_type", k.call("expr_mk_app", prop, prop)) == 0
  assert k.call("get_error") == 4
  k.call("clear_error")

  # App type mismatch -> ERR_TYPE_MISMATCH (3)
  assert k.call("infer_type", k.call("expr_mk_app", id_type, type0)) == 0
  assert k.call("get_error") == 3
  k.call("clear_error")

  # LetE: let x : Type := Prop in x : Type
  let_ok = k.call("expr_mk_let", 0, type0, prop, k.call("expr_mk_bvar", 0))
  assert k.call("is_def_eq", k.call("infer_type", let_ok), type0) == 1

  # LetE mismatch -> ERR_TYPE_MISMATCH (3)
  let_bad = k.call("expr_mk_let", 0, prop, type0, k.call("expr_mk_bvar", 0))
  assert k.call("infer_type", let_bad) == 0
  assert k.call("get_error") == 3
  k.call("clear_error")

  # MData transparent
  assert k.call("is_def_eq", k.call("infer_type", k.call("expr_mk_mdata", prop)), type0) == 1

  # Unknown Const -> ERR_UNKNOWN_CONST (2)
  n_unknown = k.mk_name("Unknown")
  assert k.call("infer_type", k.call("expr_mk_const", n_unknown, 0, 0)) == 0
  assert k.call("get_error") == 2
  k.call("clear_error")

  k.assert_canaries()
  print("PASS: test_infer_type_core")


def test_decls_and_quot():
  k = KernelHarness()
  l0 = 0
  l1 = k.call("level_mk_succ", l0)
  prop = k.call("expr_mk_sort", l0)
  type0 = k.call("expr_mk_sort", l1)

  # Universe-polymorphic axiom: id.{u} : ∀ (α : Sort u), α → α
  n_u = k.mk_name("u")
  l_u = k.call("level_mk_param", n_u)
  lp_u = k.mk_aux_u32s([n_u])
  sort_u = k.call("expr_mk_sort", l_u)
  id_ty = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0), k.call("expr_mk_bvar", 1), 0),
      0,
  )
  id_val = k.call(
      "expr_mk_lam", 0, sort_u,
      k.call("expr_mk_lam", 0, k.call("expr_mk_bvar", 0), k.call("expr_mk_bvar", 0), 0),
      0,
  )
  n_id = k.mk_name("myId")
  assert k.call("add_def", n_id, lp_u, 1, id_ty, id_val, 1) == 1
  assert k.call("env_find", n_id) > 0

  # Duplicate decl -> ERR_DUPLICATE_DECL (8)
  assert k.call("add_def", n_id, lp_u, 1, id_ty, id_val, 1) == 0
  assert k.call("get_error") == 8
  k.call("clear_error")

  # Const level mismatch -> ERR_LEVEL_MISMATCH (6)
  assert k.call("infer_type", k.call("expr_mk_const", n_id, 0, 0)) == 0
  assert k.call("get_error") == 6
  k.call("clear_error")

  # Const universe instantiation: myId.{1} Prop : Prop -> Prop
  lv_1 = k.mk_aux_u32s([l1])
  c_id_1 = k.call("expr_mk_const", n_id, lv_1, 1)
  app_id_prop = k.call("expr_mk_app", c_id_1, prop)
  assert k.call("is_def_eq", k.call("infer_type", app_id_prop), k.call("expr_mk_forall", 0, prop, prop, 0)) == 1

  # Axiom & Theorem
  n_P = k.mk_name("P")
  assert k.call("add_axiom", n_P, 0, 0, prop) == 1
  c_P = k.call("expr_mk_const", n_P, 0, 0)
  p_imp_p = k.call("expr_mk_forall", 0, c_P, c_P, 0)
  p_proof = k.call("expr_mk_lam", 0, c_P, k.call("expr_mk_bvar", 0), 0)
  n_thm = k.mk_name("P_imp_P")
  assert k.call("add_thm", n_thm, 0, 0, p_imp_p, p_proof) == 1

  # Non-Prop theorem rejected!
  n_bad_thm = k.mk_name("BadThm")
  assert k.call("add_thm", n_bad_thm, 0, 0, type0, prop) == 0
  assert k.call("get_error") == 3
  k.call("clear_error")

  # Opaque
  n_opq = k.mk_name("MyOpaque")
  assert k.call("add_opaque", n_opq, 0, 0, type0, prop) == 1
  d_opq = k.call("env_find", n_opq)
  assert k.decl_field(d_opq, 0) == 4  # kind = Opaque

  # Quotients
  assert k.call("add_quot") == 1
  assert k.call("add_quot") == 1  # idempotent
  for qname in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]:
    did = k.call("env_find", k.mk_name(qname))
    assert did > 0, f"{qname} not registered"
    assert k.decl_field(did, 0) == 5

  k.assert_canaries()
  print("PASS: test_decls_and_quot")


def test_inductives_and_proj():
  k = KernelHarness()
  l0 = 0
  l1 = k.call("level_mk_succ", l0)
  prop = k.call("expr_mk_sort", l0)
  type0 = k.call("expr_mk_sort", l1)

  # 1. Nat : Type, zero : Nat, succ : Nat -> Nat
  n_nat = k.mk_name("Nat")
  n_zero = k.mk_name("Nat.zero")
  n_succ = k.mk_name("Nat.succ")
  c_nat = k.call("expr_mk_const", n_nat, 0, 0)
  ty_zero = c_nat
  ty_succ = k.call("expr_mk_forall", 0, c_nat, c_nat, 0)
  ctors_nat = k.mk_aux_u32s([n_zero, ty_zero, n_succ, ty_succ])
  assert k.call("add_inductive", n_nat, 0, 0, 0, type0, ctors_nat, 2, 1) == 1

  d_nat = k.call("env_find", n_nat)
  d_zero = k.call("env_find", n_zero)
  d_succ = k.call("env_find", n_succ)
  d_nat_rec = k.call("env_find", k.mk_name("Nat.rec"))
  assert d_nat > 0 and k.decl_field(d_nat, 0) == 6
  assert d_zero > 0 and k.decl_field(d_zero, 0) == 7 and k.decl_field(d_zero, 32) == 0
  assert d_succ > 0 and k.decl_field(d_succ, 0) == 7 and k.decl_field(d_succ, 32) == 1
  assert d_nat_rec > 0 and k.decl_field(d_nat_rec, 0) == 8
  assert k.decl_field(d_nat_rec, 44) == 2  # num_rules
  assert k.decl_field(d_nat_rec, 48) == 0  # k_rule = 0

  # Verify Nat.rec type is well-typed & rules RHS are closed!
  nat_rec_ty = k.decl_field(d_nat_rec, 16)
  assert k.call("ensure_sort", k.call("infer_type", nat_rec_ty)) >= 0
  rules_off = k.decl_field(d_nat_rec, 40)
  for r_i in range(2):
    rhs = k.read_u32(rules_off + r_i * 12 + 8)
    assert k.expr_field(rhs, 24) == 0, f"Nat.rec rule {r_i} has loose bvars!"
    assert (k.expr_field(rhs, 28) & 1) == 0, f"Nat.rec rule {r_i} has fvars!"

  # LitNat now works!
  lit42 = k.call("expr_mk_lit_nat", 42, 0)
  assert k.call("is_def_eq", k.call("infer_type", lit42), c_nat) == 1

  # 2. Eq.{u} : (α : Sort u) -> (a : α) -> α -> Prop, Eq.refl : (α : Sort u) -> (a : α) -> Eq.{u} α a a
  n_u = k.mk_name("u")
  l_u = k.call("level_mk_param", n_u)
  lp_u = k.mk_aux_u32s([n_u])
  lv_u = k.mk_aux_u32s([l_u])
  sort_u = k.call("expr_mk_sort", l_u)
  n_eq = k.mk_name("Eq")
  n_refl = k.mk_name("Eq.refl")
  c_eq_u = k.call("expr_mk_const", n_eq, lv_u, 1)
  ty_eq = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1), prop, 0), 0),
      0,
  )
  ty_refl = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_app",
                    k.call("expr_mk_app",
                           k.call("expr_mk_app", c_eq_u, k.call("expr_mk_bvar", 1)),
                           k.call("expr_mk_bvar", 0)),
                    k.call("expr_mk_bvar", 0)), 0),
      0,
  )
  ctors_eq = k.mk_aux_u32s([n_refl, ty_refl])
  assert k.call("add_inductive", n_eq, lp_u, 1, 2, ty_eq, ctors_eq, 1, 0) == 1
  d_eq_rec = k.call("env_find", k.mk_name("Eq.rec"))
  assert d_eq_rec > 0
  assert k.decl_field(d_eq_rec, 48) == 1  # k_rule = 1!
  assert k.decl_field(d_eq_rec, 12) == 2  # lparams = [u_1, u] (large elim!)
  eq_rec_ty = k.decl_field(d_eq_rec, 16)
  assert k.call("ensure_sort", k.call("infer_type", eq_rec_ty)) >= 0

  # 3. Prod : Type -> Type -> Type, Prod.mk : (A B : Type) -> A -> B -> Prod A B
  n_prod = k.mk_name("Prod")
  n_pmk = k.mk_name("Prod.mk")
  c_prod = k.call("expr_mk_const", n_prod, 0, 0)
  ty_prod = k.call("expr_mk_forall", 0, type0, k.call("expr_mk_forall", 0, type0, type0, 0), 0)
  ty_pmk = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, type0,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1),
                    k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1),
                           k.call("expr_mk_app",
                                  k.call("expr_mk_app", c_prod, k.call("expr_mk_bvar", 3)),
                                  k.call("expr_mk_bvar", 2)), 0), 0), 0),
      0,
  )
  ctors_prod = k.mk_aux_u32s([n_pmk, ty_pmk])
  assert k.call("add_inductive", n_prod, 0, 0, 2, ty_prod, ctors_prod, 1, 0) == 1

  # Test Proj on Prod Nat Prop
  n_pair = k.mk_name("myPair")
  prod_nat_prop = k.call("expr_mk_app", k.call("expr_mk_app", c_prod, c_nat), prop)
  # Wait: prop : Type, so Prod Nat Prop is well-typed!
  assert k.call("add_axiom", n_pair, 0, 0, prod_nat_prop) == 1
  c_pair = k.call("expr_mk_const", n_pair, 0, 0)
  proj0 = k.call("expr_mk_proj", n_prod, 0, c_pair)
  proj1 = k.call("expr_mk_proj", n_prod, 1, c_pair)
  proj2 = k.call("expr_mk_proj", n_prod, 2, c_pair)
  assert k.call("is_def_eq", k.call("infer_type", proj0), c_nat) == 1
  assert k.call("is_def_eq", k.call("infer_type", proj1), prop) == 1
  assert k.call("infer_type", proj2) == 0
  assert k.call("get_error") == 10  # ERR_INVALID_PROJ
  k.call("clear_error")

  # 4. Soundness: projecting a non-Prop field out of a Prop inductive MUST FAIL!
  # Ex : (A : Type) -> Prop, Ex.intro : (A : Type) -> A -> Ex A
  n_ex = k.mk_name("Ex")
  n_ex_intro = k.mk_name("Ex.intro")
  c_ex = k.call("expr_mk_const", n_ex, 0, 0)
  ty_ex = k.call("expr_mk_forall", 0, type0, prop, 0)
  ty_ex_intro = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_app", c_ex, k.call("expr_mk_bvar", 1)), 0),
      0,
  )
  ctors_ex = k.mk_aux_u32s([n_ex_intro, ty_ex_intro])
  assert k.call("add_inductive", n_ex, 0, 0, 1, ty_ex, ctors_ex, 1, 0) == 1
  n_hex = k.mk_name("hEx")
  assert k.call("add_axiom", n_hex, 0, 0, k.call("expr_mk_app", c_ex, c_nat)) == 1
  c_hex = k.call("expr_mk_const", n_hex, 0, 0)
  bad_proj = k.call("expr_mk_proj", n_ex, 0, c_hex)
  assert k.call("infer_type", bad_proj) == 0
  assert k.call("get_error") == 10  # ERR_INVALID_PROJ
  k.call("clear_error")

  # 5. Negative positivity rejection & rollback: Bad : Type, Bad.mk : (Bad -> Prop) -> Bad
  n_bad = k.mk_name("Bad")
  n_bad_mk = k.mk_name("Bad.mk")
  c_bad = k.call("expr_mk_const", n_bad, 0, 0)
  ty_bad_mk = k.call("expr_mk_forall", 0, k.call("expr_mk_forall", 0, c_bad, prop, 0), c_bad, 0)
  ctors_bad = k.mk_aux_u32s([n_bad_mk, ty_bad_mk])
  assert k.call("add_inductive", n_bad, 0, 0, 0, type0, ctors_bad, 1, 1) == 0
  assert k.call("get_error") == 9  # ERR_INVALID_IND
  assert k.call("env_find", n_bad) == 0, "Failed inductive was not rolled back!"
  assert k.call("env_find", n_bad_mk) == 0
  k.call("clear_error")

  # 6. Universe constraint rejection & rollback: UTrap : Type 0, UTrap.mk : Type 0 -> UTrap
  # Field dom is Type 0 (Sort 1), whose sort is Sort 2 (level 2 > ind_lvl 1) -> INVALID!
  n_utrap = k.mk_name("UTrap")
  n_utrap_mk = k.mk_name("UTrap.mk")
  c_utrap = k.call("expr_mk_const", n_utrap, 0, 0)
  ty_utrap_mk = k.call("expr_mk_forall", 0, type0, c_utrap, 0)
  ctors_utrap = k.mk_aux_u32s([n_utrap_mk, ty_utrap_mk])
  assert k.call("add_inductive", n_utrap, 0, 0, 0, type0, ctors_utrap, 1, 0) == 0
  assert k.call("get_error") == 9  # ERR_INVALID_IND
  assert k.call("env_find", n_utrap) == 0, "Failed universe inductive was not rolled back!"
  k.call("clear_error")

  # 7. Parameter mismatch rejection & rollback: BadP : Type -> Type, BadP.mk : (A : Type) -> BadP Nat
  n_badp = k.mk_name("BadP")
  n_badp_mk = k.mk_name("BadP.mk")
  c_badp = k.call("expr_mk_const", n_badp, 0, 0)
  ty_badp = k.call("expr_mk_forall", 0, type0, type0, 0)
  ty_badp_mk = k.call("expr_mk_forall", 0, type0, k.call("expr_mk_app", c_badp, c_nat), 0)
  ctors_badp = k.mk_aux_u32s([n_badp_mk, ty_badp_mk])
  assert k.call("add_inductive", n_badp, 0, 0, 1, ty_badp, ctors_badp, 1, 0) == 0
  assert k.call("get_error") == 9  # ERR_INVALID_IND
  assert k.call("env_find", n_badp) == 0
  k.call("clear_error")

  # 8. Verify Quot, Quot.mk, Quot.lift, Quot.ind types all type-check (now that Eq is in env!)
  assert k.call("add_quot") == 1
  for qname in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]:
    did = k.call("env_find", k.mk_name(qname))
    assert did > 0
    qty = k.decl_field(did, 16)
    assert k.call("ensure_sort", k.call("infer_type", qty)) >= 0, f"{qname} type failed type-check (err={k.call('get_error')})"

  # 9. Prop inductive with Prop fields: And : Prop -> Prop -> Prop, And.intro : (a b : Prop) -> a -> b -> And a b
  # Projecting Prop fields out of a Prop inductive MUST SUCCEED, and And.rec allows large elim (subsingleton)!
  n_and = k.mk_name("And")
  n_and_intro = k.mk_name("And.intro")
  c_and = k.call("expr_mk_const", n_and, 0, 0)
  ty_and = k.call("expr_mk_forall", 0, prop, k.call("expr_mk_forall", 0, prop, prop, 0), 0)
  ty_and_intro = k.call(
      "expr_mk_forall", 0, prop,
      k.call("expr_mk_forall", 0, prop,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1),
                    k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1),
                           k.call("expr_mk_app",
                                  k.call("expr_mk_app", c_and, k.call("expr_mk_bvar", 3)),
                                  k.call("expr_mk_bvar", 2)), 0), 0), 0),
      0,
  )
  ctors_and = k.mk_aux_u32s([n_and_intro, ty_and_intro])
  assert k.call("add_inductive", n_and, 0, 0, 2, ty_and, ctors_and, 1, 0) == 1
  d_and_rec = k.call("env_find", k.mk_name("And.rec"))
  assert d_and_rec > 0
  assert k.decl_field(d_and_rec, 12) == 1  # subsingleton large elim (fresh motive universe param)
  assert k.decl_field(d_and_rec, 48) == 0  # k_rule = 0 (2 fields)
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_and_rec, 16))) >= 0

  n_P = k.mk_name("P_prop")
  n_Q = k.mk_name("Q_prop")
  assert k.call("add_axiom", n_P, 0, 0, prop) == 1
  assert k.call("add_axiom", n_Q, 0, 0, prop) == 1
  c_P = k.call("expr_mk_const", n_P, 0, 0)
  c_Q = k.call("expr_mk_const", n_Q, 0, 0)
  n_hand = k.mk_name("hAnd")
  assert k.call("add_axiom", n_hand, 0, 0, k.call("expr_mk_app", k.call("expr_mk_app", c_and, c_P), c_Q)) == 1
  c_hand = k.call("expr_mk_const", n_hand, 0, 0)
  assert k.call("is_def_eq", k.call("infer_type", k.call("expr_mk_proj", n_and, 0, c_hand)), c_P) == 1
  assert k.call("is_def_eq", k.call("infer_type", k.call("expr_mk_proj", n_and, 1, c_hand)), c_Q) == 1

  k.assert_canaries()
  print("PASS: test_inductives_and_proj")


def test_mutual_inductives():
  k = KernelHarness()
  prop = k.call("expr_mk_sort", 0)
  lvl1 = k.call("level_mk_succ", 0)
  type0 = k.call("expr_mk_sort", lvl1)

  # Register Nat first
  n_nat = k.mk_name("Nat")
  n_zero = k.mk_name("Nat.zero")
  n_succ = k.mk_name("Nat.succ")
  c_nat = k.call("expr_mk_const", n_nat, 0, 0)
  c_zero = k.call("expr_mk_const", n_zero, 0, 0)
  c_succ = k.call("expr_mk_const", n_succ, 0, 0)
  ty_succ = k.call("expr_mk_forall", 0, c_nat, c_nat, 0)
  ctors_nat = k.mk_aux_u32s([n_zero, c_nat, n_succ, ty_succ])
  assert k.call("add_inductive", n_nat, 0, 0, 0, type0, ctors_nat, 2, 1) == 1

  # 1. Mutual inductive Even / Odd : Nat -> Prop
  # Even.zero : Even Nat.zero
  # Even.succ : (n : Nat) -> Odd n -> Even (Nat.succ n)
  # Odd.succ  : (n : Nat) -> Even n -> Odd (Nat.succ n)
  n_even = k.mk_name("Even")
  n_odd = k.mk_name("Odd")
  n_even_zero = k.mk_name("Even.zero")
  n_even_succ = k.mk_name("Even.succ")
  n_odd_succ = k.mk_name("Odd.succ")
  c_even = k.call("expr_mk_const", n_even, 0, 0)
  c_odd = k.call("expr_mk_const", n_odd, 0, 0)

  ty_even = k.call("expr_mk_forall", 0, c_nat, prop, 0)
  ty_odd = k.call("expr_mk_forall", 0, c_nat, prop, 0)

  ty_even_zero = k.call("expr_mk_app", c_even, c_zero)
  # (n : Nat) -> Odd n -> Even (Nat.succ n)
  ty_even_succ = k.call(
      "expr_mk_forall", 0, c_nat,
      k.call(
          "expr_mk_forall", 0,
          k.call("expr_mk_app", c_odd, k.call("expr_mk_bvar", 0)),
          k.call("expr_mk_app", c_even, k.call("expr_mk_app", c_succ, k.call("expr_mk_bvar", 1))),
          0,
      ),
      0,
  )
  # (n : Nat) -> Even n -> Odd (Nat.succ n)
  ty_odd_succ = k.call(
      "expr_mk_forall", 0, c_nat,
      k.call(
          "expr_mk_forall", 0,
          k.call("expr_mk_app", c_even, k.call("expr_mk_bvar", 0)),
          k.call("expr_mk_app", c_odd, k.call("expr_mk_app", c_succ, k.call("expr_mk_bvar", 1))),
          0,
      ),
      0,
  )

  ctors_even = k.mk_aux_u32s([n_even_zero, ty_even_zero, n_even_succ, ty_even_succ])
  ctors_odd = k.mk_aux_u32s([n_odd_succ, ty_odd_succ])
  inds_eo = k.mk_aux_u32s([
      n_even, ty_even, ctors_even, 2,
      n_odd, ty_odd, ctors_odd, 1,
  ])
  assert k.call("add_mutual_inductive", 0, 0, 0, inds_eo, 2, 1) == 1, f"Even/Odd failed err={k.call('get_error')}"

  for nm in ["Even", "Odd", "Even.zero", "Even.succ", "Odd.succ", "Even.rec", "Odd.rec"]:
    assert k.call("env_find", k.mk_name(nm)) > 0, f"Missing decl {nm}"

  d_even_rec = k.call("env_find", k.mk_name("Even.rec"))
  d_odd_rec = k.call("env_find", k.mk_name("Odd.rec"))
  # Mutual Prop inductives restrict to small elim (Sort 0 -> rec_lp_len == 0)
  assert k.decl_field(d_even_rec, 12) == 0
  assert k.decl_field(d_odd_rec, 12) == 0
  assert k.decl_field(d_even_rec, 32) == 2  # num_motives == 2
  assert k.decl_field(d_even_rec, 36) == 3  # num_minors == 3 (2 + 1)
  assert k.decl_field(d_even_rec, 44) == 2  # num_rules for Even.rec == 2
  assert k.decl_field(d_odd_rec, 32) == 2   # num_motives == 2
  assert k.decl_field(d_odd_rec, 36) == 3   # num_minors == 3
  assert k.decl_field(d_odd_rec, 44) == 1   # num_rules for Odd.rec == 1
  # Both recursor types must type-check!
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_even_rec, 16))) >= 0
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_odd_rec, 16))) >= 0

  # 2. Mutual inductive in Type: Tree / Forest : Type
  n_tree = k.mk_name("Tree")
  n_forest = k.mk_name("Forest")
  n_node = k.mk_name("Tree.node")
  n_fnil = k.mk_name("Forest.nil")
  n_fcons = k.mk_name("Forest.cons")
  c_tree = k.call("expr_mk_const", n_tree, 0, 0)
  c_forest = k.call("expr_mk_const", n_forest, 0, 0)
  ty_node = k.call("expr_mk_forall", 0, c_forest, c_tree, 0)
  ty_fnil = c_forest
  ty_fcons = k.call("expr_mk_forall", 0, c_tree, k.call("expr_mk_forall", 0, c_forest, c_forest, 0), 0)
  ctors_tree = k.mk_aux_u32s([n_node, ty_node])
  ctors_forest = k.mk_aux_u32s([n_fnil, ty_fnil, n_fcons, ty_fcons])
  inds_tf = k.mk_aux_u32s([
      n_tree, type0, ctors_tree, 1,
      n_forest, type0, ctors_forest, 2,
  ])
  assert k.call("add_mutual_inductive", 0, 0, 0, inds_tf, 2, 1) == 1
  d_tree_rec = k.call("env_find", k.mk_name("Tree.rec"))
  d_forest_rec = k.call("env_find", k.mk_name("Forest.rec"))
  assert k.decl_field(d_tree_rec, 12) == 1   # large elim (fresh motive u)
  assert k.decl_field(d_forest_rec, 12) == 1
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_tree_rec, 16))) >= 0
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_forest_rec, 16))) >= 0

  # 3. Negative mutual positivity violation -> REJECTED + clean rollback!
  # MutBadA : Type, MutBadA.mk : MutBadB -> MutBadA
  # MutBadB : Type, MutBadB.mk : (MutBadA -> Prop) -> MutBadB   <-- NEGATIVE occurrence of MutBadA!
  n_ba = k.mk_name("MutBadA")
  n_bb = k.mk_name("MutBadB")
  n_ba_mk = k.mk_name("MutBadA.mk")
  n_bb_mk = k.mk_name("MutBadB.mk")
  c_ba = k.call("expr_mk_const", n_ba, 0, 0)
  c_bb = k.call("expr_mk_const", n_bb, 0, 0)
  ty_ba_mk = k.call("expr_mk_forall", 0, c_bb, c_ba, 0)
  ty_bb_mk = k.call("expr_mk_forall", 0, k.call("expr_mk_forall", 0, c_ba, prop, 0), c_bb, 0)
  ctors_ba = k.mk_aux_u32s([n_ba_mk, ty_ba_mk])
  ctors_bb = k.mk_aux_u32s([n_bb_mk, ty_bb_mk])
  inds_bad = k.mk_aux_u32s([
      n_ba, type0, ctors_ba, 1,
      n_bb, type0, ctors_bb, 1,
  ])
  assert k.call("add_mutual_inductive", 0, 0, 0, inds_bad, 2, 1) == 0
  assert k.call("get_error") == 9  # ERR_INVALID_IND
  for nm in ["MutBadA", "MutBadB", "MutBadA.mk", "MutBadB.mk", "MutBadA.rec", "MutBadB.rec"]:
    assert k.call("env_find", k.mk_name(nm)) == 0, f"Rollback missed {nm}!"
  k.call("clear_error")

  # 4. Mismatched param types across mutual block -> REJECTED + clean rollback
  n_mp1 = k.mk_name("MutP1")
  n_mp2 = k.mk_name("MutP2")
  ty_mp1 = k.call("expr_mk_forall", 0, type0, type0, 0)
  ty_mp2 = k.call("expr_mk_forall", 0, prop, type0, 0)
  inds_mp = k.mk_aux_u32s([
      n_mp1, ty_mp1, 0, 0,
      n_mp2, ty_mp2, 0, 0,
  ])
  assert k.call("add_mutual_inductive", 0, 0, 1, inds_mp, 2, 0) == 0
  assert k.call("get_error") == 9  # ERR_INVALID_IND
  assert k.call("env_find", n_mp1) == 0
  assert k.call("env_find", n_mp2) == 0
  k.call("clear_error")

  k.assert_canaries()
  print("PASS: test_mutual_inductives")


def test_subsingleton_elimination():
  k = KernelHarness()
  prop = k.call("expr_mk_sort", 0)
  lvl1 = k.call("level_mk_succ", 0)
  type0 = k.call("expr_mk_sort", lvl1)
  n_u = k.mk_name("u")
  l_u = k.call("level_mk_param", n_u)
  sort_u = k.call("expr_mk_sort", l_u)
  lp_u = k.mk_aux_u32s([n_u])
  lv_u = k.mk_aux_u32s([l_u])

  # 1. False : Prop (0 ctors) -> LARGE elimination (Sort u, rec_lp_len == 1)
  n_false = k.mk_name("False")
  assert k.call("add_inductive", n_false, 0, 0, 0, prop, 0, 0, 0) == 1
  d_false_rec = k.call("env_find", k.mk_name("False.rec"))
  assert d_false_rec > 0
  assert k.decl_field(d_false_rec, 12) == 1  # fresh motive level param -> Sort u
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_false_rec, 16))) >= 0

  # 2. Eq.{u} : (α : Sort u) -> α -> α -> Prop (1 ctor, 0 fields) -> LARGE elim (rec_lp_len == 2), k_rule == 1
  n_eq = k.mk_name("Eq")
  n_refl = k.mk_name("Eq.refl")
  c_eq_u = k.call("expr_mk_const", n_eq, lv_u, 1)
  ty_eq = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1), prop, 0), 0),
      0,
  )
  ty_refl = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_app",
                    k.call("expr_mk_app",
                           k.call("expr_mk_app", c_eq_u, k.call("expr_mk_bvar", 1)),
                           k.call("expr_mk_bvar", 0)),
                    k.call("expr_mk_bvar", 0)), 0),
      0,
  )
  ctors_eq = k.mk_aux_u32s([n_refl, ty_refl])
  assert k.call("add_inductive", n_eq, lp_u, 1, 2, ty_eq, ctors_eq, 1, 0) == 1
  d_eq_rec = k.call("env_find", k.mk_name("Eq.rec"))
  assert k.decl_field(d_eq_rec, 12) == 2  # [u_1, u] -> large elim
  assert k.decl_field(d_eq_rec, 48) == 1  # k_rule == 1
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_eq_rec, 16))) >= 0

  # 3. Acc.{u} : (α : Sort u) -> (r : α -> α -> Prop) -> α -> Prop
  #    Acc.intro : (α : Sort u) -> (r : α -> α -> Prop) -> (x : α) -> (∀ y : α, r y x -> Acc α r y) -> Acc α r x
  #    Field x : α is NOT Prop, but appears as index arg in return type; field h lives in Prop -> LARGE elim!
  n_acc = k.mk_name("Acc")
  n_acc_intro = k.mk_name("Acc.intro")
  c_acc_u = k.call("expr_mk_const", n_acc, lv_u, 1)
  rel_ty = k.call(
      "expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1), prop, 0),
      0,
  )
  ty_acc = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, rel_ty,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1), prop, 0), 0),
      0,
  )
  # Under α (2), r (1), x (0): h_ty = ∀ (y : α), r y x -> Acc α r y
  # Under α (3), r (2), x (1), y (0): r y x = App(App(bvar 2, bvar 0), bvar 1)
  # Under α (4), r (3), x (2), y (1), h_ryx (0): Acc α r y = App(App(App(c_acc_u, bvar 4), bvar 3), bvar 1)
  acc_y = k.call(
      "expr_mk_app",
      k.call("expr_mk_app", k.call("expr_mk_app", c_acc_u, k.call("expr_mk_bvar", 4)), k.call("expr_mk_bvar", 3)),
      k.call("expr_mk_bvar", 1),
  )
  ryx = k.call("expr_mk_app", k.call("expr_mk_app", k.call("expr_mk_bvar", 2), k.call("expr_mk_bvar", 0)), k.call("expr_mk_bvar", 1))
  h_ty = k.call(
      "expr_mk_forall", 0, k.call("expr_mk_bvar", 2),
      k.call("expr_mk_forall", 0, ryx, acc_y, 0),
      0,
  )
  # Return under α (3), r (2), x (1), h (0): Acc α r x
  acc_x = k.call(
      "expr_mk_app",
      k.call("expr_mk_app", k.call("expr_mk_app", c_acc_u, k.call("expr_mk_bvar", 3)), k.call("expr_mk_bvar", 2)),
      k.call("expr_mk_bvar", 1),
  )
  ty_acc_intro = k.call(
      "expr_mk_forall", 0, sort_u,
      k.call("expr_mk_forall", 0, rel_ty,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1),
                    k.call("expr_mk_forall", 0, h_ty, acc_x, 0), 0), 0),
      0,
  )
  ctors_acc = k.mk_aux_u32s([n_acc_intro, ty_acc_intro])
  assert k.call("add_inductive", n_acc, lp_u, 1, 2, ty_acc, ctors_acc, 1, 1) == 1
  d_acc_rec = k.call("env_find", k.mk_name("Acc.rec"))
  assert k.decl_field(d_acc_rec, 12) == 2  # [u_1, u] -> large elim!
  assert k.decl_field(d_acc_rec, 48) == 0  # k_rule == 0 (has fields)
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_acc_rec, 16))) >= 0

  # 4. Or : Prop -> Prop -> Prop (2 ctors) -> SMALL elimination (Sort 0, rec_lp_len == 0)
  n_or = k.mk_name("Or")
  n_inl = k.mk_name("Or.inl")
  n_inr = k.mk_name("Or.inr")
  c_or = k.call("expr_mk_const", n_or, 0, 0)
  ty_or = k.call("expr_mk_forall", 0, prop, k.call("expr_mk_forall", 0, prop, prop, 0), 0)
  or_ab = k.call("expr_mk_app", k.call("expr_mk_app", c_or, k.call("expr_mk_bvar", 2)), k.call("expr_mk_bvar", 1))
  ty_inl = k.call(
      "expr_mk_forall", 0, prop,
      k.call("expr_mk_forall", 0, prop,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 1), or_ab, 0), 0),
      0,
  )
  ty_inr = k.call(
      "expr_mk_forall", 0, prop,
      k.call("expr_mk_forall", 0, prop,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0), or_ab, 0), 0),
      0,
  )
  ctors_or = k.mk_aux_u32s([n_inl, ty_inl, n_inr, ty_inr])
  assert k.call("add_inductive", n_or, 0, 0, 2, ty_or, ctors_or, 2, 0) == 1
  d_or_rec = k.call("env_find", k.mk_name("Or.rec"))
  assert d_or_rec > 0
  assert k.decl_field(d_or_rec, 12) == 0  # small elim (Sort 0)
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_or_rec, 16))) >= 0

  # 5. Ex : (A : Type) -> Prop, Ex.intro : (A : Type) -> A -> Ex A
  #    Non-Prop field (a : A) does NOT appear as index arg -> SMALL elimination (Sort 0, rec_lp_len == 0)
  n_ex = k.mk_name("Ex")
  n_ex_intro = k.mk_name("Ex.intro")
  c_ex = k.call("expr_mk_const", n_ex, 0, 0)
  ty_ex = k.call("expr_mk_forall", 0, type0, prop, 0)
  ty_ex_intro = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_app", c_ex, k.call("expr_mk_bvar", 1)), 0),
      0,
  )
  ctors_ex = k.mk_aux_u32s([n_ex_intro, ty_ex_intro])
  assert k.call("add_inductive", n_ex, 0, 0, 1, ty_ex, ctors_ex, 1, 0) == 1
  d_ex_rec = k.call("env_find", k.mk_name("Ex.rec"))
  assert d_ex_rec > 0
  assert k.decl_field(d_ex_rec, 12) == 0  # small elim (Sort 0)
  assert k.call("ensure_sort", k.call("infer_type", k.decl_field(d_ex_rec, 16))) >= 0

  k.assert_canaries()
  print("PASS: test_subsingleton_elimination")


def test_deep_binders():
  k = KernelHarness()
  prop = k.call("expr_mk_sort", 0)
  lvl1 = k.call("level_mk_succ", 0)
  lvl2 = k.call("level_mk_succ", lvl1)
  type0 = k.call("expr_mk_sort", lvl1)
  type1 = k.call("expr_mk_sort", lvl2)

  # Axiom A : Type, a : A
  n_A = k.mk_name("A")
  n_a = k.mk_name("a")
  assert k.call("add_axiom", n_A, 0, 0, type0) == 1
  c_A = k.call("expr_mk_const", n_A, 0, 0)
  assert k.call("add_axiom", n_a, 0, 0, c_A) == 1
  c_a = k.call("expr_mk_const", n_a, 0, 0)

  DEPTH = 3000

  # 1. Deep Lam (3,000 nested lambdas returning outermost binder BVar(2999))
  e_lam = k.call("expr_mk_bvar", DEPTH - 1)
  for _ in range(DEPTH):
    e_lam = k.call("expr_mk_lam", 0, c_A, e_lam, 0)
  ty_lam = k.call("infer_type", e_lam)
  assert ty_lam > 0, f"Deep Lam failed err={k.call('get_error')}"
  # Type of deep Lam should be a ForallE (tag == 6)
  assert k.read_u32(0x00A00000 + (ty_lam << 5)) == 6

  # 2. Deep ForallE (3,000 nested pis ending in Prop -> Sort 0, and ending in Type 0 -> Sort 2)
  e_pi_prop = prop
  for _ in range(DEPTH):
    e_pi_prop = k.call("expr_mk_forall", 0, c_A, e_pi_prop, 0)
  ty_pi_prop = k.call("infer_type", e_pi_prop)
  assert ty_pi_prop > 0, f"Deep ForallE (Prop) failed err={k.call('get_error')}"
  assert k.call("is_def_eq", ty_pi_prop, type0) == 1

  e_pi_type = type0
  for _ in range(DEPTH):
    e_pi_type = k.call("expr_mk_forall", 0, c_A, e_pi_type, 0)
  ty_pi_type = k.call("infer_type", e_pi_type)
  assert ty_pi_type > 0, f"Deep ForallE (Type) failed err={k.call('get_error')}"
  assert k.call("is_def_eq", ty_pi_type, type1) == 1

  # 3. Deep LetE (3,000 nested lets: let x0 : A := a; let x1 : A := x0; ...; x_{2999})
  e_let = k.call("expr_mk_bvar", 0)
  for i in range(DEPTH - 1, -1, -1):
    val = c_a if i == 0 else k.call("expr_mk_bvar", 0)
    e_let = k.call("expr_mk_let", 0, c_A, val, e_let)
  ty_let = k.call("infer_type", e_let)
  assert ty_let > 0, f"Deep LetE failed err={k.call('get_error')}"
  assert k.call("is_def_eq", ty_let, c_A) == 1

  k.assert_canaries()
  print("PASS: test_deep_binders")


def test_nested_inductives():
  k = KernelHarness()
  lvl1 = k.call("level_mk_succ", 0)
  type0 = k.call("expr_mk_sort", lvl1)

  # 1. List : Type -> Type
  n_list = k.mk_name("List")
  n_nil = k.mk_name("List.nil")
  n_cons = k.mk_name("List.cons")
  c_list = k.call("expr_mk_const", n_list, 0, 0)
  ty_list = k.call("expr_mk_forall", 0, type0, type0, 0)
  ty_nil = k.call("expr_mk_forall", 0, type0, k.call("expr_mk_app", c_list, k.call("expr_mk_bvar", 0)), 0)
  ty_cons = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0),
             k.call("expr_mk_forall", 0, k.call("expr_mk_app", c_list, k.call("expr_mk_bvar", 1)),
                    k.call("expr_mk_app", c_list, k.call("expr_mk_bvar", 2)), 0), 0), 0,
  )
  ctors_list = k.mk_aux_u32s([n_nil, ty_nil, n_cons, ty_cons])
  assert k.call("add_inductive", n_list, 0, 0, 1, ty_list, ctors_list, 2, 1) == 1

  # 2. Array : Type -> Type | mk (toList : List α) : Array α
  n_arr = k.mk_name("Array")
  n_arr_mk = k.mk_name("Array.mk")
  c_arr = k.call("expr_mk_const", n_arr, 0, 0)
  ty_arr = k.call("expr_mk_forall", 0, type0, type0, 0)
  ty_arr_mk = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0, k.call("expr_mk_app", c_list, k.call("expr_mk_bvar", 0)),
             k.call("expr_mk_app", c_arr, k.call("expr_mk_bvar", 1)), 0), 0,
  )
  ctors_arr = k.mk_aux_u32s([n_arr_mk, ty_arr_mk])
  assert k.call("add_inductive", n_arr, 0, 0, 1, ty_arr, ctors_arr, 1, 0) == 1

  # 3. Nested inductive: Tree : Type | leaf : Tree | node (children : Array Tree) : Tree
  n_tree = k.mk_name("Tree")
  n_leaf = k.mk_name("Tree.leaf")
  n_node = k.mk_name("Tree.node")
  c_tree = k.call("expr_mk_const", n_tree, 0, 0)
  ty_node = k.call("expr_mk_forall", 0, k.call("expr_mk_app", c_arr, c_tree), c_tree, 0)
  ctors_tree = k.mk_aux_u32s([n_leaf, c_tree, n_node, ty_node])
  assert k.call("add_inductive", n_tree, 0, 0, 0, type0, ctors_tree, 2, 1) == 1

  # Verify Tree.rec, Tree.rec_1 (Array Tree), Tree.rec_2 (List Tree) exist and are well-typed
  for rname, exp_rules in [("Tree.rec", 2), ("Tree.rec_1", 1), ("Tree.rec_2", 2)]:
    d_rec = k.call("env_find", k.mk_name(rname))
    assert d_rec > 0, f"Missing nested recursor {rname}"
    assert k.decl_field(d_rec, 32) == 3, f"{rname} expected 3 motives"
    assert k.decl_field(d_rec, 36) == 5, f"{rname} expected 5 minors"
    assert k.decl_field(d_rec, 44) == exp_rules, f"{rname} expected {exp_rules} rules"
    rec_ty = k.decl_field(d_rec, 16)
    assert k.call("ensure_sort", k.call("infer_type", rec_ty)) >= 0, f"{rname} type ill-typed"

  # 4. Negative soundness test:
  #    Bad (α : Type) | mk : (α -> Type0_const) -> Bad α   (valid by itself)
  #    Evil : Type    | mk : Bad Evil -> Evil              (MUST be rejected: negative occurrence through Bad!)
  n_unit = k.mk_name("UnitT")
  assert k.call("add_axiom", n_unit, 0, 0, type0) == 1
  c_unit = k.call("expr_mk_const", n_unit, 0, 0)

  n_bad = k.mk_name("Bad")
  n_bad_mk = k.mk_name("Bad.mk")
  c_bad = k.call("expr_mk_const", n_bad, 0, 0)
  ty_bad = k.call("expr_mk_forall", 0, type0, type0, 0)
  ty_bad_mk = k.call(
      "expr_mk_forall", 0, type0,
      k.call("expr_mk_forall", 0,
             k.call("expr_mk_forall", 0, k.call("expr_mk_bvar", 0), c_unit, 0),
             k.call("expr_mk_app", c_bad, k.call("expr_mk_bvar", 1)), 0), 0,
  )
  ctors_bad = k.mk_aux_u32s([n_bad_mk, ty_bad_mk])
  assert k.call("add_inductive", n_bad, 0, 0, 1, ty_bad, ctors_bad, 1, 0) == 1

  n_evil = k.mk_name("Evil")
  n_evil_mk = k.mk_name("Evil.mk")
  c_evil = k.call("expr_mk_const", n_evil, 0, 0)
  ty_evil_mk = k.call("expr_mk_forall", 0, k.call("expr_mk_app", c_bad, c_evil), c_evil, 0)
  ctors_evil = k.mk_aux_u32s([n_evil_mk, ty_evil_mk])
  assert k.call("add_inductive", n_evil, 0, 0, 0, type0, ctors_evil, 1, 1) == 0
  assert k.call("get_error") == 9, f"Expected ERR_INVALID_IND (9), got {k.call('get_error')}"
  k.call("clear_error")
  assert k.call("env_find", n_evil) == 0, "Failed nested inductive was not rolled back!"
  assert k.call("env_find", k.mk_name("Evil.rec")) == 0

  k.assert_canaries()
  print("PASS: test_nested_inductives")


def test_fvar_cache_and_imax1():
  k = KernelHarness()
  lvl1 = k.call("level_mk_succ", 0)
  type0 = k.call("expr_mk_sort", lvl1)

  # 1. Sibling binders reusing the same FVar ID at the same lctx_sp with different types
  n_A = k.mk_name("A")
  n_B = k.mk_name("B")
  assert k.call("add_axiom", n_A, 0, 0, type0) == 1
  assert k.call("add_axiom", n_B, 0, 0, type0) == 1
  c_A = k.call("expr_mk_const", n_A, 0, 0)
  c_B = k.call("expr_mk_const", n_B, 0, 0)

  # (λ x : A => x) then (λ x : B => x) — both allocate FVar(1) at lctx_sp=1!
  lam_A = k.call("expr_mk_lam", 0, c_A, k.call("expr_mk_bvar", 0), 0)
  lam_B = k.call("expr_mk_lam", 0, c_B, k.call("expr_mk_bvar", 0), 0)
  ty_A = k.call("infer_type", lam_A)
  ty_B = k.call("infer_type", lam_B)
  assert k.call("is_def_eq", ty_A, k.call("expr_mk_forall", 0, c_A, c_A, 0)) == 1
  assert k.call("is_def_eq", ty_B, k.call("expr_mk_forall", 0, c_B, c_B, 0)) == 1
  assert k.call("is_def_eq", ty_A, ty_B) == 0

  # 2. imax(1, u) == u: (∀ _ : A, Sort u) has type Sort (succ u) / body Sort u
  n_u = k.mk_name("u")
  l_u = k.call("level_mk_param", n_u)
  sort_u = k.call("expr_mk_sort", l_u)
  # (∀ x : A, P) where P : Sort u has type Sort u (since A : Sort 1 and imax(1, u) == u)
  fa = k.call(
      "expr_mk_lam", 0, sort_u,
      k.call("expr_mk_forall", 0, c_A, k.call("expr_mk_bvar", 1), 0),
      0,
  )
  ty_fa = k.call("infer_type", fa)
  expected = k.call("expr_mk_forall", 0, sort_u, sort_u, 0)
  assert k.call("is_def_eq", ty_fa, expected) == 1, "Expected imax(1, u) == u"

  k.assert_canaries()
  print("PASS: test_fvar_cache_and_imax1")


def test_real_lean4_corpora():
  from harness.ndjson import pack_ndjson
  from harness.runner import KernelRunner

  root = Path(__file__).resolve().parent.parent
  wasm_bytes, _ = assemble()
  runner = KernelRunner(wasm_bytes=wasm_bytes, consume_fuel=False)

  # 1. Nat.add_succ.ndjson (19/19 with verify_recs=True)
  data, meta = pack_ndjson(root / "corpora" / "Nat.add_succ.ndjson", verify_recs=True)
  res = runner.check_binary(data)
  assert res.ok and res.canaries_ok, f"Nat.add_succ failed: {res}"
  assert meta["decl_count"] == 19

  # 2. Init.Prelude.ndjson (1837/1837 with verify_recs=True)
  data, meta = pack_ndjson(root / "corpora" / "Init.Prelude.ndjson", verify_recs=True)
  res = runner.check_binary(data)
  assert res.ok and res.canaries_ok, f"Init.Prelude failed: {res}"
  assert meta["decl_count"] == 1837

  # 3. Init.Core.ndjson (3477/3477 top-level / 3913 total decls with verify_recs=True)
  core_path = root / "corpora" / "Init.Core.ndjson"
  if core_path.is_file():
    data, meta = pack_ndjson(core_path, verify_recs=True)
    res = runner.check_binary(data)
    assert res.ok and res.canaries_ok, f"Init.Core failed: {res}"
    assert meta["decl_count"] == 3477

  # 4. Negative soundness test: ProjFromProp/export MUST be rejected with ERR_INVALID_PROJ (10)
  data, _ = pack_ndjson(root / "corpora" / "nanoda_lib" / "test_resources" / "ProjFromProp" / "export")
  res = runner.check_binary(data)
  assert not res.ok and res.err_code == 10 and res.canaries_ok, f"ProjFromProp unexpected result: {res}"

  print("PASS: test_real_lean4_corpora")


if __name__ == "__main__":
  test_env_and_sort()
  test_infer_type_core()
  test_decls_and_quot()
  test_inductives_and_proj()
  test_mutual_inductives()
  test_subsingleton_elimination()
  test_deep_binders()
  test_nested_inductives()
  test_fvar_cache_and_imax1()
  test_real_lean4_corpora()
  print("ALL TRACK 3 TESTS PASSED!")
