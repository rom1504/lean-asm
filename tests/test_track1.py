#!/usr/bin/env python3
"""Unit & stress tests for Track 1 (wat/01_core.wat)."""

import math
from pathlib import Path
import random
import struct
import sys
import time
import wasmtime

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from harness.build import assemble

EXTRA_EXPORTS = """
  (export "kernel_init" (func $kernel_init))
  (export "check_canaries" (func $check_canaries))
  (export "get_error" (func $get_error))
  (export "aux_alloc" (func $aux_alloc))
  (export "str_intern" (func $str_intern))
  (export "name_mk_str" (func $name_mk_str))
  (export "name_mk_num" (func $name_mk_num))
  (export "level_mk_succ" (func $level_mk_succ))
  (export "level_mk_max" (func $level_mk_max))
  (export "level_mk_imax" (func $level_mk_imax))
  (export "level_mk_param" (func $level_mk_param))
  (export "level_normalize" (func $level_normalize))
  (export "level_is_zero" (func $level_is_zero))
  (export "level_is_nonzero" (func $level_is_nonzero))
  (export "level_is_geq" (func $level_is_geq))
  (export "level_is_equiv" (func $level_is_equiv))
  (export "level_subst" (func $level_subst))
  (export "expr_mk_bvar" (func $expr_mk_bvar))
  (export "expr_mk_fvar" (func $expr_mk_fvar))
  (export "expr_mk_sort" (func $expr_mk_sort))
  (export "expr_mk_const" (func $expr_mk_const))
  (export "expr_mk_app" (func $expr_mk_app))
  (export "expr_mk_lam" (func $expr_mk_lam))
  (export "expr_mk_forall" (func $expr_mk_forall))
  (export "expr_mk_let" (func $expr_mk_let))
  (export "expr_mk_lit_nat" (func $expr_mk_lit_nat))
  (export "expr_mk_lit_nat_big" (func $expr_mk_lit_nat_big))
  (export "expr_mk_lit_str" (func $expr_mk_lit_str))
  (export "expr_mk_proj" (func $expr_mk_proj))
  (export "expr_mk_mdata" (func $expr_mk_mdata))
  (export "expr_instantiate1" (func $expr_instantiate1))
  (export "expr_instantiate_rev" (func $expr_instantiate_rev))
  (export "expr_abstract1" (func $expr_abstract1))
  (export "expr_lift_bvars" (func $expr_lift_bvars))
  (export "expr_subst_levels" (func $expr_subst_levels))
  (export "nat_is_zero" (func $nat_is_zero))
  (export "nat_succ" (func $nat_succ))
  (export "nat_pred" (func $nat_pred))
  (export "nat_add" (func $nat_add))
  (export "nat_sub" (func $nat_sub))
  (export "nat_mul" (func $nat_mul))
  (export "nat_div" (func $nat_div))
  (export "nat_mod" (func $nat_mod))
  (export "nat_pow" (func $nat_pow))
  (export "nat_gcd" (func $nat_gcd))
  (export "nat_beq" (func $nat_beq))
  (export "nat_ble" (func $nat_ble))
  (export "nat_land" (func $nat_land))
  (export "nat_lor" (func $nat_lor))
  (export "nat_xor" (func $nat_xor))
  (export "nat_shift_left" (func $nat_shift_left))
  (export "nat_shift_right" (func $nat_shift_right))
  (func (export "get_name_ht_mask") (result i32) (global.get $g_name_ht_mask))
  (func (export "get_level_ht_mask") (result i32) (global.get $g_level_ht_mask))
  (func (export "get_expr_ht_mask") (result i32) (global.get $g_expr_ht_mask))
  (func (export "get_env_ht_mask") (result i32) (global.get $g_env_ht_mask))
"""

SCRATCH_BASE = 0x40C00000


class Track1Env:
  def __init__(self):
    wasm_bytes, _ = assemble(["00_header.wat", "01_core.wat"], extra_wat=EXTRA_EXPORTS)
    cfg = wasmtime.Config()
    cfg.consume_fuel = True
    self.engine = wasmtime.Engine(cfg)
    self.module = wasmtime.Module(self.engine, wasm_bytes)
    self.store = wasmtime.Store(self.engine)
    self.store.set_fuel(10_000_000_000)
    self.inst = wasmtime.Instance(self.store, self.module, [])
    self.exp = self.inst.exports(self.store)
    self.mem = self.exp["memory"]
    self.call("kernel_init")

  def call(self, name, *args):
    return self.exp[name](self.store, *args)

  def fuel_used(self, fn):
    before = self.store.get_fuel()
    res = fn()
    after = self.store.get_fuel()
    return res, before - after

  def read_u32(self, addr):
    raw = self.mem.read(self.store, addr, addr + 4)
    return struct.unpack("<I", raw)[0]

  def write_u32(self, addr, val):
    self.mem.write(self.store, struct.pack("<I", val), addr)

  def intern_str(self, s: str) -> int:
    b = s.encode("utf-8")
    self.mem.write(self.store, b, SCRATCH_BASE)
    return self.call("str_intern", SCRATCH_BASE, len(b))

  def alloc_u32_list(self, vals):
    if not vals:
      return 0
    off = self.call("aux_alloc", len(vals))
    assert off != 0
    for i, v in enumerate(vals):
      self.write_u32(off + i * 4, v)
    return off

  def expr_field(self, eid, field_off):
    return self.read_u32(0x06800000 + (eid << 5) + field_off)

  def expr_lbr(self, eid):
    return self.expr_field(eid, 24)

  def expr_flags(self, eid):
    return self.expr_field(eid, 28)

  def mk_nat(self, val: int, scratch_off: int = SCRATCH_BASE) -> int:
    assert val >= 0
    if val < (1 << 64):
      return self.call("expr_mk_lit_nat", val & 0xFFFFFFFF, (val >> 32) & 0xFFFFFFFF)
    limbs = []
    tmp = val
    while tmp:
      limbs.append(tmp & 0xFFFFFFFF)
      tmp >>= 32
    for i, w in enumerate(limbs):
      self.write_u32(scratch_off + i * 4, w)
    return self.call("expr_mk_lit_nat_big", scratch_off, len(limbs))

  def read_nat(self, eid: int) -> int:
    assert eid >= 1, f"Expected valid LitNat ExprId, got {eid}"
    tag = self.expr_field(eid, 0)
    assert tag == 8, f"Expected LitNat tag=8, got {tag}"
    assert self.expr_lbr(eid) == 0
    assert self.expr_flags(eid) == 0
    a = self.expr_field(eid, 4)
    b = self.expr_field(eid, 8)
    c = self.expr_field(eid, 12)
    if c == 0:
      return a | (b << 32)
    assert c >= 3, f"Bignum must have c >= 3, got {c}"
    assert b == 0, f"Bignum must have b == 0, got {b}"
    assert 0x2E800000 <= a < 0x32800000, f"Bignum limbs_off out of Aux: {hex(a)}"
    val = 0
    top = 0
    for i in range(c):
      w = self.read_u32(a + i * 4)
      val |= w << (32 * i)
      top = w
    assert top != 0, f"Bignum top limb must be non-zero (c={c})"
    return val


def test_names(env: Track1Env):
  s1 = env.intern_str("Nat")
  s2 = env.intern_str("Nat")  # duplicate string content at different offset
  assert s1 != s2

  n1 = env.call("name_mk_str", 0, s1)
  n2 = env.call("name_mk_str", 0, s2)
  assert n1 >= 1
  assert n1 == n2, f"Expected duplicate string content to hash-cons: {n1} vs {n2}"

  s_add = env.intern_str("add")
  n_add1 = env.call("name_mk_str", n1, s_add)
  n_add2 = env.call("name_mk_str", n2, env.intern_str("add"))
  assert n_add1 == n_add2
  assert n_add1 != n1

  # Name.Num vs Name.Str("0")
  s_zero = env.intern_str("0")
  n_str0 = env.call("name_mk_str", n1, s_zero)
  n_num0 = env.call("name_mk_num", n1, 0)
  n_num0_b = env.call("name_mk_num", n1, 0)
  assert n_num0 == n_num0_b
  assert n_num0 != n_str0
  print("  [PASS] test_names")


def test_levels(env: Track1Env):
  zero = 0
  one = env.call("level_mk_succ", zero)
  two = env.call("level_mk_succ", one)
  three = env.call("level_mk_succ", two)
  assert one == env.call("level_mk_succ", zero)
  assert env.call("level_is_zero", zero) == 1
  assert env.call("level_is_zero", one) == 0
  assert env.call("level_is_nonzero", zero) == 0
  assert env.call("level_is_nonzero", one) == 1

  nu = env.call("name_mk_str", 0, env.intern_str("u"))
  nv = env.call("name_mk_str", 0, env.intern_str("v"))
  nw = env.call("name_mk_str", 0, env.intern_str("w"))
  u = env.call("level_mk_param", nu)
  v = env.call("level_mk_param", nv)
  w = env.call("level_mk_param", nw)
  assert u == env.call("level_mk_param", nu)
  assert u != v
  assert env.call("level_is_nonzero", u) == 0

  # max algebraic rules
  assert env.call("level_mk_max", zero, u) == u
  assert env.call("level_mk_max", u, zero) == u
  assert env.call("level_mk_max", u, u) == u
  assert env.call("level_mk_max", one, two) == two
  assert env.call("level_mk_max", three, one) == three

  su = env.call("level_mk_succ", u)
  sv = env.call("level_mk_succ", v)
  max_uv = env.call("level_mk_max", u, v)
  assert env.call("level_mk_max", su, sv) == env.call("level_mk_succ", max_uv)
  assert env.call("level_is_nonzero", env.call("level_mk_max", u, one)) == 1
  assert env.call("level_is_nonzero", max_uv) == 0

  # imax algebraic rules
  assert env.call("level_mk_imax", u, zero) == zero
  assert env.call("level_mk_imax", u, one) == env.call("level_mk_max", u, one)
  assert env.call("level_mk_imax", u, sv) == env.call("level_mk_max", u, sv)
  assert env.call("level_mk_imax", zero, v) == v
  assert env.call("level_mk_imax", u, u) == u
  imax_uv = env.call("level_mk_imax", u, v)
  assert env.call("level_is_nonzero", imax_uv) == 0
  assert env.call("level_mk_imax", u, env.call("level_mk_max", v, one)) == env.call(
      "level_mk_max", u, env.call("level_mk_max", v, one)
  )

  # is_geq & is_equiv
  assert env.call("level_is_geq", u, zero) == 1
  assert env.call("level_is_geq", zero, zero) == 1
  assert env.call("level_is_geq", zero, one) == 0
  assert env.call("level_is_geq", three, two) == 1
  assert env.call("level_is_geq", two, three) == 0
  assert env.call("level_is_geq", su, u) == 1
  assert env.call("level_is_geq", u, su) == 0
  assert env.call("level_is_geq", u, v) == 0
  assert env.call("level_is_geq", max_uv, u) == 1
  assert env.call("level_is_geq", max_uv, v) == 1
  assert env.call("level_is_geq", env.call("level_mk_max", v, u), max_uv) == 1
  assert env.call("level_is_equiv", env.call("level_mk_max", u, v), env.call("level_mk_max", v, u)) == 1

  # Associativity of max
  lhs_assoc = env.call("level_mk_max", env.call("level_mk_max", u, v), w)
  rhs_assoc = env.call("level_mk_max", u, env.call("level_mk_max", v, w))
  assert env.call("level_is_equiv", lhs_assoc, rhs_assoc) == 1

  # succ(max(u, v)) >= succ(u)
  assert env.call("level_is_geq", env.call("level_mk_succ", max_uv), su) == 1
  assert env.call("level_is_geq", max_uv, imax_uv) == 1
  assert env.call("level_is_geq", imax_uv, v) == 1
  assert env.call("level_is_geq", imax_uv, u) == 0
  assert env.call("level_is_geq", env.call("level_mk_imax", su, sv), imax_uv) == 1

  # normalize: imax(u, max(v, w)) == max(imax(u, v), imax(u, w))
  im_max = env.call("level_mk_imax", u, env.call("level_mk_max", v, w))
  dist = env.call("level_mk_max", env.call("level_mk_imax", u, v), env.call("level_mk_imax", u, w))
  assert env.call("level_is_equiv", im_max, dist) == 1

  # level_subst
  params_off = env.alloc_u32_list([nu, nv])
  args_off = env.alloc_u32_list([two, zero])
  assert env.call("level_subst", imax_uv, params_off, args_off, 2) == zero
  assert env.call("level_subst", max_uv, params_off, args_off, 2) == two

  args_off2 = env.alloc_u32_list([one, two])
  assert env.call("level_subst", imax_uv, params_off, args_off2, 2) == two
  assert env.call("level_subst", env.call("level_mk_succ", u), params_off, args_off2, 2) == two
  print("  [PASS] test_levels")


def test_exprs_and_hash_consing(env: Track1Env):
  hits_before = env.read_u32(0x10)
  misses_before = env.read_u32(0x14)

  b0 = env.call("expr_mk_bvar", 0)
  b0_dup = env.call("expr_mk_bvar", 0)
  b1 = env.call("expr_mk_bvar", 1)
  assert b0 == b0_dup and b0 != b1
  assert env.expr_lbr(b0) == 1 and env.expr_flags(b0) == 0
  assert env.expr_lbr(b1) == 2 and env.expr_flags(b1) == 0

  fv1 = env.call("expr_mk_fvar", 1)
  fv2 = env.call("expr_mk_fvar", 2)
  assert fv1 == env.call("expr_mk_fvar", 1) and fv1 != fv2
  assert env.expr_lbr(fv1) == 0 and env.expr_flags(fv1) == 1

  prop = env.call("expr_mk_sort", 0)
  type0 = env.call("expr_mk_sort", env.call("level_mk_succ", 0))
  assert prop == env.call("expr_mk_sort", 0) and prop != type0
  assert env.expr_lbr(prop) == 0 and env.expr_flags(prop) == 0

  # Const hash-consing across different Aux offsets
  n_list = env.call("name_mk_str", 0, env.intern_str("List"))
  nu = env.call("name_mk_str", 0, env.intern_str("u"))
  u = env.call("level_mk_param", nu)
  off1 = env.alloc_u32_list([u])
  off2 = env.alloc_u32_list([u])
  assert off1 != off2
  c1 = env.call("expr_mk_const", n_list, off1, 1)
  c2 = env.call("expr_mk_const", n_list, off2, 1)
  assert c1 == c2, "Const with identical level list at different aux offsets must hash-cons"
  assert env.expr_lbr(c1) == 0 and env.expr_flags(c1) == 0

  # App
  app1 = env.call("expr_mk_app", c1, b1)
  assert env.expr_lbr(app1) == 2 and env.expr_flags(app1) == 0
  app_fv = env.call("expr_mk_app", app1, fv1)
  assert env.expr_lbr(app_fv) == 2 and env.expr_flags(app_fv) == 1

  # Lam / ForallE / LetE loose_bvar_range decrements body's lbr by 1
  nx = env.call("name_mk_str", 0, env.intern_str("x"))
  lam1 = env.call("expr_mk_lam", nx, prop, b0, 0)
  assert env.expr_lbr(lam1) == 0 and env.expr_flags(lam1) == 0
  lam2 = env.call("expr_mk_lam", nx, prop, app_fv, 0)
  assert env.expr_lbr(lam2) == 1 and env.expr_flags(lam2) == 1

  fa1 = env.call("expr_mk_forall", nx, prop, b1, 0)
  assert env.expr_lbr(fa1) == 1 and env.expr_flags(fa1) == 0

  let1 = env.call("expr_mk_let", nx, prop, fv1, b1)
  assert env.expr_lbr(let1) == 1 and env.expr_flags(let1) == 1

  # LitNat & LitStr
  ln1 = env.call("expr_mk_lit_nat", 42, 0)
  ln2 = env.call("expr_mk_lit_nat", 42, 0)
  assert ln1 == ln2 and env.expr_lbr(ln1) == 0

  ls1 = env.call("expr_mk_lit_str", env.intern_str("hello"))
  ls2 = env.call("expr_mk_lit_str", env.intern_str("hello"))
  ls3 = env.call("expr_mk_lit_str", env.intern_str("world"))
  assert ls1 == ls2 and ls1 != ls3

  # Proj & MData
  n_prod = env.call("name_mk_str", 0, env.intern_str("Prod"))
  p1 = env.call("expr_mk_proj", n_prod, 0, app_fv)
  assert env.expr_lbr(p1) == 2 and env.expr_flags(p1) == 1
  m1 = env.call("expr_mk_mdata", p1)
  assert env.expr_lbr(m1) == 2 and env.expr_flags(m1) == 1

  hits_after = env.read_u32(0x10)
  misses_after = env.read_u32(0x14)
  assert hits_after > hits_before, "Expected Expr HT hits"
  assert misses_after > misses_before, "Expected Expr HT misses"
  print(f"  [PASS] test_exprs_and_hash_consing (hits={hits_after - hits_before}, misses={misses_after - misses_before})")


def test_subst_ops(env: Track1Env):
  b0 = env.call("expr_mk_bvar", 0)
  b1 = env.call("expr_mk_bvar", 1)
  b2 = env.call("expr_mk_bvar", 2)
  b3 = env.call("expr_mk_bvar", 3)
  prop = env.call("expr_mk_sort", 0)
  fv1 = env.call("expr_mk_fvar", 1)
  fv2 = env.call("expr_mk_fvar", 2)
  nx = env.call("name_mk_str", 0, env.intern_str("x"))
  n_f = env.call("name_mk_str", 0, env.intern_str("f"))
  cf = env.call("expr_mk_const", n_f, 0, 0)

  # 1. expr_instantiate1: O(1) fast path on closed term
  closed_lam = env.call("expr_mk_lam", nx, prop, b0, 0)
  res, fuel_closed = env.fuel_used(lambda: env.call("expr_instantiate1", closed_lam, cf))
  assert res == closed_lam
  assert fuel_closed < 100, f"Closed instantiate1 should be O(1), used {fuel_closed} fuel"

  # Basic instantiate1: (BVar 0) (BVar 1) [0 := cf] => cf (BVar 0)
  e = env.call("expr_mk_app", b0, b1)
  r = env.call("expr_instantiate1", e, cf)
  assert r == env.call("expr_mk_app", cf, b0)

  # Under binder with open subst (BVar 0):
  # (\x. BVar 1 BVar 0) [0 := BVar 0] => (\x. BVar 1 BVar 0)
  # Wait: BVar 1 under 1 binder refers to outer BVar 0; lifting subst=BVar 0 by depth=1 gives BVar 1!
  e_lam = env.call("expr_mk_lam", nx, prop, env.call("expr_mk_app", b1, b0), 0)
  r_lam = env.call("expr_instantiate1", e_lam, b0)
  assert r_lam == e_lam

  # (\x. BVar 2 BVar 1 BVar 0) [0 := cf] => (\x. BVar 1 cf BVar 0)
  body = env.call("expr_mk_app", env.call("expr_mk_app", b2, b1), b0)
  e_lam2 = env.call("expr_mk_lam", nx, prop, body, 0)
  expected_body = env.call("expr_mk_app", env.call("expr_mk_app", b1, cf), b0)
  assert env.call("expr_instantiate1", e_lam2, cf) == env.call("expr_mk_lam", nx, prop, expected_body, 0)

  # 2. expr_instantiate_rev: args = [a, b, c] -> BVar(0)=c, BVar(1)=b, BVar(2)=a, BVar(3)->BVar(0)
  na = env.call("expr_mk_lit_nat", 10, 0)
  nb = env.call("expr_mk_lit_nat", 20, 0)
  nc = env.call("expr_mk_lit_nat", 30, 0)
  args_off = env.alloc_u32_list([na, nb, nc])
  t = env.call("expr_mk_app", env.call("expr_mk_app", b2, b1), env.call("expr_mk_app", b0, b3))
  r_rev = env.call("expr_instantiate_rev", t, args_off, 3)
  exp_rev = env.call("expr_mk_app", env.call("expr_mk_app", na, nb), env.call("expr_mk_app", nc, b0))
  assert r_rev == exp_rev

  # 3. expr_abstract1: O(1) fast path when has_fvar == 0
  res_abs, fuel_abs = env.fuel_used(lambda: env.call("expr_abstract1", closed_lam, 1))
  assert res_abs == closed_lam
  assert fuel_abs < 100

  # Abstract fv1 under a binder, keep fv2 untouched
  t_fv = env.call("expr_mk_lam", nx, prop, env.call("expr_mk_app", env.call("expr_mk_app", fv1, fv2), b0), 0)
  abs_fv = env.call("expr_abstract1", t_fv, 1)
  exp_abs = env.call("expr_mk_lam", nx, prop, env.call("expr_mk_app", env.call("expr_mk_app", b1, fv2), b0), 0)
  assert abs_fv == exp_abs
  # Roundtrip: instantiate1(abstract1(t_fv, 1), fv1) == t_fv
  assert env.call("expr_instantiate1", abs_fv, fv1) == t_fv

  # 4. expr_lift_bvars
  res_lift, fuel_lift = env.fuel_used(lambda: env.call("expr_lift_bvars", closed_lam, 0, 5))
  assert res_lift == closed_lam and fuel_lift < 100
  e_l = env.call("expr_mk_app", b0, b2)
  assert env.call("expr_lift_bvars", e_l, 1, 3) == env.call("expr_mk_app", b0, env.call("expr_mk_bvar", 5))
  assert env.call("expr_lift_bvars", e_l, 0, 2) == env.call("expr_mk_app", b2, env.call("expr_mk_bvar", 4))

  # 5. expr_subst_levels
  nu = env.call("name_mk_str", 0, env.intern_str("u"))
  nv = env.call("name_mk_str", 0, env.intern_str("v"))
  lu = env.call("level_mk_param", nu)
  lv = env.call("level_mk_param", nv)
  l1 = env.call("level_mk_succ", 0)
  l2 = env.call("level_mk_succ", l1)
  s_u = env.call("expr_mk_sort", lu)
  c_uv = env.call("expr_mk_const", n_f, env.alloc_u32_list([lu, lv]), 2)
  e_lvl = env.call("expr_mk_lam", nx, s_u, env.call("expr_mk_app", c_uv, b0), 0)

  p_off = env.alloc_u32_list([nu, nv])
  a_off = env.alloc_u32_list([l1, l2])
  e_sub = env.call("expr_subst_levels", e_lvl, p_off, a_off, 2)
  exp_sub = env.call(
      "expr_mk_lam",
      nx,
      env.call("expr_mk_sort", l1),
      env.call("expr_mk_app", env.call("expr_mk_const", n_f, env.alloc_u32_list([l1, l2]), 2), b0),
      0,
  )
  assert e_sub == exp_sub
  print(f"  [PASS] test_subst_ops (closed_inst_fuel={fuel_closed}, no_fvar_abs_fuel={fuel_abs}, noop_lift_fuel={fuel_lift})")


def test_dag_depth_30(env: Track1Env):
  """Depth-30 shared binary DAG: 2^30 tree nodes, 30 DAG nodes. Must finish in ms!"""
  b0 = env.call("expr_mk_bvar", 0)
  fv1 = env.call("expr_mk_fvar", 1)
  nu = env.call("name_mk_str", 0, env.intern_str("u"))
  lu = env.call("level_mk_param", nu)
  l1 = env.call("level_mk_succ", 0)
  sort_u = env.call("expr_mk_sort", lu)

  # Build DAG with BVar(0), FVar(1), Sort(u) at leaves
  leaf = env.call("expr_mk_app", env.call("expr_mk_app", b0, fv1), sort_u)
  cur = leaf
  for _ in range(30):
    cur = env.call("expr_mk_app", cur, cur)

  # 1. instantiate1 on depth-30 DAG
  subst = env.call("expr_mk_lit_nat", 777, 0)
  t0 = time.perf_counter()
  res_inst, fuel_inst = env.fuel_used(lambda: env.call("expr_instantiate1", cur, subst))
  dt_inst = (time.perf_counter() - t0) * 1000

  # Verify result structurally equals independently built DAG
  exp_leaf = env.call("expr_mk_app", env.call("expr_mk_app", subst, fv1), sort_u)
  exp_cur = exp_leaf
  for _ in range(30):
    exp_cur = env.call("expr_mk_app", exp_cur, exp_cur)
  assert res_inst == exp_cur
  assert dt_inst < 100.0, f"Depth-30 DAG instantiate1 took too long: {dt_inst:.2f}ms"

  # 2. lift_bvars on depth-30 DAG
  t0 = time.perf_counter()
  res_lift, fuel_lift = env.fuel_used(lambda: env.call("expr_lift_bvars", cur, 0, 5))
  dt_lift = (time.perf_counter() - t0) * 1000
  exp_lift_leaf = env.call("expr_mk_app", env.call("expr_mk_app", env.call("expr_mk_bvar", 5), fv1), sort_u)
  exp_lift = exp_lift_leaf
  for _ in range(30):
    exp_lift = env.call("expr_mk_app", exp_lift, exp_lift)
  assert res_lift == exp_lift
  assert dt_lift < 100.0

  # 3. abstract1 on depth-30 DAG
  t0 = time.perf_counter()
  res_abs, fuel_abs = env.fuel_used(lambda: env.call("expr_abstract1", cur, 1))
  dt_abs = (time.perf_counter() - t0) * 1000
  exp_abs_leaf = env.call("expr_mk_app", env.call("expr_mk_app", b0, b0), sort_u)
  exp_abs = exp_abs_leaf
  for _ in range(30):
    exp_abs = env.call("expr_mk_app", exp_abs, exp_abs)
  assert res_abs == exp_abs
  assert dt_abs < 100.0

  # 4. subst_levels on depth-30 DAG
  p_off = env.alloc_u32_list([nu])
  a_off = env.alloc_u32_list([l1])
  t0 = time.perf_counter()
  res_lvl, fuel_lvl = env.fuel_used(lambda: env.call("expr_subst_levels", cur, p_off, a_off, 1))
  dt_lvl = (time.perf_counter() - t0) * 1000
  exp_lvl_leaf = env.call("expr_mk_app", env.call("expr_mk_app", b0, fv1), env.call("expr_mk_sort", l1))
  exp_lvl = exp_lvl_leaf
  for _ in range(30):
    exp_lvl = env.call("expr_mk_app", exp_lvl, exp_lvl)
  assert res_lvl == exp_lvl
  assert dt_lvl < 100.0

  print(
      f"  [PASS] test_dag_depth_30: "
      f"inst={dt_inst:.2f}ms ({fuel_inst} fuel), "
      f"lift={dt_lift:.2f}ms ({fuel_lift} fuel), "
      f"abs={dt_abs:.2f}ms ({fuel_abs} fuel), "
      f"lvl={dt_lvl:.2f}ms ({fuel_lvl} fuel)"
  )


def test_deep_chain(env: Track1Env):
  """Depth-5000 linear chain to verify iterative Work Stack A avoids call-stack overflow."""
  b0 = env.call("expr_mk_bvar", 0)
  cf = env.call("expr_mk_const", env.call("name_mk_str", 0, env.intern_str("f")), 0, 0)
  cur = b0
  for _ in range(5000):
    cur = env.call("expr_mk_app", cf, cur)

  subst = env.call("expr_mk_lit_nat", 99, 0)
  res, fuel = env.fuel_used(lambda: env.call("expr_instantiate1", cur, subst))
  assert res != 0
  assert env.expr_lbr(res) == 0
  print(f"  [PASS] test_deep_chain (depth=5000, fuel={fuel})")


def test_bignum_hash_consing(env: Track1Env):
  # Leading zero limbs must normalize to inline 64-bit
  for i, w in enumerate([0, 0, 0, 0]):
    env.write_u32(SCRATCH_BASE + i * 4, w)
  z_big = env.call("expr_mk_lit_nat_big", SCRATCH_BASE, 4)
  z_inl = env.call("expr_mk_lit_nat", 0, 0)
  assert z_big == z_inl and env.expr_field(z_big, 12) == 0

  for i, w in enumerate([42, 0, 0, 0]):
    env.write_u32(SCRATCH_BASE + i * 4, w)
  e42_big = env.call("expr_mk_lit_nat_big", SCRATCH_BASE, 4)
  assert e42_big == env.call("expr_mk_lit_nat", 42, 0) and env.expr_field(e42_big, 12) == 0

  for i, w in enumerate([0xDEADBEEF, 0xCAFEBABE, 0, 0]):
    env.write_u32(SCRATCH_BASE + i * 4, w)
  e64_big = env.call("expr_mk_lit_nat_big", SCRATCH_BASE, 4)
  assert e64_big == env.call("expr_mk_lit_nat", 0xDEADBEEF, 0xCAFEBABE)
  assert env.expr_field(e64_big, 12) == 0

  # Bignum (>= 2^64) at different memory locations must hash-cons to identical ExprId
  val = (1 << 200) + 0x123456789ABCDEF0123456789ABCDEF
  b1 = env.mk_nat(val, SCRATCH_BASE)
  b2 = env.mk_nat(val, SCRATCH_BASE + 512)
  assert b1 == b2, f"Bignums at different scratch offsets must hash-cons: {b1} vs {b2}"
  assert env.read_nat(b1) == val

  # Also test with trailing zero limbs and Aux-allocated limbs
  limbs = []
  t = val
  while t:
    limbs.append(t & 0xFFFFFFFF)
    t >>= 32
  aux_off = env.alloc_u32_list(limbs + [0, 0])
  b3 = env.call("expr_mk_lit_nat_big", aux_off, len(limbs) + 2)
  assert b3 == b1

  # Distinct bignums must get distinct ExprIds
  b4 = env.mk_nat(val + 1, SCRATCH_BASE + 1024)
  assert b4 != b1 and env.read_nat(b4) == val + 1
  print("  [PASS] test_bignum_hash_consing")


def test_nat_arithmetic(env: Track1Env):
  vals = [
      0,
      1,
      2,
      3,
      7,
      42,
      (1 << 32) - 1,
      1 << 32,
      (1 << 32) + 1,
      (1 << 63) - 1,
      1 << 63,
      (1 << 64) - 2,
      (1 << 64) - 1,
      1 << 64,
      (1 << 64) + 1,
      (1 << 96) - 1,
      1 << 96,
      (1 << 128) - 1,
      1 << 128,
      (1 << 128) + 0x123456789ABCDEF,
      (1 << 192) - 123456789,
      (1 << 255) + 0xDEADBEEFCAFEBABE0123456789ABCDEF,
      (1 << 256) - 1,
      3 ** 160,
      # Knuth Algorithm D stress values (add-back & qhat == 2^32 cases)
      0x7FFFFFFF800000000000000000000000,
      0x80000000FFFFFFFF,
      0xFFFFFFFF000000000000000000000001,
      0xFFFFFFFFFFFFFFFF0000000000000001,
  ]
  eids = [env.mk_nat(v) for v in vals]

  # Unary ops: is_zero, succ, pred
  for v, e in zip(vals, eids):
    assert env.call("nat_is_zero", e) == (1 if v == 0 else 0)
    assert env.read_nat(env.call("nat_succ", e)) == v + 1
    assert env.read_nat(env.call("nat_pred", e)) == (0 if v == 0 else v - 1)
    # Roundtrip succ/pred across boundaries
    assert env.call("nat_pred", env.call("nat_succ", e)) == e

  # Binary ops on full Cartesian product
  for v1, e1 in zip(vals, eids):
    for v2, e2 in zip(vals, eids):
      assert env.call("nat_beq", e1, e2) == (1 if v1 == v2 else 0)
      assert env.call("nat_ble", e1, e2) == (1 if v1 <= v2 else 0)
      assert env.read_nat(env.call("nat_add", e1, e2)) == v1 + v2
      assert env.read_nat(env.call("nat_sub", e1, e2)) == max(0, v1 - v2)
      assert env.read_nat(env.call("nat_mul", e1, e2)) == v1 * v2

      exp_div = 0 if v2 == 0 else v1 // v2
      exp_mod = v1 if v2 == 0 else v1 % v2
      got_div = env.read_nat(env.call("nat_div", e1, e2))
      got_mod = env.read_nat(env.call("nat_mod", e1, e2))
      assert got_div == exp_div, f"div({hex(v1)}, {hex(v2)}): got {hex(got_div)}, exp {hex(exp_div)}"
      assert got_mod == exp_mod, f"mod({hex(v1)}, {hex(v2)}): got {hex(got_mod)}, exp {hex(exp_mod)}"

      assert env.read_nat(env.call("nat_land", e1, e2)) == (v1 & v2)
      assert env.read_nat(env.call("nat_lor", e1, e2)) == (v1 | v2)
      assert env.read_nat(env.call("nat_xor", e1, e2)) == (v1 ^ v2)

  # GCD tests (including 0, small, 64-bit, 128-bit, 256-bit, Fibonacci, shared factors)
  gcd_pairs = [
      (0, 0),
      (0, 42),
      (42, 0),
      (0, (1 << 200) + 7),
      ((1 << 200) + 7, 0),
      (48, 18),
      ((1 << 64) - 1, (1 << 32) - 1),
      ((1 << 128) - 1, (1 << 96) - 1),
      ((1 << 256) - 1, (1 << 192) - 1),
      (3 ** 160, 3 ** 95 * 7 ** 30),
      (1234567890123456789012345678901234567890 * 98765432109876543210987654321,
       1234567890123456789012345678901234567890 * 11111111111111111111111111111),
  ]
  # Add large Fibonacci pair (worst case for Euclidean algorithm)
  fa, fb = 1, 1
  for _ in range(360):
    fa, fb = fb, fa + fb
  gcd_pairs.append((fb, fa))
  for v1, v2 in gcd_pairs:
    g = env.read_nat(env.call("nat_gcd", env.mk_nat(v1), env.mk_nat(v2)))
    assert g == math.gcd(v1, v2), f"gcd({v1}, {v2}): got {g}, exp {math.gcd(v1, v2)}"

  # Pow tests + guards
  pow_cases = [
      (0, 0),
      (0, 1),
      (0, 65536),
      (1, 0),
      (1, 65536),
      (2, 0),
      (2, 1),
      (2, 63),
      (2, 64),
      (2, 128),
      (2, 256),
      (2, 1024),
      (3, 100),
      (10, 77),
      ((1 << 64) - 1, 4),
      ((1 << 128) + 7, 3),
  ]
  for base, exp in pow_cases:
    r = env.call("nat_pow", env.mk_nat(base), env.mk_nat(exp))
    assert env.read_nat(r) == pow(base, exp), f"pow({base}, {exp}) mismatch"
  # Pow guards: exp > 65536 or result > 256 limbs -> returns 0
  assert env.call("nat_pow", env.mk_nat(2), env.mk_nat(65537)) == 0
  assert env.call("nat_pow", env.mk_nat(2), env.mk_nat(1 << 64)) == 0
  assert env.call("nat_pow", env.mk_nat(2), env.mk_nat(8193)) == 0  # > 256*32 = 8192 bits

  # Shift left & shift right tests + guards
  shift_vals = [0, 1, 0x8000000000000001, (1 << 64) - 1, (1 << 128) + 0xABCDEF0123456789, (1 << 256) - 1]
  shifts = [0, 1, 7, 31, 32, 33, 63, 64, 65, 96, 127, 128, 255, 256, 300]
  for v in shift_vals:
    ev = env.mk_nat(v)
    for sh in shifts:
      esh = env.mk_nat(sh)
      assert env.read_nat(env.call("nat_shift_left", ev, esh)) == (v << sh)
      assert env.read_nat(env.call("nat_shift_right", ev, esh)) == (v >> sh)
    # Huge shift_right -> 0
    assert env.read_nat(env.call("nat_shift_right", ev, env.mk_nat(1 << 64))) == 0
    assert env.read_nat(env.call("nat_shift_right", ev, env.mk_nat(1 << 100))) == 0
  # Shift left boundary (4096 ok, > 4096 returns 0)
  assert env.read_nat(env.call("nat_shift_left", env.mk_nat(1), env.mk_nat(4096))) == (1 << 4096)
  assert env.call("nat_shift_left", env.mk_nat(1), env.mk_nat(4097)) == 0
  assert env.call("nat_shift_left", env.mk_nat(1), env.mk_nat(1 << 64)) == 0

  # Randomized 256-bit div/mod/mul/add/sub/gcd fuzz (deterministic seed)
  rng = random.Random(20261204)
  for _ in range(100):
    bits1 = rng.choice([32, 64, 96, 128, 192, 256])
    bits2 = rng.choice([16, 32, 64, 96, 128, 192, 256])
    a = rng.getrandbits(bits1)
    b = rng.getrandbits(bits2)
    ea, eb = env.mk_nat(a), env.mk_nat(b)
    assert env.read_nat(env.call("nat_add", ea, eb)) == a + b
    assert env.read_nat(env.call("nat_sub", ea, eb)) == max(0, a - b)
    assert env.read_nat(env.call("nat_mul", ea, eb)) == a * b
    if b > 0:
      assert env.read_nat(env.call("nat_div", ea, eb)) == a // b
      assert env.read_nat(env.call("nat_mod", ea, eb)) == a % b
    assert env.read_nat(env.call("nat_gcd", ea, eb)) == math.gcd(a, b)

  # Fuel benchmarks for inline vs 256-bit bignum ops
  e_small1 = env.mk_nat(123456789)
  e_small2 = env.mk_nat(987654321)
  e_big1 = env.mk_nat((1 << 255) + 0x123456789ABCDEF0123456789ABCDEF)
  e_big2 = env.mk_nat((1 << 127) + 0xFEDCBA987654321)
  _, fuel_add64 = env.fuel_used(lambda: env.call("nat_add", e_small1, e_small2))
  _, fuel_mul256 = env.fuel_used(lambda: env.call("nat_mul", e_big1, e_big2))
  _, fuel_div256 = env.fuel_used(lambda: env.call("nat_div", e_big1, e_big2))
  _, fuel_gcd256 = env.fuel_used(lambda: env.call("nat_gcd", e_big1, e_big2))
  _, fuel_pow256 = env.fuel_used(lambda: env.call("nat_pow", env.mk_nat(3), env.mk_nat(160)))
  print(
      f"  [PASS] test_nat_arithmetic ("
      f"add64={fuel_add64} fuel, mul256={fuel_mul256} fuel, "
      f"div256={fuel_div256} fuel, gcd256={fuel_gcd256} fuel, pow_3_160={fuel_pow256} fuel)"
  )


def test_dynamic_ht_rehash(env: Track1Env):
  """Insert >140,000 distinct Exprs (plus >33k Names & Levels) to trigger dynamic HT doubling."""
  env.call("kernel_init")
  assert env.call("get_name_ht_mask") == 0xFFFF
  assert env.call("get_level_ht_mask") == 0xFFFF
  assert env.call("get_expr_ht_mask") == 0x3FFFF
  assert env.call("get_env_ht_mask") == 0xFFFF

  # 1. Trigger Name HT rehash (65,536 -> 131,072 slots)
  n_names = 35_000
  name_ids = [env.call("name_mk_num", 0, i) for i in range(n_names)]
  assert env.call("get_name_ht_mask") == 0x1FFFF, f"Expected Name HT mask 0x1FFFF, got {hex(env.call('get_name_ht_mask'))}"
  for i in range(n_names):
    got = env.call("name_mk_num", 0, i)
    assert got == name_ids[i], f"Name rehash mismatch at {i}: got {got}, expected {name_ids[i]}"

  # 2. Trigger Level HT rehash (65,536 -> 131,072 slots)
  n_levels = 35_000
  level_ids = [env.call("level_mk_param", name_ids[i]) for i in range(n_levels)]
  assert env.call("get_level_ht_mask") == 0x1FFFF, f"Expected Level HT mask 0x1FFFF, got {hex(env.call('get_level_ht_mask'))}"
  for i in range(n_levels):
    got = env.call("level_mk_param", name_ids[i])
    assert got == level_ids[i], f"Level rehash mismatch at {i}: got {got}, expected {level_ids[i]}"

  # 3. Trigger Expr HT rehash (262,144 -> 524,288 slots) with >140,000 distinct Exprs
  n_exprs = 145_000
  t0 = time.perf_counter()
  expr_ids = [env.call("expr_mk_lit_nat", i, 0xCAFE) for i in range(n_exprs)]
  dt_ins = (time.perf_counter() - t0) * 1000
  assert env.call("get_expr_ht_mask") == 0x7FFFF, f"Expected Expr HT mask 0x7FFFF, got {hex(env.call('get_expr_ht_mask'))}"

  t1 = time.perf_counter()
  for i in range(n_exprs):
    got = env.call("expr_mk_lit_nat", i, 0xCAFE)
    assert got == expr_ids[i], f"Expr rehash mismatch at {i}: got {got}, expected {expr_ids[i]}"
  dt_ver = (time.perf_counter() - t1) * 1000

  assert env.call("get_error") == 0
  assert env.call("check_canaries") == 1, "Canary corruption detected after dynamic HT rehash!"
  print(
      f"  [PASS] test_dynamic_ht_rehash "
      f"(names={n_names} mask=0x1FFFF, levels={n_levels} mask=0x1FFFF, "
      f"exprs={n_exprs} mask=0x7FFFF, insert={dt_ins:.1f}ms, verify={dt_ver:.1f}ms)"
  )


def test_expr_reclaim_selective_cache_invalidation(env: Track1Env):
  """Verify $expr_reclaim(mark) keeps cache entries with id < mark intact and clears entries with id >= mark."""
  env.call("kernel_init")
  # Persistent exprs (id < mark)
  e_p1 = env.call("expr_mk_lit_nat", 100, 0)
  e_p2 = env.call("expr_mk_lit_nat", 200, 0)
  mark = env.call("expr_mark")
  assert e_p1 < mark and e_p2 < mark

  # Transient exprs (id >= mark)
  e_t1 = env.call("expr_mk_lit_nat", 300, 0)
  e_t2 = env.call("expr_mk_lit_nat", 400, 0)
  assert e_t1 >= mark and e_t2 >= mark

  epoch = 1  # fresh kernel_init sets $g_cache_epoch = 1

  # 1. WHNF Cache (0x35000000): [+0: e, +4: res, +8: epoch, +12: ctx_key]
  whnf_base = 0x35000000
  # slot 0: persistent -> MUST SURVIVE
  for off, val in [(0, e_p1), (4, e_p2), (8, epoch), (12, 0)]:
    env.write_u32(whnf_base + 0 * 16 + off, val)
  # slot 1: key >= mark -> MUST BE CLEARED
  for off, val in [(0, e_t1), (4, e_p2), (8, epoch), (12, 0)]:
    env.write_u32(whnf_base + 1 * 16 + off, val)
  # slot 2: res >= mark -> MUST BE CLEARED
  for off, val in [(0, e_p1), (4, e_t2), (8, epoch), (12, 0)]:
    env.write_u32(whnf_base + 2 * 16 + off, val)

  # 2. InferType Cache (0x36000000): [+0: expr, +4: lctx_key, +8: ty, +12: epoch]
  infer_base = 0x36000000
  # slot 0: persistent -> MUST SURVIVE
  for off, val in [(0, e_p1), (4, 0), (8, e_p2), (12, epoch)]:
    env.write_u32(infer_base + 0 * 16 + off, val)
  # slot 1: expr >= mark -> MUST BE CLEARED
  for off, val in [(0, e_t1), (4, 0), (8, e_p2), (12, epoch)]:
    env.write_u32(infer_base + 1 * 16 + off, val)
  # slot 2: persistent expr/ty with large lctx_key >= mark -> MUST SURVIVE
  for off, val in [(0, e_p1), (4, mark + 999), (8, e_p2), (12, epoch)]:
    env.write_u32(infer_base + 2 * 16 + off, val)
  # slot 3: ty >= mark -> MUST BE CLEARED
  for off, val in [(0, e_p1), (4, 0), (8, e_t2), (12, epoch)]:
    env.write_u32(infer_base + 3 * 16 + off, val)

  # 3. IsDefEq Cache (0x37000000): [+0: e1, +4: e2, +8: ctx_key, +12: (epoch << 2) | (res + 1)]
  defeq_base = 0x37000000
  packed_true = (epoch << 2) | 2
  packed_false = (epoch << 2) | 1
  # slot 0: persistent -> MUST SURVIVE
  for off, val in [(0, e_p1), (4, e_p2), (8, 0), (12, packed_true)]:
    env.write_u32(defeq_base + 0 * 16 + off, val)
  # slot 1: e1 >= mark -> MUST BE CLEARED
  for off, val in [(0, e_t1), (4, e_p2), (8, 0), (12, packed_true)]:
    env.write_u32(defeq_base + 1 * 16 + off, val)
  # slot 2: e2 >= mark -> MUST BE CLEARED
  for off, val in [(0, e_p1), (4, e_t2), (8, 0), (12, packed_false)]:
    env.write_u32(defeq_base + 2 * 16 + off, val)
  # slot 3: persistent e1/e2 with large ctx_key >= mark -> MUST SURVIVE
  for off, val in [(0, e_p1), (4, e_p2), (8, mark + 555), (12, packed_false)]:
    env.write_u32(defeq_base + 3 * 16 + off, val)

  # Reclaim transient exprs
  env.call("expr_reclaim", mark)
  assert env.call("expr_mark") == mark

  # Check WHNF Cache
  assert env.read_u32(whnf_base + 0 * 16 + 8) == epoch, "WHNF persistent entry was cleared!"
  assert env.read_u32(whnf_base + 1 * 16 + 8) == 0, "WHNF transient-key entry was NOT cleared!"
  assert env.read_u32(whnf_base + 2 * 16 + 8) == 0, "WHNF transient-res entry was NOT cleared!"

  # Check InferType Cache
  assert env.read_u32(infer_base + 0 * 16 + 12) == epoch, "InferType persistent entry was cleared!"
  assert env.read_u32(infer_base + 1 * 16 + 12) == 0, "InferType transient-expr entry was NOT cleared!"
  assert env.read_u32(infer_base + 2 * 16 + 12) == epoch, "InferType persistent entry with large lctx_key was cleared!"
  assert env.read_u32(infer_base + 3 * 16 + 12) == 0, "InferType transient-ty entry was NOT cleared!"

  # Check IsDefEq Cache
  assert env.read_u32(defeq_base + 0 * 16 + 12) == packed_true, "IsDefEq persistent entry was cleared!"
  assert env.read_u32(defeq_base + 1 * 16 + 12) == 0, "IsDefEq transient-e1 entry was NOT cleared!"
  assert env.read_u32(defeq_base + 2 * 16 + 12) == 0, "IsDefEq transient-e2 entry was NOT cleared!"
  assert env.read_u32(defeq_base + 3 * 16 + 12) == packed_false, "IsDefEq persistent entry with large ctx_key was cleared!"

  # Verify persistent exprs still hash-cons to the exact same IDs
  assert env.call("expr_mk_lit_nat", 100, 0) == e_p1
  assert env.call("expr_mk_lit_nat", 200, 0) == e_p2
  assert env.call("check_canaries") == 1
  print("  [PASS] test_expr_reclaim_selective_cache_invalidation")


def main():
  env = Track1Env()
  print("Running Track 1 tests...")
  test_names(env)
  test_levels(env)
  test_exprs_and_hash_consing(env)
  test_subst_ops(env)
  test_dag_depth_30(env)
  test_deep_chain(env)
  test_bignum_hash_consing(env)
  test_nat_arithmetic(env)
  test_dynamic_ht_rehash(env)
  test_expr_reclaim_selective_cache_invalidation(env)

  assert env.call("get_error") == 0, f"Unexpected error code: {env.call('get_error')}"
  assert env.call("check_canaries") == 1, "Canary corruption detected!"

  # Re-init test (also verifies masks reset cleanly after growth)
  env.call("kernel_init")
  assert env.call("get_name_ht_mask") == 0xFFFF
  assert env.call("get_level_ht_mask") == 0xFFFF
  assert env.call("get_expr_ht_mask") == 0x3FFFF
  assert env.call("get_env_ht_mask") == 0xFFFF
  assert env.call("check_canaries") == 1
  assert env.call("get_error") == 0
  print("ALL TRACK 1 TESTS PASSED (canaries intact).")


if __name__ == "__main__":
  main()
