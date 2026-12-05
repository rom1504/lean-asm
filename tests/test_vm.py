#!/usr/bin/env python3
"""Track 5 (Wave 7 Approach B): Tests & head-to-head benchmarks for wat/08_vm.wat.

Assembles ["00_header.wat", "01_core.wat", "02_reduce.wat", "03_checker.wat",
"04_io.wat", "08_vm.wat"] via harness.build.assemble, verifies exact equivalence
between $vm_eval_expr and $whnf across all Lean constructs, and benchmarks
$vm_eval_expr (compile+run and run-only) vs $whnf in Wasmtime Fuel-ON and
Fuel-OFF AOT modes.
"""

from __future__ import annotations

import struct
import sys
import time
from pathlib import Path

import wasmtime

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "harness"))

import build

WAT_FILES = [
    "00_header.wat",
    "01_core.wat",
    "02_reduce.wat",
    "03_checker.wat",
    "04_io.wat",
    "08_vm.wat",
]

EXPR_ARENA = 0x06800000
WHNF_CACHE = 0x35000000
WHNF_CACHE_SIZE = 0x200000  # 2 MiB (65,536 sets x 2 ways x 16 B)
STR_SCRATCH = 0x42000000


class VMKernel:
  """Thin wrapper around the assembled lean-asm + 08_vm.wat Wasm instance."""

  def __init__(self, wasm_bytes: bytes, consume_fuel: bool = False, aot: bool = False):
    cfg = wasmtime.Config()
    cfg.cranelift_opt_level = "speed"
    if consume_fuel:
      cfg.consume_fuel = True
    self.consume_fuel = consume_fuel
    self.engine = wasmtime.Engine(cfg)
    if aot:
      mod = wasmtime.Module(self.engine, wasm_bytes)
      aot_bytes = mod.serialize()
      self.module = wasmtime.Module.deserialize(self.engine, aot_bytes)
    else:
      self.module = wasmtime.Module(self.engine, wasm_bytes)
    self.store = wasmtime.Store(self.engine)
    if consume_fuel:
      self.store.set_fuel(10**14)
    self.instance = wasmtime.Instance(self.store, self.module, [])
    self.exports = self.instance.exports(self.store)
    self.mem = self.exports["memory"]
    self.call("kernel_init")
    self.call("vm_reset")

  def call(self, name: str, *args: int) -> int:
    return self.exports[name](self.store, *args)

  def call_timed(self, name: str, *args: int):
    """Returns (result, elapsed_ms, fuel_used)."""
    if self.consume_fuel:
      self.store.set_fuel(10**14)
      f0 = self.store.get_fuel()
    t0 = time.perf_counter()
    res = self.exports[name](self.store, *args)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    fuel_used = (f0 - self.store.get_fuel()) if self.consume_fuel else 0
    return res, dt_ms, fuel_used

  def clear_whnf_cache(self):
    self.mem.write(self.store, bytes(WHNF_CACHE_SIZE), WHNF_CACHE)

  def intern_str(self, s: str) -> int:
    b = s.encode("utf-8")
    self.mem.write(self.store, b, STR_SCRATCH)
    return self.call("str_intern", STR_SCRATCH, len(b))

  def mk_name(self, dotted: str) -> int:
    cur = 0
    for part in dotted.split("."):
      off = self.intern_str(part)
      cur = self.call("name_mk_str", cur, off)
    return cur

  def aux_u32s(self, vals: list[int]) -> int:
    if not vals:
      return 0
    off = self.call("aux_alloc", len(vals))
    self.mem.write(self.store, struct.pack(f"<{len(vals)}I", *vals), off)
    return off

  def mk_const(self, name: int, lvls: list[int] | None = None) -> int:
    lvls = lvls or []
    off = self.aux_u32s(lvls)
    return self.call("expr_mk_const", name, off, len(lvls))

  def mk_app(self, fn: int, arg: int) -> int:
    return self.call("expr_mk_app", fn, arg)

  def mk_apps(self, fn: int, *args: int) -> int:
    cur = fn
    for a in args:
      cur = self.mk_app(cur, a)
    return cur

  def mk_bvar(self, idx: int) -> int:
    return self.call("expr_mk_bvar", idx)

  def mk_fvar(self, fvar_id: int) -> int:
    return self.call("expr_mk_fvar", fvar_id)

  def mk_lam(self, name: int, dom: int, body: int, binfo: int = 0) -> int:
    return self.call("expr_mk_lam", name, dom, body, binfo)

  def mk_forall(self, name: int, dom: int, body: int, binfo: int = 0) -> int:
    return self.call("expr_mk_forall", name, dom, body, binfo)

  def mk_arrow(self, dom: int, cod: int) -> int:
    return self.mk_forall(0, dom, cod, 0)

  def mk_let(self, name: int, ty: int, val: int, body: int) -> int:
    return self.call("expr_mk_let", name, ty, val, body)

  def mk_nat(self, n: int) -> int:
    if n < (1 << 64):
      return self.call("expr_mk_lit_nat", n & 0xFFFFFFFF, (n >> 32) & 0xFFFFFFFF)
    limbs = []
    tmp = n
    while tmp > 0:
      limbs.append(tmp & 0xFFFFFFFF)
      tmp >>= 32
    off = self.aux_u32s(limbs)
    return self.call("expr_mk_lit_nat_big", off, len(limbs))

  def mk_proj(self, sname: int, idx: int, e: int) -> int:
    return self.call("expr_mk_proj", sname, idx, e)

  def read_expr_nat(self, e: int) -> int:
    addr = EXPR_ARENA + (e << 5)
    tag, a, b, c = struct.unpack("<4I", self.mem.read(self.store, addr, addr + 16))
    assert tag == 8, f"Expected LitNat (tag=8), got tag={tag} for expr {e}"
    if c == 0:
      return a | (b << 32)
    raw = self.mem.read(self.store, a, a + 4 * c)
    limbs = struct.unpack(f"<{c}I", raw)
    val = 0
    for limb in reversed(limbs):
      val = (val << 32) | limb
    return val

  def setup_prelude(self):
    """Register Nat, Bool, and Prod inductives in the kernel environment."""
    l0 = 0
    l1 = self.call("level_mk_succ", l0)
    type0 = self.call("expr_mk_sort", l1)

    # 1. Nat
    n_nat = self.mk_name("Nat")
    n_zero = self.mk_name("Nat.zero")
    n_succ = self.mk_name("Nat.succ")
    c_nat = self.mk_const(n_nat)
    ctors = self.aux_u32s([n_zero, c_nat, n_succ, self.mk_arrow(c_nat, c_nat)])
    assert self.call("add_inductive", n_nat, 0, 0, 0, type0, ctors, 2, 1) == 1

    # Register Nat.add / Nat.mul axioms so add_def type-checking accepts them
    nat_bin_ty = self.mk_arrow(c_nat, self.mk_arrow(c_nat, c_nat))
    assert self.call("add_axiom", self.mk_name("Nat.add"), 0, 0, nat_bin_ty) == 1
    assert self.call("add_axiom", self.mk_name("Nat.mul"), 0, 0, nat_bin_ty) == 1

    # 2. Bool (standard Lean 4 order: false = ctor 0, true = ctor 1)
    n_bool = self.mk_name("Bool")
    n_false = self.mk_name("Bool.false")
    n_true = self.mk_name("Bool.true")
    c_bool = self.mk_const(n_bool)
    b_ctors = self.aux_u32s([n_false, c_bool, n_true, c_bool])
    assert self.call("add_inductive", n_bool, 0, 0, 0, type0, b_ctors, 2, 0) == 1

    # 3. Prod.{u, v} (α : Sort (u+1)) (β : Sort (v+1)) : Sort (max u v + 1)
    # Simpler monomorphic-friendly universe-polymorphic Prod:
    n_u = self.mk_name("u")
    n_v = self.mk_name("v")
    lu = self.call("level_mk_param", n_u)
    lv = self.call("level_mk_param", n_v)
    lu1 = self.call("level_mk_succ", lu)
    lv1 = self.call("level_mk_succ", lv)
    lmax1 = self.call("level_mk_succ", self.call("level_mk_max", lu, lv))
    su = self.call("expr_mk_sort", lu1)
    sv = self.call("expr_mk_sort", lv1)
    smax = self.call("expr_mk_sort", lmax1)
    n_prod = self.mk_name("Prod")
    n_prod_mk = self.mk_name("Prod.mk")
    c_prod_uv = self.mk_const(n_prod, [lu, lv])
    # Prod : (α : Type u) -> (β : Type v) -> Type (max u v)
    prod_ty = self.mk_forall(self.mk_name("α"), su, self.mk_forall(self.mk_name("β"), sv, smax))
    # Prod.mk : (α : Type u) -> (β : Type v) -> α -> β -> Prod.{u, v} α β
    b0, b1, b2, b3 = self.mk_bvar(0), self.mk_bvar(1), self.mk_bvar(2), self.mk_bvar(3)
    prod_mk_ty = self.mk_forall(
        self.mk_name("α"), su,
        self.mk_forall(
            self.mk_name("β"), sv,
            self.mk_forall(
                self.mk_name("fst"), b1,
                self.mk_forall(
                    self.mk_name("snd"), b1,
                    self.mk_apps(c_prod_uv, b3, b2),
                ),
            ),
        ),
    )
    lp_off = self.aux_u32s([n_u, n_v])
    p_ctors = self.aux_u32s([n_prod_mk, prod_mk_ty])
    assert self.call("add_inductive", n_prod, lp_off, 2, 2, prod_ty, p_ctors, 1, 0) == 1

    # 4. Option.{u} (α : Type u) : Type u
    n_opt = self.mk_name("Option")
    n_opt_none = self.mk_name("Option.none")
    n_opt_some = self.mk_name("Option.some")
    c_opt_u = self.mk_const(n_opt, [lu])
    opt_ty = self.mk_forall(self.mk_name("α"), su, su)
    opt_none_ty = self.mk_forall(self.mk_name("α"), su, self.mk_app(c_opt_u, b0))
    opt_some_ty = self.mk_forall(
        self.mk_name("α"), su,
        self.mk_forall(self.mk_name("val"), b0, self.mk_app(c_opt_u, b1)),
    )
    lp_u_off = self.aux_u32s([n_u])
    opt_ctors = self.aux_u32s([n_opt_none, opt_none_ty, n_opt_some, opt_some_ty])
    assert self.call("add_inductive", n_opt, lp_u_off, 1, 1, opt_ty, opt_ctors, 2, 0) == 1

    # 5. Sum.{u, v} (α : Type u) (β : Type v) : Type (max u v)
    n_sum = self.mk_name("Sum")
    n_sum_inl = self.mk_name("Sum.inl")
    n_sum_inr = self.mk_name("Sum.inr")
    c_sum_uv = self.mk_const(n_sum, [lu, lv])
    sum_ty = self.mk_forall(self.mk_name("α"), su, self.mk_forall(self.mk_name("β"), sv, smax))
    sum_inl_ty = self.mk_forall(
        self.mk_name("α"), su,
        self.mk_forall(
            self.mk_name("β"), sv,
            self.mk_forall(self.mk_name("val"), b1, self.mk_apps(c_sum_uv, b2, b1)),
        ),
    )
    sum_inr_ty = self.mk_forall(
        self.mk_name("α"), su,
        self.mk_forall(
            self.mk_name("β"), sv,
            self.mk_forall(self.mk_name("val"), b0, self.mk_apps(c_sum_uv, b2, b1)),
        ),
    )
    sum_ctors = self.aux_u32s([n_sum_inl, sum_inl_ty, n_sum_inr, sum_inr_ty])
    assert self.call("add_inductive", n_sum, lp_off, 2, 2, sum_ty, sum_ctors, 2, 0) == 1

    # 6. List.{u} (α : Type u) : Type u (recursive inductive, for fallback testing)
    n_list = self.mk_name("List")
    n_list_nil = self.mk_name("List.nil")
    n_list_cons = self.mk_name("List.cons")
    c_list_u = self.mk_const(n_list, [lu])
    list_ty = self.mk_forall(self.mk_name("α"), su, su)
    list_nil_ty = self.mk_forall(self.mk_name("α"), su, self.mk_app(c_list_u, b0))
    list_cons_ty = self.mk_forall(
        self.mk_name("α"), su,
        self.mk_forall(
            self.mk_name("head"), b0,
            self.mk_forall(self.mk_name("tail"), self.mk_app(c_list_u, b1), self.mk_app(c_list_u, b2)),
        ),
    )
    list_ctors = self.aux_u32s([n_list_nil, list_nil_ty, n_list_cons, list_cons_ty])
    assert self.call("add_inductive", n_list, lp_u_off, 1, 1, list_ty, list_ctors, 2, 1) == 1

    # Return handy Expr constants
    return {
        "l0": l0,
        "l1": l1,
        "Nat": c_nat,
        "Nat.zero": self.mk_const(n_zero),
        "Nat.succ": self.mk_const(n_succ),
        "Nat.pred": self.mk_const(self.mk_name("Nat.pred")),
        "Nat.add": self.mk_const(self.mk_name("Nat.add")),
        "Nat.sub": self.mk_const(self.mk_name("Nat.sub")),
        "Nat.mul": self.mk_const(self.mk_name("Nat.mul")),
        "Nat.div": self.mk_const(self.mk_name("Nat.div")),
        "Nat.mod": self.mk_const(self.mk_name("Nat.mod")),
        "Nat.pow": self.mk_const(self.mk_name("Nat.pow")),
        "Nat.gcd": self.mk_const(self.mk_name("Nat.gcd")),
        "Nat.land": self.mk_const(self.mk_name("Nat.land")),
        "Nat.lor": self.mk_const(self.mk_name("Nat.lor")),
        "Nat.xor": self.mk_const(self.mk_name("Nat.xor")),
        "Nat.shiftLeft": self.mk_const(self.mk_name("Nat.shiftLeft")),
        "Nat.shiftRight": self.mk_const(self.mk_name("Nat.shiftRight")),
        "Nat.beq": self.mk_const(self.mk_name("Nat.beq")),
        "Nat.ble": self.mk_const(self.mk_name("Nat.ble")),
        "Nat.rec1": self.mk_const(self.mk_name("Nat.rec"), [l1]),
        "Bool": c_bool,
        "Bool.false": self.mk_const(n_false),
        "Bool.true": self.mk_const(n_true),
        "Bool.rec1": self.mk_const(self.mk_name("Bool.rec"), [l1]),
        "Prod_name": n_prod,
        "Prod00": self.mk_const(n_prod, [l0, l0]),
        "Prod.mk00": self.mk_const(n_prod_mk, [l0, l0]),
        "Prod.rec100": self.mk_const(self.mk_name("Prod.rec"), [l1, l0, l0]),
        "Option0": self.mk_const(n_opt, [l0]),
        "Option.none0": self.mk_const(n_opt_none, [l0]),
        "Option.some0": self.mk_const(n_opt_some, [l0]),
        "Option.rec10": self.mk_const(self.mk_name("Option.rec"), [l1, l0]),
        "Sum00": self.mk_const(n_sum, [l0, l0]),
        "Sum.inl00": self.mk_const(n_sum_inl, [l0, l0]),
        "Sum.inr00": self.mk_const(n_sum_inr, [l0, l0]),
        "Sum.rec100": self.mk_const(self.mk_name("Sum.rec"), [l1, l0, l0]),
        "List0": self.mk_const(n_list, [l0]),
        "List.nil0": self.mk_const(n_list_nil, [l0]),
        "List.cons0": self.mk_const(n_list_cons, [l0]),
        "List.rec10": self.mk_const(self.mk_name("List.rec"), [l1, l0]),
    }


def check_equiv(k: VMKernel, label: str, expr: int, expected_nat: int | None = None):
  k.clear_whnf_cache()
  w = k.call("whnf", expr)
  v = k.call("vm_eval_expr", expr)
  assert v == w, f"[{label}] MISMATCH: vm_eval_expr={v} != whnf={w}"
  if expected_nat is not None:
    got = k.read_expr_nat(v)
    assert got == expected_nat, f"[{label}] VALUE MISMATCH: got {got}, expected {expected_nat}"
  assert k.call("check_canaries") == 1, f"[{label}] CANARY CORRUPTED!"


def run_equivalence_tests(wasm_bytes: bytes):
  print("=== Running Equivalence Tests ($vm_eval_expr == $whnf) ===")
  k = VMKernel(wasm_bytes, consume_fuel=False, aot=False)
  P = k.setup_prelude()
  Nat = P["Nat"]
  b0, b1, b2 = k.mk_bvar(0), k.mk_bvar(1), k.mk_bvar(2)

  # 1. Arithmetic & Overflow -> Bignum promotion
  check_equiv(k, "nat_add", k.mk_apps(P["Nat.add"], k.mk_nat(12345), k.mk_nat(67890)), 80235)
  check_equiv(k, "nat_sub_pos", k.mk_apps(P["Nat.sub"], k.mk_nat(100), k.mk_nat(37)), 63)
  check_equiv(k, "nat_sub_sat", k.mk_apps(P["Nat.sub"], k.mk_nat(3), k.mk_nat(10)), 0)
  check_equiv(k, "nat_mul", k.mk_apps(P["Nat.mul"], k.mk_nat(1234), k.mk_nat(5678)), 1234 * 5678)
  check_equiv(k, "nat_div", k.mk_apps(P["Nat.div"], k.mk_nat(1000), k.mk_nat(7)), 142)
  check_equiv(k, "nat_div_zero", k.mk_apps(P["Nat.div"], k.mk_nat(1000), k.mk_nat(0)), 0)
  check_equiv(k, "nat_mod", k.mk_apps(P["Nat.mod"], k.mk_nat(1000), k.mk_nat(7)), 6)
  check_equiv(k, "nat_mod_zero", k.mk_apps(P["Nat.mod"], k.mk_nat(42), k.mk_nat(0)), 42)
  check_equiv(k, "nat_succ", k.mk_app(P["Nat.succ"], k.mk_nat(99)), 100)
  check_equiv(k, "nat_pred", k.mk_app(P["Nat.pred"], k.mk_nat(99)), 98)
  check_equiv(k, "nat_pred_0", k.mk_app(P["Nat.pred"], k.mk_nat(0)), 0)
  check_equiv(k, "nat_beq_t", k.mk_apps(P["Nat.beq"], k.mk_nat(42), k.mk_nat(42)))
  check_equiv(k, "nat_beq_f", k.mk_apps(P["Nat.beq"], k.mk_nat(42), k.mk_nat(43)))
  check_equiv(k, "nat_ble_t", k.mk_apps(P["Nat.ble"], k.mk_nat(10), k.mk_nat(20)))
  check_equiv(k, "nat_ble_f", k.mk_apps(P["Nat.ble"], k.mk_nat(25), k.mk_nat(20)))
  # 32-bit overflow -> 64-bit & arbitrary-precision bignum!
  check_equiv(k, "nat_add_ovf32", k.mk_apps(P["Nat.add"], k.mk_nat(0xFFFFFFFF), k.mk_nat(5)), 0x100000004)
  check_equiv(k, "nat_mul_ovf32", k.mk_apps(P["Nat.mul"], k.mk_nat(100000), k.mk_nat(100000)), 10**10)
  check_equiv(
      k, "nat_mul_big",
      k.mk_apps(P["Nat.mul"], k.mk_nat(10**12), k.mk_nat(10**12)),
      10**24,
  )
  check_equiv(
      k, "nat_succ_ovf32",
      k.mk_app(P["Nat.succ"], k.mk_nat(0xFFFFFFFF)),
      1 << 32,
  )
  check_equiv(
      k, "nat_peano_3",
      k.mk_app(P["Nat.succ"], k.mk_app(P["Nat.succ"], k.mk_app(P["Nat.succ"], P["Nat.zero"]))),
      3,
  )
  print("  [PASS] Arithmetic & 32-bit/bignum overflow promotion (20 cases)")

  # 2. LetE bindings (nested, inside args, shadowed)
  let_expr = k.mk_let(
      k.mk_name("x"), Nat, k.mk_nat(10),
      k.mk_let(
          k.mk_name("y"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_nat(3)),
          k.mk_apps(P["Nat.add"], b0, b1),
      ),
  )
  check_equiv(k, "let_nested", let_expr, 40)

  let_in_arg = k.mk_apps(
      P["Nat.add"],
      k.mk_let(k.mk_name("x"), Nat, k.mk_nat(7), k.mk_apps(P["Nat.mul"], b0, b0)),
      k.mk_let(k.mk_name("y"), Nat, k.mk_nat(5), k.mk_apps(P["Nat.add"], b0, k.mk_nat(1))),
  )
  check_equiv(k, "let_in_arg", let_in_arg, 55)
  print("  [PASS] LetE bindings (nested & inside args)")

  # 3. Lam / App closures & higher-order functions
  beta1 = k.mk_app(k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(1))), k.mk_nat(41))
  check_equiv(k, "beta1", beta1, 42)

  beta2 = k.mk_apps(
      k.mk_lam(k.mk_name("x"), Nat, k.mk_lam(k.mk_name("y"), Nat,
          k.mk_apps(P["Nat.add"], k.mk_apps(P["Nat.mul"], b1, b0), b1))),
      k.mk_nat(6), k.mk_nat(7),
  )
  check_equiv(k, "beta2", beta2, 48)

  # Closure capturing outer LetE var
  clos_cap = k.mk_let(
      k.mk_name("a"), Nat, k.mk_nat(10),
      k.mk_let(
          k.mk_name("f"), k.mk_arrow(Nat, Nat),
          k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, b1)),
          k.mk_app(b0, k.mk_app(b0, k.mk_nat(5))),
      ),
  )
  check_equiv(k, "clos_capture", clos_cap, 25)

  # Higher-order: (fun f => f (f 3)) (fun x => x * 2 + 1) = 15
  ho_fn = k.mk_lam(k.mk_name("f"), k.mk_arrow(Nat, Nat), k.mk_app(b0, k.mk_app(b0, k.mk_nat(3))))
  ho_arg = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], k.mk_apps(P["Nat.mul"], b0, k.mk_nat(2)), k.mk_nat(1)))
  check_equiv(k, "higher_order", k.mk_app(ho_fn, ho_arg), 15)
  print("  [PASS] Lam/App closures, captures & higher-order functions")

  # 4. Def lazy compilation & caching (OP_CALL_DEF)
  n_dbl = k.mk_name("double")
  dbl_val = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, b0))
  assert k.call("add_def", n_dbl, 0, 0, k.mk_arrow(Nat, Nat), dbl_val, 1) == 1
  c_dbl = k.mk_const(n_dbl)

  n_quad = k.mk_name("quad")
  quad_val = k.mk_lam(k.mk_name("x"), Nat, k.mk_app(c_dbl, k.mk_app(c_dbl, b0)))
  assert k.call("add_def", n_quad, 0, 0, k.mk_arrow(Nat, Nat), quad_val, 1) == 1
  c_quad = k.mk_const(n_quad)

  check_equiv(k, "def_quad_1", k.mk_app(c_quad, k.mk_nat(11)), 44)
  check_equiv(k, "def_quad_2_cached", k.mk_app(c_quad, k.mk_nat(25)), 100)
  print("  [PASS] OP_CALL_DEF lazy compilation & Compiled Def Cache")

  # 5. Bool.rec (OP_BOOL_SWITCH)
  b_motive = k.mk_lam(k.mk_name("_"), P["Bool"], Nat)
  check_equiv(k, "bool_rec_true", k.mk_apps(P["Bool.rec1"], b_motive, k.mk_nat(100), k.mk_nat(200), P["Bool.true"]), 200)
  check_equiv(k, "bool_rec_false", k.mk_apps(P["Bool.rec1"], b_motive, k.mk_nat(100), k.mk_nat(200), P["Bool.false"]), 100)
  dyn_cond = k.mk_apps(P["Nat.ble"], k.mk_nat(7), k.mk_nat(12))
  check_equiv(k, "bool_rec_dyn", k.mk_apps(P["Bool.rec1"], b_motive, k.mk_nat(111), k.mk_nat(999), dyn_cond), 999)
  print("  [PASS] Bool.rec (OP_BOOL_SWITCH)")

  # 6. Prod / Proj (OP_MAKE_CTOR & OP_PROJ)
  pair = k.mk_apps(
      P["Prod.mk00"], Nat, Nat,
      k.mk_apps(P["Nat.add"], k.mk_nat(10), k.mk_nat(20)),
      k.mk_apps(P["Nat.mul"], k.mk_nat(3), k.mk_nat(4)),
  )
  check_equiv(k, "prod_proj0", k.mk_proj(P["Prod_name"], 0, pair), 30)
  check_equiv(k, "prod_proj1", k.mk_proj(P["Prod_name"], 1, pair), 12)
  # Check quoting a Prod value directly via is_def_eq
  p_whnf = k.call("whnf", pair)
  p_vm = k.call("vm_eval_expr", pair)
  assert k.call("is_def_eq", p_whnf, p_vm) == 1
  print("  [PASS] Prod / Proj (OP_MAKE_CTOR, OP_PROJ & ctor quoting)")

  # 7. Nat.rec (OP_NAT_REC): base 0, fast uncurried, curried via Def, captured var, Fib with Prod
  nat_motive = k.mk_lam(k.mk_name("_"), Nat, Nat)
  sum_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_app(P["Nat.succ"], b1))),
  )
  check_equiv(k, "nat_rec_0", k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(77), sum_step, k.mk_nat(0)), 77)
  check_equiv(k, "nat_rec_sum_100", k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), sum_step, k.mk_nat(100)), 5050)

  # Curried step via Def (tests arity == 1 2-phase NAT_REC_APPLY_IH -> NAT_REC_NEXT)
  n_step_def = k.mk_name("sum_step_def")
  assert k.call("add_def", n_step_def, 0, 0, k.mk_arrow(Nat, k.mk_arrow(Nat, Nat)), sum_step, 1) == 1
  check_equiv(
      k, "nat_rec_curried_def",
      k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), k.mk_const(n_step_def), k.mk_nat(50)),
      1275,
  )

  # Nat.rec with captured outer variable: let k := 3 in Nat.rec _ 0 (fun _ ih => ih + k) 20 = 60
  rec_cap = k.mk_let(
      k.mk_name("k"), Nat, k.mk_nat(3),
      k.mk_apps(
          P["Nat.rec1"], nat_motive, k.mk_nat(0),
          k.mk_lam(k.mk_name("_"), Nat, k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.add"], b0, b2))),
          k.mk_nat(20),
      ),
  )
  check_equiv(k, "nat_rec_capture", rec_cap, 60)

  # Iterative Fibonacci via Nat.rec + Prod + Proj (including bignum fib(60)!)
  prod_nn = k.mk_apps(P["Prod00"], Nat, Nat)
  fib_motive = k.mk_lam(k.mk_name("_"), Nat, prod_nn)
  fib_init = k.mk_apps(P["Prod.mk00"], Nat, Nat, k.mk_nat(0), k.mk_nat(1))
  p_fst = k.mk_proj(P["Prod_name"], 0, b0)
  p_snd = k.mk_proj(P["Prod_name"], 1, b0)
  fib_step = k.mk_lam(
      k.mk_name("_"), Nat,
      k.mk_lam(k.mk_name("p"), prod_nn,
               k.mk_apps(P["Prod.mk00"], Nat, Nat, p_snd, k.mk_apps(P["Nat.add"], p_fst, p_snd))),
  )
  fib15 = k.mk_proj(P["Prod_name"], 0, k.mk_apps(P["Nat.rec1"], fib_motive, fib_init, fib_step, k.mk_nat(15)))
  check_equiv(k, "nat_rec_fib15", fib15, 610)

  # Bignum fib(60) = 1548008755920 in VM (call-by-value avoids exponential thunk blowup!)
  fib60 = k.mk_proj(P["Prod_name"], 0, k.mk_apps(P["Nat.rec1"], fib_motive, fib_init, fib_step, k.mk_nat(60)))
  assert k.read_expr_nat(k.call("vm_eval_expr", fib60)) == 1548008755920
  print("  [PASS] Nat.rec (0, fast 2-arg, curried Def, capture, fib15 == whnf, fib60 bignum)")

  # 8. Extended Nat ops: pow, gcd, land, lor, xor, shiftLeft, shiftRight (u32 & bignum)
  check_equiv(k, "nat_pow_small", k.mk_apps(P["Nat.pow"], k.mk_nat(3), k.mk_nat(10)), 3**10)
  check_equiv(k, "nat_pow_zero", k.mk_apps(P["Nat.pow"], k.mk_nat(123), k.mk_nat(0)), 1)
  check_equiv(k, "nat_pow_big", k.mk_apps(P["Nat.pow"], k.mk_nat(2), k.mk_nat(100)), 1 << 100)
  check_equiv(k, "nat_gcd_u32", k.mk_apps(P["Nat.gcd"], k.mk_nat(48), k.mk_nat(18)), 6)
  check_equiv(k, "nat_gcd_zero", k.mk_apps(P["Nat.gcd"], k.mk_nat(0), k.mk_nat(42)), 42)
  check_equiv(k, "nat_gcd_big", k.mk_apps(P["Nat.gcd"], k.mk_nat(6 * (1 << 80)), k.mk_nat(15 * (1 << 80))), 3 * (1 << 80))
  check_equiv(k, "nat_land_u32", k.mk_apps(P["Nat.land"], k.mk_nat(0xF0F0), k.mk_nat(0x0FF0)), 0x00F0)
  check_equiv(k, "nat_land_big", k.mk_apps(P["Nat.land"], k.mk_nat((1 << 70) | 0xAB), k.mk_nat((1 << 70) | 0x0F)), (1 << 70) | 0x0B)
  check_equiv(k, "nat_lor_u32", k.mk_apps(P["Nat.lor"], k.mk_nat(0xF000), k.mk_nat(0x00F0)), 0xF0F0)
  check_equiv(k, "nat_lor_big", k.mk_apps(P["Nat.lor"], k.mk_nat(1 << 70), k.mk_nat(0x55)), (1 << 70) | 0x55)
  check_equiv(k, "nat_xor_u32", k.mk_apps(P["Nat.xor"], k.mk_nat(0xFF00), k.mk_nat(0x0FF0)), 0xF0F0)
  check_equiv(k, "nat_xor_big", k.mk_apps(P["Nat.xor"], k.mk_nat((1 << 70) | 0xFF), k.mk_nat((1 << 70) | 0x0F)), 0xF0)
  check_equiv(k, "nat_shl_u32", k.mk_apps(P["Nat.shiftLeft"], k.mk_nat(7), k.mk_nat(5)), 7 << 5)
  check_equiv(k, "nat_shl_ovf", k.mk_apps(P["Nat.shiftLeft"], k.mk_nat(1), k.mk_nat(40)), 1 << 40)
  check_equiv(k, "nat_shl_big", k.mk_apps(P["Nat.shiftLeft"], k.mk_nat(3), k.mk_nat(100)), 3 << 100)
  check_equiv(k, "nat_shr_u32", k.mk_apps(P["Nat.shiftRight"], k.mk_nat(0x1234), k.mk_nat(4)), 0x123)
  check_equiv(k, "nat_shr_32", k.mk_apps(P["Nat.shiftRight"], k.mk_nat(0x1234), k.mk_nat(32)), 0)
  check_equiv(k, "nat_shr_big", k.mk_apps(P["Nat.shiftRight"], k.mk_nat(3 << 100), k.mk_nat(99)), 6)
  print("  [PASS] Extended Nat ops: pow, gcd, land, lor, xor, shiftLeft, shiftRight (18 cases)")

  # 9. Non-recursive Rec: Prod.rec, Option.rec, Sum.rec (OP_CTOR_SWITCH / OP_CTOR_BIND / OP_SWAP)
  # 9a. Prod.rec with lambda minor + captured outer var
  prod_motive = k.mk_lam(k.mk_name("_"), prod_nn, Nat)
  prod_rec_e = k.mk_let(
      k.mk_name("k"), Nat, k.mk_nat(5),
      k.mk_apps(
          P["Prod.rec100"], Nat, Nat, prod_motive,
          k.mk_lam(k.mk_name("a"), Nat, k.mk_lam(k.mk_name("b"), Nat,
              k.mk_apps(P["Nat.add"], k.mk_apps(P["Nat.mul"], b1, b2), b0))),
          k.mk_apps(P["Prod.mk00"], Nat, Nat, k.mk_nat(7), k.mk_nat(3)),
      ),
  )
  check_equiv(k, "prod_rec_cap", prod_rec_e, 7 * 5 + 3)

  # 9b. Prod.rec with closed Def minor
  n_pair_fn = k.mk_name("pair_fn")
  pair_fn_val = k.mk_lam(k.mk_name("a"), Nat, k.mk_lam(k.mk_name("b"), Nat, k.mk_apps(P["Nat.add"], b1, k.mk_apps(P["Nat.mul"], b0, k.mk_nat(10)))))
  assert k.call("add_def", n_pair_fn, 0, 0, k.mk_arrow(Nat, k.mk_arrow(Nat, Nat)), pair_fn_val, 1) == 1
  prod_rec_def = k.mk_apps(
      P["Prod.rec100"], Nat, Nat, prod_motive,
      k.mk_const(n_pair_fn),
      k.mk_apps(P["Prod.mk00"], Nat, Nat, k.mk_nat(4), k.mk_nat(9)),
  )
  check_equiv(k, "prod_rec_def", prod_rec_def, 94)

  # 9c. Option.rec (none & some, plus open 1-field minor via OP_SWAP)
  opt_nat = k.mk_app(P["Option0"], Nat)
  opt_motive = k.mk_lam(k.mk_name("_"), opt_nat, Nat)
  opt_none = k.mk_app(P["Option.none0"], Nat)
  opt_some_42 = k.mk_apps(P["Option.some0"], Nat, k.mk_nat(42))
  opt_some_minor = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(8)))
  check_equiv(k, "option_rec_none", k.mk_apps(P["Option.rec10"], Nat, opt_motive, k.mk_nat(99), opt_some_minor, opt_none), 99)
  check_equiv(k, "option_rec_some", k.mk_apps(P["Option.rec10"], Nat, opt_motive, k.mk_nat(99), opt_some_minor, opt_some_42), 50)
  opt_open_minor = k.mk_let(
      k.mk_name("f"), k.mk_arrow(Nat, Nat),
      k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_nat(3))),
      k.mk_apps(P["Option.rec10"], Nat, opt_motive, k.mk_nat(0), b0, opt_some_42),
  )
  check_equiv(k, "option_rec_open_minor", opt_open_minor, 126)

  # 9d. Sum.rec (inl & inr)
  sum_nn = k.mk_apps(P["Sum00"], Nat, Nat)
  sum_motive = k.mk_lam(k.mk_name("_"), sum_nn, Nat)
  sum_inl = k.mk_apps(P["Sum.inl00"], Nat, Nat, k.mk_nat(15))
  sum_inr = k.mk_apps(P["Sum.inr00"], Nat, Nat, k.mk_nat(15))
  inl_minor = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(100)))
  inr_minor = k.mk_lam(k.mk_name("y"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_nat(10)))
  check_equiv(k, "sum_rec_inl", k.mk_apps(P["Sum.rec100"], Nat, Nat, sum_motive, inl_minor, inr_minor, sum_inl), 115)
  check_equiv(k, "sum_rec_inr", k.mk_apps(P["Sum.rec100"], Nat, Nat, sum_motive, inl_minor, inr_minor, sum_inr), 150)

  assert k.call("check_canaries") == 1
  print("  [PASS] Prod.rec, Option.rec, Sum.rec (OP_CTOR_SWITCH / OP_CTOR_BIND / OP_SWAP)")
  print("  [PASS] All 16 memory canaries intact ($check_canaries() == 1)\n")


def run_try_eval_nat_rec_tests(wasm_bytes: bytes):
  print("=== Running Live Hook Tests ($vm_try_eval_nat_rec, Fallback Safety & Epoch Auto-Reset) ===")
  k = VMKernel(wasm_bytes, consume_fuel=False, aot=False)
  P = k.setup_prelude()
  Nat = P["Nat"]
  b0, b1 = k.mk_bvar(0), k.mk_bvar(1)
  nat_motive = k.mk_lam(k.mk_name("_"), Nat, Nat)

  def check_try_eval(label: str, expr: int, expected_nat: int):
    k.clear_whnf_cache()
    w = k.call("whnf", expr)
    v = k.call("vm_try_eval_nat_rec", expr)
    assert v != 0, f"[{label}] vm_try_eval_nat_rec unexpectedly returned 0 (fallback)"
    assert v == w, f"[{label}] MISMATCH: vm_try_eval_nat_rec={v} != whnf={w}"
    got = k.read_expr_nat(v)
    assert got == expected_nat, f"[{label}] VALUE MISMATCH: got {got}, expected {expected_nat}"
    assert k.call("get_error") == 0, f"[{label}] get_error() != 0"
    assert k.call("check_canaries") == 1, f"[{label}] CANARY CORRUPTED!"

  # 1. Closed Nat.rec: sum_1000
  sum_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_app(P["Nat.succ"], b1))),
  )
  e_sum1000 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), sum_step, k.mk_nat(1000))
  check_try_eval("try_eval_sum_1000", e_sum1000, 500500)

  # 2. Closed Nat.rec: fib_20 (using Prod.rec inside Nat.rec!)
  prod_nn = k.mk_apps(P["Prod00"], Nat, Nat)
  fib_motive = k.mk_lam(k.mk_name("_"), Nat, prod_nn)
  fib_init = k.mk_apps(P["Prod.mk00"], Nat, Nat, k.mk_nat(0), k.mk_nat(1))
  prod_rec_motive = k.mk_lam(k.mk_name("_"), prod_nn, prod_nn)
  fib_step_rec = k.mk_lam(
      k.mk_name("_"), Nat,
      k.mk_lam(
          k.mk_name("p"), prod_nn,
          k.mk_apps(
              P["Prod.rec100"], Nat, Nat, prod_rec_motive,
              k.mk_lam(k.mk_name("a"), Nat, k.mk_lam(k.mk_name("b"), Nat,
                  k.mk_apps(P["Prod.mk00"], Nat, Nat, b0, k.mk_apps(P["Nat.add"], b1, b0)))),
              b0,
          ),
      ),
  )
  e_fib20 = k.mk_proj(P["Prod_name"], 0, k.mk_apps(P["Nat.rec1"], fib_motive, fib_init, fib_step_rec, k.mk_nat(20)))
  check_try_eval("try_eval_fib_20_prod_rec", e_fib20, 6765)

  # 3. Closed Nat.rec using pow, gcd, land, lor, xor, shiftLeft, shiftRight
  # Loop 25 times: acc = gcd(acc + (2^5), 1024) ^ ((n << 2) | (n >> 1)) & 0xFF
  ops_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(
          k.mk_name("acc"), Nat,
          k.mk_apps(
              P["Nat.land"],
              k.mk_apps(
                  P["Nat.xor"],
                  k.mk_apps(
                      P["Nat.gcd"],
                      k.mk_apps(P["Nat.add"], b0, k.mk_apps(P["Nat.pow"], k.mk_nat(2), k.mk_nat(5))),
                      k.mk_nat(1024),
                  ),
                  k.mk_apps(
                      P["Nat.lor"],
                      k.mk_apps(P["Nat.shiftLeft"], b1, k.mk_nat(2)),
                      k.mk_apps(P["Nat.shiftRight"], b1, k.mk_nat(1)),
                  ),
              ),
              k.mk_nat(0xFF),
          ),
      ),
  )
  import math
  acc = 17
  for n in range(25):
    acc = (math.gcd(acc + (2**5), 1024) ^ ((n << 2) | (n >> 1))) & 0xFF
  e_nat_ops = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(17), ops_step, k.mk_nat(25))
  check_try_eval("try_eval_nat_rec_pow_gcd_bitwise", e_nat_ops, acc)

  # 4. Closed Nat.rec using Option.rec & Sum.rec inside step
  opt_nat = k.mk_app(P["Option0"], Nat)
  opt_motive = k.mk_lam(k.mk_name("_"), opt_nat, Nat)
  opt_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(
          k.mk_name("acc"), Nat,
          k.mk_apps(
              P["Option.rec10"], Nat, opt_motive,
              k.mk_nat(0),
              k.mk_lam(k.mk_name("v"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(1))),
              k.mk_apps(P["Option.some0"], Nat, b0),
          ),
      ),
  )
  e_opt_rec = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(10), opt_step, k.mk_nat(30))
  check_try_eval("try_eval_nat_rec_option_rec", e_opt_rec, 40)
  print("  [PASS] $vm_try_eval_nat_rec == $whnf on closed Nat.rec (sum_1000, fib_20, pow/gcd/bitwise, Option.rec)")

  # 5. Safe fallback (must return 0, get_error() == 0, check_canaries() == 1)
  def check_fallback(label: str, expr: int):
    v = k.call("vm_try_eval_nat_rec", expr)
    assert v == 0, f"[{label}] Expected fallback 0, got {v}"
    assert k.call("get_error") == 0, f"[{label}] get_error() != 0 after fallback"
    assert k.call("check_canaries") == 1, f"[{label}] CANARY CORRUPTED after fallback!"

  # 5a. Open term with BVar (loose_bvar_range > 0)
  open_bvar = k.mk_apps(P["Nat.rec1"], nat_motive, b0, sum_step, k.mk_nat(20))
  check_fallback("fallback_open_bvar", open_bvar)

  # 5b. Open term with FVar (flags & 1 != 0)
  open_fvar = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_fvar(1), sum_step, k.mk_nat(20))
  check_fallback("fallback_open_fvar", open_fvar)

  # 5c. Unsupported under-applied Nat.add
  check_fallback("fallback_underapplied_nat_add", k.mk_app(P["Nat.add"], k.mk_nat(5)))

  # 5d. Unsupported recursive List.rec
  list_nat = k.mk_app(P["List0"], Nat)
  list_motive = k.mk_lam(k.mk_name("_"), list_nat, Nat)
  list_cons_minor = k.mk_lam(
      k.mk_name("h"), Nat,
      k.mk_lam(k.mk_name("t"), list_nat, k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(1)))),
  )
  e_list_rec = k.mk_apps(P["List.rec10"], Nat, list_motive, k.mk_nat(0), list_cons_minor, k.mk_app(P["List.nil0"], Nat))
  check_fallback("fallback_recursive_list_rec", e_list_rec)

  # 5e. Symbolic Axiom as Nat.rec step (runtime t2 != VAL_CLOS fallback)
  n_mystery = k.mk_name("mystery_step")
  assert k.call("add_axiom", n_mystery, 0, 0, k.mk_arrow(Nat, k.mk_arrow(Nat, Nat))) == 1
  e_sym_step = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), k.mk_const(n_mystery), k.mk_nat(20))
  check_fallback("fallback_axiom_step", e_sym_step)

  # 5f. Out-of-range Nat.pow / Nat.shiftLeft (guards return 0 -> fallback)
  check_fallback("fallback_pow_guard", k.mk_apps(P["Nat.pow"], k.mk_nat(2), k.mk_nat(100000)))
  check_fallback("fallback_shl_guard", k.mk_apps(P["Nat.shiftLeft"], k.mk_nat(1), k.mk_nat(5000)))

  # 5g. Step budget exceeded (N = 2,000,000 > 5,000,000 VM instructions -> clean fallback)
  e_budget = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), sum_step, k.mk_nat(2_000_000))
  check_fallback("fallback_step_budget", e_budget)
  print("  [PASS] $vm_try_eval_nat_rec safe fallback (BVar, FVar, under-applied, List.rec, Axiom, guards, budget)")

  # 6. Epoch auto-reset & warm Compiled Def Cache
  n_inc = k.mk_name("inc_def")
  inc_val = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(1)))
  assert k.call("add_def", n_inc, 0, 0, k.mk_arrow(Nat, Nat), inc_val, 1) == 1
  c_inc = k.mk_const(n_inc)
  inc_decl_id = k.call("env_find", n_inc)
  assert inc_decl_id > 0

  # First call populates Compiled Def Cache for inc_def (no manual vm_reset!)
  inc_step = k.mk_lam(k.mk_name("_"), Nat, k.mk_lam(k.mk_name("ih"), Nat, k.mk_app(c_inc, b0)))
  e_inc50 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), inc_step, k.mk_nat(50))
  check_try_eval("epoch_before_bump", e_inc50, 50)
  cache_slot_addr = 0x3BF00000 + (inc_decl_id << 2)
  cached_off_1 = struct.unpack("<I", k.mem.read(k.store, cache_slot_addr, cache_slot_addr + 4))[0]
  assert cached_off_1 >= 0x3B800000, "Expected inc_def to be cached in Compiled Def Cache"

  # Repeated calls on same epoch keep Compiled Def Cache warm & reclaim top-level bytecode
  for _ in range(200):
    assert k.read_expr_nat(k.call("vm_try_eval_nat_rec", e_inc50)) == 50
  cached_off_2 = struct.unpack("<I", k.mem.read(k.store, cache_slot_addr, cache_slot_addr + 4))[0]
  assert cached_off_2 == cached_off_1, "Compiled Def Cache should stay warm across same-epoch calls"

  # Adding an inductive (Unit2) unconditionally bumps $g_cache_epoch -> next $vm_try_eval_nat_rec auto-resets VM!
  n_unit2 = k.mk_name("Unit2")
  n_unit2_mk = k.mk_name("Unit2.mk")
  c_unit2 = k.mk_const(n_unit2)
  type0 = k.call("expr_mk_sort", P["l1"])
  u2_ctors = k.aux_u32s([n_unit2_mk, c_unit2])
  assert k.call("add_inductive", n_unit2, 0, 0, 0, type0, u2_ctors, 1, 0) == 1

  n_inc2 = k.mk_name("inc2_def")
  inc2_val = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(2)))
  assert k.call("add_def", n_inc2, 0, 0, k.mk_arrow(Nat, Nat), inc2_val, 1) == 1
  c_inc2 = k.mk_const(n_inc2)
  inc2_step = k.mk_lam(k.mk_name("_"), Nat, k.mk_lam(k.mk_name("ih"), Nat, k.mk_app(c_inc2, b0)))
  e_inc2_50 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), inc2_step, k.mk_nat(50))
  # Run e_inc2_50 without calling vm_reset: auto-reset wipes old inc_def slot and compiles inc2_def!
  check_try_eval("epoch_after_bump_new_def", e_inc2_50, 100)
  cached_off_after = struct.unpack("<I", k.mem.read(k.store, cache_slot_addr, cache_slot_addr + 4))[0]
  assert cached_off_after == 0, "Expected epoch auto-reset to clear stale Compiled Def Cache slot!"
  # Re-running e_inc50 cleanly recompiles inc_def in the new epoch
  check_try_eval("epoch_after_bump_old_def", e_inc50, 50)
  assert k.call("get_error") == 0
  assert k.call("check_canaries") == 1
  print("  [PASS] Epoch auto-reset ($g_vm_epoch != $g_cache_epoch) & warm-cache bytecode reclamation\n")


def build_benchmarks(k: VMKernel):
  """Construct the benchmark expressions and their expected Nat results."""
  P = k.setup_prelude()
  Nat = P["Nat"]
  b0, b1 = k.mk_bvar(0), k.mk_bvar(1)
  nat_motive = k.mk_lam(k.mk_name("_"), Nat, Nat)

  # 1. Nat.rec iterative sum: 1 + 2 + ... + 1000 = 500500
  sum_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_app(P["Nat.succ"], b1))),
  )
  e_sum1000 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), sum_step, k.mk_nat(1000))

  # 2a. Nat.rec Fibonacci via Prod: fib(20) = 6765 (linear in CBV VM, memoized in $whnf)
  prod_nn = k.mk_apps(P["Prod00"], Nat, Nat)
  fib_motive = k.mk_lam(k.mk_name("_"), Nat, prod_nn)
  fib_init = k.mk_apps(P["Prod.mk00"], Nat, Nat, k.mk_nat(0), k.mk_nat(1))
  p_fst = k.mk_proj(P["Prod_name"], 0, b0)
  p_snd = k.mk_proj(P["Prod_name"], 1, b0)
  fib_step = k.mk_lam(
      k.mk_name("_"), Nat,
      k.mk_lam(k.mk_name("p"), prod_nn,
               k.mk_apps(P["Prod.mk00"], Nat, Nat, p_snd, k.mk_apps(P["Nat.add"], p_fst, p_snd))),
  )
  e_fib = k.mk_proj(P["Prod_name"], 0, k.mk_apps(P["Nat.rec1"], fib_motive, fib_init, fib_step, k.mk_nat(20)))

  # 2b. Nat.rec factorial: 20! = 2432902008176640000 (hits 32->64-bit promotion!)
  fact_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_app(P["Nat.succ"], b1))),
  )
  e_fact20 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(1), fact_step, k.mk_nat(20))

  # 2c. Nat.rec power loop: 3^50 (arbitrary-precision bignum promotion!)
  pow_step = k.mk_lam(
      k.mk_name("_"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_nat(3))),
  )
  e_pow = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(1), pow_step, k.mk_nat(50))

  # 3. Deep beta / closure application: let f := fun x => x + 3 in f (f (... (f 0))) (depth 500)
  #    Result = 1500
  f_lam = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(3)))
  chain = k.mk_nat(0)
  for _ in range(500):
    chain = k.mk_app(b0, chain)
  e_deep_beta = k.mk_let(k.mk_name("f"), k.mk_arrow(Nat, Nat), f_lam, chain)

  return [
      ("nat_rec_sum_1000", e_sum1000, 500500),
      ("nat_rec_fib_20", e_fib, 6765),
      ("nat_rec_fact_20", e_fact20, 2432902008176640000),
      ("nat_rec_pow_3_50", e_pow, 3**50),
      ("deep_clos_beta_500", e_deep_beta, 1500),
  ]


def run_benchmark_mode(wasm_bytes: bytes, mode_name: str, consume_fuel: bool, aot: bool, iters: int = 5):
  print(f"=== Head-to-Head Benchmark: {mode_name} (iters={iters}) ===")
  k = VMKernel(wasm_bytes, consume_fuel=consume_fuel, aot=aot)
  benches = build_benchmarks(k)

  header = (
      f"{'Benchmark':<20} | {'Compile(ms)':>11} | {'VM Run(ms)':>10} | {'VM Tot(ms)':>10} | "
      f"{'$whnf(ms)':>10} | {'Speedup(run)':>12} | {'Speedup(tot)':>12}"
  )
  if consume_fuel:
    header += f" | {'Fuel($whnf)':>12} | {'Fuel(VM)':>10} | {'Fuel Red':>9}"
  print(header)
  print("-" * len(header))

  rows = []
  for name, expr, expected in benches:
    # Warm up + verify exact equivalence first
    k.clear_whnf_cache()
    w_res = k.call("whnf", expr)
    k.call("vm_reset")
    v_res = k.call("vm_eval_expr", expr)
    assert w_res == v_res, f"[{name}] Mismatch: whnf={w_res} vs vm={v_res}"
    assert k.read_expr_nat(v_res) == expected, f"[{name}] Expected {expected}, got {k.read_expr_nat(v_res)}"

    # Measure $whnf (cold cache each iter)
    whnf_ms_list = []
    whnf_fuel = 0
    for _ in range(iters):
      k.clear_whnf_cache()
      r, ms, fl = k.call_timed("whnf", expr)
      assert r == w_res
      whnf_ms_list.append(ms)
      whnf_fuel = fl

    # Measure compile-only
    comp_ms_list = []
    code_off = 0
    for _ in range(iters):
      k.call("vm_reset")
      code_off, ms, _ = k.call_timed("vm_compile_expr", expr)
      assert code_off >= 0x3B800000
      comp_ms_list.append(ms)

    # Measure VM run-only (on pre-compiled code_off)
    run_ms_list = []
    run_fuel = 0
    for _ in range(iters):
      r, ms, fl = k.call_timed("vm_run_code", code_off)
      assert r == w_res
      run_ms_list.append(ms)
      run_fuel = fl

    # Measure VM total (compile + run via vm_eval_expr)
    tot_ms_list = []
    tot_fuel = 0
    for _ in range(iters):
      k.call("vm_reset")
      r, ms, fl = k.call_timed("vm_eval_expr", expr)
      assert r == w_res
      tot_ms_list.append(ms)
      tot_fuel = fl

    whnf_ms = sorted(whnf_ms_list)[iters // 2]
    comp_ms = sorted(comp_ms_list)[iters // 2]
    run_ms = sorted(run_ms_list)[iters // 2]
    tot_ms = sorted(tot_ms_list)[iters // 2]
    sp_run = whnf_ms / max(run_ms, 1e-9)
    sp_tot = whnf_ms / max(tot_ms, 1e-9)

    line = (
        f"{name:<20} | {comp_ms:11.4f} | {run_ms:10.4f} | {tot_ms:10.4f} | "
        f"{whnf_ms:10.4f} | {sp_run:11.1f}x | {sp_tot:11.1f}x"
    )
    if consume_fuel:
      f_red = whnf_fuel / max(run_fuel, 1)
      line += f" | {whnf_fuel:12,d} | {run_fuel:10,d} | {f_red:8.1f}x"
    print(line)
    rows.append((name, comp_ms, run_ms, tot_ms, whnf_ms, sp_run, sp_tot, whnf_fuel, run_fuel, tot_fuel))

  canary_ok = k.call("check_canaries")
  assert canary_ok == 1, "CANARY CORRUPTED!"
  print(f"Canaries intact: $check_canaries() == {canary_ok}\n")
  return rows


def main():
  wasm_bytes, _ = build.assemble(WAT_FILES)
  print(f"Assembled {WAT_FILES} -> {len(wasm_bytes):,} bytes (VALID)\n")
  run_equivalence_tests(wasm_bytes)
  run_try_eval_nat_rec_tests(wasm_bytes)
  run_benchmark_mode(wasm_bytes, "Wasmtime Fuel-ON", consume_fuel=True, aot=False, iters=5)
  run_benchmark_mode(wasm_bytes, "Wasmtime Fuel-OFF AOT", consume_fuel=False, aot=True, iters=11)


if __name__ == "__main__":
  main()
