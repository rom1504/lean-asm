#!/usr/bin/env python3
"""Wave 10: 4-Tier Head-to-Head Compiler Benchmark & Equivalence Suite.

Compares ALL 4 execution tiers on the 5+1 Lean benchmarks:
  Tier 1: Syntactic $whnf interpreter (Wasmtime Fuel-OFF AOT)
  Tier 2: 08_vm.wat bytecode compiler + br_table VM (Wasmtime Fuel-OFF AOT)
  Tier 3: Lean-to-x86_64 PROT_EXEC Native Machine-Code JIT (x86_64/05_jit.s)
  Tier 4: Hand-written Gold-Standard x86_64 assembly (x86_64/gold_bench.s)

Verifies exact numerical equivalence across all 4 tiers and reports
compile µs, native run µs, JIT/Gold overhead ratio, and $whnf/JIT speedup.
"""

from __future__ import annotations

import ctypes
import os
import struct
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
X86_DIR = Path(__file__).resolve().parent
JIT_LIB_PATH = X86_DIR / "build" / "libjit_bench.so"

sys.path.insert(0, str(ROOT / "harness"))
sys.path.insert(0, str(ROOT / "tests"))

import build as wasm_build
import wasmtime


# =============================================================================
# Tier 3 & 4: Native x86_64 Kernel + PROT_EXEC JIT + Gold Assembly (ctypes)
# =============================================================================

class NativeX86JIT:
  """ctypes binding to x86_64/build/libjit_bench.so."""

  def __init__(self, lib_path: Path = JIT_LIB_PATH):
    if not lib_path.is_file():
      raise FileNotFoundError(f"Shared library not found: {lib_path} (run `make -C x86_64`)")
    self.lib = ctypes.CDLL(str(lib_path))
    L = self.lib

    L.jit_lib_init.argtypes = []
    L.jit_lib_init.restype = ctypes.c_int

    L.jit_reset.argtypes = []
    L.jit_reset.restype = None

    L.jit_code_size.argtypes = []
    L.jit_code_size.restype = ctypes.c_uint32

    L.jit_compile.argtypes = [ctypes.c_uint32]
    L.jit_compile.restype = ctypes.c_void_p

    L.jit_run_code.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)]
    L.jit_run_code.restype = ctypes.c_uint64

    L.jit_compile_and_run.argtypes = [ctypes.c_uint32]
    L.jit_compile_and_run.restype = ctypes.c_uint32

    L.jit_bench_compile.argtypes = [
        ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint64)
    ]
    L.jit_bench_compile.restype = ctypes.c_void_p

    L.jit_bench_run.argtypes = [
        ctypes.c_void_p, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64)
    ]
    L.jit_bench_run.restype = ctypes.c_uint64

    # Gold benchmarks + native timer
    L.bench_repeat_gold.argtypes = [
        ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64,
        ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)
    ]
    L.bench_repeat_gold.restype = ctypes.c_uint64

    # C-ABI kernel wrappers
    L.c_str_intern.argtypes = [ctypes.c_char_p, ctypes.c_uint32]
    L.c_str_intern.restype = ctypes.c_uint32
    L.c_name_mk_str.argtypes = [ctypes.c_uint32, ctypes.c_uint32]
    L.c_name_mk_str.restype = ctypes.c_uint32
    L.c_level_mk_succ.argtypes = [ctypes.c_uint32]
    L.c_level_mk_succ.restype = ctypes.c_uint32
    L.c_level_mk_param.argtypes = [ctypes.c_uint32]
    L.c_level_mk_param.restype = ctypes.c_uint32
    L.c_level_mk_max.argtypes = [ctypes.c_uint32, ctypes.c_uint32]
    L.c_level_mk_max.restype = ctypes.c_uint32
    L.c_aux_alloc_write.argtypes = [ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32]
    L.c_aux_alloc_write.restype = ctypes.c_uint32
    L.c_expr_mk_bvar.argtypes = [ctypes.c_uint32]
    L.c_expr_mk_bvar.restype = ctypes.c_uint32
    L.c_expr_mk_sort.argtypes = [ctypes.c_uint32]
    L.c_expr_mk_sort.restype = ctypes.c_uint32
    L.c_expr_mk_const.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_const.restype = ctypes.c_uint32
    L.c_expr_mk_app.argtypes = [ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_app.restype = ctypes.c_uint32
    L.c_expr_mk_lam.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_lam.restype = ctypes.c_uint32
    L.c_expr_mk_forall.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_forall.restype = ctypes.c_uint32
    L.c_expr_mk_let.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_let.restype = ctypes.c_uint32
    L.c_expr_mk_lit_nat.argtypes = [ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_lit_nat.restype = ctypes.c_uint32
    L.c_expr_mk_proj.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    L.c_expr_mk_proj.restype = ctypes.c_uint32
    L.c_add_axiom.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32]
    L.c_add_axiom.restype = ctypes.c_uint32
    L.c_add_inductive_group.argtypes = [
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32
    ]
    L.c_add_inductive_group.restype = ctypes.c_uint32
    L.c_whnf.argtypes = [ctypes.c_uint32]
    L.c_whnf.restype = ctypes.c_uint32
    L.c_clear_whnf_cache.argtypes = []
    L.c_clear_whnf_cache.restype = None
    L.c_read_nat.argtypes = [ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32]
    L.c_read_nat.restype = ctypes.c_int32
    L.c_check_canaries.argtypes = []
    L.c_check_canaries.restype = ctypes.c_uint32
    L.c_get_error.argtypes = []
    L.c_get_error.restype = ctypes.c_uint32

    assert L.jit_lib_init() == 1, "jit_lib_init() failed!"

  def mk_name(self, dotted: str) -> int:
    cur = 0
    for part in dotted.split("."):
      b = part.encode("utf-8")
      soff = self.lib.c_str_intern(b, len(b))
      cur = self.lib.c_name_mk_str(cur, soff)
    return cur

  def aux_u32s(self, vals: list[int]) -> int:
    if not vals:
      return 0
    arr = (ctypes.c_uint32 * len(vals))(*vals)
    return self.lib.c_aux_alloc_write(arr, len(vals))

  def mk_const(self, name: int, lvls: list[int] | None = None) -> int:
    lvls = lvls or []
    off = self.aux_u32s(lvls)
    return self.lib.c_expr_mk_const(name, off, len(lvls))

  def mk_app(self, fn: int, arg: int) -> int:
    return self.lib.c_expr_mk_app(fn, arg)

  def mk_apps(self, fn: int, *args: int) -> int:
    cur = fn
    for a in args:
      cur = self.mk_app(cur, a)
    return cur

  def mk_bvar(self, idx: int) -> int:
    return self.lib.c_expr_mk_bvar(idx)

  def mk_lam(self, name: int, dom: int, body: int, binfo: int = 0) -> int:
    return self.lib.c_expr_mk_lam(name, dom, body, binfo)

  def mk_forall(self, name: int, dom: int, body: int, binfo: int = 0) -> int:
    return self.lib.c_expr_mk_forall(name, dom, body, binfo)

  def mk_arrow(self, dom: int, cod: int) -> int:
    return self.mk_forall(0, dom, cod, 0)

  def mk_let(self, name: int, ty: int, val: int, body: int) -> int:
    return self.lib.c_expr_mk_let(name, ty, val, body)

  def mk_nat(self, n: int) -> int:
    assert 0 <= n < (1 << 64)
    return self.lib.c_expr_mk_lit_nat(n & 0xFFFFFFFF, (n >> 32) & 0xFFFFFFFF)

  def mk_proj(self, sname: int, idx: int, e: int) -> int:
    return self.lib.c_expr_mk_proj(sname, idx, e)

  def read_nat(self, expr_id: int) -> int:
    buf = (ctypes.c_uint32 * 16)()
    n = self.lib.c_read_nat(expr_id, buf, 16)
    assert n > 0, f"Expected LitNat for expr {expr_id}, got n={n}"
    val = 0
    for i in range(n - 1, -1, -1):
      val = (val << 32) | int(buf[i])
    return val

  def setup_prelude(self) -> dict[str, int]:
    """Construct well-known names & Expr handles for Nat, Bool, Prod."""
    l0 = 0
    l1 = self.lib.c_level_mk_succ(l0)
    P = {
        "l0": l0,
        "l1": l1,
        "Nat": self.mk_const(self.mk_name("Nat")),
        "Nat.zero": self.mk_const(self.mk_name("Nat.zero")),
        "Nat.succ": self.mk_const(self.mk_name("Nat.succ")),
        "Nat.pred": self.mk_const(self.mk_name("Nat.pred")),
        "Nat.add": self.mk_const(self.mk_name("Nat.add")),
        "Nat.sub": self.mk_const(self.mk_name("Nat.sub")),
        "Nat.mul": self.mk_const(self.mk_name("Nat.mul")),
        "Nat.div": self.mk_const(self.mk_name("Nat.div")),
        "Nat.mod": self.mk_const(self.mk_name("Nat.mod")),
        "Nat.beq": self.mk_const(self.mk_name("Nat.beq")),
        "Nat.ble": self.mk_const(self.mk_name("Nat.ble")),
        "Nat.rec1": self.mk_const(self.mk_name("Nat.rec"), [l1]),
        "Bool": self.mk_const(self.mk_name("Bool")),
        "Bool.false": self.mk_const(self.mk_name("Bool.false")),
        "Bool.true": self.mk_const(self.mk_name("Bool.true")),
        "Bool.rec1": self.mk_const(self.mk_name("Bool.rec"), [l1]),
        "Prod_name": self.mk_name("Prod"),
        "Prod00": self.mk_const(self.mk_name("Prod"), [l0, l0]),
        "Prod.mk00": self.mk_const(self.mk_name("Prod.mk"), [l0, l0]),
    }
    return P

  def build_benchmarks(self, P: dict[str, int]):
    Nat = P["Nat"]
    b0, b1 = self.mk_bvar(0), self.mk_bvar(1)
    nat_motive = self.mk_lam(self.mk_name("_"), Nat, Nat)

    sum_step = self.mk_lam(
        self.mk_name("n"), Nat,
        self.mk_lam(self.mk_name("ih"), Nat,
                    self.mk_apps(P["Nat.add"], b0, self.mk_app(P["Nat.succ"], b1))),
    )
    e_sum1000 = self.mk_apps(P["Nat.rec1"], nat_motive, self.mk_nat(0), sum_step, self.mk_nat(1000))
    e_sum100000 = self.mk_apps(P["Nat.rec1"], nat_motive, self.mk_nat(0), sum_step, self.mk_nat(100000))

    prod_nn = self.mk_apps(P["Prod00"], Nat, Nat)
    fib_motive = self.mk_lam(self.mk_name("_"), Nat, prod_nn)
    fib_init = self.mk_apps(P["Prod.mk00"], Nat, Nat, self.mk_nat(0), self.mk_nat(1))
    p_fst = self.mk_proj(P["Prod_name"], 0, b0)
    p_snd = self.mk_proj(P["Prod_name"], 1, b0)
    fib_step = self.mk_lam(
        self.mk_name("_"), Nat,
        self.mk_lam(self.mk_name("p"), prod_nn,
                    self.mk_apps(P["Prod.mk00"], Nat, Nat, p_snd,
                                 self.mk_apps(P["Nat.add"], p_fst, p_snd))),
    )
    e_fib20 = self.mk_proj(P["Prod_name"], 0,
                           self.mk_apps(P["Nat.rec1"], fib_motive, fib_init, fib_step, self.mk_nat(20)))

    fact_step = self.mk_lam(
        self.mk_name("n"), Nat,
        self.mk_lam(self.mk_name("ih"), Nat,
                    self.mk_apps(P["Nat.mul"], b0, self.mk_app(P["Nat.succ"], b1))),
    )
    e_fact20 = self.mk_apps(P["Nat.rec1"], nat_motive, self.mk_nat(1), fact_step, self.mk_nat(20))

    pow_step = self.mk_lam(
        self.mk_name("_"), Nat,
        self.mk_lam(self.mk_name("ih"), Nat,
                    self.mk_apps(P["Nat.mul"], b0, self.mk_nat(3))),
    )
    e_pow = self.mk_apps(P["Nat.rec1"], nat_motive, self.mk_nat(1), pow_step, self.mk_nat(50))

    f_lam = self.mk_lam(self.mk_name("x"), Nat, self.mk_apps(P["Nat.add"], b0, self.mk_nat(3)))
    chain = self.mk_nat(0)
    for _ in range(500):
      chain = self.mk_app(b0, chain)
    e_deep_beta = self.mk_let(self.mk_name("f"), self.mk_arrow(Nat, Nat), f_lam, chain)

    return {
        "nat_rec_sum_1000":   (e_sum1000,   500500),
        "nat_rec_sum_100000": (e_sum100000, 5000050000),
        "nat_rec_fib_20":     (e_fib20,     6765),
        "nat_rec_fact_20":    (e_fact20,    2432902008176640000),
        "nat_rec_pow_3_50":   (e_pow,       3**50),
        "deep_clos_beta_500": (e_deep_beta, 1500),
    }

  def run_jit_unit_tests(self, P: dict[str, int]):
    Nat = P["Nat"]
    b0 = self.mk_bvar(0)
    cases = [
        ("lit_0",       self.mk_nat(0), 0),
        ("lit_42",      self.mk_nat(42), 42),
        ("lit_u64",     self.mk_nat(0x123456789ABCDEF0), 0x123456789ABCDEF0),
        ("nat_succ",    self.mk_app(P["Nat.succ"], self.mk_nat(99)), 100),
        ("nat_pred_0",  self.mk_app(P["Nat.pred"], self.mk_nat(0)), 0),
        ("nat_pred_7",  self.mk_app(P["Nat.pred"], self.mk_nat(7)), 6),
        ("nat_add",     self.mk_apps(P["Nat.add"], self.mk_nat(123), self.mk_nat(456)), 579),
        ("nat_sub_ok",  self.mk_apps(P["Nat.sub"], self.mk_nat(50), self.mk_nat(17)), 33),
        ("nat_sub_sat", self.mk_apps(P["Nat.sub"], self.mk_nat(3), self.mk_nat(10)), 0),
        ("nat_mul",     self.mk_apps(P["Nat.mul"], self.mk_nat(12345), self.mk_nat(6789)), 12345 * 6789),
        ("nat_div_ok",  self.mk_apps(P["Nat.div"], self.mk_nat(100), self.mk_nat(7)), 14),
        ("nat_div_0",   self.mk_apps(P["Nat.div"], self.mk_nat(100), self.mk_nat(0)), 0),
        ("nat_mod_ok",  self.mk_apps(P["Nat.mod"], self.mk_nat(100), self.mk_nat(7)), 2),
        ("nat_mod_0",   self.mk_apps(P["Nat.mod"], self.mk_nat(100), self.mk_nat(0)), 100),
        ("nat_beq_t",   self.mk_apps(P["Nat.beq"], self.mk_nat(42), self.mk_nat(42)), 1),
        ("nat_beq_f",   self.mk_apps(P["Nat.beq"], self.mk_nat(42), self.mk_nat(43)), 0),
        ("nat_ble_t",   self.mk_apps(P["Nat.ble"], self.mk_nat(10), self.mk_nat(20)), 1),
        ("nat_ble_f",   self.mk_apps(P["Nat.ble"], self.mk_nat(21), self.mk_nat(20)), 0),
        ("let_scalar",  self.mk_let(self.mk_name("x"), Nat, self.mk_nat(21),
                                    self.mk_apps(P["Nat.add"], b0, b0)), 42),
        ("beta_direct", self.mk_app(self.mk_lam(self.mk_name("x"), Nat,
                                                self.mk_apps(P["Nat.mul"], b0, b0)),
                                    self.mk_nat(13)), 169),
        ("prod_proj0",  self.mk_proj(P["Prod_name"], 0,
                                     self.mk_apps(P["Prod.mk00"], Nat, Nat,
                                                  self.mk_nat(11), self.mk_nat(22))), 11),
        ("prod_proj1",  self.mk_proj(P["Prod_name"], 1,
                                     self.mk_apps(P["Prod.mk00"], Nat, Nat,
                                                  self.mk_nat(11), self.mk_nat(22))), 22),
        ("bool_rec_t",  self.mk_apps(P["Bool.rec1"],
                                     self.mk_lam(self.mk_name("_"), P["Bool"], Nat),
                                     self.mk_nat(111), self.mk_nat(222),
                                     self.mk_apps(P["Nat.beq"], self.mk_nat(5), self.mk_nat(5))), 222),
        ("bool_rec_f",  self.mk_apps(P["Bool.rec1"],
                                     self.mk_lam(self.mk_name("_"), P["Bool"], Nat),
                                     self.mk_nat(111), self.mk_nat(222),
                                     self.mk_apps(P["Nat.beq"], self.mk_nat(5), self.mk_nat(6))), 111),
    ]
    for name, expr, expected in cases:
      self.lib.jit_reset()
      res_expr = self.lib.jit_compile_and_run(expr)
      assert res_expr != 0, f"[JIT unit {name}] jit_compile_and_run returned 0!"
      val = self.read_nat(res_expr)
      assert val == expected, f"[JIT unit {name}] expected {expected}, got {val}"
    assert self.lib.c_check_canaries() == 1, "Canaries corrupted after JIT unit tests!"
    print(f"=== JIT Unit Tests: {len(cases)}/{len(cases)} PASSED (canaries intact) ===")


# =============================================================================
# Tier 1 & 2: Wasmtime Fuel-OFF AOT ($whnf + 08_vm.wat)
# =============================================================================

def build_wasm_tier12():
  from test_vm import VMKernel, WAT_FILES
  wasm_bytes, _ = wasm_build.assemble(WAT_FILES)
  k = VMKernel(wasm_bytes, consume_fuel=False, aot=True)
  P = k.setup_prelude()
  Nat = P["Nat"]
  b0, b1 = k.mk_bvar(0), k.mk_bvar(1)
  nat_motive = k.mk_lam(k.mk_name("_"), Nat, Nat)

  sum_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_app(P["Nat.succ"], b1))),
  )
  e_sum1000 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), sum_step, k.mk_nat(1000))
  e_sum100000 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(0), sum_step, k.mk_nat(100000))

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
  e_fib20 = k.mk_proj(P["Prod_name"], 0, k.mk_apps(P["Nat.rec1"], fib_motive, fib_init, fib_step, k.mk_nat(20)))

  fact_step = k.mk_lam(
      k.mk_name("n"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_app(P["Nat.succ"], b1))),
  )
  e_fact20 = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(1), fact_step, k.mk_nat(20))

  pow_step = k.mk_lam(
      k.mk_name("_"), Nat,
      k.mk_lam(k.mk_name("ih"), Nat, k.mk_apps(P["Nat.mul"], b0, k.mk_nat(3))),
  )
  e_pow = k.mk_apps(P["Nat.rec1"], nat_motive, k.mk_nat(1), pow_step, k.mk_nat(50))

  f_lam = k.mk_lam(k.mk_name("x"), Nat, k.mk_apps(P["Nat.add"], b0, k.mk_nat(3)))
  chain = k.mk_nat(0)
  for _ in range(500):
    chain = k.mk_app(b0, chain)
  e_deep_beta = k.mk_let(k.mk_name("f"), k.mk_arrow(Nat, Nat), f_lam, chain)

  exprs = {
      "nat_rec_sum_1000":   e_sum1000,
      "nat_rec_sum_100000": e_sum100000,
      "nat_rec_fib_20":     e_fib20,
      "nat_rec_fact_20":    e_fact20,
      "nat_rec_pow_3_50":   e_pow,
      "deep_clos_beta_500": e_deep_beta,
  }
  return k, exprs


def main():
  jit = NativeX86JIT()
  P = jit.setup_prelude()
  jit.run_jit_unit_tests(P)
  jit_benches = jit.build_benchmarks(P)

  wasm_k, wasm_exprs = build_wasm_tier12()

  # Map each benchmark to its Gold-Standard x86_64 function pointer & args
  L = jit.lib
  gold_hi = ctypes.c_uint64(0)
  gold_specs = {
      "nat_rec_sum_1000":   (ctypes.cast(L.gold_nat_rec_sum, ctypes.c_void_p).value,   1000, 0, 0, 50000),
      "nat_rec_sum_100000": (ctypes.cast(L.gold_nat_rec_sum, ctypes.c_void_p).value, 100000, 0, 0, 2000),
      "nat_rec_fib_20":     (ctypes.cast(L.gold_nat_rec_fib, ctypes.c_void_p).value,     20, 0, 0, 200000),
      "nat_rec_fact_20":    (ctypes.cast(L.gold_nat_rec_fact, ctypes.c_void_p).value,    20, 0, 0, 200000),
      "nat_rec_pow_3_50":   (ctypes.cast(L.gold_nat_rec_pow, ctypes.c_void_p).value,      3, 50, ctypes.addressof(gold_hi), 100000),
      "deep_clos_beta_500": (ctypes.cast(L.gold_deep_clos_beta, ctypes.c_void_p).value, 500, 0, 0, 50000),
  }

  print("\n=== 4-Tier Head-to-Head Compiler Benchmark (all times in µs, median) ===")
  hdr = (
      f"{'Benchmark':<19} | {'T1:$whnf':>10} | {'T2:VM run':>10} | "
      f"{'T3:JIT cmp':>10} | {'T3:JIT run':>10} | {'T4:Gold':>9} | "
      f"{'JIT/Gold':>8} | {'$whnf/JIT':>10} | {'Code(B)':>7}"
  )
  print(hdr)
  print("-" * len(hdr))

  for name in (
      "nat_rec_sum_1000",
      "nat_rec_sum_100000",
      "nat_rec_fib_20",
      "nat_rec_fact_20",
      "nat_rec_pow_3_50",
      "deep_clos_beta_500",
  ):
    jit_expr, expected = jit_benches[name]
    wasm_expr = wasm_exprs[name]

    # --- Tier 1: Syntactic $whnf (Wasmtime Fuel-OFF AOT) ---
    t1_iters = 1 if name == "nat_rec_sum_100000" else 5
    t1_us_list = []
    t1_val = None
    for _ in range(t1_iters):
      wasm_k.clear_whnf_cache()
      w_res, w_ms, _ = wasm_k.call_timed("whnf", wasm_expr)
      t1_val = wasm_k.read_expr_nat(w_res)
      t1_us_list.append(w_ms * 1000.0)
    assert t1_val == expected, f"[{name}] Tier 1 ($whnf) mismatch: {t1_val} != {expected}"
    t1_us = sorted(t1_us_list)[len(t1_us_list) // 2]

    # --- Tier 2: 08_vm.wat bytecode VM (Wasmtime Fuel-OFF AOT) ---
    wasm_k.call("vm_reset")
    code_off = wasm_k.call("vm_compile_expr", wasm_expr)
    assert code_off >= 0x3B800000
    t2_iters = 5 if name == "nat_rec_sum_100000" else 11
    t2_us_list = []
    t2_val = None
    for _ in range(t2_iters):
      v_res, v_ms, _ = wasm_k.call_timed("vm_run_code", code_off)
      t2_val = wasm_k.read_expr_nat(v_res)
      t2_us_list.append(v_ms * 1000.0)
    assert t2_val == expected, f"[{name}] Tier 2 (08_vm.wat) mismatch: {t2_val} != {expected}"
    t2_us = sorted(t2_us_list)[len(t2_us_list) // 2]

    # --- Tier 3: Lean-to-x86_64 PROT_EXEC JIT (05_jit.s) ---
    # 3a. Verify end-to-end jit_compile_and_run (compile + native exec + quote to LitNat ExprId)
    L.jit_reset()
    quoted_expr = L.jit_compile_and_run(jit_expr)
    assert quoted_expr != 0, f"[{name}] jit_compile_and_run failed!"
    t3_quoted_val = jit.read_nat(quoted_expr)
    assert t3_quoted_val == expected, f"[{name}] Tier 3 (JIT quoted) mismatch: {t3_quoted_val} != {expected}"
    code_bytes = L.jit_code_size()

    # 3b. Measure JIT compile time (µs) via native clock_gettime loop
    comp_ns = ctypes.c_uint64(0)
    comp_iters = 5000 if name != "deep_clos_beta_500" else 500
    code_ptr = L.jit_bench_compile(jit_expr, comp_iters, ctypes.byref(comp_ns))
    assert code_ptr, f"[{name}] jit_bench_compile returned NULL!"
    t3_cmp_us = (comp_ns.value / comp_iters) / 1000.0

    # 3c. Measure JIT native run time (µs) via native clock_gettime loop
    fn_ptr, a1, a2, a3, run_iters = gold_specs[name]
    jit_ns = ctypes.c_uint64(0)
    jit_hi = ctypes.c_uint64(0)
    jit_lo = L.jit_bench_run(code_ptr, run_iters, ctypes.byref(jit_ns), ctypes.byref(jit_hi))
    t3_val = jit_lo | (jit_hi.value << 64)
    assert t3_val == expected, f"[{name}] Tier 3 (JIT native) mismatch: {t3_val} != {expected}"
    t3_run_us = (jit_ns.value / run_iters) / 1000.0

    # --- Tier 4: Hand-written Gold-Standard x86_64 (gold_bench.s) ---
    gold_hi.value = 0
    gold_ns = ctypes.c_uint64(0)
    gold_lo = L.bench_repeat_gold(fn_ptr, a1, a2, a3, run_iters, ctypes.byref(gold_ns))
    t4_val = gold_lo | (gold_hi.value << 64)
    assert t4_val == expected, f"[{name}] Tier 4 (Gold x86_64) mismatch: {t4_val} != {expected}"
    t4_us = (gold_ns.value / run_iters) / 1000.0

    ratio = t3_run_us / max(t4_us, 1e-9)
    speedup = t1_us / max(t3_run_us, 1e-9)

    print(
        f"{name:<19} | {t1_us:10.2f} | {t2_us:10.3f} | "
        f"{t3_cmp_us:10.3f} | {t3_run_us:10.4f} | {t4_us:9.4f} | "
        f"{ratio:7.2f}x | {speedup:9.0f}x | {code_bytes:7d}"
    )

  assert L.c_check_canaries() == 1, "x86_64 canaries corrupted!"
  assert wasm_k.call("check_canaries") == 1, "Wasm canaries corrupted!"
  print("\nALL 4 TIERS VERIFIED NUMERICALLY EQUIVALENT (canaries intact)!")


if __name__ == "__main__":
  main()
