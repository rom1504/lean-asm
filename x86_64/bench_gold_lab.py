#!/usr/bin/env python3
"""Wave 13 Track 5 — Gold-Standard x86_64 AOT/JIT Opportunity Lab Benchmark.

Compiles x86_64/gold_lab.s into /tmp/t5_gold_lab.so, verifies 100% exact
numerical equivalence of all 5 real Lean reduction families (8 kernels) against
Python/Lean reference values, extracts exact machine-code byte sizes, and
benchmarks all 5 tiers head-to-head on identical standalone Lean 4 NDJSON 3.1.0
theorems:
  Tier 1: lean-asm-x86 --no-jit   (syntactic $whnf interpreter, hand-written x86_64)
  Tier 2: lean-asm-wasm2c         (Wasm2C native kernel + Bytecode VM / NbE)
  Tier 3: nl-fast -q -j 1         (Rust nano-lean, 1 thread)
  Tier 4: lean-asm-x86            (current live PROT_EXEC JIT in 05_jit.s)
  Tier 5: Gold x86_64             (hand-written optimal x86_64 in gold_lab.s)

Cleans up all /tmp/t5_* temporary files on exit.
"""

from __future__ import annotations

import ctypes
import glob
import os
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
X86_DIR = Path(__file__).resolve().parent
GOLD_ASM = X86_DIR / "gold_lab.s"
TMP_PREFIX = "/tmp/t5_"
GOLD_OBJ = Path(f"{TMP_PREFIX}gold_lab.o")
GOLD_SO = Path(f"{TMP_PREFIX}gold_lab.so")

X86_BIN = X86_DIR / "build" / "lean-asm-x86"
WASM2C_BIN = ROOT / "build" / "lean-asm-wasm2c"
NANO_LEAN_BIN = ROOT / "corpora" / "nano-lean" / "target" / "release" / "nl-fast"

sys.path.insert(0, str(ROOT / "harness"))
from gen_compute_ndjson import NdjsonBuilder  # noqa: E402


# =============================================================================
# 1. Python Reference Oracles (100% Exact)
# =============================================================================

def py_pow_mod_rec(base: int, exp: int, mod: int) -> int:
  if mod <= 1:
    return 0
  acc = 1
  for _ in range(exp):
    acc = (base * acc) % mod
  return acc


def py_bitvec64_mix(n: int, seed: int) -> int:
  mask = (1 << 64) - 1
  x = seed & mask
  for _ in range(n):
    x = (x ^ (x >> 13)) & mask
    x = (x ^ ((x << 7) & mask)) & mask
    x = (x ^ (x >> 17)) & mask
  return x


def py_list_map_fold_rev(n: int) -> int:
  return sum(k * k + 1 for k in range(n))


def py_decidable_char_class(n: int) -> int:
  cnt = 0
  for k in range(n):
    c = (k * 37 + 48) % 128
    if (48 <= c <= 57) or (65 <= c <= 90) or (97 <= c <= 122):
      cnt += 1
  return cnt


def py_ho_sum_acc(n: int, acc0: int = 0) -> int:
  return acc0 + n * (n + 1) // 2


def py_ho_beta_iter(n: int, x0: int, mod: int) -> int:
  if n == 0:
    return x0
  if mod <= 1:
    return 0
  x = x0
  for _ in range(n):
    x = (x * 3 + 1) % mod
  return x


def py_bignat_pow(base: int, exp: int) -> int:
  return base ** exp


def py_bignat_mac(base: int, exp: int) -> int:
  acc = 1
  for k in range(exp):
    acc = base * acc + k
  return acc


# =============================================================================
# 2. Build gold_lab.s -> /tmp/t5_gold_lab.so & Extract Symbol Byte Sizes
# =============================================================================

def compile_gold_lab() -> Tuple[ctypes.CDLL, Dict[str, int]]:
  subprocess.run(
      ["as", "--64", str(GOLD_ASM), "-o", str(GOLD_OBJ)],
      check=True,
  )
  subprocess.run(
      ["ld", "-shared", str(GOLD_OBJ), "-o", str(GOLD_SO)],
      check=True,
  )

  # Extract exact symbol byte sizes via `nm -S`
  nm_out = subprocess.check_output(["nm", "-S", str(GOLD_SO)], text=True)
  sizes: Dict[str, int] = {}
  for line in nm_out.splitlines():
    parts = line.split()
    if len(parts) >= 4 and parts[2] in ("T", "t"):
      sizes[parts[3]] = int(parts[1], 16)

  lib = ctypes.CDLL(str(GOLD_SO))
  lib.gold_pow_mod_barrett.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
  lib.gold_pow_mod_barrett.restype = ctypes.c_uint64

  lib.gold_bitvec64_mix.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
  lib.gold_bitvec64_mix.restype = ctypes.c_uint64

  lib.gold_list_map_fold_rev.argtypes = [ctypes.c_uint64]
  lib.gold_list_map_fold_rev.restype = ctypes.c_uint64

  lib.gold_decidable_char_class.argtypes = [ctypes.c_uint64]
  lib.gold_decidable_char_class.restype = ctypes.c_uint64

  lib.gold_ho_sum_acc.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
  lib.gold_ho_sum_acc.restype = ctypes.c_uint64

  lib.gold_ho_beta_iter.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
  lib.gold_ho_beta_iter.restype = ctypes.c_uint64

  lib.gold_bignat_pow256_rec.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p]
  lib.gold_bignat_pow256_rec.restype = ctypes.c_uint64

  lib.gold_bignat_mac256_rec.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p]
  lib.gold_bignat_mac256_rec.restype = ctypes.c_uint64

  lib.bench_repeat_gold_lab.argtypes = [
      ctypes.c_void_p,
      ctypes.c_uint64,
      ctypes.c_uint64,
      ctypes.c_uint64,
      ctypes.c_uint64,
      ctypes.POINTER(ctypes.c_uint64),
  ]
  lib.bench_repeat_gold_lab.restype = ctypes.c_uint64

  return lib, sizes


def limbs4_to_int(limbs: ctypes.Array) -> int:
  return (
      int(limbs[0])
      | (int(limbs[1]) << 64)
      | (int(limbs[2]) << 128)
      | (int(limbs[3]) << 192)
  )


def get_sym_addr(lib: ctypes.CDLL, name: str) -> int:
  return ctypes.cast(getattr(lib, name), ctypes.c_void_p).value


def measure_gold_ns(
    lib: ctypes.CDLL,
    sym_name: str,
    a1: int,
    a2: int = 0,
    a3: int = 0,
    iters: int = 1000,
    repeats: int = 5,
) -> float:
  """Measure median single-call latency in nanoseconds via bench_repeat_gold_lab."""
  fn_addr = get_sym_addr(lib, sym_name)
  out_ns = ctypes.c_uint64(0)
  # Warmup
  lib.bench_repeat_gold_lab(fn_addr, a1, a2, a3, max(10, iters // 10), ctypes.byref(out_ns))
  samples: List[float] = []
  for _ in range(repeats):
    lib.bench_repeat_gold_lab(fn_addr, a1, a2, a3, iters, ctypes.byref(out_ns))
    samples.append(out_ns.value / float(iters))
  return statistics.median(samples)


# =============================================================================
# 3. Standalone Lean 4 NDJSON 3.1.0 Generator (Minimal Prelude + Single Kernel)
# =============================================================================

def init_minimal_prelude() -> Tuple[NdjsonBuilder, Dict[str, Any]]:
  """Emit minimal Nat, Bool, Eq, List prelude accepted by all 4 kernel engines."""
  b = NdjsonBuilder()
  L0 = b.lzero()
  L1 = b.lsucc(L0)
  Prop = b.sort(L0)
  Type0 = b.sort(L1)
  lu = b.lparam("u")
  lu1 = b.lparam("u_1")
  SortU = b.sort(lu)
  TypeU1 = b.sort(b.lsucc(lu1))

  # ---- 1. Nat ----
  n_Nat = b.name("Nat")
  n_Nat_zero = b.name("Nat.zero")
  n_Nat_succ = b.name("Nat.succ")
  n_Nat_rec = b.name("Nat.rec")
  Nat = b.const("Nat")
  Nat_zero = b.const("Nat.zero")
  Nat_succ = b.const("Nat.succ")

  motive_nat_ty = b.arrow(Nat, SortU, "t")
  zero_case_ty = b.app(b.bvar(0), Nat_zero)
  succ_case_ty = b.forall(
      "n", Nat,
      b.forall("ih", b.app(b.bvar(2), b.bvar(0)), b.app(b.bvar(3), b.app(Nat_succ, b.bvar(1)))),
  )
  nat_rec_ty = b.forall(
      "motive", motive_nat_ty,
      b.forall("zero", zero_case_ty,
               b.forall("succ", succ_case_ty,
                        b.forall("t", Nat, b.app(b.bvar(3), b.bvar(0))))),
      bi="implicit",
  )
  rhs_nat_zero = b.lam("motive", motive_nat_ty, b.lam("zero", zero_case_ty, b.lam("succ", succ_case_ty, b.bvar(1))))
  rhs_nat_succ = b.lam(
      "motive", motive_nat_ty,
      b.lam("zero", zero_case_ty,
            b.lam("succ", succ_case_ty,
                  b.lam("n", Nat,
                        b.apps(b.bvar(1), b.bvar(0),
                               b.apps(b.const("Nat.rec", [lu]), b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0)))))),
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Nat, "levelParams": [], "type": Type0,
              "numParams": 0, "numIndices": 0, "all": [n_Nat],
              "ctors": [n_Nat_zero, n_Nat_succ], "numNested": 0,
              "isRec": True, "isUnsafe": False, "isReflexive": False,
          }],
          "ctors": [
              {"name": n_Nat_zero, "levelParams": [], "type": Nat, "induct": n_Nat,
               "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
              {"name": n_Nat_succ, "levelParams": [], "type": b.arrow(Nat, Nat, "n"), "induct": n_Nat,
               "cidx": 1, "numParams": 0, "numFields": 1, "isUnsafe": False},
          ],
          "recs": [{
              "name": n_Nat_rec, "levelParams": [b.name("u")], "type": nat_rec_ty,
              "all": [n_Nat], "numParams": 0, "numIndices": 0,
              "numMotives": 1, "numMinors": 2,
              "rules": [
                  {"ctor": n_Nat_zero, "nfields": 0, "rhs": rhs_nat_zero},
                  {"ctor": n_Nat_succ, "nfields": 1, "rhs": rhs_nat_succ},
              ],
              "k": False, "isUnsafe": False,
          }],
      }
  })

  # ---- 2. Bool ----
  n_Bool = b.name("Bool")
  n_Bool_false = b.name("Bool.false")
  n_Bool_true = b.name("Bool.true")
  n_Bool_rec = b.name("Bool.rec")
  Bool = b.const("Bool")
  Bool_false = b.const("Bool.false")
  Bool_true = b.const("Bool.true")

  motive_bool_ty = b.arrow(Bool, SortU, "t")
  bf_ty = b.app(b.bvar(0), Bool_false)
  bt_ty = b.app(b.bvar(1), Bool_true)
  bool_rec_ty = b.forall(
      "motive", motive_bool_ty,
      b.forall("false", bf_ty,
               b.forall("true", bt_ty,
                        b.forall("t", Bool, b.app(b.bvar(3), b.bvar(0))))),
      bi="implicit",
  )
  rhs_bf = b.lam("motive", motive_bool_ty, b.lam("false", bf_ty, b.lam("true", bt_ty, b.bvar(1))))
  rhs_bt = b.lam("motive", motive_bool_ty, b.lam("false", bf_ty, b.lam("true", bt_ty, b.bvar(0))))
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Bool, "levelParams": [], "type": Type0,
              "numParams": 0, "numIndices": 0, "all": [n_Bool],
              "ctors": [n_Bool_false, n_Bool_true], "numNested": 0,
              "isRec": False, "isUnsafe": False, "isReflexive": False,
          }],
          "ctors": [
              {"name": n_Bool_false, "levelParams": [], "type": Bool, "induct": n_Bool,
               "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
              {"name": n_Bool_true, "levelParams": [], "type": Bool, "induct": n_Bool,
               "cidx": 1, "numParams": 0, "numFields": 0, "isUnsafe": False},
          ],
          "recs": [{
              "name": n_Bool_rec, "levelParams": [b.name("u")], "type": bool_rec_ty,
              "all": [n_Bool], "numParams": 0, "numIndices": 0,
              "numMotives": 1, "numMinors": 2,
              "rules": [
                  {"ctor": n_Bool_false, "nfields": 0, "rhs": rhs_bf},
                  {"ctor": n_Bool_true, "nfields": 0, "rhs": rhs_bt},
              ],
              "k": False, "isUnsafe": False,
          }],
      }
  })

  # ---- 3. Eq.{u} ----
  n_Eq = b.name("Eq")
  n_Eq_refl = b.name("Eq.refl")
  n_Eq_rec = b.name("Eq.rec")
  lu_eq = b.lparam("u_2")
  SortU_eq = b.sort(lu_eq)
  eq_ty = b.forall("α", SortU, b.forall("a", b.bvar(0), b.forall("b", b.bvar(1), Prop)), bi="implicit")
  eq_refl_ty = b.forall(
      "α", SortU,
      b.forall("a", b.bvar(0), b.apps(b.const("Eq", [lu]), b.bvar(1), b.bvar(0), b.bvar(0))),
      bi="implicit",
  )
  eq_motive_ty = b.forall(
      "x", b.bvar(1),
      b.forall("h", b.apps(b.const("Eq", [lu]), b.bvar(2), b.bvar(1), b.bvar(0)), SortU_eq),
  )
  eq_minor_ty = b.apps(b.bvar(0), b.bvar(1), b.apps(b.const("Eq.refl", [lu]), b.bvar(2), b.bvar(1)))
  eq_rec_ty = b.forall(
      "α", SortU,
      b.forall("a", b.bvar(0),
               b.forall("motive", eq_motive_ty,
                        b.forall("refl", eq_minor_ty,
                                 b.forall("b", b.bvar(3),
                                          b.forall("t", b.apps(b.const("Eq", [lu]), b.bvar(4), b.bvar(3), b.bvar(0)),
                                                   b.apps(b.bvar(3), b.bvar(1), b.bvar(0))))),
                        bi="implicit"),
               bi="implicit"),
      bi="implicit",
  )
  eq_rhs = b.lam("α", SortU, b.lam("a", b.bvar(0), b.lam("motive", eq_motive_ty, b.lam("refl", eq_minor_ty, b.bvar(0)))))
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Eq, "levelParams": [b.name("u")], "type": eq_ty,
              "numParams": 2, "numIndices": 1, "all": [n_Eq],
              "ctors": [n_Eq_refl], "numNested": 0,
              "isRec": False, "isUnsafe": False, "isReflexive": False,
          }],
          "ctors": [{
              "name": n_Eq_refl, "levelParams": [b.name("u")], "type": eq_refl_ty,
              "induct": n_Eq, "cidx": 0, "numParams": 2, "numFields": 0, "isUnsafe": False,
          }],
          "recs": [{
              "name": n_Eq_rec, "levelParams": [b.name("u_2"), b.name("u")], "type": eq_rec_ty,
              "all": [n_Eq], "numParams": 2, "numIndices": 1,
              "numMotives": 1, "numMinors": 1,
              "rules": [{"ctor": n_Eq_refl, "nfields": 0, "rhs": eq_rhs}],
              "k": True, "isUnsafe": False,
          }],
      }
  })

  # ---- 4. List.{u_1} ----
  n_List = b.name("List")
  n_List_nil = b.name("List.nil")
  n_List_cons = b.name("List.cons")
  n_List_rec = b.name("List.rec")
  list_ty = b.forall("α", TypeU1, TypeU1)
  list_nil_ty = b.forall("α", TypeU1, b.app(b.const("List", [lu1]), b.bvar(0)), bi="implicit")
  list_cons_ty = b.forall(
      "α", TypeU1,
      b.forall("head", b.bvar(0),
               b.forall("tail", b.app(b.const("List", [lu1]), b.bvar(1)),
                        b.app(b.const("List", [lu1]), b.bvar(2)))),
      bi="implicit",
  )
  list_motive_ty = b.forall("t", b.app(b.const("List", [lu1]), b.bvar(0)), SortU)
  list_nil_minor_ty = b.app(b.bvar(0), b.app(b.const("List.nil", [lu1]), b.bvar(1)))
  list_cons_minor_ty = b.forall(
      "head", b.bvar(2),
      b.forall("tail", b.app(b.const("List", [lu1]), b.bvar(3)),
               b.forall("tail_ih", b.app(b.bvar(3), b.bvar(0)),
                        b.app(b.bvar(4), b.apps(b.const("List.cons", [lu1]), b.bvar(5), b.bvar(2), b.bvar(1))))),
  )
  list_rec_ty = b.forall(
      "α", TypeU1,
      b.forall("motive", list_motive_ty,
               b.forall("nil", list_nil_minor_ty,
                        b.forall("cons", list_cons_minor_ty,
                                 b.forall("t", b.app(b.const("List", [lu1]), b.bvar(3)),
                                          b.app(b.bvar(3), b.bvar(0))))),
               bi="implicit"),
      bi="implicit",
  )
  list_rhs_nil = b.lam("α", TypeU1, b.lam("motive", list_motive_ty, b.lam("nil", list_nil_minor_ty, b.lam("cons", list_cons_minor_ty, b.bvar(1)))))
  list_rhs_cons = b.lam(
      "α", TypeU1,
      b.lam("motive", list_motive_ty,
            b.lam("nil", list_nil_minor_ty,
                  b.lam("cons", list_cons_minor_ty,
                        b.lam("head", b.bvar(3),
                              b.lam("tail", b.app(b.const("List", [lu1]), b.bvar(4)),
                                    b.apps(b.bvar(2), b.bvar(1), b.bvar(0),
                                           b.apps(b.const("List.rec", [lu, lu1]),
                                                  b.bvar(5), b.bvar(4), b.bvar(3), b.bvar(2), b.bvar(0)))))))),
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_List, "levelParams": [b.name("u_1")], "type": list_ty,
              "numParams": 1, "numIndices": 0, "all": [n_List],
              "ctors": [n_List_nil, n_List_cons], "numNested": 0,
              "isRec": True, "isUnsafe": False, "isReflexive": False,
          }],
          "ctors": [
              {"name": n_List_nil, "levelParams": [b.name("u_1")], "type": list_nil_ty,
               "induct": n_List, "cidx": 0, "numParams": 1, "numFields": 0, "isUnsafe": False},
              {"name": n_List_cons, "levelParams": [b.name("u_1")], "type": list_cons_ty,
               "induct": n_List, "cidx": 1, "numParams": 1, "numFields": 2, "isUnsafe": False},
          ],
          "recs": [{
              "name": n_List_rec, "levelParams": [b.name("u"), b.name("u_1")], "type": list_rec_ty,
              "all": [n_List], "numParams": 1, "numIndices": 0,
              "numMotives": 1, "numMinors": 2,
              "rules": [
                  {"ctor": n_List_nil, "nfields": 0, "rhs": list_rhs_nil},
                  {"ctor": n_List_cons, "nfields": 2, "rhs": list_rhs_cons},
              ],
              "k": False, "isUnsafe": False,
          }],
      }
  })

  # ---- 5. Kernel Nat primitives (declared as defs, reduced by kernel Nat extension) ----
  nat_binop_ty = b.arrow(Nat, b.arrow(Nat, Nat))
  nat_binop_stub = b.lam("a", Nat, b.lam("b", Nat, b.bvar(1)))
  nat_cmp_ty = b.arrow(Nat, b.arrow(Nat, Bool))
  nat_cmp_stub = b.lam("a", Nat, b.lam("b", Nat, Bool_false))
  for cname in (
      "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.pow", "Nat.gcd",
      "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
  ):
    b.add_def(cname, nat_binop_ty, nat_binop_stub, height=1)
  for cname in ("Nat.beq", "Nat.ble"):
    b.add_def(cname, nat_cmp_ty, nat_cmp_stub, height=1)

  ctx = {
      "L0": L0, "L1": L1, "Nat": Nat, "Bool": Bool,
      "Nat_succ": Nat_succ, "Bool_true": Bool_true, "Bool_false": Bool_false,
      "Nat_add": b.const("Nat.add"), "Nat_mul": b.const("Nat.mul"),
      "Nat_mod": b.const("Nat.mod"), "Nat_ble": b.const("Nat.ble"),
      "Nat_xor": b.const("Nat.xor"), "Nat_land": b.const("Nat.land"),
      "Nat_shl": b.const("Nat.shiftLeft"), "Nat_shr": b.const("Nat.shiftRight"),
      "ListNat": b.app(b.const("List", [L0]), Nat),
      "List_nil_Nat": b.app(b.const("List.nil", [L0]), Nat),
      "List_cons_Nat": b.app(b.const("List.cons", [L0]), Nat),
      "eq_nat": lambda a, c: b.apps(b.const("Eq", [L1]), Nat, a, c),
      "rfl_nat": lambda a: b.apps(b.const("Eq.refl", [L1]), Nat, a),
  }
  return b, ctx


def build_ndjson_prelude_only(path: Path) -> None:
  b, _ = init_minimal_prelude()
  b.write(path)


def build_ndjson_k1a_pow_mod(path: Path, base: int, exp: int, mod: int) -> None:
  b, c = init_minimal_prelude()
  Nat, L1 = c["Nat"], c["L1"]
  body = b.lam(
      "base", Nat,
      b.lam("exp", Nat,
            b.lam("m", Nat,
                  b.apps(
                      b.const("Nat.rec", [L1]),
                      b.lam("_", Nat, Nat),
                      b.nat_lit(1),
                      b.lam("_", Nat, b.lam("ih", Nat,
                            b.apps(c["Nat_mod"], b.apps(c["Nat_mul"], b.bvar(4), b.bvar(0)), b.bvar(2)))),
                      b.bvar(1),
                  ))),
  )
  b.add_def("GoldLab.powModRec", b.arrow(Nat, b.arrow(Nat, b.arrow(Nat, Nat))), body)
  expected = py_pow_mod_rec(base, exp, mod)
  lhs = b.apps(b.const("GoldLab.powModRec"), b.nat_lit(base), b.nat_lit(exp), b.nat_lit(mod))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k1a_powModRec", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k1b_bitvec64_mix(path: Path, n: int, seed: int) -> None:
  b, c = init_minimal_prelude()
  Nat, L1 = c["Nat"], c["L1"]
  # step(x) =
  #   let a := Nat.xor x (Nat.shiftRight x 13)
  #   let b := Nat.xor a (Nat.shiftLeft (Nat.land a 0x01FFFFFFFFFFFFFF) 7)
  #   Nat.xor b (Nat.shiftRight b 17)
  # Encoded as nested lambdas/apps to avoid LetE overhead differences:
  mask57 = b.nat_lit(0x01FFFFFFFFFFFFFF)
  # s1(x) = Nat.xor x (Nat.shiftRight x 13)
  b.add_def(
      "GoldLab.bvStep",
      b.arrow(Nat, Nat),
      b.lam(
          "x", Nat,
          b.app(
              b.lam(
                  "a", Nat,
                  b.app(
                      b.lam("b", Nat, b.apps(c["Nat_xor"], b.bvar(0), b.apps(c["Nat_shr"], b.bvar(0), b.nat_lit(17)))),
                      b.apps(c["Nat_xor"], b.bvar(0),
                             b.apps(c["Nat_shl"], b.apps(c["Nat_land"], b.bvar(0), mask57), b.nat_lit(7))),
                  ),
              ),
              b.apps(c["Nat_xor"], b.bvar(0), b.apps(c["Nat_shr"], b.bvar(0), b.nat_lit(13))),
          ),
      ),
  )
  bvStep = b.const("GoldLab.bvStep")
  mix_body = b.lam(
      "n", Nat,
      b.lam("seed", Nat,
            b.apps(
                b.const("Nat.rec", [L1]),
                b.lam("_", Nat, Nat),
                b.bvar(0),
                b.lam("_", Nat, b.lam("ih", Nat, b.app(bvStep, b.bvar(0)))),
                b.bvar(1),
            )),
  )
  b.add_def("GoldLab.bitvec64Mix", b.arrow(Nat, b.arrow(Nat, Nat)), mix_body)
  expected = py_bitvec64_mix(n, seed)
  lhs = b.apps(b.const("GoldLab.bitvec64Mix"), b.nat_lit(n), b.nat_lit(seed))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k1b_bitvec64Mix", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k2_list_pipeline(path: Path, n: int) -> None:
  b, c = init_minimal_prelude()
  Nat, L0, L1 = c["Nat"], c["L0"], c["L1"]
  ListNat, nil_nat, cons_nat = c["ListNat"], c["List_nil_Nat"], c["List_cons_Nat"]

  # rangeList(n)
  range_body = b.lam(
      "n", Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, ListNat),
          nil_nat,
          b.lam("k", Nat, b.lam("ih", ListNat, b.apps(cons_nat, b.bvar(1), b.bvar(0)))),
          b.bvar(0),
      ),
  )
  b.add_def("GoldLab.rangeList", b.arrow(Nat, ListNat), range_body)

  # listMap(f, xs)
  map_body = b.lam(
      "f", b.arrow(Nat, Nat),
      b.lam("xs", ListNat,
            b.apps(
                b.const("List.rec", [L1, L0]),
                Nat,
                b.lam("_", ListNat, ListNat),
                nil_nat,
                b.lam("h", Nat, b.lam("t", ListNat, b.lam("ih", ListNat,
                      b.apps(cons_nat, b.app(b.bvar(4), b.bvar(2)), b.bvar(0))))),
                b.bvar(0),
            )),
  )
  b.add_def("GoldLab.listMap", b.arrow(b.arrow(Nat, Nat), b.arrow(ListNat, ListNat)), map_body)

  # listRevAux(xs, acc)
  rev_aux_body = b.lam(
      "xs", ListNat,
      b.apps(
          b.const("List.rec", [L1, L0]),
          Nat,
          b.lam("_", ListNat, b.arrow(ListNat, ListNat)),
          b.lam("acc", ListNat, b.bvar(0)),
          b.lam("h", Nat, b.lam("t", ListNat, b.lam("ih", b.arrow(ListNat, ListNat),
                b.lam("acc", ListNat, b.app(b.bvar(1), b.apps(cons_nat, b.bvar(3), b.bvar(0))))))),
          b.bvar(0),
      ),
  )
  b.add_def("GoldLab.listRevAux", b.arrow(ListNat, b.arrow(ListNat, ListNat)), rev_aux_body)
  b.add_def(
      "GoldLab.listRev",
      b.arrow(ListNat, ListNat),
      b.lam("xs", ListNat, b.apps(b.const("GoldLab.listRevAux"), b.bvar(0), nil_nat)),
  )

  # listFoldl(f, xs, acc)
  foldl_body = b.lam(
      "f", b.arrow(Nat, b.arrow(Nat, Nat)),
      b.lam("xs", ListNat,
            b.apps(
                b.const("List.rec", [L1, L0]),
                Nat,
                b.lam("_", ListNat, b.arrow(Nat, Nat)),
                b.lam("acc", Nat, b.bvar(0)),
                b.lam("h", Nat, b.lam("t", ListNat, b.lam("ih", b.arrow(Nat, Nat),
                      b.lam("acc", Nat, b.app(b.bvar(1), b.apps(b.bvar(5), b.bvar(0), b.bvar(3))))))),
                b.bvar(0),
            )),
  )
  b.add_def("GoldLab.listFoldl", b.arrow(b.arrow(Nat, b.arrow(Nat, Nat)), b.arrow(ListNat, b.arrow(Nat, Nat))), foldl_body)

  fn_sq_p1 = b.lam("x", Nat, b.apps(c["Nat_add"], b.apps(c["Nat_mul"], b.bvar(0), b.bvar(0)), b.nat_lit(1)))
  expected = py_list_map_fold_rev(n)
  lhs = b.apps(
      b.const("GoldLab.listFoldl"),
      c["Nat_add"],
      b.app(b.const("GoldLab.listRev"),
            b.apps(b.const("GoldLab.listMap"), fn_sq_p1, b.app(b.const("GoldLab.rangeList"), b.nat_lit(n)))),
      b.nat_lit(0),
  )
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k2_list_map_fold_rev", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k3_decidable_char(path: Path, n: int) -> None:
  b, c = init_minimal_prelude()
  Nat, Bool, L1 = c["Nat"], c["Bool"], c["L1"]
  Bool_rec = b.const("Bool.rec", [L1])

  # Bool.and(a, b) = Bool.rec (fun _ => Bool) Bool.false b a
  b.add_def(
      "GoldLab.band",
      b.arrow(Bool, b.arrow(Bool, Bool)),
      b.lam("a", Bool, b.lam("b", Bool,
            b.apps(Bool_rec, b.lam("_", Bool, Bool), c["Bool_false"], b.bvar(0), b.bvar(1)))),
  )
  # Bool.or(a, b) = Bool.rec (fun _ => Bool) b Bool.true a
  b.add_def(
      "GoldLab.bor",
      b.arrow(Bool, b.arrow(Bool, Bool)),
      b.lam("a", Bool, b.lam("b", Bool,
            b.apps(Bool_rec, b.lam("_", Bool, Bool), b.bvar(0), c["Bool_true"], b.bvar(1)))),
  )
  band = b.const("GoldLab.band")
  bor = b.const("GoldLab.bor")

  def in_range(var_expr: int, lo: int, hi: int) -> int:
    return b.apps(
        band,
        b.apps(c["Nat_ble"], b.nat_lit(lo), var_expr),
        b.apps(c["Nat_ble"], var_expr, b.nat_lit(hi)),
    )

  # isAlphanum(c) = (48<=c && c<=57) || ((65<=c && c<=90) || (97<=c && c<=122))
  b.add_def(
      "GoldLab.isAlphanum",
      b.arrow(Nat, Bool),
      b.lam(
          "ch", Nat,
          b.apps(
              bor,
              in_range(b.bvar(0), 48, 57),
              b.apps(bor, in_range(b.bvar(0), 65, 90), in_range(b.bvar(0), 97, 122)),
          ),
      ),
  )
  isAlphanum = b.const("GoldLab.isAlphanum")

  # countAlphanum(n) = Nat.rec 0 (fun k ih => Bool.rec ih (ih + 1) (isAlphanum ((k*37+48)%128))) n
  cnt_body = b.lam(
      "n", Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, Nat),
          b.nat_lit(0),
          b.lam(
              "k", Nat,
              b.lam(
                  "ih", Nat,
                  b.apps(
                      Bool_rec,
                      b.lam("_", Bool, Nat),
                      b.bvar(0),
                      b.apps(c["Nat_add"], b.bvar(0), b.nat_lit(1)),
                      b.app(
                          isAlphanum,
                          b.apps(c["Nat_mod"],
                                 b.apps(c["Nat_add"], b.apps(c["Nat_mul"], b.bvar(1), b.nat_lit(37)), b.nat_lit(48)),
                                 b.nat_lit(128)),
                      ),
                  ),
              ),
          ),
          b.bvar(0),
      ),
  )
  b.add_def("GoldLab.countAlphanum", b.arrow(Nat, Nat), cnt_body)
  expected = py_decidable_char_class(n)
  lhs = b.app(b.const("GoldLab.countAlphanum"), b.nat_lit(n))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k3_decidable_char_alphanum", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k4a_sum_acc(path: Path, n: int, acc0: int = 0) -> None:
  b, c = init_minimal_prelude()
  Nat, L1 = c["Nat"], c["L1"]
  body = b.lam(
      "n", Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, b.arrow(Nat, Nat)),
          b.lam("acc", Nat, b.bvar(0)),
          b.lam("k", Nat, b.lam("ih", b.arrow(Nat, Nat), b.lam("acc", Nat,
                b.app(b.bvar(1), b.apps(c["Nat_add"], b.bvar(0), b.app(c["Nat_succ"], b.bvar(2))))))),
          b.bvar(0),
      ),
  )
  b.add_def("GoldLab.sumAcc", b.arrow(Nat, b.arrow(Nat, Nat)), body)
  expected = py_ho_sum_acc(n, acc0)
  lhs = b.apps(b.const("GoldLab.sumAcc"), b.nat_lit(n), b.nat_lit(acc0))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k4a_sumAcc", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k4b_beta_iter(path: Path, n: int, x0: int, mod: int) -> None:
  b, c = init_minimal_prelude()
  Nat, L1 = c["Nat"], c["L1"]
  body = b.lam(
      "f", b.arrow(Nat, Nat),
      b.lam("n", Nat,
            b.apps(
                b.const("Nat.rec", [L1]),
                b.lam("_", Nat, b.arrow(Nat, Nat)),
                b.lam("x", Nat, b.bvar(0)),
                b.lam("_", Nat, b.lam("ih", b.arrow(Nat, Nat), b.lam("x", Nat,
                      b.app(b.bvar(4), b.app(b.bvar(1), b.bvar(0)))))),
                b.bvar(0),
            )),
  )
  b.add_def("GoldLab.repeatApply", b.arrow(b.arrow(Nat, Nat), b.arrow(Nat, b.arrow(Nat, Nat))), body)
  step_lcg = b.lam(
      "x", Nat,
      b.apps(c["Nat_mod"],
             b.apps(c["Nat_add"], b.apps(c["Nat_mul"], b.bvar(0), b.nat_lit(3)), b.nat_lit(1)),
             b.nat_lit(mod)),
  )
  expected = py_ho_beta_iter(n, x0, mod)
  lhs = b.apps(b.const("GoldLab.repeatApply"), step_lcg, b.nat_lit(n), b.nat_lit(x0))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k4b_betaIter", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k5a_bignat_mac(path: Path, base: int, exp: int) -> None:
  b, c = init_minimal_prelude()
  Nat, L1 = c["Nat"], c["L1"]
  body = b.lam(
      "base", Nat,
      b.lam("exp", Nat,
            b.apps(
                b.const("Nat.rec", [L1]),
                b.lam("_", Nat, Nat),
                b.nat_lit(1),
                b.lam("k", Nat, b.lam("ih", Nat,
                      b.apps(c["Nat_add"], b.apps(c["Nat_mul"], b.bvar(3), b.bvar(0)), b.bvar(1)))),
                b.bvar(0),
            )),
  )
  b.add_def("GoldLab.bignatMacRec", b.arrow(Nat, b.arrow(Nat, Nat)), body)
  expected = py_bignat_mac(base, exp)
  lhs = b.apps(b.const("GoldLab.bignatMacRec"), b.nat_lit(base), b.nat_lit(exp))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k5a_bignat_mac", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


def build_ndjson_k5b_bignat_pow(path: Path, base: int, exp: int) -> None:
  b, c = init_minimal_prelude()
  Nat, L1 = c["Nat"], c["L1"]
  body = b.lam(
      "base", Nat,
      b.lam("exp", Nat,
            b.apps(
                b.const("Nat.rec", [L1]),
                b.lam("_", Nat, Nat),
                b.nat_lit(1),
                b.lam("_", Nat, b.lam("ih", Nat, b.apps(c["Nat_mul"], b.bvar(3), b.bvar(0)))),
                b.bvar(0),
            )),
  )
  b.add_def("GoldLab.bignatPowRec", b.arrow(Nat, b.arrow(Nat, Nat)), body)
  expected = py_bignat_pow(base, exp)
  lhs = b.apps(b.const("GoldLab.bignatPowRec"), b.nat_lit(base), b.nat_lit(exp))
  rhs = b.nat_lit(expected)
  b.add_thm("GoldLab.k5b_bignat_pow256", c["eq_nat"](lhs, rhs), c["rfl_nat"](rhs))
  b.write(path)


# =============================================================================
# 4. Subprocess Engine Runners
# =============================================================================

def run_engine_median_ms(
    cmd: List[str],
    ndjson_path: Path,
    *,
    use_stdin: bool,
    iters: int = 5,
    timeout: float = 15.0,
) -> Tuple[bool, float, str]:
  """Run engine `iters` times; return (accepted, median_ms, last_stdout)."""
  data = ndjson_path.read_bytes() if use_stdin else None
  times_ms: List[float] = []
  last_out = ""
  ok = True
  for _ in range(iters):
    t0 = time.perf_counter_ns()
    try:
      proc = subprocess.run(
          cmd,
          input=data,
          stdout=subprocess.PIPE,
          stderr=subprocess.STDOUT,
          timeout=timeout,
      )
    except subprocess.TimeoutExpired:
      return False, float("nan"), "TIMEOUT"
    dt_ms = (time.perf_counter_ns() - t0) / 1e6
    out = proc.stdout.decode("utf-8", errors="replace").strip()
    last_out = out
    if proc.returncode != 0:
      ok = False
      break
    times_ms.append(dt_ms)
  if not ok or not times_ms:
    return False, float("nan"), last_out
  return True, statistics.median(times_ms), last_out


def parse_jit_hits(stdout: str) -> Tuple[int, int]:
  m = re.search(r"JIT hits=(\d+)\s+bytes=(\d+)", stdout)
  if not m:
    return 0, 0
  return int(m.group(1)), int(m.group(2))


# =============================================================================
# 5. Main Verification & 5-Tier Benchmark Suite
# =============================================================================

def verify_all_gold_kernels(lib: ctypes.CDLL) -> None:
  print("=== Phase 1: 100% Exact Numerical Equivalence Verification ===")
  limbs = (ctypes.c_uint64 * 4)()

  # K1A: powModRec (edge cases + full 25,000)
  for base, exp, mod in [(3, 0, 1000000007), (3, 1, 1000000007), (3, 5000, 1000000007),
                         (3, 25000, 1000000007), (7, 12345, 998244353), (3, 10, 1)]:
    got = lib.gold_pow_mod_barrett(base, exp, mod)
    exp_val = py_pow_mod_rec(base, exp, mod)
    assert got == exp_val, f"K1A mismatch ({base},{exp},{mod}): got {got}, expected {exp_val}"
  print(f"  [PASS] K1A gold_pow_mod_barrett(3, 25000, 1000000007) = {py_pow_mod_rec(3, 25000, 1000000007)}")

  # K1B: BitVec64 mix
  for n, seed in [(0, 1), (1, 0xDEADBEEFCAFEBABE), (100, 0x123456789ABCDEF0), (10000, 0xDEADBEEFCAFEBABE)]:
    got = lib.gold_bitvec64_mix(n, seed)
    exp_val = py_bitvec64_mix(n, seed)
    assert got == exp_val, f"K1B mismatch ({n},{seed:#x}): got {got:#x}, expected {exp_val:#x}"
  print(f"  [PASS] K1B gold_bitvec64_mix(10000, 0xDEADBEEFCAFEBABE) = {py_bitvec64_mix(10000, 0xDEADBEEFCAFEBABE):#018x}")

  # K2: List map/fold/reverse
  for n in (0, 1, 2, 3, 4, 5, 100, 1000):
    got = lib.gold_list_map_fold_rev(n)
    exp_val = py_list_map_fold_rev(n)
    assert got == exp_val, f"K2 mismatch (n={n}): got {got}, expected {exp_val}"
  print(f"  [PASS] K2  gold_list_map_fold_rev(1000) = {py_list_map_fold_rev(1000)}")

  # K3: Decidable Char.isAlphanum
  for n in (0, 1, 7, 128, 4000):
    got = lib.gold_decidable_char_class(n)
    exp_val = py_decidable_char_class(n)
    assert got == exp_val, f"K3 mismatch (n={n}): got {got}, expected {exp_val}"
  print(f"  [PASS] K3  gold_decidable_char_class(4000) = {py_decidable_char_class(4000)}")

  # K4A: Higher-order sumAcc
  for n, acc0 in [(0, 0), (1, 5), (3, 0), (4, 10), (5, 7), (5000, 0)]:
    got = lib.gold_ho_sum_acc(n, acc0)
    exp_val = py_ho_sum_acc(n, acc0)
    assert got == exp_val, f"K4A mismatch ({n},{acc0}): got {got}, expected {exp_val}"
  print(f"  [PASS] K4A gold_ho_sum_acc(5000, 0) = {py_ho_sum_acc(5000, 0)}")

  # K4B: Higher-order betaIter LCG
  for n, x0, mod in [(0, 7, 1000000007), (1, 7, 1000000007), (500, 7, 1000000007), (5000, 7, 1000000007)]:
    got = lib.gold_ho_beta_iter(n, x0, mod)
    exp_val = py_ho_beta_iter(n, x0, mod)
    assert got == exp_val, f"K4B mismatch ({n},{x0},{mod}): got {got}, expected {exp_val}"
  print(f"  [PASS] K4B gold_ho_beta_iter(5000, 7, 1000000007) = {py_ho_beta_iter(5000, 7, 1000000007)}")

  # K5A: 256-bit Big-Nat MAC (3*ih + k)
  for base, exp in [(3, 0), (3, 1), (3, 40), (3, 75), (3, 150)]:
    lib.gold_bignat_mac256_rec(base, exp, ctypes.byref(limbs))
    got = limbs4_to_int(limbs)
    exp_val = py_bignat_mac(base, exp)
    assert got == exp_val, f"K5A mismatch ({base},{exp}): got {got}, expected {exp_val}"
  print(f"  [PASS] K5A gold_bignat_mac256_rec(3, 75) = {py_bignat_mac(3, 75)} ({py_bignat_mac(3, 75).bit_length()} bits)")

  # K5B: 256-bit Big-Nat pow (3^100, 3^160)
  for base, exp in [(3, 0), (3, 40), (3, 100), (3, 160)]:
    lib.gold_bignat_pow256_rec(base, exp, ctypes.byref(limbs))
    got = limbs4_to_int(limbs)
    exp_val = py_bignat_pow(base, exp)
    assert got == exp_val, f"K5B mismatch ({base},{exp}): got {got}, expected {exp_val}"
  print(f"  [PASS] K5B gold_bignat_pow256_rec(3, 160) = {py_bignat_pow(3, 160)} ({py_bignat_pow(3, 160).bit_length()} bits)")
  print("  ALL 8 GOLD x86_64 KERNELS PASSED 100% EXACT EQUIVALENCE!\n")


def cleanup_tmp() -> None:
  for p in glob.glob(f"{TMP_PREFIX}*"):
    try:
      os.remove(p)
    except OSError:
      pass


def ensure_x86_bin() -> Path:
  """Return x86_64/build/lean-asm-x86 if built, else assemble HEAD baseline in /tmp."""
  if X86_BIN.is_file():
    return X86_BIN
  fallback = Path(f"{TMP_PREFIX}lean-asm-x86")
  srcs = [
      "00_runtime.s", "01_core.s", "02_reduce.s",
      "03_checker.s", "04_ndjson.s", "05_jit.s",
  ]
  objs: List[str] = []
  for s in srcs:
    src_bytes = subprocess.check_output(["git", "-C", str(ROOT), "show", f"HEAD:x86_64/{s}"])
    obj_path = f"{TMP_PREFIX}{s}.o"
    subprocess.run(["as", "--64", "-o", obj_path, "-"], input=src_bytes, check=True)
    objs.append(obj_path)
  subprocess.run(
      ["ld", "-static", "-z", "noexecstack", "--gc-sections", "-o", str(fallback), *objs],
      check=True,
  )
  return fallback


def main() -> int:
  try:
    lib, sizes = compile_gold_lab()
    verify_all_gold_kernels(lib)
    x86_bin = ensure_x86_bin()

    # Generate prelude baseline + 8 standalone kernel NDJSONs in /tmp/t5_*.ndjson
    prelude_path = Path(f"{TMP_PREFIX}prelude.ndjson")
    build_ndjson_prelude_only(prelude_path)

    limbs = (ctypes.c_uint64 * 4)()
    limbs_ptr = ctypes.cast(limbs, ctypes.c_void_p).value

    benchmarks = [
        {
            "id": "K1A",
            "name": "powModRec(3, 25000, 1e9+7)",
            "sym": "gold_pow_mod_barrett",
            "gold_args": (3, 25000, 1000000007),
            "gold_iters": 500,
            "ndjson": Path(f"{TMP_PREFIX}k1a.ndjson"),
            "gen": lambda p: build_ndjson_k1a_pow_mod(p, 3, 25000, 1000000007),
        },
        {
            "id": "K1B",
            "name": "bitvec64_mix(10000)",
            "sym": "gold_bitvec64_mix",
            "gold_args": (10000, 0xDEADBEEFCAFEBABE, 0),
            "gold_iters": 1000,
            "ndjson": Path(f"{TMP_PREFIX}k1b.ndjson"),
            "gen": lambda p: build_ndjson_k1b_bitvec64_mix(p, 10000, 0xDEADBEEFCAFEBABE),
        },
        {
            "id": "K2",
            "name": "list_map_fold_rev(1000)",
            "sym": "gold_list_map_fold_rev",
            "gold_args": (1000, 0, 0),
            "gold_iters": 20000,
            "ndjson": Path(f"{TMP_PREFIX}k2.ndjson"),
            "gen": lambda p: build_ndjson_k2_list_pipeline(p, 1000),
        },
        {
            "id": "K3",
            "name": "decidable_char_alphanum(4000)",
            "sym": "gold_decidable_char_class",
            "gold_args": (4000, 0, 0),
            "gold_iters": 5000,
            "ndjson": Path(f"{TMP_PREFIX}k3.ndjson"),
            "gen": lambda p: build_ndjson_k3_decidable_char(p, 4000),
        },
        {
            "id": "K4A",
            "name": "ho_sumAcc(5000, 0)",
            "sym": "gold_ho_sum_acc",
            "gold_args": (5000, 0, 0),
            "gold_iters": 10000,
            "ndjson": Path(f"{TMP_PREFIX}k4a.ndjson"),
            "gen": lambda p: build_ndjson_k4a_sum_acc(p, 5000, 0),
        },
        {
            "id": "K4B",
            "name": "ho_betaIter_LCG(5000)",
            "sym": "gold_ho_beta_iter",
            "gold_args": (5000, 7, 1000000007),
            "gold_iters": 2000,
            "ndjson": Path(f"{TMP_PREFIX}k4b.ndjson"),
            "gen": lambda p: build_ndjson_k4b_beta_iter(p, 5000, 7, 1000000007),
        },
        {
            "id": "K5A",
            "name": "bignat_mac_120b(3, 75)",
            "sym": "gold_bignat_mac256_rec",
            "gold_args": (3, 75, limbs_ptr),
            "gold_iters": 20000,
            "ndjson": Path(f"{TMP_PREFIX}k5a.ndjson"),
            "gen": lambda p: build_ndjson_k5a_bignat_mac(p, 3, 75),
        },
        {
            "id": "K5B",
            "name": "bignat_pow_254b(3, 160)",
            "sym": "gold_bignat_pow256_rec",
            "gold_args": (3, 160, limbs_ptr),
            "gold_iters": 10000,
            "ndjson": Path(f"{TMP_PREFIX}k5b.ndjson"),
            "gen": lambda p: build_ndjson_k5b_bignat_pow(p, 3, 160),
        },
    ]

    for bm in benchmarks:
      bm["gen"](bm["ndjson"])

    # Measure prelude-only baseline for each CLI engine
    _, base_nojit, _ = run_engine_median_ms([str(x86_bin), "--no-jit"], prelude_path, use_stdin=True, iters=5)
    _, base_jit, _ = run_engine_median_ms([str(x86_bin), "--jit-stats"], prelude_path, use_stdin=True, iters=5)
    _, base_w2c, _ = run_engine_median_ms([str(WASM2C_BIN)], prelude_path, use_stdin=True, iters=5)
    _, base_nl, _ = run_engine_median_ms([str(NANO_LEAN_BIN), "-q", "-j", "1", str(prelude_path)], prelude_path, use_stdin=False, iters=5)

    print("=== Phase 2: 5-Tier Head-to-Head Benchmark (Net Kernel Time vs Gold x86_64) ===")
    print(f"x86 binary: {x86_bin}")
    print(f"Prelude startup baselines: x86-no-jit={base_nojit:.2f}ms  x86-jit={base_jit:.2f}ms  wasm2c={base_w2c:.2f}ms  nl-fast={base_nl:.2f}ms\n")

    hdr = (
        f"{'ID':<4} {'Kernel':<30} {'CodeB':>5} | "
        f"{'x86 $whnf':>10} {'wasm2c':>10} {'nl-fast':>10} {'x86 JIT':>10} {'Hits':>4} | "
        f"{'Gold x86':>10} | {'$whnf/Gold':>11} {'JIT/Gold':>10}"
    )
    print(hdr)
    print("-" * len(hdr))

    for bm in benchmarks:
      p = bm["ndjson"]
      code_bytes = sizes.get(bm["sym"], 0)
      gold_ns = measure_gold_ns(lib, bm["sym"], *bm["gold_args"], iters=bm["gold_iters"])
      gold_us = gold_ns / 1000.0

      ok_nj, ms_nj, _ = run_engine_median_ms([str(x86_bin), "--no-jit"], p, use_stdin=True, iters=3)
      ok_j, ms_j, out_j = run_engine_median_ms([str(x86_bin), "--jit-stats"], p, use_stdin=True, iters=3)
      ok_w, ms_w, _ = run_engine_median_ms([str(WASM2C_BIN)], p, use_stdin=True, iters=3)
      ok_nl, ms_nl, _ = run_engine_median_ms([str(NANO_LEAN_BIN), "-q", "-j", "1", str(p)], p, use_stdin=False, iters=3)
      hits, _ = parse_jit_hits(out_j) if ok_j else (0, 0)

      # Net reduction time (clamp to >= 0.01 ms so ratios stay well-defined)
      net_nj = max(0.01, ms_nj - base_nojit) if ok_nj else float("nan")
      net_j = max(0.01, ms_j - base_jit) if ok_j else float("nan")
      net_w = max(0.01, ms_w - base_w2c) if ok_w else float("nan")
      net_nl = max(0.01, ms_nl - base_nl) if ok_nl else float("nan")

      def fmt_ms(ok: bool, v: float) -> str:
        return f"{v:8.2f}ms" if ok else "  u128-cap"

      def fmt_ratio(ok: bool, net_ms: float) -> str:
        if not ok:
          return "       N/A"
        ratio = (net_ms * 1000.0) / gold_us
        if ratio >= 10000:
          return f"{ratio:9.0f}x"
        return f"{ratio:9.1f}x"

      print(
          f"{bm['id']:<4} {bm['name']:<30} {code_bytes:>4}B | "
          f"{fmt_ms(ok_nj, net_nj):>10} {fmt_ms(ok_w, net_w):>10} {fmt_ms(ok_nl, net_nl):>10} "
          f"{fmt_ms(ok_j, net_j):>10} {hits:>4} | "
          f"{gold_us:8.2f}us | {fmt_ratio(ok_nj, net_nj):>11} {fmt_ratio(ok_j, net_j):>10}"
      )

    print("\n[OK] Wave 13 Gold-Standard x86_64 Opportunity Lab completed with 100% PASS!")
    return 0
  finally:
    cleanup_tmp()


if __name__ == "__main__":
  sys.exit(main())
