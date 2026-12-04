#!/usr/bin/env python3
"""End-to-end Tier 0 positive conformance tests & adversarial negative soundness tests."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "harness"))

import build
import packer
from packer import ExportBuilder
import runner
from runner import KernelRunner


# -----------------------------------------------------------------------------
# Shared Prelude Builders (Eq, Bool, Nat, Prod)
# -----------------------------------------------------------------------------
def add_eq(b: ExportBuilder):
  """inductive Eq.{u} : {A : Sort u} -> A -> A -> Prop | refl : {A : Sort u} -> (a : A) -> Eq A a a"""
  n_eq = b.name("Eq")
  n_refl = b.name("Eq.refl")
  n_u = b.name("u")
  lu = b.lvl_param(n_u)
  su = b.sort(lu)
  prop = b.prop()
  b0, b1 = b.bvar(0), b.bvar(1)

  # Eq : (A : Sort u) -> (a : A) -> (b : A) -> Prop
  eq_ty = b.forall(
      b.name("A"), su,
      b.forall(b.name("a"), b0, b.forall(b.name("b"), b1, prop)),
  )
  # Eq.refl : (A : Sort u) -> (a : A) -> Eq.{u} A a a
  eq_const = b.const(n_eq, [lu])
  refl_ty = b.forall(
      b.name("A"), su,
      b.forall(b.name("a"), b0, b.apps(eq_const, b1, b0, b0)),
  )
  b.add_inductive(n_eq, eq_ty, num_params=2, ctors=[(n_refl, refl_ty)], is_rec=0, lparams=[n_u])
  return n_eq, n_refl


def add_bool(b: ExportBuilder):
  """inductive Bool : Type 0 | false : Bool | true : Bool"""
  n_bool = b.name("Bool")
  n_false = b.name("Bool.false")
  n_true = b.name("Bool.true")
  c_bool = b.const(n_bool)
  b.add_inductive(
      n_bool, b.type_(0), num_params=0,
      ctors=[(n_false, c_bool), (n_true, c_bool)], is_rec=0,
  )
  return n_bool, n_false, n_true


def add_nat(b: ExportBuilder):
  """inductive Nat : Type 0 | zero : Nat | succ : Nat -> Nat"""
  n_nat = b.name("Nat")
  n_zero = b.name("Nat.zero")
  n_succ = b.name("Nat.succ")
  c_nat = b.const(n_nat)
  b.add_inductive(
      n_nat, b.type_(0), num_params=0,
      ctors=[(n_zero, c_nat), (n_succ, b.arrow(c_nat, c_nat))], is_rec=1,
  )
  return n_nat, n_zero, n_succ


def add_prod(b: ExportBuilder):
  """inductive Prod.{u, v} : Type u -> Type v -> Type (max u v) | mk : ..."""
  n_prod = b.name("Prod")
  n_mk = b.name("Prod.mk")
  n_u = b.name("u")
  n_v = b.name("v")
  lu = b.lvl_param(n_u)
  lv = b.lvl_param(n_v)
  lu1 = b.lvl_succ(lu)
  lv1 = b.lvl_succ(lv)
  lmax1 = b.lvl_max(lu1, lv1)
  su1, sv1, smax1 = b.sort(lu1), b.sort(lv1), b.sort(lmax1)
  b0, b1, b2, b3 = b.bvar(0), b.bvar(1), b.bvar(2), b.bvar(3)

  prod_ty = b.forall(b.name("A"), su1, b.forall(b.name("B"), sv1, smax1))
  c_prod = b.const(n_prod, [lu, lv])
  # Prod.mk : (A : Type u) -> (B : Type v) -> (a : A) -> (b : B) -> Prod A B
  mk_ty = b.forall(
      b.name("A"), su1,
      b.forall(
          b.name("B"), sv1,
          b.forall(
              b.name("a"), b1,
              b.forall(b.name("b"), b1, b.apps(c_prod, b3, b2)),
          ),
      ),
  )
  b.add_inductive(
      n_prod, prod_ty, num_params=2, ctors=[(n_mk, mk_ty)], is_rec=0, lparams=[n_u, n_v]
  )
  return n_prod, n_mk


# -----------------------------------------------------------------------------
# Test Suite
# -----------------------------------------------------------------------------
class TestLeanAsmE2E(unittest.TestCase):
  @classmethod
  def setUpClass(cls):
    wasm_bytes, _ = build.assemble()
    cls.runner = KernelRunner(wasm_bytes=wasm_bytes)

  def _check_ok(self, b: ExportBuilder, label: str = ""):
    res = self.runner.check_binary(b.build())
    self.assertTrue(res.canaries_ok, f"[{label}] Canaries corrupted!")
    self.assertTrue(
        res.ok,
        f"[{label}] Expected ACCEPT, got ret={res.ret} err={res.err_name} "
        f"(a={res.err_a}, b={res.err_b})",
    )
    return res

  def _check_reject(self, payload: bytes, label: str = "", expected_err: int | None = None):
    res = self.runner.check_binary(payload)
    self.assertTrue(res.canaries_ok, f"[{label}] Canaries corrupted!")
    self.assertEqual(res.ret, 0, f"[{label}] SOUNDNESS FAILURE: kernel accepted invalid input!")
    self.assertNotEqual(res.err_code, 0, f"[{label}] Expected non-zero error code")
    if expected_err is not None:
      self.assertEqual(
          res.err_code, expected_err,
          f"[{label}] Expected err={expected_err}, got {res.err_code} ({res.err_name})",
      )
    return res

  # ===========================================================================
  # TIER 0 POSITIVE TESTS
  # ===========================================================================

  def test_01_sort_and_universes(self):
    b = ExportBuilder()
    b.add_axiom(b.name("A_prop"), b.prop())
    b.add_axiom(b.name("A_type"), b.type_(0))
    n_u = b.name("u")
    lu = b.lvl_param(n_u)
    b.add_def(b.name("PolySort"), b.sort(b.lvl_succ(lu)), b.sort(lu), lparams=[n_u])
    self._check_ok(b, "Sort & universes")

  def test_02_pi_and_id(self):
    b = ExportBuilder()
    n_u = b.name("u")
    n_v = b.name("v")
    lu, lv = b.lvl_param(n_u), b.lvl_param(n_v)
    su, sv = b.sort(lu), b.sort(lv)
    b0, b1, b3 = b.bvar(0), b.bvar(1), b.bvar(3)

    # Id.{u} : (A : Sort u) -> A -> A := fun A x => x
    id_ty = b.forall(b.name("A"), su, b.forall(b.name("x"), b0, b1))
    id_val = b.lam(b.name("A"), su, b.lam(b.name("x"), b0, b0))
    b.add_def(b.name("Id"), id_ty, id_val, lparams=[n_u])

    # K.{u, v} : (A : Sort u) -> (B : Sort v) -> A -> B -> A := fun A B x y => x
    k_ty = b.forall(
        b.name("A"), su,
        b.forall(
            b.name("B"), sv,
            b.forall(b.name("x"), b1, b.forall(b.name("y"), b1, b3)),
        ),
    )
    k_val = b.lam(
        b.name("A"), su,
        b.lam(
            b.name("B"), sv,
            b.lam(b.name("x"), b1, b.lam(b.name("y"), b1, b1)),
        ),
    )
    b.add_def(b.name("K"), k_ty, k_val, lparams=[n_u, n_v])
    self._check_ok(b, "Pi & Id")

  def test_03_bool_and_iota(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_bool, n_false, n_true = add_bool(b)
    c_bool = b.const(n_bool)
    c_false = b.const(n_false)
    c_true = b.const(n_true)
    l1 = b.lvl_nat(1)
    c_eq1 = b.const(n_eq, [l1])
    c_refl1 = b.const(n_refl, [l1])

    # not : Bool -> Bool := fun b => Bool.rec.{1} (fun _ => Bool) Bool.true Bool.false b
    c_brec = b.const(b.name("Bool.rec"), [l1])
    motive = b.lam(b.name("_"), c_bool, c_bool)
    not_val = b.lam(b.name("b"), c_bool, b.apps(c_brec, motive, c_true, c_false, b.bvar(0)))
    n_not = b.name("not")
    b.add_def(n_not, b.arrow(c_bool, c_bool), not_val)

    # thm not_false : Eq Bool (not Bool.false) Bool.true := Eq.refl Bool Bool.true
    c_not = b.const(n_not)
    thm_ty = b.apps(c_eq1, c_bool, b.app(c_not, c_false), c_true)
    thm_val = b.apps(c_refl1, c_bool, c_true)
    b.add_thm(b.name("not_false"), thm_ty, thm_val)
    self._check_ok(b, "Bool & iota")

  def test_04_nat_and_rec_iota(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_nat, n_zero, n_succ = add_nat(b)
    c_nat = b.const(n_nat)
    c_zero = b.const(n_zero)
    c_succ = b.const(n_succ)
    l1 = b.lvl_nat(1)
    c_eq1 = b.const(n_eq, [l1])
    c_refl1 = b.const(n_refl, [l1])

    # pred : Nat -> Nat := fun n => Nat.rec.{1} (fun _ => Nat) Nat.zero (fun k ih => k) n
    c_nrec = b.const(b.name("Nat.rec"), [l1])
    motive = b.lam(b.name("_"), c_nat, c_nat)
    step = b.lam(b.name("k"), c_nat, b.lam(b.name("ih"), c_nat, b.bvar(1)))
    pred_val = b.lam(b.name("n"), c_nat, b.apps(c_nrec, motive, c_zero, step, b.bvar(0)))
    n_pred = b.name("pred")
    b.add_def(n_pred, b.arrow(c_nat, c_nat), pred_val)

    # thm pred_one : Eq Nat (pred (Nat.succ Nat.zero)) Nat.zero := Eq.refl Nat Nat.zero
    one = b.app(c_succ, c_zero)
    thm_ty = b.apps(c_eq1, c_nat, b.app(b.const(n_pred), one), c_zero)
    thm_val = b.apps(c_refl1, c_nat, c_zero)
    b.add_thm(b.name("pred_one"), thm_ty, thm_val)
    self._check_ok(b, "Nat & recursive iota")

  def test_05_prod_and_proj(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_bool, n_false, n_true = add_bool(b)
    n_nat, n_zero, _ = add_nat(b)
    n_prod, n_mk = add_prod(b)

    n_u, n_v = b.name("u"), b.name("v")
    lu, lv = b.lvl_param(n_u), b.lvl_param(n_v)
    su1, sv1 = b.sort(b.lvl_succ(lu)), b.sort(b.lvl_succ(lv))
    b0, b1, b2 = b.bvar(0), b.bvar(1), b.bvar(2)
    c_prod_uv = b.const(n_prod, [lu, lv])

    # fst.{u, v} : (A : Type u) -> (B : Type v) -> Prod A B -> A := fun A B p => p.0
    fst_ty = b.forall(
        b.name("A"), su1,
        b.forall(b.name("B"), sv1, b.forall(b.name("p"), b.apps(c_prod_uv, b1, b0), b2)),
    )
    fst_val = b.lam(
        b.name("A"), su1,
        b.lam(b.name("B"), sv1, b.lam(b.name("p"), b.apps(c_prod_uv, b1, b0), b.proj(n_prod, 0, b0))),
    )
    n_fst = b.name("fst")
    b.add_def(n_fst, fst_ty, fst_val, lparams=[n_u, n_v])

    # thm fst_mk : Eq Bool (fst.{0,0} Bool Nat (Prod.mk.{0,0} Bool Nat true zero)) true := Eq.refl
    l0, l1 = b.lvl_zero(), b.lvl_nat(1)
    c_bool, c_nat = b.const(n_bool), b.const(n_nat)
    c_true, c_zero = b.const(n_true), b.const(n_zero)
    pair = b.apps(b.const(n_mk, [l0, l0]), c_bool, c_nat, c_true, c_zero)
    lhs = b.apps(b.const(n_fst, [l0, l0]), c_bool, c_nat, pair)
    thm_ty = b.apps(b.const(n_eq, [l1]), c_bool, lhs, c_true)
    thm_val = b.apps(b.const(n_refl, [l1]), c_bool, c_true)
    b.add_thm(b.name("fst_mk"), thm_ty, thm_val)
    self._check_ok(b, "Prod & Proj")

  def test_06_quot_and_lift(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_bool, _, n_true = add_bool(b)
    b.add_quot()

    l1 = b.lvl_nat(1)
    c_bool, c_true = b.const(n_bool), b.const(n_true)
    c_eq1 = b.const(n_eq, [l1])
    c_refl1 = b.const(n_refl, [l1])
    rel = b.app(c_eq1, c_bool)  # Eq Bool : Bool -> Bool -> Prop
    id_bool = b.lam(b.name("x"), c_bool, b.bvar(0))
    # proof : (a b : Bool) -> Eq Bool a b -> Eq Bool a b := fun a b h => h
    b0, b1 = b.bvar(0), b.bvar(1)
    h_proof = b.lam(
        b.name("a"), c_bool,
        b.lam(b.name("b"), c_bool, b.lam(b.name("h"), b.apps(c_eq1, c_bool, b1, b0), b0)),
    )
    q_val = b.apps(b.const(b.name("Quot.mk"), [l1]), c_bool, rel, c_true)
    lifted = b.apps(b.const(b.name("Quot.lift"), [l1, l1]), c_bool, rel, c_bool, id_bool, h_proof, q_val)
    thm_ty = b.apps(c_eq1, c_bool, lifted, c_true)
    thm_val = b.apps(c_refl1, c_bool, c_true)
    b.add_thm(b.name("quot_lift_beta"), thm_ty, thm_val)
    self._check_ok(b, "Quot & Quot.lift")

  def test_07_let_beta_eta_proof_irrel(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_bool, n_false, n_true = add_bool(b)
    l0, l1 = b.lvl_zero(), b.lvl_nat(1)
    c_bool, c_true = b.const(n_bool), b.const(n_true)
    c_eq0, c_refl0 = b.const(n_eq, [l0]), b.const(n_refl, [l0])
    c_eq1, c_refl1 = b.const(n_eq, [l1]), b.const(n_refl, [l1])

    # Let (zeta reduction)
    let_expr = b.let(b.name("x"), c_bool, c_true, b.bvar(0))
    b.add_thm(
        b.name("zeta_ok"),
        b.apps(c_eq1, c_bool, let_expr, c_true),
        b.apps(c_refl1, c_bool, c_true),
    )

    # Beta reduction
    beta_expr = b.app(b.lam(b.name("x"), c_bool, b.bvar(0)), c_true)
    b.add_thm(
        b.name("beta_ok"),
        b.apps(c_eq1, c_bool, beta_expr, c_true),
        b.apps(c_refl1, c_bool, c_true),
    )

    # Eta equivalence: (fun x : Bool => f x) == f
    n_f = b.name("f")
    fn_ty = b.arrow(c_bool, c_bool)
    b.add_axiom(n_f, fn_ty)
    c_f = b.const(n_f)
    eta_lhs = b.lam(b.name("x"), c_bool, b.app(c_f, b.bvar(0)))
    b.add_thm(
        b.name("eta_ok"),
        b.apps(c_eq1, fn_ty, eta_lhs, c_f),
        b.apps(c_refl1, fn_ty, c_f),
    )

    # Proof irrelevance: for P : Prop, p1 p2 : P, Eq.{0} P p1 p2 by Eq.refl.{0} P p1
    n_P, n_p1, n_p2 = b.name("P"), b.name("p1"), b.name("p2")
    b.add_axiom(n_P, b.prop())
    c_P = b.const(n_P)
    b.add_axiom(n_p1, c_P)
    b.add_axiom(n_p2, c_P)
    b.add_thm(
        b.name("proof_irrel_ok"),
        b.apps(c_eq0, c_P, b.const(n_p1), b.const(n_p2)),
        b.apps(c_refl0, c_P, b.const(n_p1)),
    )
    self._check_ok(b, "Let/Beta/Eta/ProofIrrel")

  # ===========================================================================
  # ADVERSARIAL NEGATIVE SOUNDNESS TESTS (MUST BE REJECTED)
  # ===========================================================================

  def test_neg_01_type_in_type(self):
    b = ExportBuilder()
    b.add_def(b.name("Girard"), b.type_(0), b.type_(0))
    self._check_reject(b.build(), "Type : Type", expected_err=3)

  def test_neg_02_non_positive_inductive(self):
    b = ExportBuilder()
    n_bad = b.name("Bad")
    c_bad = b.const(n_bad)
    # Bad.mk : (Bad -> Bad) -> Bad  (negative occurrence of Bad!)
    ctor_ty = b.arrow(b.arrow(c_bad, c_bad), c_bad)
    b.add_inductive(n_bad, b.type_(0), num_params=0, ctors=[(b.name("Bad.mk"), ctor_ty)], is_rec=1)
    self._check_reject(b.build(), "Non-positive inductive", expected_err=9)

  def test_neg_03_bad_proj(self):
    # Proj on multi-ctor inductive Bool (not a structure)
    b = ExportBuilder()
    n_bool, _, _ = add_bool(b)
    c_bool = b.const(n_bool)
    b.add_def(
        b.name("bad_proj"),
        b.arrow(c_bool, c_bool),
        b.lam(b.name("x"), c_bool, b.proj(n_bool, 0, b.bvar(0))),
    )
    self._check_reject(b.build(), "Bad proj on non-struct", expected_err=10)

  def test_neg_04_bad_thm_non_prop(self):
    b = ExportBuilder()
    # Theorem whose type is Type 0 (not Prop!)
    b.add_thm(b.name("bad_thm"), b.type_(0), b.prop())
    self._check_reject(b.build(), "Bad thm non-Prop")

  def test_neg_05_loose_bvar(self):
    b = ExportBuilder()
    b.add_axiom(b.name("bad_bvar"), b.bvar(0))
    self._check_reject(b.build(), "Loose bvar")

  def test_neg_06_type_mismatch(self):
    b = ExportBuilder()
    n_bool, _, _ = add_bool(b)
    n_nat, n_zero, _ = add_nat(b)
    b.add_def(b.name("bad_val"), b.const(n_bool), b.const(n_zero))
    self._check_reject(b.build(), "Type mismatch", expected_err=3)

  def test_neg_07_duplicate_decl(self):
    b = ExportBuilder()
    n_dup = b.name("Dup")
    b.add_axiom(n_dup, b.prop())
    b.add_axiom(n_dup, b.prop())
    self._check_reject(b.build(), "Duplicate decl", expected_err=8)

  def test_neg_08_unknown_const(self):
    b = ExportBuilder()
    b.add_axiom(b.name("uses_unknown"), b.const(b.name("NoSuchConst")))
    self._check_reject(b.build(), "Unknown const", expected_err=2)

  def test_neg_09_bad_universe_inductive(self):
    # Inductive in Type 0 (Sort 1) with a field of type Type 0 (: Sort 2) -> universe violation!
    b = ExportBuilder()
    n_bad = b.name("BadUniv")
    c_bad = b.const(n_bad)
    ctor_ty = b.arrow(b.type_(0), c_bad)
    b.add_inductive(n_bad, b.type_(0), num_params=0, ctors=[(b.name("BadUniv.mk"), ctor_ty)], is_rec=0)
    self._check_reject(b.build(), "Bad universe in inductive", expected_err=9)

  def test_neg_10_malformed_binary(self):
    self._check_reject(b"\x00\x00\x00\x00", "Short buffer", expected_err=12)
    self._check_reject(b"XXXX\x01\x00\x00\x00\x00\x00\x00\x00", "Bad magic", expected_err=12)
    # Valid header, unknown opcode 999
    self._check_reject(
        packer._u32(packer.MAGIC, packer.VERSION, 1, 999),
        "Unknown opcode",
        expected_err=12,
    )

  def test_neg_11_mutation_fuzz(self):
    b = ExportBuilder()
    add_bool(b)
    add_nat(b)
    seed = b.build()
    report = runner.fuzz_binary(self.runner, [seed], iterations=200, rng_seed=12345)
    self.assertEqual(report["traps"], 0, f"Wasm traps during fuzzing: {report}")
    self.assertEqual(report["canary_failures"], 0, f"Canary failures during fuzzing: {report}")


if __name__ == "__main__":
  unittest.main(verbosity=2)
