#!/usr/bin/env python3
"""End-to-end Tier 0 positive conformance tests & adversarial negative soundness tests."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "harness"))

import bench_compare
import build
import diff_oracle
import ndjson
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
  # SPRINT 2 E2E TESTS
  # ===========================================================================

  def test_08_bignum_nat_fast_paths(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_bool, n_bfalse, n_btrue = add_bool(b)
    n_nat, _, _ = add_nat(b)
    l1 = b.lvl_nat(1)
    c_nat, c_bool = b.const(n_nat), b.const(n_bool)
    c_bfalse, c_btrue = b.const(n_bfalse), b.const(n_btrue)
    c_eq1, c_refl1 = b.const(n_eq, [l1]), b.const(n_refl, [l1])

    nat_bin = b.arrow(c_nat, b.arrow(c_nat, c_nat))
    nat_cmp = b.arrow(c_nat, b.arrow(c_nat, c_bool))
    for op_name, ty in [
        ("Nat.add", nat_bin),
        ("Nat.mul", nat_bin),
        ("Nat.pow", nat_bin),
        ("Nat.div", nat_bin),
        ("Nat.mod", nat_bin),
        ("Nat.beq", nat_cmp),
    ]:
      b.add_axiom(b.name(op_name), ty)

    c_add = b.const(b.name("Nat.add"))
    c_mul = b.const(b.name("Nat.mul"))
    c_pow = b.const(b.name("Nat.pow"))
    c_div = b.const(b.name("Nat.div"))
    c_mod = b.const(b.name("Nat.mod"))
    c_beq = b.const(b.name("Nat.beq"))

    a64 = (1 << 62) + 123456789012345
    b64 = (1 << 61) + 987654321098765
    a256 = (1 << 220) + 0xFEDCBA98765432100123456789ABCDEF12345678
    b256 = (1 << 200) + 0x0123456789ABCDEFFEDCBA987654321087654321
    c128 = (1 << 120) + 0xCAFEBABEDEADBEEF11223344

    nat_cases = [
        ("add_64", b.apps(c_add, b.lit_nat(a64), b.lit_nat(b64)), b.lit_nat_big(a64 + b64)),
        ("mul_64", b.apps(c_mul, b.lit_nat(a64), b.lit_nat(b64)), b.lit_nat_big(a64 * b64)),
        ("add_256", b.apps(c_add, b.lit_nat_big(a256), b.lit_nat_big(b256)), b.lit_nat_big(a256 + b256)),
        ("mul_256", b.apps(c_mul, b.lit_nat_big(c128), b.lit_nat_big(c128)), b.lit_nat_big(c128 * c128)),
        ("pow_2_256", b.apps(c_pow, b.lit_nat(2), b.lit_nat(256)), b.lit_nat_big(1 << 256)),
        ("div_256", b.apps(c_div, b.lit_nat_big(a256), b.lit_nat_big(c128)), b.lit_nat_big(a256 // c128)),
        ("mod_256", b.apps(c_mod, b.lit_nat_big(a256), b.lit_nat_big(c128)), b.lit_nat_big(a256 % c128)),
    ]
    for pname, lhs, rhs in nat_cases:
      b.add_thm(b.name(pname), b.apps(c_eq1, c_nat, lhs, rhs), b.apps(c_refl1, c_nat, rhs))

    b.add_thm(
        b.name("beq_256_true"),
        b.apps(c_eq1, c_bool, b.apps(c_beq, b.lit_nat_big(a256), b.lit_nat_big(a256)), c_btrue),
        b.apps(c_refl1, c_bool, c_btrue),
    )
    b.add_thm(
        b.name("beq_256_false"),
        b.apps(c_eq1, c_bool, b.apps(c_beq, b.lit_nat_big(a256), b.lit_nat_big(b256)), c_bfalse),
        b.apps(c_refl1, c_bool, c_bfalse),
    )
    self._check_ok(b, "Bignum Nat fast paths (64-bit & 256-bit)")

  def test_09_structure_eta(self):
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_nat, _, _ = add_nat(b)
    n_bool, _, _ = add_bool(b)
    n_prod, n_mk = add_prod(b)
    l0, l1 = b.lvl_zero(), b.lvl_nat(1)
    c_nat, c_bool = b.const(n_nat), b.const(n_bool)
    c_prod00 = b.const(n_prod, [l0, l0])
    c_mk00 = b.const(n_mk, [l0, l0])
    c_eq1, c_refl1 = b.const(n_eq, [l1]), b.const(n_refl, [l1])

    prod_nb = b.apps(c_prod00, c_nat, c_bool)
    b0 = b.bvar(0)
    eta_lhs = b.apps(c_mk00, c_nat, c_bool, b.proj(n_prod, 0, b0), b.proj(n_prod, 1, b0))
    # forall (p : Prod Nat Bool), Eq (Prod Nat Bool) (Prod.mk p.0 p.1) p := fun p => Eq.refl p
    b.add_thm(
        b.name("prod_eta"),
        b.forall(b.name("p"), prod_nb, b.apps(c_eq1, prod_nb, eta_lhs, b0)),
        b.lam(b.name("p"), prod_nb, b.apps(c_refl1, prod_nb, b0)),
    )
    self._check_ok(b, "Structure eta (Prod.mk p.1 p.2 = p)")

  def test_10_mutual_inductive_even_odd(self):
    # Positive: valid mutual inductive Even / Odd
    b = ExportBuilder()
    n_nat, n_zero, n_succ = add_nat(b)
    c_nat, c_zero, c_succ = b.const(n_nat), b.const(n_zero), b.const(n_succ)
    prop = b.prop()
    b0, b1 = b.bvar(0), b.bvar(1)

    n_even, n_odd = b.name("Even"), b.name("Odd")
    n_ez, n_es, n_os = b.name("Even.zero"), b.name("Even.succ"), b.name("Odd.succ")
    c_even, c_odd = b.const(n_even), b.const(n_odd)
    nat_to_prop = b.forall(b.name("n"), c_nat, prop)

    b.add_mutual_inductive(
        num_params=0,
        inds=[
            (
                n_even,
                nat_to_prop,
                [
                    (n_ez, b.app(c_even, c_zero)),
                    (
                        n_es,
                        b.forall(
                            b.name("n"), c_nat,
                            b.forall(b.name("h"), b.app(c_odd, b0), b.app(c_even, b.app(c_succ, b1))),
                        ),
                    ),
                ],
            ),
            (
                n_odd,
                nat_to_prop,
                [
                    (
                        n_os,
                        b.forall(
                            b.name("n"), c_nat,
                            b.forall(b.name("h"), b.app(c_even, b0), b.app(c_odd, b.app(c_succ, b1))),
                        ),
                    ),
                ],
            ),
        ],
        is_rec=1,
    )
    b.verify_exists(n_ez)
    b.verify_exists(n_es)
    b.verify_exists(n_os)
    b.verify_exists(b.name("Even.rec"))
    b.verify_exists(b.name("Odd.rec"))

    n1 = b.app(c_succ, c_zero)
    n2 = b.app(c_succ, n1)
    pf_e2 = b.apps(b.const(n_es), n1, b.apps(b.const(n_os), c_zero, b.const(n_ez)))
    b.add_thm(b.name("even_two"), b.app(c_even, n2), pf_e2)
    self._check_ok(b, "Mutual inductive Even/Odd")

    # Negative: mutual non-positive occurrence (BadA has (BadB -> Nat) -> BadA, BadB has BadA -> BadB)
    b_neg = ExportBuilder()
    n_nat2, _, _ = add_nat(b_neg)
    c_nat2 = b_neg.const(n_nat2)
    n_ba, n_bb = b_neg.name("BadA"), b_neg.name("BadB")
    c_ba, c_bb = b_neg.const(n_ba), b_neg.const(n_bb)
    b_neg.add_mutual_inductive(
        num_params=0,
        inds=[
            (n_ba, b_neg.type_(0), [(b_neg.name("BadA.mk"), b_neg.arrow(b_neg.arrow(c_bb, c_nat2), c_ba))]),
            (n_bb, b_neg.type_(0), [(b_neg.name("BadB.mk"), b_neg.arrow(c_ba, c_bb))]),
        ],
        is_rec=1,
    )
    self._check_reject(b_neg.build(), "Negative mutual positivity", expected_err=9)

  def test_11_subsingleton_elim(self):
    # Positive: False and Eq allow large elimination into Type 0
    b = ExportBuilder()
    n_eq, n_refl = add_eq(b)
    n_nat, n_zero, _ = add_nat(b)
    n_false = b.name("False")
    c_false = b.const(n_false)
    b.add_inductive(n_false, b.prop(), num_params=0, ctors=[], is_rec=0)

    l1 = b.lvl_nat(1)
    c_nat, c_zero = b.const(n_nat), b.const(n_zero)
    b0, b1 = b.bvar(0), b.bvar(1)

    # False.rec.{1} (fun _ => Nat) : False -> Nat
    b.add_def(
        b.name("false_to_nat"),
        b.arrow(c_false, c_nat),
        b.lam(b.name("h"), c_false, b.apps(b.const(b.name("False.rec"), [l1]), b.lam(b.name("_"), c_false, c_nat), b0)),
    )
    # Eq.rec.{1, 1} into Type 0: (a b : Nat) -> Eq Nat a b -> Nat
    c_eq1 = b.const(n_eq, [l1])
    motive = b.lam(b.name("x"), c_nat, b.lam(b.name("_"), b.apps(c_eq1, c_nat, b3 := b.bvar(3), b0), c_nat))
    b.add_def(
        b.name("eq_to_nat"),
        b.forall(b.name("a"), c_nat, b.forall(b.name("b"), c_nat, b.arrow(b.apps(c_eq1, c_nat, b1, b0), c_nat))),
        b.lam(
            b.name("a"), c_nat,
            b.lam(
                b.name("b"), c_nat,
                b.lam(
                    b.name("h"), b.apps(c_eq1, c_nat, b1, b0),
                    b.apps(b.const(b.name("Eq.rec"), [l1, l1]), c_nat, b.bvar(2), motive, c_zero, b1, b0),
                ),
            ),
        ),
    )
    self._check_ok(b, "Subsingleton large elim (False & Eq into Type 0)")

    # Negative: Or has 2 ctors in Prop -> large elim into Type 0 MUST be rejected!
    b_neg = ExportBuilder()
    n_nat2, n_zero2, _ = add_nat(b_neg)
    c_nat2, c_zero2 = b_neg.const(n_nat2), b_neg.const(n_zero2)
    prop = b_neg.prop()
    nb0, nb1, nb2 = b_neg.bvar(0), b_neg.bvar(1), b_neg.bvar(2)
    n_or = b_neg.name("Or")
    c_or = b_neg.const(n_or)
    b_neg.add_inductive(
        n_or,
        b_neg.forall(b_neg.name("a"), prop, b_neg.forall(b_neg.name("b"), prop, prop)),
        num_params=2,
        ctors=[
            (b_neg.name("Or.inl"), b_neg.forall(b_neg.name("a"), prop, b_neg.forall(b_neg.name("b"), prop, b_neg.forall(b_neg.name("h"), nb1, b_neg.apps(c_or, nb2, nb1))))),
            (b_neg.name("Or.inr"), b_neg.forall(b_neg.name("a"), prop, b_neg.forall(b_neg.name("b"), prop, b_neg.forall(b_neg.name("h"), nb0, b_neg.apps(c_or, nb2, nb1))))),
        ],
        is_rec=0,
    )
    n_true = b_neg.name("True")
    b_neg.add_inductive(n_true, prop, num_params=0, ctors=[(b_neg.name("True.intro"), b_neg.const(n_true))], is_rec=0)
    c_true = b_neg.const(n_true)
    or_tt = b_neg.apps(c_or, c_true, c_true)
    # Try to eliminate Or True True into Nat (Type 0) via Or.rec.{1}
    b_neg.add_def(
        b_neg.name("bad_or_elim"),
        b_neg.arrow(or_tt, c_nat2),
        b_neg.lam(
            b_neg.name("h"), or_tt,
            b_neg.apps(
                b_neg.const(b_neg.name("Or.rec"), [b_neg.lvl_nat(1)]),
                c_true, c_true,
                b_neg.lam(b_neg.name("_"), or_tt, c_nat2),
                b_neg.lam(b_neg.name("_"), c_true, c_zero2),
                b_neg.lam(b_neg.name("_"), c_true, c_zero2),
                nb0,
            ),
        ),
    )
    self._check_reject(b_neg.build(), "Or large elim into Type 0 rejected")

  def test_12_mini_prelude_corpus(self):
    # Full Mini-Prelude lean4export text -> pack_lean4export -> check_binary == 1, canaries intact!
    export_text = bench_compare.build_mini_prelude_export_text()
    packed = packer.pack_lean4export(export_text)
    res = self.runner.check_binary(packed)
    self.assertTrue(res.canaries_ok, "[Mini-Prelude corpus] Canaries corrupted!")
    self.assertTrue(
        res.ok,
        f"[Mini-Prelude corpus] Expected ACCEPT, got ret={res.ret} err={res.err_name} "
        f"(a={res.err_a}, b={res.err_b})",
    )

  def test_13_real_lean4_oracle_samples(self):
    # Real Lean 4 NDJSON exports from nanoda_lib test_resources, cross-checked vs. nanoda_bin
    test_res_dir = ROOT / "corpora" / "nanoda_lib" / "test_resources"
    empty_path = test_res_dir / "Empty" / "export"
    proj_path = test_res_dir / "ProjFromProp" / "export"
    if not (empty_path.is_file() and proj_path.is_file()):
      self.skipTest("corpora/nanoda_lib/test_resources not present")

    nanoda_exe = diff_oracle.find_nanoda_bin()

    # 1. Empty/export -> ACCEPT (matches nanoda_bin)
    empty_bin, empty_meta = ndjson.pack_ndjson(empty_path)
    self.assertEqual(empty_meta["decl_count"], 0)
    res_empty = self.runner.check_binary(empty_bin)
    self.assertTrue(res_empty.canaries_ok, "[Empty/export] Canaries corrupted!")
    self.assertTrue(
        res_empty.ok,
        f"[Empty/export] Expected ACCEPT, got ret={res_empty.ret} err={res_empty.err_name}",
    )
    if nanoda_exe is not None:
      na_empty = diff_oracle.run_nanoda(empty_path, nanoda_bin=nanoda_exe)
      self.assertTrue(na_empty.ok, f"[Empty/export] nanoda_bin failed: rc={na_empty.returncode}")
      self.assertEqual(res_empty.ok, na_empty.ok, "[Empty/export] Verdict diverged from nanoda_bin")

    # 2. ProjFromProp/export -> REJECT with ERR_INVALID_PROJ (matches nanoda_bin)
    proj_bin, proj_meta = ndjson.pack_ndjson(proj_path)
    self.assertGreater(proj_meta["decl_count"], 0)
    res_proj = self._check_reject(proj_bin, "ProjFromProp/export", expected_err=10)
    self.assertEqual(res_proj.err_name, "ERR_INVALID_PROJ")
    if nanoda_exe is not None:
      na_proj = diff_oracle.run_nanoda(proj_path, nanoda_bin=nanoda_exe)
      self.assertFalse(na_proj.ok, "[ProjFromProp/export] nanoda_bin unexpectedly accepted!")
      self.assertEqual(res_proj.ok, na_proj.ok, "[ProjFromProp/export] Verdict diverged from nanoda_bin")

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
