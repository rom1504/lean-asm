#!/usr/bin/env python3
"""Head-to-head benchmark harness for lean-asm (Fuel-ON, Fuel-OFF JIT, AOT, & reference checkers).

Workloads:
  1. Mini-Prelude (Init.Prelude core): PUnit, Empty, True, False, Bool, Nat + arithmetic,
     Eq + symm/trans/subst, Prod, Sigma, Sum, Option, List, And, Or, Exists, Quot,
     Even/Odd mutual inductive, and 50+ proofs (256-bit Nat rfl, structure-eta, etc.).
  2. Scaling stress tests: 500-decl and 2,000-decl generated theorem libraries.
  3. Real Lean 4 NDJSON exports via --ndjson <path.ndjson> (or auto-detected in --export)
     and default corpora/Init.Prelude.ndjson, with head-to-head comparison vs. Rust nanoda_bin.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "harness") not in sys.path:
  sys.path.insert(0, str(ROOT / "harness"))

import build
import diff_oracle
import ndjson
import packer
from packer import ExportBuilder
import runner
from runner import KernelRunner

DEFAULT_PRELUDE_NDJSON = ROOT / "corpora" / "Init.Prelude.ndjson"


# =============================================================================
# 1. Mini-Prelude (Init.Prelude core) Workload Builder
# =============================================================================
def build_mini_prelude() -> Tuple[ExportBuilder, int]:
  """Build a realistic Init.Prelude core + 50+ proofs/computations.

  Returns (ExportBuilder, proof_count).
  """
  b = ExportBuilder()
  l0 = b.lvl_zero()
  l1 = b.lvl_nat(1)
  prop = b.prop()
  type0 = b.type_(0)
  b0, b1, b2, b3, b4, b5, b6, b7 = (b.bvar(i) for i in range(8))

  n_u = b.name("u")
  n_v = b.name("v")
  lu = b.lvl_param(n_u)
  lv = b.lvl_param(n_v)
  lu1 = b.lvl_succ(lu)
  lv1 = b.lvl_succ(lv)
  lmax1 = b.lvl_max(lu1, lv1)
  su, sv = b.sort(lu), b.sort(lv)
  su1, sv1, smax1 = b.sort(lu1), b.sort(lv1), b.sort(lmax1)

  # --- PUnit.{u} : Sort u | PUnit.unit : PUnit.{u} ---
  n_punit = b.name("PUnit")
  n_punit_unit = b.name("PUnit.unit")
  c_punit_u = b.const(n_punit, [lu])
  b.add_inductive(
      n_punit, su, num_params=0,
      ctors=[(n_punit_unit, c_punit_u)], is_rec=0, lparams=[n_u],
  )

  # --- Empty : Type 0 ---
  n_empty = b.name("Empty")
  b.add_inductive(n_empty, type0, num_params=0, ctors=[], is_rec=0)

  # --- True : Prop | True.intro : True ---
  n_true_p = b.name("True")
  n_true_intro = b.name("True.intro")
  c_true_p = b.const(n_true_p)
  b.add_inductive(n_true_p, prop, num_params=0, ctors=[(n_true_intro, c_true_p)], is_rec=0)

  # --- False : Prop ---
  n_false_p = b.name("False")
  c_false_p = b.const(n_false_p)
  b.add_inductive(n_false_p, prop, num_params=0, ctors=[], is_rec=0)

  # --- Bool : Type 0 | Bool.false | Bool.true ---
  n_bool = b.name("Bool")
  n_bfalse = b.name("Bool.false")
  n_btrue = b.name("Bool.true")
  c_bool = b.const(n_bool)
  c_bfalse = b.const(n_bfalse)
  c_btrue = b.const(n_btrue)
  b.add_inductive(
      n_bool, type0, num_params=0,
      ctors=[(n_bfalse, c_bool), (n_btrue, c_bool)], is_rec=0,
  )

  # --- Nat : Type 0 | Nat.zero | Nat.succ : Nat -> Nat ---
  n_nat = b.name("Nat")
  n_zero = b.name("Nat.zero")
  n_succ = b.name("Nat.succ")
  c_nat = b.const(n_nat)
  c_zero = b.const(n_zero)
  c_succ = b.const(n_succ)
  b.add_inductive(
      n_nat, type0, num_params=0,
      ctors=[(n_zero, c_nat), (n_succ, b.arrow(c_nat, c_nat))], is_rec=1,
  )

  # --- Nat operations ---
  c_nrec1 = b.const(b.name("Nat.rec"), [l1])
  nat_motive = b.lam(b.name("_"), c_nat, c_nat)
  nat_bin_ty = b.arrow(c_nat, b.arrow(c_nat, c_nat))
  nat_cmp_ty = b.arrow(c_nat, b.arrow(c_nat, c_bool))

  # Nat.pred
  n_npred = b.name("Nat.pred")
  npred_val = b.lam(
      b.name("n"), c_nat,
      b.apps(c_nrec1, nat_motive, c_zero, b.lam(b.name("k"), c_nat, b.lam(b.name("_"), c_nat, b1)), b0),
  )
  b.add_def(n_npred, b.arrow(c_nat, c_nat), npred_val)
  c_npred = b.const(n_npred)

  # Nat.add
  n_nadd = b.name("Nat.add")
  nadd_val = b.lam(
      b.name("m"), c_nat,
      b.lam(
          b.name("n"), c_nat,
          b.apps(
              c_nrec1, nat_motive, b1,
              b.lam(b.name("_"), c_nat, b.lam(b.name("ih"), c_nat, b.app(c_succ, b0))),
              b0,
          ),
      ),
  )
  b.add_def(n_nadd, nat_bin_ty, nadd_val)
  c_nadd = b.const(n_nadd)

  # Nat.mul
  n_nmul = b.name("Nat.mul")
  nmul_val = b.lam(
      b.name("m"), c_nat,
      b.lam(
          b.name("n"), c_nat,
          b.apps(
              c_nrec1, nat_motive, c_zero,
              b.lam(b.name("_"), c_nat, b.lam(b.name("ih"), c_nat, b.apps(c_nadd, b0, b3))),
              b0,
          ),
      ),
  )
  b.add_def(n_nmul, nat_bin_ty, nmul_val)
  c_nmul = b.const(n_nmul)

  # Nat.sub
  n_nsub = b.name("Nat.sub")
  nsub_val = b.lam(
      b.name("m"), c_nat,
      b.lam(
          b.name("n"), c_nat,
          b.apps(
              c_nrec1, nat_motive, b1,
              b.lam(b.name("_"), c_nat, b.lam(b.name("ih"), c_nat, b.app(c_npred, b0))),
              b0,
          ),
      ),
  )
  b.add_def(n_nsub, nat_bin_ty, nsub_val)
  c_nsub = b.const(n_nsub)

  # Nat.pow
  n_npow = b.name("Nat.pow")
  npow_val = b.lam(
      b.name("m"), c_nat,
      b.lam(
          b.name("n"), c_nat,
          b.apps(
              c_nrec1, nat_motive, b.app(c_succ, c_zero),
              b.lam(b.name("_"), c_nat, b.lam(b.name("ih"), c_nat, b.apps(c_nmul, b0, b3))),
              b0,
          ),
      ),
  )
  b.add_def(n_npow, nat_bin_ty, npow_val)
  c_npow = b.const(n_npow)

  # Nat.div, Nat.mod, Nat.beq, Nat.ble (kernel fast-path builtins)
  n_ndiv = b.name("Nat.div")
  n_nmod = b.name("Nat.mod")
  n_nbeq = b.name("Nat.beq")
  n_nble = b.name("Nat.ble")
  b.add_axiom(n_ndiv, nat_bin_ty)
  b.add_axiom(n_nmod, nat_bin_ty)
  b.add_axiom(n_nbeq, nat_cmp_ty)
  b.add_axiom(n_nble, nat_cmp_ty)
  c_ndiv, c_nmod = b.const(n_ndiv), b.const(n_nmod)
  c_nbeq, c_nble = b.const(n_nbeq), b.const(n_nble)

  # --- Eq.{u} + Eq.refl, Eq.symm, Eq.trans, Eq.subst ---
  n_eq = b.name("Eq")
  n_refl = b.name("Eq.refl")
  c_eq_u = b.const(n_eq, [lu])
  c_refl_u = b.const(n_refl, [lu])
  eq_ty = b.forall(
      b.name("A"), su,
      b.forall(b.name("a"), b0, b.forall(b.name("b"), b1, prop)),
  )
  refl_ty = b.forall(
      b.name("A"), su,
      b.forall(b.name("a"), b0, b.apps(c_eq_u, b1, b0, b0)),
  )
  b.add_inductive(n_eq, eq_ty, num_params=2, ctors=[(n_refl, refl_ty)], is_rec=0, lparams=[n_u])

  c_eq0, c_refl0 = b.const(n_eq, [l0]), b.const(n_refl, [l0])
  c_eq1, c_refl1 = b.const(n_eq, [l1]), b.const(n_refl, [l1])

  # Eq.symm.{u} : (A : Sort u) -> (a b : A) -> Eq A a b -> Eq A b a
  n_symm = b.name("Eq.symm")
  symm_ty = b.forall(
      b.name("A"), su,
      b.forall(
          b.name("a"), b0,
          b.forall(
              b.name("b"), b1,
              b.forall(b.name("h"), b.apps(c_eq_u, b2, b1, b0), b.apps(c_eq_u, b3, b1, b2)),
          ),
      ),
  )
  symm_motive = b.lam(
      b.name("x"), b3,
      b.lam(b.name("_"), b.apps(c_eq_u, b4, b3, b0), b.apps(c_eq_u, b5, b1, b4)),
  )
  symm_val = b.lam(
      b.name("A"), su,
      b.lam(
          b.name("a"), b0,
          b.lam(
              b.name("b"), b1,
              b.lam(
                  b.name("h"), b.apps(c_eq_u, b2, b1, b0),
                  b.apps(
                      b.const(b.name("Eq.rec"), [l0, lu]),
                      b3, b2, symm_motive, b.apps(c_refl_u, b3, b2), b1, b0,
                  ),
              ),
          ),
      ),
  )
  b.add_thm(n_symm, symm_ty, symm_val, lparams=[n_u])

  # Eq.trans.{u} : (A : Sort u) -> (a b c : A) -> Eq A a b -> Eq A b c -> Eq A a c
  n_trans = b.name("Eq.trans")
  trans_ty = b.forall(
      b.name("A"), su,
      b.forall(
          b.name("a"), b0,
          b.forall(
              b.name("b"), b1,
              b.forall(
                  b.name("c"), b2,
                  b.forall(
                      b.name("h1"), b.apps(c_eq_u, b3, b2, b1),
                      b.forall(
                          b.name("h2"), b.apps(c_eq_u, b4, b2, b1),
                          b.apps(c_eq_u, b5, b4, b2),
                      ),
                  ),
              ),
          ),
      ),
  )
  trans_motive = b.lam(
      b.name("x"), b5,
      b.lam(b.name("_"), b.apps(c_eq_u, b6, b4, b0), b.apps(c_eq_u, b7, b6, b1)),
  )
  trans_val = b.lam(
      b.name("A"), su,
      b.lam(
          b.name("a"), b0,
          b.lam(
              b.name("b"), b1,
              b.lam(
                  b.name("c"), b2,
                  b.lam(
                      b.name("h1"), b.apps(c_eq_u, b3, b2, b1),
                      b.lam(
                          b.name("h2"), b.apps(c_eq_u, b4, b2, b1),
                          b.apps(
                              b.const(b.name("Eq.rec"), [l0, lu]),
                              b5, b3, trans_motive, b1, b2, b0,
                          ),
                      ),
                  ),
              ),
          ),
      ),
  )
  b.add_thm(n_trans, trans_ty, trans_val, lparams=[n_u])

  # Eq.subst.{u, v} : (A : Sort u) -> (P : A -> Sort v) -> (a b : A) -> Eq A a b -> P a -> P b
  n_subst = b.name("Eq.subst")
  subst_ty = b.forall(
      b.name("A"), su,
      b.forall(
          b.name("P"), b.forall(b.name("_"), b0, sv),
          b.forall(
              b.name("a"), b1,
              b.forall(
                  b.name("b"), b2,
                  b.forall(
                      b.name("h"), b.apps(c_eq_u, b3, b1, b0),
                      b.forall(b.name("pa"), b.app(b3, b2), b.app(b4, b2)),
                  ),
              ),
          ),
      ),
  )
  subst_motive = b.lam(
      b.name("x"), b5,
      b.lam(b.name("_"), b.apps(c_eq_u, b6, b4, b0), b.app(b6, b1)),
  )
  subst_val = b.lam(
      b.name("A"), su,
      b.lam(
          b.name("P"), b.forall(b.name("_"), b0, sv),
          b.lam(
              b.name("a"), b1,
              b.lam(
                  b.name("b"), b2,
                  b.lam(
                      b.name("h"), b.apps(c_eq_u, b3, b1, b0),
                      b.lam(
                          b.name("pa"), b.app(b3, b2),
                          b.apps(
                              b.const(b.name("Eq.rec"), [lv, lu]),
                              b5, b3, subst_motive, b0, b2, b1,
                          ),
                      ),
                  ),
              ),
          ),
      ),
  )
  b.add_def(n_subst, subst_ty, subst_val, lparams=[n_u, n_v])

  # --- Prod.{u, v} ---
  n_prod = b.name("Prod")
  n_prod_mk = b.name("Prod.mk")
  c_prod_uv = b.const(n_prod, [lu, lv])
  prod_ty = b.forall(b.name("A"), su1, b.forall(b.name("B"), sv1, smax1))
  prod_mk_ty = b.forall(
      b.name("A"), su1,
      b.forall(
          b.name("B"), sv1,
          b.forall(b.name("a"), b1, b.forall(b.name("b"), b1, b.apps(c_prod_uv, b3, b2))),
      ),
  )
  b.add_inductive(
      n_prod, prod_ty, num_params=2, ctors=[(n_prod_mk, prod_mk_ty)], is_rec=0, lparams=[n_u, n_v],
  )

  # --- Sigma.{u, v} ---
  n_sigma = b.name("Sigma")
  n_sigma_mk = b.name("Sigma.mk")
  c_sigma_uv = b.const(n_sigma, [lu, lv])
  sigma_ty = b.forall(b.name("A"), su1, b.forall(b.name("B"), b.forall(b.name("_"), b0, sv1), smax1))
  sigma_mk_ty = b.forall(
      b.name("A"), su1,
      b.forall(
          b.name("B"), b.forall(b.name("_"), b0, sv1),
          b.forall(
              b.name("a"), b1,
              b.forall(b.name("b"), b.app(b1, b0), b.apps(c_sigma_uv, b3, b2)),
          ),
      ),
  )
  b.add_inductive(
      n_sigma, sigma_ty, num_params=2, ctors=[(n_sigma_mk, sigma_mk_ty)], is_rec=0, lparams=[n_u, n_v],
  )

  # --- Sum.{u, v} ---
  n_sum = b.name("Sum")
  n_sum_inl = b.name("Sum.inl")
  n_sum_inr = b.name("Sum.inr")
  c_sum_uv = b.const(n_sum, [lu, lv])
  sum_ty = b.forall(b.name("A"), su1, b.forall(b.name("B"), sv1, smax1))
  sum_inl_ty = b.forall(
      b.name("A"), su1,
      b.forall(b.name("B"), sv1, b.forall(b.name("a"), b1, b.apps(c_sum_uv, b2, b1))),
  )
  sum_inr_ty = b.forall(
      b.name("A"), su1,
      b.forall(b.name("B"), sv1, b.forall(b.name("b"), b0, b.apps(c_sum_uv, b2, b1))),
  )
  b.add_inductive(
      n_sum, sum_ty, num_params=2,
      ctors=[(n_sum_inl, sum_inl_ty), (n_sum_inr, sum_inr_ty)], is_rec=0, lparams=[n_u, n_v],
  )

  # --- Option.{u} ---
  n_option = b.name("Option")
  n_none = b.name("Option.none")
  n_some = b.name("Option.some")
  c_opt_u = b.const(n_option, [lu])
  opt_ty = b.forall(b.name("A"), su1, su1)
  none_ty = b.forall(b.name("A"), su1, b.app(c_opt_u, b0))
  some_ty = b.forall(b.name("A"), su1, b.forall(b.name("a"), b0, b.app(c_opt_u, b1)))
  b.add_inductive(
      n_option, opt_ty, num_params=1,
      ctors=[(n_none, none_ty), (n_some, some_ty)], is_rec=0, lparams=[n_u],
  )

  # --- List.{u} ---
  n_list = b.name("List")
  n_nil = b.name("List.nil")
  n_cons = b.name("List.cons")
  c_list_u = b.const(n_list, [lu])
  list_ty = b.forall(b.name("A"), su1, su1)
  nil_ty = b.forall(b.name("A"), su1, b.app(c_list_u, b0))
  cons_ty = b.forall(
      b.name("A"), su1,
      b.forall(
          b.name("h"), b0,
          b.forall(b.name("t"), b.app(c_list_u, b1), b.app(c_list_u, b2)),
      ),
  )
  b.add_inductive(
      n_list, list_ty, num_params=1,
      ctors=[(n_nil, nil_ty), (n_cons, cons_ty)], is_rec=1, lparams=[n_u],
  )

  # --- And, Or, Exists ---
  n_and = b.name("And")
  n_and_intro = b.name("And.intro")
  c_and = b.const(n_and)
  and_ty = b.forall(b.name("a"), prop, b.forall(b.name("b"), prop, prop))
  and_intro_ty = b.forall(
      b.name("a"), prop,
      b.forall(b.name("b"), prop, b.forall(b.name("l"), b1, b.forall(b.name("r"), b1, b.apps(c_and, b3, b2)))),
  )
  b.add_inductive(n_and, and_ty, num_params=2, ctors=[(n_and_intro, and_intro_ty)], is_rec=0)

  n_or = b.name("Or")
  n_or_inl = b.name("Or.inl")
  n_or_inr = b.name("Or.inr")
  c_or = b.const(n_or)
  or_ty = b.forall(b.name("a"), prop, b.forall(b.name("b"), prop, prop))
  or_inl_ty = b.forall(b.name("a"), prop, b.forall(b.name("b"), prop, b.forall(b.name("h"), b1, b.apps(c_or, b2, b1))))
  or_inr_ty = b.forall(b.name("a"), prop, b.forall(b.name("b"), prop, b.forall(b.name("h"), b0, b.apps(c_or, b2, b1))))
  b.add_inductive(
      n_or, or_ty, num_params=2, ctors=[(n_or_inl, or_inl_ty), (n_or_inr, or_inr_ty)], is_rec=0,
  )

  n_exists = b.name("Exists")
  n_exists_intro = b.name("Exists.intro")
  c_exists_u = b.const(n_exists, [lu])
  exists_ty = b.forall(b.name("A"), su, b.forall(b.name("p"), b.forall(b.name("_"), b0, prop), prop))
  exists_intro_ty = b.forall(
      b.name("A"), su,
      b.forall(
          b.name("p"), b.forall(b.name("_"), b0, prop),
          b.forall(
              b.name("w"), b1,
              b.forall(b.name("h"), b.app(b1, b0), b.apps(c_exists_u, b3, b2)),
          ),
      ),
  )
  b.add_inductive(
      n_exists, exists_ty, num_params=2,
      ctors=[(n_exists_intro, exists_intro_ty)], is_rec=0, lparams=[n_u],
  )

  # --- Quot ---
  b.add_quot()

  # --- Mutual Inductive: Even / Odd : Nat -> Prop ---
  n_even = b.name("Even")
  n_odd = b.name("Odd")
  n_even_zero = b.name("Even.zero")
  n_even_succ = b.name("Even.succ")
  n_odd_succ = b.name("Odd.succ")
  c_even = b.const(n_even)
  c_odd = b.const(n_odd)
  nat_to_prop = b.forall(b.name("n"), c_nat, prop)
  even_zero_ty = b.app(c_even, c_zero)
  even_succ_ty = b.forall(
      b.name("n"), c_nat,
      b.forall(b.name("h"), b.app(c_odd, b0), b.app(c_even, b.app(c_succ, b1))),
  )
  odd_succ_ty = b.forall(
      b.name("n"), c_nat,
      b.forall(b.name("h"), b.app(c_even, b0), b.app(c_odd, b.app(c_succ, b1))),
  )
  b.add_mutual_inductive(
      num_params=0,
      inds=[
          (n_even, nat_to_prop, [(n_even_zero, even_zero_ty), (n_even_succ, even_succ_ty)]),
          (n_odd, nat_to_prop, [(n_odd_succ, odd_succ_ty)]),
      ],
      is_rec=1,
  )
  b.verify_exists(n_even_zero)
  b.verify_exists(n_even_succ)
  b.verify_exists(n_odd_succ)
  b.verify_exists(b.name("Even.rec"))
  b.verify_exists(b.name("Odd.rec"))

  # ===========================================================================
  # 50+ Proofs & Computations
  # ===========================================================================
  proofs = 0

  # Helper: Bool.not, Bool.and, Bool.or
  c_brec1 = b.const(b.name("Bool.rec"), [l1])
  bmotive = b.lam(b.name("_"), c_bool, c_bool)
  n_bnot = b.name("Bool.not")
  b.add_def(n_bnot, b.arrow(c_bool, c_bool), b.lam(b.name("x"), c_bool, b.apps(c_brec1, bmotive, c_btrue, c_bfalse, b0)))
  n_band = b.name("Bool.and")
  b.add_def(
      n_band, b.arrow(c_bool, b.arrow(c_bool, c_bool)),
      b.lam(b.name("x"), c_bool, b.lam(b.name("y"), c_bool, b.apps(c_brec1, bmotive, c_bfalse, b0, b1))),
  )
  n_bor = b.name("Bool.or")
  b.add_def(
      n_bor, b.arrow(c_bool, b.arrow(c_bool, c_bool)),
      b.lam(b.name("x"), c_bool, b.lam(b.name("y"), c_bool, b.apps(c_brec1, bmotive, b0, c_btrue, b1))),
  )
  c_bnot, c_band, c_bor = b.const(n_bnot), b.const(n_band), b.const(n_bor)

  # 1..8: Bool computation rfl proofs
  bool_cases = [
      ("bool_not_false", b.app(c_bnot, c_bfalse), c_btrue),
      ("bool_not_true", b.app(c_bnot, c_btrue), c_bfalse),
      ("bool_and_tt", b.apps(c_band, c_btrue, c_btrue), c_btrue),
      ("bool_and_tf", b.apps(c_band, c_btrue, c_bfalse), c_bfalse),
      ("bool_and_ft", b.apps(c_band, c_bfalse, c_btrue), c_bfalse),
      ("bool_or_ff", b.apps(c_bor, c_bfalse, c_bfalse), c_bfalse),
      ("bool_or_ft", b.apps(c_bor, c_bfalse, c_btrue), c_btrue),
      ("bool_or_tf", b.apps(c_bor, c_btrue, c_bfalse), c_btrue),
  ]
  for pname, lhs, rhs in bool_cases:
    b.add_thm(b.name(pname), b.apps(c_eq1, c_bool, lhs, rhs), b.apps(c_refl1, c_bool, rhs))
    proofs += 1

  # 9..24: 64-bit & 256-bit Nat arithmetic rfl proofs (16 proofs)
  big_a = (1 << 200) + 0xDEADBEEFCAFEBABE123456789ABCDEF0
  big_b = (1 << 199) + 0x112233445566778899AABBCCDDEEFF01
  big_c = (1 << 128) + 9876543210123456789
  big_d = (1 << 127) + 1234567890987654321
  nat_eq_cases = [
      ("nat_add_64", b.apps(c_nadd, b.lit_nat(10**18), b.lit_nat(2 * 10**18)), b.lit_nat(3 * 10**18)),
      ("nat_mul_64", b.apps(c_nmul, b.lit_nat(10**9), b.lit_nat(10**9)), b.lit_nat(10**18)),
      ("nat_sub_64", b.apps(c_nsub, b.lit_nat(10**18), b.lit_nat(123456789)), b.lit_nat(10**18 - 123456789)),
      ("nat_sub_sat", b.apps(c_nsub, b.lit_nat(42), b.lit_nat(100)), b.lit_nat(0)),
      ("nat_add_256_a", b.apps(c_nadd, b.lit_nat_big(big_a), b.lit_nat_big(big_b)), b.lit_nat_big(big_a + big_b)),
      ("nat_add_256_b", b.apps(c_nadd, b.lit_nat_big(big_c), b.lit_nat_big(big_d)), b.lit_nat_big(big_c + big_d)),
      ("nat_sub_256", b.apps(c_nsub, b.lit_nat_big(big_a), b.lit_nat_big(big_b)), b.lit_nat_big(big_a - big_b)),
      ("nat_mul_256", b.apps(c_nmul, b.lit_nat_big(big_c), b.lit_nat_big(big_d)), b.lit_nat_big(big_c * big_d)),
      ("nat_pow_2_128", b.apps(c_npow, b.lit_nat(2), b.lit_nat(128)), b.lit_nat_big(1 << 128)),
      ("nat_pow_2_256", b.apps(c_npow, b.lit_nat(2), b.lit_nat(256)), b.lit_nat_big(1 << 256)),
      ("nat_pow_3_100", b.apps(c_npow, b.lit_nat(3), b.lit_nat(100)), b.lit_nat_big(3**100)),
      ("nat_div_256", b.apps(c_ndiv, b.lit_nat_big(big_a), b.lit_nat_big(big_c)), b.lit_nat_big(big_a // big_c)),
      ("nat_mod_256", b.apps(c_nmod, b.lit_nat_big(big_a), b.lit_nat_big(big_c)), b.lit_nat_big(big_a % big_c)),
  ]
  for pname, lhs, rhs in nat_eq_cases:
    b.add_thm(b.name(pname), b.apps(c_eq1, c_nat, lhs, rhs), b.apps(c_refl1, c_nat, rhs))
    proofs += 1

  nat_cmp_cases = [
      ("nat_beq_256_true", b.apps(c_nbeq, b.lit_nat_big(big_a), b.lit_nat_big(big_a)), c_btrue),
      ("nat_beq_256_false", b.apps(c_nbeq, b.lit_nat_big(big_a), b.lit_nat_big(big_b)), c_bfalse),
      ("nat_ble_256_true", b.apps(c_nble, b.lit_nat_big(big_b), b.lit_nat_big(big_a)), c_btrue),
  ]
  for pname, lhs, rhs in nat_cmp_cases:
    b.add_thm(b.name(pname), b.apps(c_eq1, c_bool, lhs, rhs), b.apps(c_refl1, c_bool, rhs))
    proofs += 1

  # 25..30: Structure-eta proofs (Prod & Sigma)
  c_prod00 = b.const(n_prod, [l0, l0])
  c_prod_mk00 = b.const(n_prod_mk, [l0, l0])
  prod_nb = b.apps(c_prod00, c_nat, c_bool)
  for idx_i, (ta, tb) in enumerate([(c_nat, c_bool), (c_bool, c_nat), (c_nat, c_nat), (c_bool, c_bool)]):
    pty = b.apps(c_prod00, ta, tb)
    eta_lhs = b.apps(c_prod_mk00, ta, tb, b.proj(n_prod, 0, b0), b.proj(n_prod, 1, b0))
    b.add_thm(
        b.name(f"prod_eta_{idx_i}"),
        b.forall(b.name("p"), pty, b.apps(c_eq1, pty, eta_lhs, b0)),
        b.lam(b.name("p"), pty, b.apps(c_refl1, pty, b0)),
    )
    proofs += 1

  # Polymorphic Prod eta
  prod_ab = b.apps(c_prod_uv, b1, b0)
  prod_ab_p = b.apps(c_prod_uv, b2, b1)
  eta_poly_lhs = b.apps(b.const(n_prod_mk, [lu, lv]), b2, b1, b.proj(n_prod, 0, b0), b.proj(n_prod, 1, b0))
  b.add_thm(
      b.name("prod_eta_poly"),
      b.forall(
          b.name("A"), su1,
          b.forall(
              b.name("B"), sv1,
              b.forall(b.name("p"), prod_ab, b.apps(b.const(n_eq, [lmax1]), prod_ab_p, eta_poly_lhs, b0)),
          ),
      ),
      b.lam(
          b.name("A"), su1,
          b.lam(
              b.name("B"), sv1,
              b.lam(b.name("p"), prod_ab, b.apps(b.const(n_refl, [lmax1]), prod_ab_p, b0)),
          ),
      ),
      lparams=[n_u, n_v],
  )
  proofs += 1

  # Sigma eta
  c_sig00 = b.const(n_sigma, [l0, l0])
  c_sig_mk00 = b.const(n_sigma_mk, [l0, l0])
  const_bool_fam = b.lam(b.name("_"), c_nat, c_bool)
  sig_nb = b.apps(c_sig00, c_nat, const_bool_fam)
  sig_eta_lhs = b.apps(c_sig_mk00, c_nat, const_bool_fam, b.proj(n_sigma, 0, b0), b.proj(n_sigma, 1, b0))
  b.add_thm(
      b.name("sigma_eta"),
      b.forall(b.name("s"), sig_nb, b.apps(c_eq1, sig_nb, sig_eta_lhs, b0)),
      b.lam(b.name("s"), sig_nb, b.apps(c_refl1, sig_nb, b0)),
  )
  proofs += 1

  # 31..36: Option & List defs + rfl proofs
  c_opt0 = b.const(n_option, [l0])
  c_none0 = b.const(n_none, [l0])
  c_some0 = b.const(n_some, [l0])
  n_is_some = b.name("Option.isSome")
  opt_nat = b.app(c_opt0, c_nat)
  is_some_val = b.lam(
      b.name("o"), opt_nat,
      b.apps(
          b.const(b.name("Option.rec"), [l1, l0]),
          c_nat,
          b.lam(b.name("_"), opt_nat, c_bool),
          c_bfalse,
          b.lam(b.name("_"), c_nat, c_btrue),
          b0,
      ),
  )
  b.add_def(n_is_some, b.arrow(opt_nat, c_bool), is_some_val)
  c_is_some = b.const(n_is_some)
  b.add_thm(
      b.name("opt_isSome_none"),
      b.apps(c_eq1, c_bool, b.app(c_is_some, b.app(c_none0, c_nat)), c_bfalse),
      b.apps(c_refl1, c_bool, c_bfalse),
  )
  b.add_thm(
      b.name("opt_isSome_some"),
      b.apps(c_eq1, c_bool, b.app(c_is_some, b.apps(c_some0, c_nat, b.lit_nat(7))), c_btrue),
      b.apps(c_refl1, c_bool, c_btrue),
  )
  proofs += 2

  c_list0 = b.const(n_list, [l0])
  c_nil0 = b.const(n_nil, [l0])
  c_cons0 = b.const(n_cons, [l0])
  list_nat = b.app(c_list0, c_nat)
  n_length = b.name("List.length")
  len_val = b.lam(
      b.name("xs"), list_nat,
      b.apps(
          b.const(b.name("List.rec"), [l1, l0]),
          c_nat,
          b.lam(b.name("_"), list_nat, c_nat),
          c_zero,
          b.lam(b.name("_"), c_nat, b.lam(b.name("_"), list_nat, b.lam(b.name("ih"), c_nat, b.app(c_succ, b0)))),
          b0,
      ),
  )
  b.add_def(n_length, b.arrow(list_nat, c_nat), len_val)
  c_length = b.const(n_length)
  xs0 = b.app(c_nil0, c_nat)
  xs1 = b.apps(c_cons0, c_nat, b.lit_nat(10), xs0)
  xs2 = b.apps(c_cons0, c_nat, b.lit_nat(20), xs1)
  xs3 = b.apps(c_cons0, c_nat, b.lit_nat(30), xs2)
  for k, xs in enumerate([xs0, xs1, xs2, xs3]):
    b.add_thm(
        b.name(f"list_len_{k}"),
        b.apps(c_eq1, c_nat, b.app(c_length, xs), b.lit_nat(k)),
        b.apps(c_refl1, c_nat, b.lit_nat(k)),
    )
    proofs += 1

  # 37..41: Even / Odd mutual inductive proofs
  c_ez, c_es, c_os = b.const(n_even_zero), b.const(n_even_succ), b.const(n_odd_succ)
  p_e0 = c_ez
  p_o1 = b.apps(c_os, c_zero, p_e0)
  n1 = b.app(c_succ, c_zero)
  p_e2 = b.apps(c_es, n1, p_o1)
  n2 = b.app(c_succ, n1)
  p_o3 = b.apps(c_os, n2, p_e2)
  n3 = b.app(c_succ, n2)
  p_e4 = b.apps(c_es, n3, p_o3)
  n4 = b.app(c_succ, n3)
  for pname, pred, arg, pf in [
      ("even_0", c_even, c_zero, p_e0),
      ("odd_1", c_odd, n1, p_o1),
      ("even_2", c_even, n2, p_e2),
      ("odd_3", c_odd, n3, p_o3),
      ("even_4", c_even, n4, p_e4),
  ]:
    b.add_thm(b.name(pname), b.app(pred, arg), pf)
    proofs += 1

  # 42..50: Logic (True, False.rec large elim, And, Or, Exists, Eq.symm/trans, Quot.lift)
  c_tintro = b.const(n_true_intro)
  b.add_thm(b.name("true_holds"), c_true_p, c_tintro)
  b.add_thm(
      b.name("and_true_true"),
      b.apps(c_and, c_true_p, c_true_p),
      b.apps(b.const(n_and_intro), c_true_p, c_true_p, c_tintro, c_tintro),
  )
  b.add_thm(
      b.name("or_true_false"),
      b.apps(c_or, c_true_p, c_false_p),
      b.apps(b.const(n_or_inl), c_true_p, c_false_p, c_tintro),
  )
  b.add_thm(
      b.name("or_false_true"),
      b.apps(c_or, c_false_p, c_true_p),
      b.apps(b.const(n_or_inr), c_false_p, c_true_p, c_tintro),
  )
  b.add_thm(
      b.name("exists_even"),
      b.apps(b.const(n_exists, [l1]), c_nat, c_even),
      b.apps(b.const(n_exists_intro, [l1]), c_nat, c_even, n2, p_e2),
  )
  # False large elimination into Type 0
  b.add_def(
      b.name("false_elim_nat"),
      b.arrow(c_false_p, c_nat),
      b.lam(b.name("h"), c_false_p, b.apps(b.const(b.name("False.rec"), [l1]), b.lam(b.name("_"), c_false_p, c_nat), b0)),
  )
  # Eq.symm and Eq.trans usages
  b.add_thm(
      b.name("eq_symm_nat"),
      b.apps(c_eq1, c_nat, b.lit_nat(5), b.lit_nat(5)),
      b.apps(b.const(n_symm, [l1]), c_nat, b.lit_nat(5), b.lit_nat(5), b.apps(c_refl1, c_nat, b.lit_nat(5))),
  )
  b.add_thm(
      b.name("eq_trans_nat"),
      b.apps(c_eq1, c_nat, b.lit_nat(7), b.lit_nat(7)),
      b.apps(
          b.const(n_trans, [l1]), c_nat, b.lit_nat(7), b.lit_nat(7), b.lit_nat(7),
          b.apps(c_refl1, c_nat, b.lit_nat(7)), b.apps(c_refl1, c_nat, b.lit_nat(7)),
      ),
  )
  # Quot.lift beta
  rel = b.app(c_eq1, c_nat)
  id_nat = b.lam(b.name("x"), c_nat, b0)
  q_h = b.lam(
      b.name("a"), c_nat,
      b.lam(b.name("b"), c_nat, b.lam(b.name("h"), b.apps(c_eq1, c_nat, b1, b0), b0)),
  )
  q_val = b.apps(b.const(b.name("Quot.mk"), [l1]), c_nat, rel, b.lit_nat(99))
  q_lifted = b.apps(b.const(b.name("Quot.lift"), [l1, l1]), c_nat, rel, c_nat, id_nat, q_h, q_val)
  b.add_thm(
      b.name("quot_lift_nat"),
      b.apps(c_eq1, c_nat, q_lifted, b.lit_nat(99)),
      b.apps(c_refl1, c_nat, b.lit_nat(99)),
  )
  proofs += 9

  # 51..62: Additional arithmetic / polymorphic identity / projection theorems (12 proofs -> 62 total)
  for k in range(12):
    a_val = (1 << (64 + k * 8)) + k * 1337 + 1
    b_val = (1 << (60 + k * 8)) + k * 7919 + 3
    lhs = b.apps(c_nadd, b.lit_nat_big(a_val), b.lit_nat_big(b_val))
    rhs = b.lit_nat_big(a_val + b_val)
    b.add_thm(b.name(f"bignum_chain_{k}"), b.apps(c_eq1, c_nat, lhs, rhs), b.apps(c_refl1, c_nat, rhs))
    proofs += 1

  return b, proofs


def binary_to_lean4export_text(data: bytes) -> str:
  """Convert a Compact Binary Export buffer into standard lean4export text format."""
  dec = packer.unpack_binary(data)
  lines: List[str] = ["0.1.4"]
  binfo_tags = {0: "#BD", 1: "#BI", 2: "#BS", 3: "#BC"}
  for rec in dec["records"]:
    op = rec[0]
    if op == "NAME_STR":
      _, idx, parent, s = rec
      lines.append(f"{idx} #NS {parent} {s}")
    elif op == "NAME_NUM":
      _, idx, parent, num = rec
      lines.append(f"{idx} #NI {parent} {num}")
    elif op == "LVL_SUCC":
      lines.append(f"{rec[1]} #US {rec[2]}")
    elif op == "LVL_MAX":
      lines.append(f"{rec[1]} #UM {rec[2]} {rec[3]}")
    elif op == "LVL_IMAX":
      lines.append(f"{rec[1]} #UIM {rec[2]} {rec[3]}")
    elif op == "LVL_PARAM":
      lines.append(f"{rec[1]} #UP {rec[2]}")
    elif op == "EXPR_BVAR":
      lines.append(f"{rec[1]} #EV {rec[2]}")
    elif op == "EXPR_SORT":
      lines.append(f"{rec[1]} #ES {rec[2]}")
    elif op == "EXPR_CONST":
      _, idx, name_idx, lvls = rec
      lvl_s = (" " + " ".join(str(x) for x in lvls)) if lvls else ""
      lines.append(f"{idx} #EC {name_idx}{lvl_s}")
    elif op == "EXPR_APP":
      lines.append(f"{rec[1]} #EA {rec[2]} {rec[3]}")
    elif op == "EXPR_LAM":
      _, idx, name_idx, binfo, dom, body = rec
      lines.append(f"{idx} #EL {binfo_tags.get(binfo, '#BD')} {name_idx} {dom} {body}")
    elif op == "EXPR_FORALL":
      _, idx, name_idx, binfo, dom, body = rec
      lines.append(f"{idx} #EP {binfo_tags.get(binfo, '#BD')} {name_idx} {dom} {body}")
    elif op == "EXPR_LET":
      _, idx, name_idx, ty, val, body = rec
      lines.append(f"{idx} #EZ {name_idx} {ty} {val} {body}")
    elif op == "EXPR_LIT_NAT":
      _, idx, lo, hi = rec
      val = lo | (hi << 32)
      lines.append(f"{idx} #ELN {val}")
    elif op == "EXPR_LIT_NAT_BIG":
      _, idx, limbs = rec
      val = 0
      for i, limb in enumerate(limbs):
        val |= limb << (32 * i)
      lines.append(f"{idx} #ELN {val}")
    elif op == "EXPR_LIT_STR":
      _, idx, s = rec
      hex_bytes = " ".join(f"{byte:02x}" for byte in s.encode("utf-8"))
      lines.append(f"{idx} #ELS {hex_bytes}".rstrip())
    elif op == "EXPR_PROJ":
      lines.append(f"{rec[1]} #EJ {rec[2]} {rec[3]} {rec[4]}")
    elif op == "EXPR_MDATA":
      lines.append(f"{rec[1]} #EM 0 {rec[2]}")
    elif op == "DECL_AXIOM":
      _, name_idx, ty_idx, lps = rec
      lp_s = (" " + " ".join(str(x) for x in lps)) if lps else ""
      lines.append(f"#AX {name_idx} {ty_idx}{lp_s}")
    elif op == "DECL_DEF":
      _, name_idx, ty_idx, val_idx, hints, lps = rec
      if hints == packer.HINTS_OPAQUE:
        hint_s = "O"
      elif hints == packer.HINTS_ABBREV:
        hint_s = "A"
      else:
        hint_s = f"R {hints}"
      lp_s = (" " + " ".join(str(x) for x in lps)) if lps else ""
      lines.append(f"#DEF {name_idx} {ty_idx} {val_idx} {hint_s}{lp_s}")
    elif op == "DECL_THM":
      _, name_idx, ty_idx, val_idx, lps = rec
      lp_s = (" " + " ".join(str(x) for x in lps)) if lps else ""
      lines.append(f"#THM {name_idx} {ty_idx} {val_idx}{lp_s}")
    elif op == "DECL_OPAQUE":
      _, name_idx, ty_idx, val_idx, lps = rec
      lp_s = (" " + " ".join(str(x) for x in lps)) if lps else ""
      lines.append(f"#OPAQ {name_idx} {ty_idx} {val_idx}{lp_s}")
    elif op == "DECL_QUOT":
      lines.append("#QUOT")
    elif op == "DECL_IND":
      _, name_idx, ty_idx, num_params, is_rec, lps, ctors = rec
      cnames = [cn for cn, _ in ctors]
      lp_s = (" " + " ".join(str(x) for x in lps)) if lps else ""
      cn_s = (" " + " ".join(str(x) for x in cnames)) if cnames else ""
      # Emit standard real lean4export #IND + #CTOR lines
      lines.append(
          f"#IND {name_idx} {ty_idx} 0 {is_rec} 0 {num_params} 0 1 {name_idx} "
          f"{len(cnames)}{cn_s} 0{lp_s}"
      )
      for cidx, (cn, ct) in enumerate(ctors):
        lines.append(f"#CTOR {cn} {ct} {name_idx} {cidx} {num_params} 0{lp_s}")
    elif op == "DECL_MUTUAL_IND":
      _, num_params, is_rec, lps, inds = rec
      all_names = [iname for iname, _, _ in inds]
      all_s = " ".join(str(x) for x in all_names)
      lp_s = (" " + " ".join(str(x) for x in lps)) if lps else ""
      for iname, ity, ctors in inds:
        cnames = [cn for cn, _ in ctors]
        cn_s = (" " + " ".join(str(x) for x in cnames)) if cnames else ""
        lines.append(
            f"#IND {iname} {ity} 0 {is_rec} 0 {num_params} 0 {len(all_names)} {all_s} "
            f"{len(cnames)}{cn_s} 0{lp_s}"
        )
      for iname, _, ctors in inds:
        for cidx, (cn, ct) in enumerate(ctors):
          lines.append(f"#CTOR {cn} {ct} {iname} {cidx} {num_params} 0{lp_s}")
    elif op == "DECL_VERIFY_EXISTS":
      lines.append(f"#REC {rec[1]}")
  return "\n".join(lines) + "\n"


def build_mini_prelude_export_text() -> str:
  """Return the Mini-Prelude serialized as a real lean4export text stream."""
  b, _ = build_mini_prelude()
  return binary_to_lean4export_text(b.build())


# =============================================================================
# 2. Scaling Stress Test Builder (N-decl generated theorem library)
# =============================================================================
def build_scaling_library(num_decls: int) -> ExportBuilder:
  """Generate a valid library with `num_decls` declarations mixing defs, thms, and Nat rfl."""
  b = ExportBuilder()
  l1 = b.lvl_nat(1)
  type0 = b.type_(0)
  prop = b.prop()
  b0, b1 = b.bvar(0), b.bvar(1)

  # Prelude: Nat, Nat.add, Eq
  n_nat = b.name("Nat")
  n_zero, n_succ = b.name("Nat.zero"), b.name("Nat.succ")
  c_nat, c_zero, c_succ = b.const(n_nat), b.const(n_zero), b.const(n_succ)
  b.add_inductive(n_nat, type0, 0, [(n_zero, c_nat), (n_succ, b.arrow(c_nat, c_nat))], is_rec=1)

  n_nadd = b.name("Nat.add")
  b.add_axiom(n_nadd, b.arrow(c_nat, b.arrow(c_nat, c_nat)))
  c_nadd = b.const(n_nadd)

  n_eq, n_refl = b.name("Eq"), b.name("Eq.refl")
  n_u = b.name("u")
  lu = b.lvl_param(n_u)
  su = b.sort(lu)
  c_eq_u = b.const(n_eq, [lu])
  b.add_inductive(
      n_eq,
      b.forall(b.name("A"), su, b.forall(b.name("a"), b0, b.forall(b.name("b"), b1, prop))),
      num_params=2,
      ctors=[(n_refl, b.forall(b.name("A"), su, b.forall(b.name("a"), b0, b.apps(c_eq_u, b1, b0, b0))))],
      is_rec=0,
      lparams=[n_u],
  )
  c_eq1, c_refl1 = b.const(n_eq, [l1]), b.const(n_refl, [l1])

  remaining = max(0, num_decls - b.decl_count)
  for i in range(remaining):
    kind = i % 3
    if kind == 0:
      # Nat literal arithmetic theorem
      x = 10_000 + i * 37
      y = 20_000 + i * 53
      b.add_thm(
          b.name(f"thm_add_{i}"),
          b.apps(c_eq1, c_nat, b.apps(c_nadd, b.lit_nat(x), b.lit_nat(y)), b.lit_nat(x + y)),
          b.apps(c_refl1, c_nat, b.lit_nat(x + y)),
      )
    elif kind == 1:
      # Identity-like def on Nat
      b.add_def(
          b.name(f"def_fn_{i}"),
          b.arrow(c_nat, c_nat),
          b.lam(b.name("x"), c_nat, b.apps(c_nadd, b0, b.lit_nat(i))),
      )
    else:
      # Beta-reduction theorem
      lhs = b.app(b.lam(b.name("x"), c_nat, b0), b.lit_nat(i))
      b.add_thm(
          b.name(f"thm_beta_{i}"),
          b.apps(c_eq1, c_nat, lhs, b.lit_nat(i)),
          b.apps(c_refl1, c_nat, b.lit_nat(i)),
      )
  return b


# =============================================================================
# 3. Benchmark Runner & Comparison Table
# =============================================================================
@dataclass
class BenchRow:
  name: str
  decls: int
  payload_kb: float
  fuel: int
  fuel_on_ms: float
  jit_ms: float
  aot_ms: float
  hit_rate: float
  peak_mib: float
  canaries_ok: bool


def bench_workload(
    name: str,
    payload: bytes,
    decl_count: int,
    r_fuel: KernelRunner,
    r_jit: KernelRunner,
    r_aot: KernelRunner,
    iters: int = 3,
) -> BenchRow:
  # Fuel-ON (1 deterministic run)
  res_fuel = r_fuel.check_binary(payload, reinit=True)
  if not res_fuel.ok:
    raise RuntimeError(
        f"[{name}] Fuel-ON FAILED: ret={res_fuel.ret} err={res_fuel.err_name} "
        f"(a={res_fuel.err_a}, b={res_fuel.err_b}) canaries={res_fuel.canaries_ok}"
    )

  # Fuel-OFF JIT (min of `iters` runs after warmup)
  r_jit.check_binary(payload, reinit=True)
  jit_times = []
  for _ in range(iters):
    rj = r_jit.check_binary(payload, reinit=True)
    if not rj.ok:
      raise RuntimeError(f"[{name}] Fuel-OFF JIT FAILED: {rj.err_name}")
    jit_times.append(rj.wall_ms)

  # Fuel-OFF AOT (min of `iters` runs after warmup)
  r_aot.check_binary(payload, reinit=True)
  aot_times = []
  for _ in range(iters):
    ra = r_aot.check_binary(payload, reinit=True)
    if not ra.ok:
      raise RuntimeError(f"[{name}] Fuel-OFF AOT FAILED: {ra.err_name}")
    aot_times.append(ra.wall_ms)

  return BenchRow(
      name=name,
      decls=decl_count,
      payload_kb=len(payload) / 1024.0,
      fuel=res_fuel.fuel_used,
      fuel_on_ms=res_fuel.wall_ms,
      jit_ms=min(jit_times),
      aot_ms=min(aot_times),
      hit_rate=res_fuel.stats.hash_hit_rate * 100.0,
      peak_mib=(res_fuel.peak_pages * 65536) / (1024.0 * 1024.0),
      canaries_ok=res_fuel.canaries_ok,
  )


def _is_ndjson_file(path: Path, text: Optional[str] = None) -> bool:
  """Return True if `path` is a lean4export v3.0/v3.1 NDJSON export."""
  if path.suffix.lower() == ".ndjson":
    return True
  if text is None:
    with path.open("r", encoding="utf-8") as f:
      for line in f:
        s = line.lstrip()
        if s:
          return s.startswith('{"meta":') or s.startswith("{")
    return False
  for line in text.splitlines():
    s = line.lstrip()
    if s:
      return s.startswith('{"meta":') or s.startswith("{")
  return False


def run_reference_checkers(export_path: Path) -> List[Tuple[str, Optional[float], str]]:
  """If nanoda_bin or lean4checker is available, time it on export_path."""
  results: List[Tuple[str, Optional[float], str]] = []
  nanoda_exe = diff_oracle.find_nanoda_bin()
  if nanoda_exe is not None and _is_ndjson_file(export_path):
    try:
      nres = diff_oracle.run_nanoda(export_path, nanoda_bin=nanoda_exe)
      status = "OK" if nres.ok else f"exit={nres.returncode}"
      results.append(("nanoda_bin", nres.wall_ms, status))
    except Exception as exc:
      results.append(("nanoda_bin", None, f"error: {exc}"))
  else:
    results.append(("nanoda_bin", None, "not built or non-NDJSON input"))

  exe = shutil.which("lean4checker")
  if not exe:
    results.append(("lean4checker", None, "not installed on PATH"))
  else:
    t0 = time.perf_counter()
    try:
      proc = subprocess.run([exe, str(export_path)], capture_output=True, text=True, timeout=120)
      dt_ms = (time.perf_counter() - t0) * 1000.0
      status = "OK" if proc.returncode == 0 else f"exit={proc.returncode}"
      results.append(("lean4checker", dt_ms, status))
    except Exception as exc:
      results.append(("lean4checker", None, f"error: {exc}"))
  return results


def count_decls_in_binary(data: bytes) -> int:
  dec = packer.unpack_binary(data)
  decl_ops = {"DECL_AXIOM", "DECL_DEF", "DECL_THM", "DECL_OPAQUE", "DECL_QUOT", "DECL_IND", "DECL_MUTUAL_IND"}
  total = 0
  for rec in dec["records"]:
    if rec[0] == "DECL_MUTUAL_IND":
      total += len(rec[4])
    elif rec[0] in decl_ops:
      total += 1
  return total


@dataclass
class HeadToHeadRow:
  label: str
  decls: int
  verdict: str
  lean_ok: bool
  lean_err: str
  pack_ms: float
  aot_ms: float
  nanoda_ms: Optional[float]
  nanoda_ok: Optional[bool]
  nanoda_rss_mib: Optional[float]
  nanoda_bytes: Optional[int]
  wasm_bytes: int


def _print_head_to_head_table(rows: List[HeadToHeadRow]) -> None:
  print("\nHead-to-Head vs. Rust nanoda_bin (real Lean 4 NDJSON corpora)")
  header = (
      f"{'Corpus':<30} {'Decls':>6} {'Verdict':<26} "
      f"{'Pack ms':>9} {'AOT ms':>8} {'nanoda ms':>10} {'Speedup':>9} {'nanoda RSS':>10}"
  )
  print(header)
  print("-" * len(header))
  for r in rows:
    if r.nanoda_ms is not None and r.aot_ms > 0:
      speedup_s = f"{(r.nanoda_ms / r.aot_ms):.2f}x"
    else:
      speedup_s = "n/a"
    nanoda_ms_s = f"{r.nanoda_ms:>10.2f}" if r.nanoda_ms is not None else f"{'n/a':>10}"
    rss_s = f"{r.nanoda_rss_mib:>8.2f}M" if r.nanoda_rss_mib is not None else f"{'n/a':>9}"
    print(
        f"{r.label:<30} {r.decls:>6} {r.verdict:<26} "
        f"{r.pack_ms:>9.2f} {r.aot_ms:>8.2f} {nanoda_ms_s} {speedup_s:>9} {rss_s:>10}"
    )
  if rows and rows[0].nanoda_bytes:
    wasm_kb = rows[0].wasm_bytes / 1024.0
    na_mb = rows[0].nanoda_bytes / (1024.0 * 1024.0)
    ratio = rows[0].nanoda_bytes / rows[0].wasm_bytes if rows[0].wasm_bytes else 0.0
    print(
        f"Binary size: lean-asm={wasm_kb:.1f} KiB (.wasm) vs. "
        f"nanoda_bin={na_mb:.2f} MiB ({ratio:.1f}x smaller)"
    )


def main() -> int:
  parser = argparse.ArgumentParser(description="lean-asm Head-to-Head Benchmark Harness")
  parser.add_argument(
      "--export",
      type=Path,
      default=None,
      help="Optional real lean4export file (legacy text or auto-detected NDJSON)",
  )
  parser.add_argument(
      "--ndjson",
      type=Path,
      default=None,
      help="Optional real lean4export v3.0/v3.1 NDJSON file for head-to-head vs. nanoda_bin",
  )
  parser.add_argument(
      "--prefix",
      type=int,
      default=None,
      help="Optional declaration prefix cap for --ndjson / NDJSON --export",
  )
  parser.add_argument("--iters", type=int, default=3, help="Timing iterations for Fuel-OFF JIT/AOT")
  args = parser.parse_args()

  # Resolve real NDJSON targets (explicit --ndjson, auto-detected --export, or default Init.Prelude)
  ndjson_targets: List[Tuple[str, Path, Optional[int]]] = []
  legacy_export_path: Optional[Path] = None

  if args.ndjson is not None:
    lbl = diff_oracle._display_name(args.ndjson)
    if args.prefix is not None:
      lbl += f"[:{args.prefix}]"
    ndjson_targets.append((lbl, args.ndjson, args.prefix))

  if args.export is not None:
    if _is_ndjson_file(args.export):
      lbl = diff_oracle._display_name(args.export)
      if args.prefix is not None:
        lbl += f"[:{args.prefix}]"
      ndjson_targets.append((lbl, args.export, args.prefix))
    else:
      legacy_export_path = args.export

  if not ndjson_targets and DEFAULT_PRELUDE_NDJSON.is_file():
    lbl = DEFAULT_PRELUDE_NDJSON.name
    if args.prefix is not None:
      lbl += f"[:{args.prefix}]"
    ndjson_targets.append((lbl, DEFAULT_PRELUDE_NDJSON, args.prefix))

  # Run nanoda_bin on NDJSON targets BEFORE loading Wasmtime so Linux ru_maxrss is exact.
  nanoda_exe = diff_oracle.find_nanoda_bin()
  pre_nanoda: List[Tuple[str, Path, Optional[int], str, Optional[diff_oracle.NanodaResult]]] = []
  tmp_files: List[Path] = []
  try:
    for lbl, npath, pref in ndjson_targets:
      if not npath.is_file():
        raise FileNotFoundError(f"NDJSON export not found: {npath}")
      if pref is not None:
        sliced_text, _ = diff_oracle.slice_ndjson_prefix(npath.read_text(encoding="utf-8"), pref)
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".ndjson", encoding="utf-8", delete=False
        ) as tf:
          tf.write(sliced_text)
          tmp_p = Path(tf.name)
        tmp_files.append(tmp_p)
        na_res = diff_oracle.run_nanoda(tmp_p, nanoda_bin=nanoda_exe) if nanoda_exe else None
        pre_nanoda.append((lbl, npath, pref, sliced_text, na_res))
      else:
        na_res = diff_oracle.run_nanoda(npath, nanoda_bin=nanoda_exe) if nanoda_exe else None
        pre_nanoda.append((lbl, npath, pref, "", na_res))
  finally:
    for tp in tmp_files:
      tp.unlink(missing_ok=True)

  print("Assembling lean-asm kernel...")
  wasm_bytes, _ = build.assemble()
  print(f"Wasm binary size: {len(wasm_bytes):,} bytes ({len(wasm_bytes)/1024:.1f} KiB)")

  r_fuel = KernelRunner(wasm_bytes=wasm_bytes, consume_fuel=True)
  r_jit = KernelRunner(wasm_bytes=wasm_bytes, consume_fuel=False, opt_level="speed")
  t_aot0 = time.perf_counter()
  aot_bytes = KernelRunner.precompile_aot(wasm_bytes=wasm_bytes, consume_fuel=False, opt_level="speed")
  t_aot_compile_ms = (time.perf_counter() - t_aot0) * 1000.0
  r_aot = KernelRunner.from_aot(aot_bytes=aot_bytes, wasm_bytes=wasm_bytes, consume_fuel=False, opt_level="speed")

  print(
      f"Module load: JIT={r_jit.load_ms:.2f} ms | "
      f"AOT precompile={t_aot_compile_ms:.2f} ms ({len(aot_bytes)/1024:.1f} KiB) | "
      f"AOT deserialize={r_aot.load_ms:.2f} ms\n"
  )

  workloads: List[Tuple[str, bytes, int]] = []
  mp_builder, mp_proofs = build_mini_prelude()
  workloads.append((f"Mini-Prelude ({mp_proofs} proofs)", mp_builder.build(), mp_builder.decl_count))

  for n in (500, 2000):
    sb = build_scaling_library(n)
    workloads.append((f"Scaling-{n} decls", sb.build(), sb.decl_count))

  if legacy_export_path is not None:
    text = legacy_export_path.read_text(encoding="utf-8")
    t_pack0 = time.perf_counter()
    packed = packer.pack_lean4export(text)
    t_pack_ms = (time.perf_counter() - t_pack0) * 1000.0
    n_decls = count_decls_in_binary(packed)
    print(f"Packed {legacy_export_path.name}: {len(packed)/1024:.1f} KiB, {n_decls} decls in {t_pack_ms:.2f} ms\n")
    workloads.append((f"Export: {legacy_export_path.name}", packed, n_decls))

  # Pack NDJSON targets and evaluate head-to-head vs nanoda_bin
  h2h_rows: List[HeadToHeadRow] = []
  for lbl, npath, pref, sliced_text, na_res in pre_nanoda:
    src = sliced_text if pref is not None else npath
    t_pack0 = time.perf_counter()
    packed, meta = ndjson.pack_ndjson(src)
    pack_ms = (time.perf_counter() - t_pack0) * 1000.0
    dcount = meta["decl_count"]

    # Warmup + timed AOT runs
    res = r_aot.check_binary(packed, reinit=True)
    aot_times = [res.wall_ms]
    for _ in range(max(1, args.iters)):
      ra = r_aot.check_binary(packed, reinit=True)
      aot_times.append(ra.wall_ms)
      res = ra
    aot_ms = min(aot_times)

    if res.ok:
      workloads.append((f"NDJSON: {lbl}"[:30], packed, dcount))

    if na_res is not None:
      if res.ok == na_res.ok:
        verdict = "MATCH (OK)" if res.ok else f"MATCH ({res.err_name})"
      else:
        verdict = f"DIVERGE ({res.err_name})" if not res.ok else "DIVERGE (lean OK)"
    else:
      verdict = "ACCEPT" if res.ok else f"REJECT ({res.err_name})"

    h2h_rows.append(
        HeadToHeadRow(
            label=lbl[:30],
            decls=dcount,
            verdict=verdict[:26],
            lean_ok=res.ok,
            lean_err=res.err_name,
            pack_ms=pack_ms,
            aot_ms=aot_ms,
            nanoda_ms=na_res.wall_ms if na_res else None,
            nanoda_ok=na_res.ok if na_res else None,
            nanoda_rss_mib=na_res.peak_rss_mib if na_res else None,
            nanoda_bytes=na_res.binary_bytes if na_res else None,
            wasm_bytes=len(wasm_bytes),
        )
    )

  rows: List[BenchRow] = []
  for wname, payload, dcount in workloads:
    rows.append(bench_workload(wname, payload, dcount, r_fuel, r_jit, r_aot, iters=args.iters))

  header = (
      f"{'Workload':<30} {'Decls':>6} {'KB':>7} {'Fuel (inst)':>13} "
      f"{'FuelON ms':>10} {'JIT ms':>8} {'AOT ms':>8} {'AOT d/s':>10} {'Hit%':>6} {'Mem':>7}"
  )
  print(header)
  print("-" * len(header))
  for r in rows:
    aot_dps = (r.decls / (r.aot_ms / 1000.0)) if r.aot_ms > 0 else 0.0
    print(
        f"{r.name:<30} {r.decls:>6} {r.payload_kb:>7.1f} {r.fuel:>13,} "
        f"{r.fuel_on_ms:>10.2f} {r.jit_ms:>8.2f} {r.aot_ms:>8.2f} {aot_dps:>10,.0f} "
        f"{r.hit_rate:>5.1f}% {r.peak_mib:>5.1f}M"
    )

  if h2h_rows:
    _print_head_to_head_table(h2h_rows)

  if legacy_export_path is not None:
    print("\nReference checkers on", legacy_export_path)
    for tool, dt_ms, status in run_reference_checkers(legacy_export_path):
      if dt_ms is not None:
        print(f"  {tool:<16} {dt_ms:>8.2f} ms  ({status})")
      else:
        print(f"  {tool:<16} ({status})")

  return 0


if __name__ == "__main__":
  raise SystemExit(main())
