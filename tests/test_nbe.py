#!/usr/bin/env python3
"""Track 4 (Wave 7 Approach A): Correctness tests & head-to-head benchmarks for 07_nbe.wat."""

from __future__ import annotations

from pathlib import Path
import statistics
import sys
import time
import wasmtime

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "harness"))

import build
from runner import KernelRunner

NBE_FILES = [
    "00_header.wat",
    "01_core.wat",
    "02_reduce.wat",
    "03_checker.wat",
    "04_io.wat",
    "07_nbe.wat",
    "08_vm.wat",
]


class EnvHelper:
  """Thin helper around a KernelRunner instance to build Lean Exprs & Decls directly."""

  def __init__(self, kr: KernelRunner):
    self.kr = kr
    self.store = kr.store
    self.mem = kr.memory
    self.exp = kr.exports
    self._scratch = 0x4200_0000

  def init(self):
    self._call("kernel_init")

  def _call(self, name: str, *args):
    return self.exp[name](self.store, *args)

  def _intern_str(self, s: str) -> int:
    raw = s.encode("utf-8")
    self.mem.write(self.store, raw, self._scratch)
    return self._call("str_intern", self._scratch, len(raw))

  def name(self, dotted: str) -> int:
    nid = 0
    for part in dotted.split("."):
      off = self._intern_str(part)
      nid = self._call("name_mk_str", nid, off)
    return nid

  def lvl_zero(self) -> int:
    return 0

  def lvl_succ(self, l: int) -> int:
    return self._call("level_mk_succ", l)

  def lvl_param(self, nid: int) -> int:
    return self._call("level_mk_param", nid)

  def aux_u32s(self, vals: list[int]) -> tuple[int, int]:
    if not vals:
      return 0, 0
    off = self._call("aux_alloc", len(vals))
    buf = b"".join(v.to_bytes(4, "little") for v in vals)
    self.mem.write(self.store, buf, off)
    return off, len(vals)

  def bvar(self, idx: int) -> int:
    return self._call("expr_mk_bvar", idx)

  def sort(self, lvl: int) -> int:
    return self._call("expr_mk_sort", lvl)

  def prop(self) -> int:
    return self.sort(0)

  def type0(self) -> int:
    return self.sort(self.lvl_succ(0))

  def const(self, nid: int, lvls: list[int] | None = None) -> int:
    off, length = self.aux_u32s(lvls or [])
    return self._call("expr_mk_const", nid, off, length)

  def app(self, fn: int, arg: int) -> int:
    return self._call("expr_mk_app", fn, arg)

  def apps(self, fn: int, *args: int) -> int:
    cur = fn
    for a in args:
      cur = self.app(cur, a)
    return cur

  def lam(self, nid: int, dom: int, body: int, binfo: int = 0) -> int:
    return self._call("expr_mk_lam", nid, dom, body, binfo)

  def forall(self, nid: int, dom: int, body: int, binfo: int = 0) -> int:
    return self._call("expr_mk_forall", nid, dom, body, binfo)

  def arrow(self, dom: int, cod: int) -> int:
    return self.forall(0, dom, cod, 0)

  def let(self, nid: int, ty: int, val: int, body: int) -> int:
    return self._call("expr_mk_let", nid, ty, val, body)

  def lit_nat(self, n: int) -> int:
    return self._call("expr_mk_lit_nat", n & 0xFFFFFFFF, (n >> 32) & 0xFFFFFFFF)

  def proj(self, sname: int, idx: int, e: int) -> int:
    return self._call("expr_mk_proj", sname, idx, e)

  def add_axiom(self, nid: int, ty: int, lparams: list[int] | None = None):
    off, length = self.aux_u32s(lparams or [])
    ok = self._call("add_axiom", nid, off, length, ty)
    assert ok == 1, f"add_axiom failed: err={self._call('get_error')}"

  def add_def(self, nid: int, ty: int, val: int, lparams: list[int] | None = None, hints: int = 2):
    off, length = self.aux_u32s(lparams or [])
    ok = self._call("add_def", nid, off, length, ty, val, hints)
    assert ok == 1, f"add_def failed: err={self._call('get_error')}"

  def add_inductive(
      self,
      nid: int,
      ty: int,
      num_params: int,
      ctors: list[tuple[int, int]],
      is_rec: int = 0,
      lparams: list[int] | None = None,
  ):
    lp_off, lp_len = self.aux_u32s(lparams or [])
    flat = []
    for cn, ct in ctors:
      flat.extend([cn, ct])
    c_off, _ = self.aux_u32s(flat)
    ok = self._call("add_inductive", nid, lp_off, lp_len, num_params, ty, c_off, len(ctors), is_rec)
    assert ok == 1, f"add_inductive failed: err={self._call('get_error')}"

  def setup_nat(self):
    n_nat = self.name("Nat")
    n_zero = self.name("Nat.zero")
    n_succ = self.name("Nat.succ")
    c_nat = self.const(n_nat)
    self.add_inductive(
        n_nat,
        self.type0(),
        num_params=0,
        ctors=[(n_zero, c_nat), (n_succ, self.arrow(c_nat, c_nat))],
        is_rec=1,
    )
    return n_nat, n_zero, n_succ, c_nat

  def setup_bool(self):
    n_bool = self.name("Bool")
    n_false = self.name("Bool.false")
    n_true = self.name("Bool.true")
    c_bool = self.const(n_bool)
    self.add_inductive(
        n_bool,
        self.type0(),
        num_params=0,
        ctors=[(n_false, c_bool), (n_true, c_bool)],
        is_rec=0,
    )
    return n_bool, n_false, n_true, c_bool

  def setup_prod(self):
    n_prod = self.name("Prod")
    n_mk = self.name("Prod.mk")
    n_u = self.name("u")
    n_v = self.name("v")
    lu = self.lvl_param(n_u)
    lv = self.lvl_param(n_v)
    su = self.sort(lu)
    sv = self.sort(lv)
    suv = self.sort(self._call("level_mk_max", lu, lv))
    # Prod.{u, v} : Type u -> Type v -> Type (max u v)
    prod_ty = self.forall(self.name("A"), su, self.forall(self.name("B"), sv, suv))
    # Prod.mk : (A : Type u) -> (B : Type v) -> A -> B -> Prod A B
    mk_ty = self.forall(
        self.name("A"), su,
        self.forall(
            self.name("B"), sv,
            self.forall(
                self.name("fst"), self.bvar(1),
                self.forall(
                    self.name("snd"), self.bvar(1),
                    self.apps(self.const(n_prod, [lu, lv]), self.bvar(3), self.bvar(2)),
                ),
            ),
        ),
    )
    self.add_inductive(
        n_prod, prod_ty, num_params=2, ctors=[(n_mk, mk_ty)], is_rec=0, lparams=[n_u, n_v]
    )
    return n_prod, n_mk

  def expr_cnt(self) -> int:
    return self._call("nbe_expr_cnt")

  def check_canaries(self) -> int:
    return self._call("check_canaries")

  def whnf(self, e: int) -> int:
    return self._call("whnf", e)

  def is_def_eq(self, e1: int, e2: int) -> int:
    return self._call("is_def_eq", e1, e2)

  def nbe_eval(self, e: int, env: int = 0) -> int:
    return self._call("nbe_eval", e, env)

  def nbe_quote(self, val: int, depth: int = 0) -> int:
    return self._call("nbe_quote", val, depth)

  def nbe_is_def_eq(self, e1: int, e2: int) -> int:
    return self._call("nbe_is_def_eq", e1, e2)

  def nbe_try_def_eq(self, e1: int, e2: int) -> int:
    return self._call("nbe_try_def_eq", e1, e2)


def make_church(h: EnvHelper, n: int, c_A: int) -> int:
  """Build Church numeral: fun (f : A -> A) (x : A) => f^n x."""
  body = h.bvar(0)
  f = h.bvar(1)
  for _ in range(n):
    body = h.app(f, body)
  return h.lam(h.name("f"), h.arrow(c_A, c_A), h.lam(h.name("x"), c_A, body))


def make_nat_rec_add_def(h: EnvHelper, c_nat: int, n_succ: int) -> int:
  """Define my_add (a b : Nat) := Nat.rec (fun _ => Nat) a (fun _ ih => Nat.succ ih) b."""
  n_rec = h.name("Nat.rec")
  c_rec = h.const(n_rec, [h.lvl_succ(0)])
  c_succ = h.const(n_succ)
  motive = h.lam(h.name("_"), c_nat, c_nat)
  # Under (a : Nat) (b : Nat): a = bvar(1), b = bvar(0)
  # succ_minor: fun (k : Nat) (ih : Nat) => Nat.succ ih
  succ_minor = h.lam(h.name("k"), c_nat, h.lam(h.name("ih"), c_nat, h.app(c_succ, h.bvar(0))))
  body = h.apps(c_rec, motive, h.bvar(1), succ_minor, h.bvar(0))
  add_val = h.lam(h.name("a"), c_nat, h.lam(h.name("b"), c_nat, body))
  n_add = h.name("my_add")
  h.add_def(n_add, h.arrow(c_nat, h.arrow(c_nat, c_nat)), add_val)
  return h.const(n_add)


def run_correctness_tests(wasm_bytes: bytes):
  print("=== Running Correctness Tests ===")
  kr = KernelRunner(wasm_bytes=wasm_bytes, consume_fuel=True)
  kr.store.set_fuel(10_000_000_000)
  h = EnvHelper(kr)
  h.init()

  n_nat, n_zero, n_succ, c_nat = h.setup_nat()
  n_bool, n_false, n_true, c_bool = h.setup_bool()
  n_prod, n_mk = h.setup_prod()

  n_A, n_f, n_a, n_b = h.name("A"), h.name("f"), h.name("a"), h.name("b")
  h.add_axiom(n_A, h.type0())
  c_A = h.const(n_A)
  h.add_axiom(n_f, h.arrow(c_A, c_A))
  h.add_axiom(n_a, c_A)
  h.add_axiom(n_b, c_A)
  c_f, c_a, c_b = h.const(n_f), h.const(n_a), h.const(n_b)

  def check_pair(label: str, e1: int, e2: int, expected: int):
    before = h.expr_cnt()
    got_nbe = h.nbe_is_def_eq(e1, e2)
    nbe_allocs = h.expr_cnt() - before
    got_syn = h.is_def_eq(e1, e2)
    assert got_nbe == expected, f"[{label}] nbe_is_def_eq={got_nbe}, expected={expected}"
    assert got_syn == expected, f"[{label}] syntactic is_def_eq={got_syn}, expected={expected}"
    assert nbe_allocs == 0, f"[{label}] expected 0 transient Expr allocs in NbE, got {nbe_allocs}"
    assert h.check_canaries() == 1, f"[{label}] canary corrupted!"

  def check_quote(label: str, e: int):
    v = h.nbe_eval(e, 0)
    q = h.nbe_quote(v, 0)
    w = h.whnf(e)
    assert h.is_def_eq(q, w) == 1, f"[{label}] quote mismatch: q={q}, whnf={w}"
    assert h.check_canaries() == 1, f"[{label}] canary corrupted!"

  # 1. Beta reduction
  id_A = h.lam(h.name("x"), c_A, h.bvar(0))
  check_pair("beta_id", h.app(id_A, c_a), c_a, 1)
  check_pair("beta_id_neg", h.app(id_A, c_a), c_b, 0)
  k_comb = h.lam(h.name("x"), c_A, h.lam(h.name("y"), c_A, h.bvar(1)))
  check_pair("beta_K", h.apps(k_comb, c_a, c_b), c_a, 1)
  check_pair("beta_K_neg", h.apps(k_comb, c_a, c_b), c_b, 0)
  check_quote("quote_beta", h.apps(k_comb, h.app(c_f, c_a), c_b))

  # 2. Zeta (LetE)
  let1 = h.let(h.name("x"), c_A, c_a, h.app(c_f, h.bvar(0)))
  check_pair("zeta_simple", let1, h.app(c_f, c_a), 1)
  let_nested = h.let(
      h.name("x"), c_A, c_a,
      h.let(h.name("y"), c_A, h.app(c_f, h.bvar(0)), h.app(c_f, h.bvar(0))),
  )
  check_pair("zeta_nested", let_nested, h.app(c_f, h.app(c_f, c_a)), 1)
  check_quote("quote_zeta", let_nested)

  # 3. Delta (Def unfolding)
  n_myid = h.name("my_id")
  h.add_def(n_myid, h.arrow(c_A, c_A), id_A)
  c_myid = h.const(n_myid)
  check_pair("delta_def", h.app(c_myid, c_a), c_a, 1)
  check_quote("quote_delta", h.app(c_myid, h.app(c_f, c_a)))

  # 4. Eta equivalence
  eta_f = h.lam(h.name("x"), c_A, h.app(c_f, h.bvar(0)))
  check_pair("eta_lhs", eta_f, c_f, 1)
  check_pair("eta_rhs", c_f, eta_f, 1)
  non_eta = h.lam(h.name("x"), c_A, h.app(c_f, c_a))
  check_pair("eta_neg", non_eta, c_f, 0)
  check_quote("quote_lam", eta_f)

  # 5. Church numerals
  c5 = make_church(h, 5, c_A)
  c3 = make_church(h, 3, c_A)
  c8 = make_church(h, 8, c_A)
  # church_add = fun m n f x => m f (n f x)
  ch_ty = h.arrow(h.arrow(c_A, c_A), h.arrow(c_A, c_A))
  ch_add = h.lam(
      h.name("m"), ch_ty,
      h.lam(
          h.name("n"), ch_ty,
          h.lam(
              h.name("f"), h.arrow(c_A, c_A),
              h.lam(
                  h.name("x"), c_A,
                  h.apps(h.bvar(3), h.bvar(1), h.apps(h.bvar(2), h.bvar(1), h.bvar(0))),
              ),
          ),
      ),
  )
  check_pair("church_add_5_3", h.apps(ch_add, c5, c3), c8, 1)
  check_pair("church_add_neg", h.apps(ch_add, c5, c3), c5, 0)
  check_quote("quote_church_add", h.apps(ch_add, c5, c3, c_f, c_a))

  # 6. Nat fast-paths (add, mul, sub, beq, ble)
  n_nadd = h.name("Nat.add")
  n_nmul = h.name("Nat.mul")
  n_nsub = h.name("Nat.sub")
  n_nbeq = h.name("Nat.beq")
  n_nble = h.name("Nat.ble")
  h.add_axiom(n_nadd, h.arrow(c_nat, h.arrow(c_nat, c_nat)))
  h.add_axiom(n_nmul, h.arrow(c_nat, h.arrow(c_nat, c_nat)))
  h.add_axiom(n_nsub, h.arrow(c_nat, h.arrow(c_nat, c_nat)))
  h.add_axiom(n_nbeq, h.arrow(c_nat, h.arrow(c_nat, c_bool)))
  h.add_axiom(n_nble, h.arrow(c_nat, h.arrow(c_nat, c_bool)))

  check_pair("nat_add", h.apps(h.const(n_nadd), h.lit_nat(123), h.lit_nat(456)), h.lit_nat(579), 1)
  check_pair("nat_mul", h.apps(h.const(n_nmul), h.lit_nat(17), h.lit_nat(23)), h.lit_nat(391), 1)
  check_pair("nat_sub", h.apps(h.const(n_nsub), h.lit_nat(100), h.lit_nat(37)), h.lit_nat(63), 1)
  check_pair("nat_sub_sat", h.apps(h.const(n_nsub), h.lit_nat(5), h.lit_nat(10)), h.lit_nat(0), 1)
  check_pair("nat_beq_t", h.apps(h.const(n_nbeq), h.lit_nat(42), h.lit_nat(42)), h.const(n_true), 1)
  check_pair("nat_beq_f", h.apps(h.const(n_nbeq), h.lit_nat(42), h.lit_nat(43)), h.const(n_false), 1)
  check_pair("nat_ble_t", h.apps(h.const(n_nble), h.lit_nat(10), h.lit_nat(20)), h.const(n_true), 1)
  check_pair("nat_ble_f", h.apps(h.const(n_nble), h.lit_nat(20), h.lit_nat(10)), h.const(n_false), 1)
  check_quote("quote_nat_add", h.apps(h.const(n_nadd), h.lit_nat(7), h.lit_nat(8)))

  # 7. Nat.rec iota
  c_my_add = make_nat_rec_add_def(h, c_nat, n_succ)
  check_pair("nat_rec_add_0", h.apps(c_my_add, h.lit_nat(7), h.lit_nat(0)), h.lit_nat(7), 1)
  check_pair("nat_rec_add_12_30", h.apps(c_my_add, h.lit_nat(12), h.lit_nat(30)), h.lit_nat(42), 1)
  check_pair("nat_rec_add_neg", h.apps(c_my_add, h.lit_nat(12), h.lit_nat(30)), h.lit_nat(41), 0)
  check_quote("quote_nat_rec", h.apps(c_my_add, h.lit_nat(10), h.lit_nat(5)))

  # 8. Bool.rec iota
  c_brec = h.const(h.name("Bool.rec"), [h.lvl_succ(0)])
  bmotive = h.lam(h.name("_"), c_bool, c_A)
  check_pair("bool_rec_false", h.apps(c_brec, bmotive, c_a, c_b, h.const(n_false)), c_a, 1)
  check_pair("bool_rec_true", h.apps(c_brec, bmotive, c_a, c_b, h.const(n_true)), c_b, 1)

  # 9. Proj on VCtor
  l1 = h.lvl_succ(0)
  pair_ab = h.apps(h.const(n_mk, [l1, l1]), c_A, c_A, c_a, c_b)
  check_pair("proj_0", h.proj(n_prod, 0, pair_ab), c_a, 1)
  check_pair("proj_1", h.proj(n_prod, 1, pair_ab), c_b, 1)
  check_pair("proj_neg", h.proj(n_prod, 0, pair_ab), c_b, 0)

  # 10. Polymorphic identity chain
  n_pid = h.name("poly_id")
  pid_val = h.lam(h.name("T"), h.type0(), h.lam(h.name("x"), h.bvar(0), h.bvar(0)))
  pid_ty = h.forall(h.name("T"), h.type0(), h.arrow(h.bvar(0), h.bvar(1)))
  h.add_def(n_pid, pid_ty, pid_val)
  c_pid = h.const(n_pid)
  chain = c_a
  for _ in range(20):
    chain = h.apps(c_pid, c_A, chain)
  check_pair("poly_id_chain_20", chain, c_a, 1)

  # 11. VPi / ForallE conversion
  pi1 = h.forall(h.name("x"), h.app(id_A, c_A) if False else c_A, h.app(id_A, c_A))
  pi2 = h.forall(h.name("y"), c_A, c_A)
  check_pair("vpi_eq", pi1, pi2, 1)
  check_quote("quote_vpi", pi1)

  # 12. Wave 8: Sound, budgeted 3-way fast-path ($nbe_try_def_eq)
  # 12a. Definite equality (1) with 0 transient Expr allocs
  before = h.expr_cnt()
  assert h.nbe_try_def_eq(h.apps(c_my_add, h.lit_nat(12), h.lit_nat(30)), h.lit_nat(42)) == 1
  assert h.nbe_try_def_eq(let_nested, h.app(c_f, h.app(c_f, c_a))) == 1
  assert h.nbe_try_def_eq(h.proj(n_prod, 0, pair_ab), c_a) == 1
  assert h.expr_cnt() - before == 0, "nbe_try_def_eq allocated transient Exprs!"

  # 12b. Definite ground inequality (0): distinct VNat or distinct VSort
  assert h.nbe_try_def_eq(h.apps(c_my_add, h.lit_nat(12), h.lit_nat(30)), h.lit_nat(41)) == 0
  assert h.nbe_try_def_eq(h.prop(), h.type0()) == 0

  # 12c. Uncertain mismatches MUST return -1 (soundness: proof irrel / struct eta / K-rule)
  assert h.nbe_try_def_eq(c_a, c_b) == -1
  assert h.nbe_try_def_eq(h.const(n_true), h.const(n_false)) == -1
  # Proj on non-ctor must return -1
  assert h.nbe_try_def_eq(h.proj(n_prod, 0, c_a), c_a) == -1
  # VClos with distinct domain types must NOT return 1
  lam_nat = h.lam(h.name("x"), c_nat, h.bvar(0))
  assert h.nbe_try_def_eq(id_A, lam_nat) == -1
  assert h.is_def_eq(id_A, lam_nat) == 0
  # Open term (FVar) must return -1
  fv = h._call("lctx_push", h.name("fv"), c_A, 0, 0)
  fv_e = h._call("expr_mk_fvar", fv)
  assert h.nbe_try_def_eq(h.app(id_A, fv_e), fv_e) == -1
  assert h.is_def_eq(h.app(id_A, fv_e), fv_e) == 1
  h._call("lctx_pop")
  # Budget exceeded (> 4096 steps) must cleanly return -1 with NO kernel error!
  assert h.nbe_try_def_eq(h.apps(c_my_add, h.lit_nat(1), h.lit_nat(5000)), h.lit_nat(5001)) == -1
  assert h._call("get_error") == 0, f"nbe_try_def_eq set error on budget abort: {h._call('get_error')}"

  # 12d. Proof irrelevance soundness: distinct constructors of a Prop inductive
  n_pind = h.name("MyProp")
  n_p1, n_p2 = h.name("MyProp.c1"), h.name("MyProp.c2")
  c_pind = h.const(n_pind)
  h.add_inductive(n_pind, h.prop(), num_params=0, ctors=[(n_p1, c_pind), (n_p2, c_pind)], is_rec=0)
  assert h.nbe_try_def_eq(h.const(n_p1), h.const(n_p2)) == -1
  assert h.is_def_eq(h.const(n_p1), h.const(n_p2)) == 1
  assert h.check_canaries() == 1, "canary corrupted after 3-way NbE tests!"

  print("ALL 35+ CORRECTNESS, 3-WAY SOUNDNESS & ZERO-TRANSIENT-EXPR TESTS PASSED! Canaries intact.")


def _build_bench_church(h: EnvHelper, n: int) -> tuple[int, int]:
  _, _, n_succ, c_nat = h.setup_nat()
  cn = make_church(h, n, c_nat)
  inc = h.lam(h.name("k"), c_nat, h.app(h.const(n_succ), h.bvar(0)))
  lhs = h.apps(cn, inc, h.lit_nat(0))
  rhs = h.lit_nat(n)
  return lhs, rhs


def _build_bench_let_poly_chain(h: EnvHelper, depth: int) -> tuple[int, int]:
  n_A, n_f, n_a = h.name("A"), h.name("f"), h.name("a")
  h.add_axiom(n_A, h.type0())
  c_A = h.const(n_A)
  h.add_axiom(n_f, h.arrow(c_A, c_A))
  h.add_axiom(n_a, c_A)
  c_f, c_a = h.const(n_f), h.const(n_a)

  # Build depth-100 nested LetE + polymorphic lambda application chain:
  # let x_0 := a; let x_1 := (fun (T:Type) (y:T) => y) A (f x_0); ...; x_{depth-1}
  pid = h.lam(h.name("T"), h.type0(), h.lam(h.name("y"), h.bvar(0), h.bvar(0)))
  body = h.bvar(0)
  for i in range(depth - 1, -1, -1):
    val = c_a if i == 0 else h.apps(pid, c_A, h.app(c_f, h.bvar(0)))
    body = h.let(h.name(f"x{i}"), c_A, val, body)

  rhs = c_a
  for _ in range(depth - 1):
    rhs = h.app(c_f, rhs)
  return body, rhs


def _build_bench_church_mul(h: EnvHelper, m: int, n: int) -> tuple[int, int]:
  """Church multiplication: (church m) (church n) inc 0 =?= m * n."""
  _, _, n_succ, c_nat = h.setup_nat()
  ch_ty = h.arrow(h.arrow(c_nat, c_nat), h.arrow(c_nat, c_nat))
  # church_mul = fun m n f x => m (n f) x
  cm = make_church(h, m, c_nat)
  cn = make_church(h, n, c_nat)
  ch_mul = h.lam(
      h.name("m"), ch_ty,
      h.lam(
          h.name("n"), ch_ty,
          h.lam(
              h.name("f"), h.arrow(c_nat, c_nat),
              h.lam(
                  h.name("x"), c_nat,
                  h.apps(h.bvar(3), h.app(h.bvar(2), h.bvar(1)), h.bvar(0)),
              ),
          ),
      ),
  )
  inc = h.lam(h.name("k"), c_nat, h.app(h.const(n_succ), h.bvar(0)))
  lhs = h.apps(ch_mul, cm, cn, inc, h.lit_nat(0))
  rhs = h.lit_nat(m * n)
  return lhs, rhs


def _build_bench_nat_rec_add(h: EnvHelper, a: int, b: int) -> tuple[int, int]:
  _, _, n_succ, c_nat = h.setup_nat()
  c_my_add = make_nat_rec_add_def(h, c_nat, n_succ)
  lhs = h.apps(c_my_add, h.lit_nat(a), h.lit_nat(b))
  rhs = h.lit_nat(a + b)
  return lhs, rhs


def run_single_bench(
    label: str,
    builder_fn,
    kr_fuel: KernelRunner,
    kr_aot: KernelRunner,
    aot_runs: int = 5,
):
  # --- 1. Fuel-ON measurement (fresh kernel_init per method so caches are cold!) ---
  def measure_fuel(method: str):
    kr_fuel.store.set_fuel(10_000_000_000)
    h = EnvHelper(kr_fuel)
    h.init()
    e1, e2 = builder_fn(h)
    expr_before = h.expr_cnt()
    kr_fuel.store.set_fuel(10_000_000_000)
    t0 = time.perf_counter()
    res = h.nbe_is_def_eq(e1, e2) if method == "nbe" else h.is_def_eq(e1, e2)
    wall_ms = (time.perf_counter() - t0) * 1000.0
    fuel_used = 10_000_000_000 - kr_fuel.store.get_fuel()
    expr_delta = h.expr_cnt() - expr_before
    assert res == 1, f"[{label}/{method}] fuel-on returned {res} (expected 1)"
    assert h.check_canaries() == 1, f"[{label}/{method}] canary failed!"
    return wall_ms, fuel_used, expr_delta

  nbe_f_ms, nbe_fuel, nbe_allocs = measure_fuel("nbe")
  syn_f_ms, syn_fuel, syn_allocs = measure_fuel("syn")

  # --- 2. Fuel-OFF AOT measurement (median of aot_runs fresh invocations) ---
  def measure_aot(method: str):
    times = []
    allocs = 0
    for _ in range(aot_runs):
      h = EnvHelper(kr_aot)
      h.init()
      e1, e2 = builder_fn(h)
      expr_before = h.expr_cnt()
      t0 = time.perf_counter()
      res = h.nbe_is_def_eq(e1, e2) if method == "nbe" else h.is_def_eq(e1, e2)
      wall_ms = (time.perf_counter() - t0) * 1000.0
      allocs = h.expr_cnt() - expr_before
      assert res == 1, f"[{label}/{method}] AOT returned {res} (expected 1)"
      assert h.check_canaries() == 1, f"[{label}/{method}] AOT canary failed!"
      times.append(wall_ms)
    return statistics.median(times), allocs

  nbe_a_ms, nbe_a_allocs = measure_aot("nbe")
  syn_a_ms, syn_a_allocs = measure_aot("syn")

  assert nbe_allocs == 0 and nbe_a_allocs == 0, f"[{label}] NbE allocated {nbe_allocs}/{nbe_a_allocs} Exprs!"

  fuel_red_pct = (1.0 - (nbe_fuel / syn_fuel)) * 100.0 if syn_fuel > 0 else 0.0
  fuel_speedup = syn_f_ms / max(nbe_f_ms, 1e-9)
  aot_speedup = syn_a_ms / max(nbe_a_ms, 1e-9)

  return {
      "label": label,
      "syn_fuel": syn_fuel,
      "nbe_fuel": nbe_fuel,
      "fuel_red_pct": fuel_red_pct,
      "syn_f_ms": syn_f_ms,
      "nbe_f_ms": nbe_f_ms,
      "fuel_speedup": fuel_speedup,
      "syn_a_ms": syn_a_ms,
      "nbe_a_ms": nbe_a_ms,
      "aot_speedup": aot_speedup,
      "syn_allocs": syn_allocs,
      "nbe_allocs": nbe_allocs,
  }


def main():
  wasm_bytes, _ = build.assemble(NBE_FILES)
  print(f"Assembled {len(NBE_FILES)} WAT modules ({len(wasm_bytes):,} bytes) — VALID\n")

  run_correctness_tests(wasm_bytes)

  print("\n=== Head-to-Head Benchmarks: NbE ($nbe_is_def_eq) vs Syntactic ($is_def_eq) ===")
  kr_fuel = KernelRunner(wasm_bytes=wasm_bytes, consume_fuel=True, opt_level="speed")
  kr_aot = KernelRunner.from_aot(wasm_bytes=wasm_bytes, consume_fuel=False, opt_level="speed")

  workloads = [
      ("church_500", lambda h: _build_bench_church(h, 500)),
      ("church_2000", lambda h: _build_bench_church(h, 2000)),
      ("church_mul_60_60", lambda h: _build_bench_church_mul(h, 60, 60)),
      ("let_poly_100", lambda h: _build_bench_let_poly_chain(h, 100)),
      ("nat_rec_add_500_500", lambda h: _build_bench_nat_rec_add(h, 500, 500)),
  ]

  results = []
  for label, fn in workloads:
    r = run_single_bench(label, fn, kr_fuel, kr_aot, aot_runs=5)
    results.append(r)

  print()
  hdr = (
      f"{'Workload':<22} | {'Syn Fuel':>12} | {'NbE Fuel':>10} | {'Fuel Red':>8} | "
      f"{'Fuel-ON (Syn/NbE)':>19} | {'AOT (Syn/NbE)':>19} | {'AOT Spdup':>9} | {'Expr Allocs (Syn/NbE)':>21}"
  )
  print(hdr)
  print("-" * len(hdr))
  for r in results:
    print(
        f"{r['label']:<22} | {r['syn_fuel']:>12,} | {r['nbe_fuel']:>10,} | {r['fuel_red_pct']:>7.1f}% | "
        f"{r['syn_f_ms']:>7.3f} / {r['nbe_f_ms']:>6.3f} ms | "
        f"{r['syn_a_ms']:>7.3f} / {r['nbe_a_ms']:>6.3f} ms | "
        f"{r['aot_speedup']:>8.2f}x | "
        f"{r['syn_allocs']:>10,} / {r['nbe_allocs']:>8,}"
    )

  print("\nAll benchmarks verified: NbE transient Expr allocations = 0, $check_canaries() == 1.")


if __name__ == "__main__":
  main()
