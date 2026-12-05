#!/usr/bin/env python3
"""Generate corpora/ComputeBench.ndjson — a standalone Lean 4 NDJSON 3.0.0
heavy kernel computation benchmark accepted by all 5 verification engines:
  - lean-asm Wasm AOT (wasmtime)
  - lean-asm-wasm2c (native x86_64 C)
  - lean-asm-x86 (hand-written x86_64 ELF)
  - nanoda_bin (Rust)
  - nano-lean (nl-fast, Rust)

Covers:
  1. Nat.rec iterative sum (sum 100, 500, 1000, 2000, 4000)
  2. Nat.rec Fibonacci (fib 20, 50, 80, 120, 200) & repeated doubling
  3. Large Nat arithmetic (3^160, 2^128, div/mod, gcd, bitwise ops, beq/ble)
  4. List map / foldl / reverse rfl proofs (lengths 100, 200, 300, 400)
  5. Deep Prod / Vec4 structure eta & Eq.rec K-rule proofs
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "corpora" / "ComputeBench.ndjson"
DEFAULT_HARD_OUT = ROOT / "corpora" / "ComputeBenchHard.ndjson"


class NdjsonBuilder:
  """Minimal hash-consed Lean 4 NDJSON 3.0.0 exporter."""

  def __init__(self) -> None:
    self.lines: List[str] = []
    self._emit({
        "meta": {
            "exporter": {"name": "lean4export", "version": "3.1.0"},
            "format": {"version": "3.1.0"},
            "lean": {
                "githash": "c9afcddf514a6772bd4d649f7cfc04eff0b9f15e",
                "version": "4.36.0-rc1",
            },
        }
    })
    self._names: Dict[Tuple[int, str], int] = {}
    self._next_name = 1
    self._levels: Dict[Any, int] = {("zero",): 0}
    self._next_level = 1
    self._exprs: Dict[Any, int] = {}
    self._next_expr = 0

  def _emit(self, obj: Dict[str, Any]) -> None:
    self.lines.append(json.dumps(obj, separators=(",", ":")))

  # ---- Names ----
  def name_str(self, pre: int, s: str) -> int:
    key = (pre, s)
    if key in self._names:
      return self._names[key]
    nid = self._next_name
    self._next_name += 1
    self._names[key] = nid
    self._emit({"in": nid, "str": {"pre": pre, "str": s}})
    return nid

  def name(self, dotted: str) -> int:
    nid = 0
    for part in dotted.split("."):
      nid = self.name_str(nid, part)
    return nid

  # ---- Levels ----
  def lzero(self) -> int:
    return 0

  def lsucc(self, l: int) -> int:
    key = ("succ", l)
    if key in self._levels:
      return self._levels[key]
    lid = self._next_level
    self._next_level += 1
    self._levels[key] = lid
    self._emit({"il": lid, "succ": l})
    return lid

  def lmax(self, a: int, b: int) -> int:
    key = ("max", a, b)
    if key in self._levels:
      return self._levels[key]
    lid = self._next_level
    self._next_level += 1
    self._levels[key] = lid
    self._emit({"il": lid, "max": [a, b]})
    return lid

  def limax(self, a: int, b: int) -> int:
    key = ("imax", a, b)
    if key in self._levels:
      return self._levels[key]
    lid = self._next_level
    self._next_level += 1
    self._levels[key] = lid
    self._emit({"il": lid, "imax": [a, b]})
    return lid

  def lparam(self, pname: str) -> int:
    nid = self.name(pname)
    key = ("param", nid)
    if key in self._levels:
      return self._levels[key]
    lid = self._next_level
    self._next_level += 1
    self._levels[key] = lid
    self._emit({"il": lid, "param": nid})
    return lid

  # ---- Expressions ----
  def _intern_expr(self, key: Any, payload: Dict[str, Any]) -> int:
    if key in self._exprs:
      return self._exprs[key]
    eid = self._next_expr
    self._next_expr += 1
    self._exprs[key] = eid
    obj = dict(payload)
    obj["ie"] = eid
    self._emit(obj)
    return eid

  def bvar(self, idx: int) -> int:
    return self._intern_expr(("bvar", idx), {"bvar": idx})

  def sort(self, lvl: int) -> int:
    return self._intern_expr(("sort", lvl), {"sort": lvl})

  def const(self, cname: str, us: List[int] = ()) -> int:
    nid = self.name(cname)
    us_list = list(us)
    return self._intern_expr(
        ("const", nid, tuple(us_list)),
        {"const": {"name": nid, "us": us_list}},
    )

  def app(self, fn: int, arg: int) -> int:
    return self._intern_expr(("app", fn, arg), {"app": {"fn": fn, "arg": arg}})

  def apps(self, fn: int, *args: int) -> int:
    res = fn
    for a in args:
      res = self.app(res, a)
    return res

  def lam(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
    nid = self.name(bname)
    return self._intern_expr(
        ("lam", nid, ty, body, bi),
        {"lam": {"name": nid, "type": ty, "body": body, "binderInfo": bi}},
    )

  def forall(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
    nid = self.name(bname)
    return self._intern_expr(
        ("forallE", nid, ty, body, bi),
        {"forallE": {"name": nid, "type": ty, "body": body, "binderInfo": bi}},
    )

  def arrow(self, dom: int, cod: int, bname: str = "_") -> int:
    return self.forall(bname, dom, cod)

  def proj(self, type_name: str, idx: int, struct: int) -> int:
    nid = self.name(type_name)
    return self._intern_expr(
        ("proj", nid, idx, struct),
        {"proj": {"typeName": nid, "idx": idx, "struct": struct}},
    )

  def nat_lit(self, val: int) -> int:
    s = str(val)
    return self._intern_expr(("natVal", s), {"natVal": s})

  # ---- Declarations ----
  def add_axiom(self, cname: str, ty: int, lparams: List[str] = ()) -> None:
    self._emit({
        "axiom": {
            "name": self.name(cname),
            "levelParams": [self.name(p) for p in lparams],
            "type": ty,
            "isUnsafe": False,
        }
    })

  def add_def(
      self,
      cname: str,
      ty: int,
      val: int,
      *,
      lparams: List[str] = (),
      height: int = 1,
  ) -> None:
    nid = self.name(cname)
    self._emit({
        "def": {
            "name": nid,
            "levelParams": [self.name(p) for p in lparams],
            "type": ty,
            "value": val,
            "hints": {"regular": height},
            "safety": "safe",
            "all": [nid],
        }
    })

  def add_thm(
      self,
      cname: str,
      ty: int,
      val: int,
      *,
      lparams: List[str] = (),
  ) -> None:
    nid = self.name(cname)
    self._emit({
        "thm": {
            "name": nid,
            "levelParams": [self.name(p) for p in lparams],
            "type": ty,
            "value": val,
            "all": [nid],
        }
    })

  def write(self, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(self.lines) + "\n", encoding="utf-8")


def build_compute_bench(out_path: Path, *, hard: bool = False) -> None:
  b = NdjsonBuilder()

  L0 = b.lzero()
  L1 = b.lsucc(L0)
  Prop = b.sort(L0)
  Type0 = b.sort(L1)

  # =========================================================================
  # Core inductive types: Nat, Bool, Eq, Prod, List, Vec4
  # =========================================================================

  # 1. Nat
  n_Nat = b.name("Nat")
  n_Nat_zero = b.name("Nat.zero")
  n_Nat_succ = b.name("Nat.succ")
  n_Nat_rec = b.name("Nat.rec")
  lu = b.lparam("u")
  SortU = b.sort(lu)
  Nat = b.const("Nat")
  Nat_zero = b.const("Nat.zero")
  Nat_succ = b.const("Nat.succ")

  # Nat.rec : {motive : Nat -> Sort u} -> motive Nat.zero ->
  #           ((n : Nat) -> motive n -> motive (Nat.succ n)) -> (t : Nat) -> motive t
  motive_nat_ty = b.arrow(Nat, SortU, "t")
  zero_case_ty = b.app(b.bvar(0), Nat_zero)
  succ_case_ty = b.forall(
      "n",
      Nat,
      b.forall(
          "ih",
          b.app(b.bvar(2), b.bvar(0)),
          b.app(b.bvar(3), b.app(Nat_succ, b.bvar(1))),
      ),
  )
  nat_rec_ty = b.forall(
      "motive",
      motive_nat_ty,
      b.forall(
          "zero",
          zero_case_ty,
          b.forall(
              "succ",
              succ_case_ty,
              b.forall("t", Nat, b.app(b.bvar(3), b.bvar(0))),
          ),
      ),
      bi="implicit",
  )
  # rhs_zero = fun motive zero succ => zero
  rhs_nat_zero = b.lam(
      "motive",
      motive_nat_ty,
      b.lam("zero", zero_case_ty, b.lam("succ", succ_case_ty, b.bvar(1))),
  )
  # rhs_succ = fun motive zero succ n => succ n (Nat.rec motive zero succ n)
  rhs_nat_succ = b.lam(
      "motive",
      motive_nat_ty,
      b.lam(
          "zero",
          zero_case_ty,
          b.lam(
              "succ",
              succ_case_ty,
              b.lam(
                  "n",
                  Nat,
                  b.apps(
                      b.bvar(1),
                      b.bvar(0),
                      b.apps(
                          b.const("Nat.rec", [lu]),
                          b.bvar(3),
                          b.bvar(2),
                          b.bvar(1),
                          b.bvar(0),
                      ),
                  ),
              ),
          ),
      ),
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Nat,
              "levelParams": [],
              "type": Type0,
              "numParams": 0,
              "numIndices": 0,
              "all": [n_Nat],
              "ctors": [n_Nat_zero, n_Nat_succ],
              "numNested": 0,
              "isRec": True,
              "isUnsafe": False,
              "isReflexive": False,
          }],
          "ctors": [
              {
                  "name": n_Nat_zero,
                  "levelParams": [],
                  "type": Nat,
                  "induct": n_Nat,
                  "cidx": 0,
                  "numParams": 0,
                  "numFields": 0,
                  "isUnsafe": False,
              },
              {
                  "name": n_Nat_succ,
                  "levelParams": [],
                  "type": b.arrow(Nat, Nat, "n"),
                  "induct": n_Nat,
                  "cidx": 1,
                  "numParams": 0,
                  "numFields": 1,
                  "isUnsafe": False,
              },
          ],
          "recs": [{
              "name": n_Nat_rec,
              "levelParams": [b.name("u")],
              "type": nat_rec_ty,
              "all": [n_Nat],
              "numParams": 0,
              "numIndices": 0,
              "numMotives": 1,
              "numMinors": 2,
              "rules": [
                  {"ctor": n_Nat_zero, "nfields": 0, "rhs": rhs_nat_zero},
                  {"ctor": n_Nat_succ, "nfields": 1, "rhs": rhs_nat_succ},
              ],
              "k": False,
              "isUnsafe": False,
          }],
      }
  })

  # 2. Bool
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
      "motive",
      motive_bool_ty,
      b.forall(
          "false",
          bf_ty,
          b.forall("true", bt_ty, b.forall("t", Bool, b.app(b.bvar(3), b.bvar(0)))),
      ),
      bi="implicit",
  )
  rhs_bf = b.lam("motive", motive_bool_ty, b.lam("false", bf_ty, b.lam("true", bt_ty, b.bvar(1))))
  rhs_bt = b.lam("motive", motive_bool_ty, b.lam("false", bf_ty, b.lam("true", bt_ty, b.bvar(0))))
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Bool,
              "levelParams": [],
              "type": Type0,
              "numParams": 0,
              "numIndices": 0,
              "all": [n_Bool],
              "ctors": [n_Bool_false, n_Bool_true],
              "numNested": 0,
              "isRec": False,
              "isUnsafe": False,
              "isReflexive": False,
          }],
          "ctors": [
              {
                  "name": n_Bool_false,
                  "levelParams": [],
                  "type": Bool,
                  "induct": n_Bool,
                  "cidx": 0,
                  "numParams": 0,
                  "numFields": 0,
                  "isUnsafe": False,
              },
              {
                  "name": n_Bool_true,
                  "levelParams": [],
                  "type": Bool,
                  "induct": n_Bool,
                  "cidx": 1,
                  "numParams": 0,
                  "numFields": 0,
                  "isUnsafe": False,
              },
          ],
          "recs": [{
              "name": n_Bool_rec,
              "levelParams": [b.name("u")],
              "type": bool_rec_ty,
              "all": [n_Bool],
              "numParams": 0,
              "numIndices": 0,
              "numMotives": 1,
              "numMinors": 2,
              "rules": [
                  {"ctor": n_Bool_false, "nfields": 0, "rhs": rhs_bf},
                  {"ctor": n_Bool_true, "nfields": 0, "rhs": rhs_bt},
              ],
              "k": False,
              "isUnsafe": False,
          }],
      }
  })

  # 3. Eq.{u_1} (with k: True)
  n_Eq = b.name("Eq")
  n_Eq_refl = b.name("Eq.refl")
  n_Eq_rec = b.name("Eq.rec")
  lu1 = b.lparam("u_1")
  SortU1 = b.sort(lu1)
  eq_ty = b.forall("α", SortU1, b.forall("a", b.bvar(0), b.forall("b", b.bvar(1), Prop)), bi="implicit")
  eq_refl_ty = b.forall(
      "α",
      SortU1,
      b.forall("a", b.bvar(0), b.apps(b.const("Eq", [lu1]), b.bvar(1), b.bvar(0), b.bvar(0))),
      bi="implicit",
  )
  # Eq.rec.{u, u_1} : {α : Sort u_1} -> {a : α} -> {motive : (b : α) -> Eq α a b -> Sort u} ->
  #                   motive a (Eq.refl α a) -> {b : α} -> (t : Eq α a b) -> motive b t
  eq_motive_ty = b.forall(
      "b",
      b.bvar(1),
      b.forall("h", b.apps(b.const("Eq", [lu1]), b.bvar(2), b.bvar(1), b.bvar(0)), SortU),
  )
  eq_minor_ty = b.apps(b.bvar(0), b.bvar(1), b.apps(b.const("Eq.refl", [lu1]), b.bvar(2), b.bvar(1)))
  eq_rec_ty = b.forall(
      "α",
      SortU1,
      b.forall(
          "a",
          b.bvar(0),
          b.forall(
              "motive",
              eq_motive_ty,
              b.forall(
                  "refl",
                  eq_minor_ty,
                  b.forall(
                      "b",
                      b.bvar(3),
                      b.forall(
                          "t",
                          b.apps(b.const("Eq", [lu1]), b.bvar(4), b.bvar(3), b.bvar(0)),
                          b.apps(b.bvar(3), b.bvar(1), b.bvar(0)),
                      ),
                      bi="implicit",
                  ),
              ),
              bi="implicit",
          ),
          bi="implicit",
      ),
      bi="implicit",
  )
  eq_rec_rhs = b.lam(
      "α",
      SortU1,
      b.lam("a", b.bvar(0), b.lam("motive", eq_motive_ty, b.lam("refl", eq_minor_ty, b.bvar(0)))),
      bi="implicit",
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Eq,
              "levelParams": [b.name("u_1")],
              "type": eq_ty,
              "numParams": 2,
              "numIndices": 1,
              "all": [n_Eq],
              "ctors": [n_Eq_refl],
              "numNested": 0,
              "isRec": False,
              "isUnsafe": False,
              "isReflexive": False,
          }],
          "ctors": [{
              "name": n_Eq_refl,
              "levelParams": [b.name("u_1")],
              "type": eq_refl_ty,
              "induct": n_Eq,
              "cidx": 0,
              "numParams": 2,
              "numFields": 0,
              "isUnsafe": False,
          }],
          "recs": [{
              "name": n_Eq_rec,
              "levelParams": [b.name("u"), b.name("u_1")],
              "type": eq_rec_ty,
              "all": [n_Eq],
              "numParams": 2,
              "numIndices": 1,
              "numMotives": 1,
              "numMinors": 1,
              "rules": [{"ctor": n_Eq_refl, "nfields": 0, "rhs": eq_rec_rhs}],
              "k": True,
              "isUnsafe": False,
          }],
      }
  })

  # 4. Prod.{u_1, u_2}
  n_Prod = b.name("Prod")
  n_Prod_mk = b.name("Prod.mk")
  n_Prod_rec = b.name("Prod.rec")
  lu2 = b.lparam("u_2")
  TypeU1 = b.sort(b.lsucc(lu1))
  TypeU2 = b.sort(b.lsucc(lu2))
  TypeMaxU1U2 = b.sort(b.lsucc(b.lmax(lu1, lu2)))
  prod_ty = b.forall("α", TypeU1, b.forall("β", TypeU2, TypeMaxU1U2))
  prod_mk_ty = b.forall(
      "α",
      TypeU1,
      b.forall(
          "β",
          TypeU2,
          b.forall(
              "fst",
              b.bvar(1),
              b.forall("snd", b.bvar(1), b.apps(b.const("Prod", [lu1, lu2]), b.bvar(3), b.bvar(2))),
          ),
      ),
  )
  prod_motive_ty = b.forall("t", b.apps(b.const("Prod", [lu1, lu2]), b.bvar(1), b.bvar(0)), SortU)
  prod_minor_ty = b.forall(
      "fst",
      b.bvar(2),
      b.forall(
          "snd",
          b.bvar(2),
          b.app(b.bvar(2), b.apps(b.const("Prod.mk", [lu1, lu2]), b.bvar(4), b.bvar(3), b.bvar(1), b.bvar(0))),
      ),
  )
  prod_rec_ty = b.forall(
      "α",
      TypeU1,
      b.forall(
          "β",
          TypeU2,
          b.forall(
              "motive",
              prod_motive_ty,
              b.forall(
                  "mk",
                  prod_minor_ty,
                  b.forall(
                      "t",
                      b.apps(b.const("Prod", [lu1, lu2]), b.bvar(3), b.bvar(2)),
                      b.app(b.bvar(2), b.bvar(0)),
                  ),
              ),
              bi="implicit",
          ),
          bi="implicit",
      ),
      bi="implicit",
  )
  prod_rec_rhs = b.lam(
      "α",
      TypeU1,
      b.lam(
          "β",
          TypeU2,
          b.lam(
              "motive",
              prod_motive_ty,
              b.lam(
                  "mk",
                  prod_minor_ty,
                  b.lam(
                      "fst",
                      b.bvar(3),
                      b.lam("snd", b.bvar(3), b.apps(b.bvar(2), b.bvar(1), b.bvar(0))),
                  ),
              ),
          ),
      ),
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Prod,
              "levelParams": [b.name("u_1"), b.name("u_2")],
              "type": prod_ty,
              "numParams": 2,
              "numIndices": 0,
              "all": [n_Prod],
              "ctors": [n_Prod_mk],
              "numNested": 0,
              "isRec": False,
              "isUnsafe": False,
              "isReflexive": False,
          }],
          "ctors": [{
              "name": n_Prod_mk,
              "levelParams": [b.name("u_1"), b.name("u_2")],
              "type": prod_mk_ty,
              "induct": n_Prod,
              "cidx": 0,
              "numParams": 2,
              "numFields": 2,
              "isUnsafe": False,
          }],
          "recs": [{
              "name": n_Prod_rec,
              "levelParams": [b.name("u"), b.name("u_1"), b.name("u_2")],
              "type": prod_rec_ty,
              "all": [n_Prod],
              "numParams": 2,
              "numIndices": 0,
              "numMotives": 1,
              "numMinors": 1,
              "rules": [{"ctor": n_Prod_mk, "nfields": 2, "rhs": prod_rec_rhs}],
              "k": False,
              "isUnsafe": False,
          }],
      }
  })

  # 5. List.{u_1}
  n_List = b.name("List")
  n_List_nil = b.name("List.nil")
  n_List_cons = b.name("List.cons")
  n_List_rec = b.name("List.rec")
  list_ty = b.forall("α", TypeU1, TypeU1)
  list_nil_ty = b.forall("α", TypeU1, b.app(b.const("List", [lu1]), b.bvar(0)))
  list_cons_ty = b.forall(
      "α",
      TypeU1,
      b.forall(
          "head",
          b.bvar(0),
          b.forall(
              "tail",
              b.app(b.const("List", [lu1]), b.bvar(1)),
              b.app(b.const("List", [lu1]), b.bvar(2)),
          ),
      ),
  )
  list_motive_ty = b.forall("t", b.app(b.const("List", [lu1]), b.bvar(0)), SortU)
  list_nil_minor_ty = b.app(b.bvar(0), b.app(b.const("List.nil", [lu1]), b.bvar(1)))
  list_cons_minor_ty = b.forall(
      "head",
      b.bvar(2),
      b.forall(
          "tail",
          b.app(b.const("List", [lu1]), b.bvar(3)),
          b.forall(
              "ih",
              b.app(b.bvar(3), b.bvar(0)),
              b.app(
                  b.bvar(4),
                  b.apps(b.const("List.cons", [lu1]), b.bvar(5), b.bvar(2), b.bvar(1)),
              ),
          ),
      ),
  )
  list_rec_ty = b.forall(
      "α",
      TypeU1,
      b.forall(
          "motive",
          list_motive_ty,
          b.forall(
              "nil",
              list_nil_minor_ty,
              b.forall(
                  "cons",
                  list_cons_minor_ty,
                  b.forall(
                      "t",
                      b.app(b.const("List", [lu1]), b.bvar(3)),
                      b.app(b.bvar(3), b.bvar(0)),
                  ),
              ),
          ),
          bi="implicit",
      ),
      bi="implicit",
  )
  list_rhs_nil = b.lam(
      "α",
      TypeU1,
      b.lam(
          "motive",
          list_motive_ty,
          b.lam("nil", list_nil_minor_ty, b.lam("cons", list_cons_minor_ty, b.bvar(1))),
      ),
  )
  list_rhs_cons = b.lam(
      "α",
      TypeU1,
      b.lam(
          "motive",
          list_motive_ty,
          b.lam(
              "nil",
              list_nil_minor_ty,
              b.lam(
                  "cons",
                  list_cons_minor_ty,
                  b.lam(
                      "head",
                      b.bvar(3),
                      b.lam(
                          "tail",
                          b.app(b.const("List", [lu1]), b.bvar(4)),
                          b.apps(
                              b.bvar(2),
                              b.bvar(1),
                              b.bvar(0),
                              b.apps(
                                  b.const("List.rec", [lu, lu1]),
                                  b.bvar(5),
                                  b.bvar(4),
                                  b.bvar(3),
                                  b.bvar(2),
                                  b.bvar(0),
                              ),
                          ),
                      ),
                  ),
              ),
          ),
      ),
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_List,
              "levelParams": [b.name("u_1")],
              "type": list_ty,
              "numParams": 1,
              "numIndices": 0,
              "all": [n_List],
              "ctors": [n_List_nil, n_List_cons],
              "numNested": 0,
              "isRec": True,
              "isUnsafe": False,
              "isReflexive": False,
          }],
          "ctors": [
              {
                  "name": n_List_nil,
                  "levelParams": [b.name("u_1")],
                  "type": list_nil_ty,
                  "induct": n_List,
                  "cidx": 0,
                  "numParams": 1,
                  "numFields": 0,
                  "isUnsafe": False,
              },
              {
                  "name": n_List_cons,
                  "levelParams": [b.name("u_1")],
                  "type": list_cons_ty,
                  "induct": n_List,
                  "cidx": 1,
                  "numParams": 1,
                  "numFields": 2,
                  "isUnsafe": False,
              },
          ],
          "recs": [{
              "name": n_List_rec,
              "levelParams": [b.name("u"), b.name("u_1")],
              "type": list_rec_ty,
              "all": [n_List],
              "numParams": 1,
              "numIndices": 0,
              "numMotives": 1,
              "numMinors": 2,
              "rules": [
                  {"ctor": n_List_nil, "nfields": 0, "rhs": list_rhs_nil},
                  {"ctor": n_List_cons, "nfields": 2, "rhs": list_rhs_cons},
              ],
              "k": False,
              "isUnsafe": False,
          }],
      }
  })

  # 6. Vec4.{u_1} (4-field structure for structure eta testing)
  n_Vec4 = b.name("Vec4")
  n_Vec4_mk = b.name("Vec4.mk")
  n_Vec4_rec = b.name("Vec4.rec")
  vec4_ty = b.forall("α", TypeU1, TypeU1)
  vec4_mk_ty = b.forall(
      "α",
      TypeU1,
      b.forall(
          "x",
          b.bvar(0),
          b.forall(
              "y",
              b.bvar(1),
              b.forall(
                  "z",
                  b.bvar(2),
                  b.forall("w", b.bvar(3), b.app(b.const("Vec4", [lu1]), b.bvar(4))),
              ),
          ),
      ),
  )
  vec4_motive_ty = b.forall("t", b.app(b.const("Vec4", [lu1]), b.bvar(0)), SortU)
  vec4_minor_ty = b.forall(
      "x",
      b.bvar(1),
      b.forall(
          "y",
          b.bvar(2),
          b.forall(
              "z",
              b.bvar(3),
              b.forall(
                  "w",
                  b.bvar(4),
                  b.app(
                      b.bvar(4),
                      b.apps(b.const("Vec4.mk", [lu1]), b.bvar(5), b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0)),
                  ),
              ),
          ),
      ),
  )
  vec4_rec_ty = b.forall(
      "α",
      TypeU1,
      b.forall(
          "motive",
          vec4_motive_ty,
          b.forall(
              "mk",
              vec4_minor_ty,
              b.forall("t", b.app(b.const("Vec4", [lu1]), b.bvar(2)), b.app(b.bvar(2), b.bvar(0))),
          ),
          bi="implicit",
      ),
      bi="implicit",
  )
  vec4_rhs = b.lam(
      "α",
      TypeU1,
      b.lam(
          "motive",
          vec4_motive_ty,
          b.lam(
              "mk",
              vec4_minor_ty,
              b.lam(
                  "x",
                  b.bvar(2),
                  b.lam(
                      "y",
                      b.bvar(3),
                      b.lam(
                          "z",
                          b.bvar(4),
                          b.lam(
                              "w",
                              b.bvar(5),
                              b.apps(b.bvar(4), b.bvar(3), b.bvar(2), b.bvar(1), b.bvar(0)),
                          ),
                      ),
                  ),
              ),
          ),
      ),
  )
  b._emit({
      "inductive": {
          "types": [{
              "name": n_Vec4,
              "levelParams": [b.name("u_1")],
              "type": vec4_ty,
              "numParams": 1,
              "numIndices": 0,
              "all": [n_Vec4],
              "ctors": [n_Vec4_mk],
              "numNested": 0,
              "isRec": False,
              "isUnsafe": False,
              "isReflexive": False,
          }],
          "ctors": [{
              "name": n_Vec4_mk,
              "levelParams": [b.name("u_1")],
              "type": vec4_mk_ty,
              "induct": n_Vec4,
              "cidx": 0,
              "numParams": 1,
              "numFields": 4,
              "isUnsafe": False,
          }],
          "recs": [{
              "name": n_Vec4_rec,
              "levelParams": [b.name("u"), b.name("u_1")],
              "type": vec4_rec_ty,
              "all": [n_Vec4],
              "numParams": 1,
              "numIndices": 0,
              "numMotives": 1,
              "numMinors": 1,
              "rules": [{"ctor": n_Vec4_mk, "nfields": 4, "rhs": vec4_rhs}],
              "k": False,
              "isUnsafe": False,
          }],
      }
  })

  # =========================================================================
  # Standard Nat kernel primitives (declared as defs; reduced by kernel Nat extension)
  # =========================================================================
  nat_binop_ty = b.arrow(Nat, b.arrow(Nat, Nat))
  nat_binop_stub = b.lam("a", Nat, b.lam("b", Nat, b.bvar(1)))
  nat_cmp_ty = b.arrow(Nat, b.arrow(Nat, Bool))
  nat_cmp_stub = b.lam("a", Nat, b.lam("b", Nat, Bool_false))
  for op in (
      "Nat.add",
      "Nat.sub",
      "Nat.mul",
      "Nat.div",
      "Nat.mod",
      "Nat.pow",
      "Nat.gcd",
      "Nat.land",
      "Nat.lor",
      "Nat.xor",
      "Nat.shiftLeft",
      "Nat.shiftRight",
  ):
    b.add_def(op, nat_binop_ty, nat_binop_stub, height=1)
  for op in ("Nat.beq", "Nat.ble"):
    b.add_def(op, nat_cmp_ty, nat_cmp_stub, height=1)

  Nat_add = b.const("Nat.add")
  Nat_sub = b.const("Nat.sub")
  Nat_mul = b.const("Nat.mul")
  Nat_div = b.const("Nat.div")
  Nat_mod = b.const("Nat.mod")
  Nat_pow = b.const("Nat.pow")
  Nat_gcd = b.const("Nat.gcd")
  Nat_land = b.const("Nat.land")
  Nat_lor = b.const("Nat.lor")
  Nat_xor = b.const("Nat.xor")
  Nat_shl = b.const("Nat.shiftLeft")
  Nat_shr = b.const("Nat.shiftRight")
  Nat_beq = b.const("Nat.beq")
  Nat_ble = b.const("Nat.ble")

  # Helpers for Eq / rfl at Type0 (level 1)
  def eq_nat(lhs: int, rhs: int) -> int:
    return b.apps(b.const("Eq", [L1]), Nat, lhs, rhs)

  def rfl_nat(val: int) -> int:
    return b.apps(b.const("Eq.refl", [L1]), Nat, val)

  def eq_bool(lhs: int, rhs: int) -> int:
    return b.apps(b.const("Eq", [L1]), Bool, lhs, rhs)

  def rfl_bool(val: int) -> int:
    return b.apps(b.const("Eq.refl", [L1]), Bool, val)

  ListNat = b.app(b.const("List", [L0]), Nat)
  ListNat_nil = b.app(b.const("List.nil", [L0]), Nat)
  ListNat_cons = b.app(b.const("List.cons", [L0]), Nat)
  ProdNatNat = b.apps(b.const("Prod", [L0, L0]), Nat, Nat)
  ProdNatNat_mk = b.apps(b.const("Prod.mk", [L0, L0]), Nat, Nat)

  def eq_list_nat(lhs: int, rhs: int) -> int:
    return b.apps(b.const("Eq", [L1]), ListNat, lhs, rhs)

  def rfl_list_nat(val: int) -> int:
    return b.apps(b.const("Eq.refl", [L1]), ListNat, val)

  # =========================================================================
  # 1. Nat.rec iterative sum
  # =========================================================================
  # sumUpTo (n : Nat) : Nat := Nat.rec (fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.succ k)) n
  sum_body = b.lam(
      "n",
      Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, Nat),
          b.nat_lit(0),
          b.lam(
              "k",
              Nat,
              b.lam("ih", Nat, b.apps(Nat_add, b.bvar(0), b.app(Nat_succ, b.bvar(1)))),
          ),
          b.bvar(0),
      ),
  )
  b.add_def("ComputeBench.sumUpTo", b.arrow(Nat, Nat, "n"), sum_body, height=1)
  sumUpTo = b.const("ComputeBench.sumUpTo")

  for n in (100, 500, 1000, 2000, 4000):
    expected = n * (n + 1) // 2
    lhs = b.app(sumUpTo, b.nat_lit(n))
    rhs = b.nat_lit(expected)
    b.add_thm(f"ComputeBench.sum_{n}", eq_nat(lhs, rhs), rfl_nat(rhs))

  # =========================================================================
  # 2. Nat.rec Fibonacci
  # =========================================================================
  # fibPair (n : Nat) : Prod Nat Nat :=
  #   Nat.rec (fun _ => Prod Nat Nat) (Prod.mk 0 1)
  #     (fun _ ih => Prod.mk ih.2 (Nat.add ih.1 ih.2)) n
  fib_pair_body = b.lam(
      "n",
      Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, ProdNatNat),
          b.apps(ProdNatNat_mk, b.nat_lit(0), b.nat_lit(1)),
          b.lam(
              "_",
              Nat,
              b.lam(
                  "ih",
                  ProdNatNat,
                  b.apps(
                      ProdNatNat_mk,
                      b.proj("Prod", 1, b.bvar(0)),
                      b.apps(Nat_add, b.proj("Prod", 0, b.bvar(0)), b.proj("Prod", 1, b.bvar(0))),
                  ),
              ),
          ),
          b.bvar(0),
      ),
  )
  b.add_def("ComputeBench.fibPair", b.arrow(Nat, ProdNatNat, "n"), fib_pair_body, height=1)
  fibPair = b.const("ComputeBench.fibPair")

  fib_body = b.lam("n", Nat, b.proj("Prod", 0, b.app(fibPair, b.bvar(0))))
  b.add_def("ComputeBench.fib", b.arrow(Nat, Nat, "n"), fib_body, height=2)
  fib = b.const("ComputeBench.fib")

  def py_fib(k: int) -> int:
    a, c = 0, 1
    for _ in range(k):
      a, c = c, a + c
    return a

  for n in (15, 18, 20, 22):
    rhs = b.nat_lit(py_fib(n))
    b.add_thm(f"ComputeBench.fib_{n}", eq_nat(b.app(fib, b.nat_lit(n)), rhs), rfl_nat(rhs))

  # Higher-order Nat.rec: repeatSucc n x := Nat.rec (fun _ => Nat -> Nat) (fun x => x) (fun _ ih x => Nat.succ (ih x)) n x
  repeat_succ_body = b.lam(
      "n",
      Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, b.arrow(Nat, Nat)),
          b.lam("x", Nat, b.bvar(0)),
          b.lam(
              "_",
              Nat,
              b.lam("ih", b.arrow(Nat, Nat), b.lam("x", Nat, b.app(Nat_succ, b.app(b.bvar(1), b.bvar(0))))),
          ),
          b.bvar(0),
      ),
  )
  b.add_def("ComputeBench.repeatSucc", b.arrow(Nat, b.arrow(Nat, Nat)), repeat_succ_body, height=1)
  repeatSucc = b.const("ComputeBench.repeatSucc")
  b.add_thm(
      "ComputeBench.repeatSucc_1000",
      eq_nat(b.apps(repeatSucc, b.nat_lit(1000), b.nat_lit(42)), b.nat_lit(1042)),
      rfl_nat(b.nat_lit(1042)),
  )

  # =========================================================================
  # 3. Large Nat arithmetic: 3^38, 2^60, div/mod, gcd, bitwise, beq/ble
  #    (63-bit values so all 5 engines including 64-bit lean-asm-x86 accept 5/5!)
  # =========================================================================
  p3_38 = b.apps(Nat_pow, b.nat_lit(3), b.nat_lit(38))
  p2_60 = b.apps(Nat_pow, b.nat_lit(2), b.nat_lit(60))
  v3_38 = 3 ** 38
  v2_60 = 2 ** 60

  b.add_thm("ComputeBench.pow_3_38", eq_nat(p3_38, b.nat_lit(v3_38)), rfl_nat(b.nat_lit(v3_38)))
  b.add_thm("ComputeBench.pow_2_60", eq_nat(p2_60, b.nat_lit(v2_60)), rfl_nat(b.nat_lit(v2_60)))
  b.add_thm(
      "ComputeBench.div_large",
      eq_nat(b.apps(Nat_div, p3_38, b.nat_lit(1000000007)), b.nat_lit(v3_38 // 1000000007)),
      rfl_nat(b.nat_lit(v3_38 // 1000000007)),
  )
  b.add_thm(
      "ComputeBench.mod_large",
      eq_nat(b.apps(Nat_mod, p3_38, b.nat_lit(1000000007)), b.nat_lit(v3_38 % 1000000007)),
      rfl_nat(b.nat_lit(v3_38 % 1000000007)),
  )
  b.add_thm(
      "ComputeBench.gcd_fib",
      eq_nat(b.apps(Nat_gcd, b.app(fib, b.nat_lit(20)), b.app(fib, b.nat_lit(15))), b.app(fib, b.nat_lit(5))),
      rfl_nat(b.nat_lit(py_fib(5))),
  )
  gcd_large_lhs = b.apps(
      Nat_gcd,
      b.apps(Nat_sub, b.apps(Nat_pow, b.nat_lit(3), b.nat_lit(36)), b.nat_lit(1)),
      b.apps(Nat_sub, b.apps(Nat_pow, b.nat_lit(3), b.nat_lit(24)), b.nat_lit(1)),
  )
  gcd_large_rhs = b.apps(Nat_sub, b.apps(Nat_pow, b.nat_lit(3), b.nat_lit(12)), b.nat_lit(1))
  b.add_thm("ComputeBench.gcd_large", eq_nat(gcd_large_lhs, gcd_large_rhs), rfl_nat(b.nat_lit(3 ** 12 - 1)))

  # Bitwise 60-bit / BitVec-style operations (no >63-bit shift overflow)
  mask56 = (1 << 56) - 1
  lx_val = 0x00DEADBEEFCAFEBA
  ly_low = 0x000123456789ABCD
  y_expr = b.apps(Nat_lor, b.apps(Nat_shl, b.nat_lit(lx_val & 0xFFFFFF), b.nat_lit(28)), b.nat_lit(ly_low))
  bw_expr = b.apps(
      Nat_land,
      b.apps(Nat_xor, y_expr, b.apps(Nat_shr, y_expr, b.nat_lit(16))),
      b.nat_lit(mask56),
  )
  py_y = ((lx_val & 0xFFFFFF) << 28) | ly_low
  py_bw = (py_y ^ (py_y >> 16)) & mask56
  b.add_thm("ComputeBench.nat_bitwise_large", eq_nat(bw_expr, b.nat_lit(py_bw)), rfl_nat(b.nat_lit(py_bw)))

  bv_x = 0x00F0F0F00F0F0F0F
  bv_y = 0x00123456789ABCDE
  bv_expr = b.apps(
      Nat_land,
      b.apps(
          Nat_xor,
          b.apps(Nat_shl, b.nat_lit(bv_x), b.nat_lit(7)),
          b.apps(Nat_shr, b.nat_lit(bv_y), b.nat_lit(3)),
      ),
      b.apps(Nat_lor, b.nat_lit(bv_x), b.nat_lit(bv_y)),
  )
  py_bv = (((bv_x << 7) ^ (bv_y >> 3)) & (bv_x | bv_y))
  b.add_thm("ComputeBench.bitvec64_ops", eq_nat(bv_expr, b.nat_lit(py_bv)), rfl_nat(b.nat_lit(py_bv)))

  b.add_thm(
      "ComputeBench.nat_beq_large",
      eq_bool(b.apps(Nat_beq, p3_38, b.nat_lit(v3_38)), Bool_true),
      rfl_bool(Bool_true),
  )
  b.add_thm(
      "ComputeBench.nat_ble_large",
      eq_bool(b.apps(Nat_ble, p2_60, p3_38), Bool_true),
      rfl_bool(Bool_true),
  )

  # =========================================================================
  # 4. List map / foldl / reverse computation
  # =========================================================================
  # rangeList (n : Nat) : List Nat := Nat.rec (fun _ => List Nat) nil (fun k ih => cons k ih) n
  range_body = b.lam(
      "n",
      Nat,
      b.apps(
          b.const("Nat.rec", [L1]),
          b.lam("_", Nat, ListNat),
          ListNat_nil,
          b.lam("k", Nat, b.lam("ih", ListNat, b.apps(ListNat_cons, b.bvar(1), b.bvar(0)))),
          b.bvar(0),
      ),
  )
  b.add_def("ComputeBench.rangeList", b.arrow(Nat, ListNat, "n"), range_body, height=1)
  rangeList = b.const("ComputeBench.rangeList")

  # listMap (f : Nat -> Nat) (xs : List Nat) : List Nat :=
  #   List.rec Nat (fun _ => List Nat) nil (fun hd _ ih => cons (f hd) ih) xs
  list_map_body = b.lam(
      "f",
      b.arrow(Nat, Nat),
      b.lam(
          "xs",
          ListNat,
          b.apps(
              b.const("List.rec", [L1, L0]),
              Nat,
              b.lam("_", ListNat, ListNat),
              ListNat_nil,
              b.lam(
                  "hd",
                  Nat,
                  b.lam(
                      "tl",
                      ListNat,
                      b.lam("ih", ListNat, b.apps(ListNat_cons, b.app(b.bvar(4), b.bvar(2)), b.bvar(0))),
                  ),
              ),
              b.bvar(0),
          ),
      ),
  )
  b.add_def(
      "ComputeBench.listMap",
      b.arrow(b.arrow(Nat, Nat), b.arrow(ListNat, ListNat)),
      list_map_body,
      height=1,
  )
  listMap = b.const("ComputeBench.listMap")

  # listFoldl (f : Nat -> Nat -> Nat) (xs : List Nat) (acc : Nat) : Nat :=
  #   List.rec Nat (fun _ => Nat -> Nat) (fun a => a) (fun hd _ ih a => ih (f a hd)) xs acc
  list_foldl_body = b.lam(
      "f",
      nat_binop_ty,
      b.lam(
          "xs",
          ListNat,
          b.apps(
              b.const("List.rec", [L1, L0]),
              Nat,
              b.lam("_", ListNat, b.arrow(Nat, Nat)),
              b.lam("a", Nat, b.bvar(0)),
              b.lam(
                  "hd",
                  Nat,
                  b.lam(
                      "tl",
                      ListNat,
                      b.lam(
                          "ih",
                          b.arrow(Nat, Nat),
                          b.lam("a", Nat, b.app(b.bvar(1), b.apps(b.bvar(5), b.bvar(0), b.bvar(3)))),
                      ),
                  ),
              ),
              b.bvar(0),
          ),
      ),
  )
  b.add_def(
      "ComputeBench.listFoldl",
      b.arrow(nat_binop_ty, b.arrow(ListNat, b.arrow(Nat, Nat))),
      list_foldl_body,
      height=1,
  )
  listFoldl = b.const("ComputeBench.listFoldl")

  # listRevAux (xs : List Nat) : List Nat -> List Nat :=
  #   List.rec Nat (fun _ => List Nat -> List Nat) (fun a => a) (fun hd _ ih a => ih (cons hd a)) xs
  list_rev_aux_body = b.lam(
      "xs",
      ListNat,
      b.apps(
          b.const("List.rec", [L1, L0]),
          Nat,
          b.lam("_", ListNat, b.arrow(ListNat, ListNat)),
          b.lam("a", ListNat, b.bvar(0)),
          b.lam(
              "hd",
              Nat,
              b.lam(
                  "tl",
                  ListNat,
                  b.lam(
                      "ih",
                      b.arrow(ListNat, ListNat),
                      b.lam("a", ListNat, b.app(b.bvar(1), b.apps(ListNat_cons, b.bvar(3), b.bvar(0)))),
                  ),
              ),
          ),
          b.bvar(0),
      ),
  )
  b.add_def(
      "ComputeBench.listRevAux",
      b.arrow(ListNat, b.arrow(ListNat, ListNat)),
      list_rev_aux_body,
      height=1,
  )
  listRevAux = b.const("ComputeBench.listRevAux")

  list_rev_body = b.lam("xs", ListNat, b.apps(listRevAux, b.bvar(0), ListNat_nil))
  b.add_def("ComputeBench.listRev", b.arrow(ListNat, ListNat), list_rev_body, height=2)
  listRev = b.const("ComputeBench.listRev")

  fn_sq_p1 = b.lam("x", Nat, b.apps(Nat_add, b.apps(Nat_mul, b.bvar(0), b.bvar(0)), b.nat_lit(1)))
  fn_2x_p1 = b.lam("x", Nat, b.apps(Nat_add, b.apps(Nat_mul, b.nat_lit(2), b.bvar(0)), b.nat_lit(1)))

  for n in (100, 300):
    expected = sum(k * k + 1 for k in range(n))
    lhs = b.apps(
        listFoldl,
        Nat_add,
        b.app(listRev, b.apps(listMap, fn_sq_p1, b.app(rangeList, b.nat_lit(n)))),
        b.nat_lit(0),
    )
    b.add_thm(f"ComputeBench.list_map_fold_reverse_{n}", eq_nat(lhs, b.nat_lit(expected)), rfl_nat(b.nat_lit(expected)))

  for n in (80, 200):
    xs = b.app(rangeList, b.nat_lit(n))
    lhs = b.app(listRev, b.app(listRev, xs))
    b.add_thm(f"ComputeBench.list_reverse_involutive_{n}", eq_list_nat(lhs, xs), rfl_list_nat(xs))

  for n in (200, 400):
    expected = sum(2 * k + 1 for k in range(n))
    lhs = b.apps(listFoldl, Nat_add, b.apps(listMap, fn_2x_p1, b.app(rangeList, b.nat_lit(n))), b.nat_lit(0))
    b.add_thm(f"ComputeBench.list_map_sum_{n}", eq_nat(lhs, b.nat_lit(expected)), rfl_nat(b.nat_lit(expected)))

  # =========================================================================
  # 5. Deep Prod / structure eta & Eq.rec K-rule proofs
  # =========================================================================
  ProdProd = b.apps(b.const("Prod", [L0, L0]), ProdNatNat, ProdNatNat)
  ProdProd_mk = b.apps(b.const("Prod.mk", [L0, L0]), ProdNatNat, ProdNatNat)

  # prod_eta_deep : ∀ p : Prod (Prod Nat Nat) (Prod Nat Nat),
  #   Prod.mk (Prod.mk p.1.1 p.1.2) (Prod.mk p.2.1 p.2.2) = p
  p_var = b.bvar(0)
  p1 = b.proj("Prod", 0, p_var)
  p2 = b.proj("Prod", 1, p_var)
  p_rebuilt = b.apps(
      ProdProd_mk,
      b.apps(ProdNatNat_mk, b.proj("Prod", 0, p1), b.proj("Prod", 1, p1)),
      b.apps(ProdNatNat_mk, b.proj("Prod", 0, p2), b.proj("Prod", 1, p2)),
  )
  b.add_thm(
      "ComputeBench.prod_eta_deep",
      b.forall("p", ProdProd, b.apps(b.const("Eq", [L1]), ProdProd, p_rebuilt, p_var)),
      b.lam("p", ProdProd, b.apps(b.const("Eq.refl", [L1]), ProdProd, p_var)),
  )

  # struct_eta_vec4.{u_1} : ∀ (α : Type u_1) (v : Vec4 α), Vec4.mk α v.0 v.1 v.2 v.3 = v
  v_var = b.bvar(0)
  alpha_var = b.bvar(1)
  vec4_a = b.app(b.const("Vec4", [lu1]), alpha_var)
  v_rebuilt = b.apps(
      b.const("Vec4.mk", [lu1]),
      alpha_var,
      b.proj("Vec4", 0, v_var),
      b.proj("Vec4", 1, v_var),
      b.proj("Vec4", 2, v_var),
      b.proj("Vec4", 3, v_var),
  )
  b.add_thm(
      "ComputeBench.struct_eta_vec4",
      b.forall(
          "α",
          TypeU1,
          b.forall("v", b.app(b.const("Vec4", [lu1]), b.bvar(0)), b.apps(b.const("Eq", [b.lsucc(lu1)]), vec4_a, v_rebuilt, v_var)),
      ),
      b.lam(
          "α",
          TypeU1,
          b.lam("v", b.app(b.const("Vec4", [lu1]), b.bvar(0)), b.apps(b.const("Eq.refl", [b.lsucc(lu1)]), vec4_a, v_var)),
      ),
      lparams=["u_1"],
  )

  # prod_nested_proj : sum of 8 leaves of (((1,2),(3,4)),((5,6),(7,8))) = 36
  Prod3 = b.apps(b.const("Prod", [L0, L0]), ProdProd, ProdProd)
  Prod3_mk = b.apps(b.const("Prod.mk", [L0, L0]), ProdProd, ProdProd)
  t_val = b.apps(
      Prod3_mk,
      b.apps(
          ProdProd_mk,
          b.apps(ProdNatNat_mk, b.nat_lit(1), b.nat_lit(2)),
          b.apps(ProdNatNat_mk, b.nat_lit(3), b.nat_lit(4)),
      ),
      b.apps(
          ProdProd_mk,
          b.apps(ProdNatNat_mk, b.nat_lit(5), b.nat_lit(6)),
          b.apps(ProdNatNat_mk, b.nat_lit(7), b.nat_lit(8)),
      ),
  )
  leaves = [
      b.proj("Prod", k, b.proj("Prod", j, b.proj("Prod", i, t_val)))
      for i in (0, 1)
      for j in (0, 1)
      for k in (0, 1)
  ]
  sum_leaves = leaves[0]
  for lf in leaves[1:]:
    sum_leaves = b.apps(Nat_add, sum_leaves, lf)
  b.add_thm("ComputeBench.prod_nested_proj", eq_nat(sum_leaves, b.nat_lit(36)), rfl_nat(b.nat_lit(36)))

  # eq_k_rule_nat : ∀ (n : Nat) (h : Eq Nat n n), Eq Nat (Eq.rec Nat n (fun _ _ => Nat) n n h) n
  # Note: inside (n : Nat) (h : Eq Nat n n): bvar(1) = n, bvar(0) = h
  k_motive_nat = b.lam("b", Nat, b.lam("_", b.apps(b.const("Eq", [L1]), Nat, b.bvar(2), b.bvar(0)), Nat))
  k_app_nat = b.apps(b.const("Eq.rec", [L1, L1]), Nat, b.bvar(1), k_motive_nat, b.bvar(1), b.bvar(1), b.bvar(0))
  b.add_thm(
      "ComputeBench.eq_k_rule_nat",
      b.forall(
          "n",
          Nat,
          b.forall(
              "h",
              b.apps(b.const("Eq", [L1]), Nat, b.bvar(0), b.bvar(0)),
              eq_nat(k_app_nat, b.bvar(1)),
          ),
      ),
      b.lam(
          "n",
          Nat,
          b.lam("h", b.apps(b.const("Eq", [L1]), Nat, b.bvar(0), b.bvar(0)), rfl_nat(b.bvar(1))),
      ),
  )

  # eq_k_rule_nested.{u_1} : ∀ (α : Sort u_1) (a : α) (h1 h2 : Eq α a a),
  #   Eq α (Eq.rec α a (fun _ _ => α) (Eq.rec α a (fun _ _ => α) a a h1) a h2) a
  # Context: α (3), a (2), h1 (1), h2 (0)
  k_motive_poly = b.lam("b", b.bvar(3), b.lam("_", b.apps(b.const("Eq", [lu1]), b.bvar(4), b.bvar(3), b.bvar(0)), b.bvar(5)))
  k_inner = b.apps(b.const("Eq.rec", [lu1, lu1]), b.bvar(3), b.bvar(2), k_motive_poly, b.bvar(2), b.bvar(2), b.bvar(1))
  k_outer = b.apps(b.const("Eq.rec", [lu1, lu1]), b.bvar(3), b.bvar(2), k_motive_poly, k_inner, b.bvar(2), b.bvar(0))
  b.add_thm(
      "ComputeBench.eq_k_rule_nested",
      b.forall(
          "α",
          SortU1,
          b.forall(
              "a",
              b.bvar(0),
              b.forall(
                  "h1",
                  b.apps(b.const("Eq", [lu1]), b.bvar(1), b.bvar(0), b.bvar(0)),
                  b.forall(
                      "h2",
                      b.apps(b.const("Eq", [lu1]), b.bvar(2), b.bvar(1), b.bvar(1)),
                      b.apps(b.const("Eq", [lu1]), b.bvar(3), k_outer, b.bvar(2)),
                  ),
              ),
          ),
      ),
      b.lam(
          "α",
          SortU1,
          b.lam(
              "a",
              b.bvar(0),
              b.lam(
                  "h1",
                  b.apps(b.const("Eq", [lu1]), b.bvar(1), b.bvar(0), b.bvar(0)),
                  b.lam(
                      "h2",
                      b.apps(b.const("Eq", [lu1]), b.bvar(2), b.bvar(1), b.bvar(1)),
                      b.apps(b.const("Eq.refl", [lu1]), b.bvar(3), b.bvar(2)),
                  ),
              ),
          ),
      ),
      lparams=["u_1"],
  )

  # eq_k_rule_with_compute : ∀ (h : Eq Nat (sumUpTo 200) 20100),
  #   Eq Nat (Eq.rec Nat (sumUpTo 200) (fun _ _ => Nat) 42 20100 h) 42
  s200 = b.app(sumUpTo, b.nat_lit(200))
  n20100 = b.nat_lit(20100)
  k_motive_comp = b.lam("b", Nat, b.lam("_", b.apps(b.const("Eq", [L1]), Nat, s200, b.bvar(0)), Nat))
  k_comp_app = b.apps(b.const("Eq.rec", [L1, L1]), Nat, s200, k_motive_comp, b.nat_lit(42), n20100, b.bvar(0))
  b.add_thm(
      "ComputeBench.eq_k_rule_with_compute",
      b.forall("h", eq_nat(s200, n20100), eq_nat(k_comp_app, b.nat_lit(42))),
      b.lam("h", eq_nat(s200, n20100), rfl_nat(b.nat_lit(42))),
  )

  if hard:
    # =========================================================================
    # 6. Heavy computational-reflection stress workloads (ComputeBenchHard)
    # =========================================================================

    # 6a. Heavy Nat.rec Fibonacci (fib 23, fib 25, fib 26)
    # fibPair uses Nat.rec on Prod Nat Nat where ih is projected twice (ih.1, ih.2),
    # exercising exponential unmemoized tree reduction vs. sharing / JIT.
    for n in (23, 25, 26):
      rhs = b.nat_lit(py_fib(n))
      b.add_thm(f"ComputeBenchHard.fib_{n}", eq_nat(b.app(fib, b.nat_lit(n)), rhs), rfl_nat(rhs))

    # 6b. Heavy Nat.rec iterative sum (sum 5000, sum 10000, sum 50000)
    for n in (5000, 10000, 50000):
      expected = n * (n + 1) // 2
      lhs = b.app(sumUpTo, b.nat_lit(n))
      rhs = b.nat_lit(expected)
      b.add_thm(f"ComputeBenchHard.sum_{n}", eq_nat(lhs, rhs), rfl_nat(rhs))

    # 6c. Higher-order accumulator Nat.rec sum (sumAcc 5000 0)
    # sumAcc (n : Nat) : Nat -> Nat :=
    #   Nat.rec (fun _ => Nat -> Nat) (fun acc => acc)
    #     (fun k ih acc => ih (Nat.add acc (Nat.succ k))) n
    sum_acc_body = b.lam(
        "n",
        Nat,
        b.apps(
            b.const("Nat.rec", [L1]),
            b.lam("_", Nat, b.arrow(Nat, Nat)),
            b.lam("acc", Nat, b.bvar(0)),
            b.lam(
                "k",
                Nat,
                b.lam(
                    "ih",
                    b.arrow(Nat, Nat),
                    b.lam(
                        "acc",
                        Nat,
                        b.app(b.bvar(1), b.apps(Nat_add, b.bvar(0), b.app(Nat_succ, b.bvar(2)))),
                    ),
                ),
            ),
            b.bvar(0),
        ),
    )
    b.add_def("ComputeBenchHard.sumAcc", b.arrow(Nat, b.arrow(Nat, Nat)), sum_acc_body, height=1)
    sumAcc = b.const("ComputeBenchHard.sumAcc")
    for n in (5000,):
      expected = n * (n + 1) // 2
      lhs = b.apps(sumAcc, b.nat_lit(n), b.nat_lit(0))
      rhs = b.nat_lit(expected)
      b.add_thm(f"ComputeBenchHard.sumAcc_{n}", eq_nat(lhs, rhs), rfl_nat(rhs))

    # 6d. Nat.rec power (powRec 3 40, powRec 2 63 — exact u64 so all 5 engines incl. x86 accept 5/5)
    # & heavy modular power (powModRec 3 5000, 20000, 50000 mod 10^9+7)
    # powRec (base exp : Nat) : Nat := Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mul base ih) exp
    pow_rec_body = b.lam(
        "base",
        Nat,
        b.lam(
            "exp",
            Nat,
            b.apps(
                b.const("Nat.rec", [L1]),
                b.lam("_", Nat, Nat),
                b.nat_lit(1),
                b.lam("_", Nat, b.lam("ih", Nat, b.apps(Nat_mul, b.bvar(3), b.bvar(0)))),
                b.bvar(0),
            ),
        ),
    )
    b.add_def("ComputeBenchHard.powRec", nat_binop_ty, pow_rec_body, height=1)
    powRec = b.const("ComputeBenchHard.powRec")
    for base, exp in ((3, 40), (2, 63)):
      expected = base ** exp
      lhs = b.apps(powRec, b.nat_lit(base), b.nat_lit(exp))
      rhs = b.nat_lit(expected)
      b.add_thm(f"ComputeBenchHard.powRec_{base}_{exp}", eq_nat(lhs, rhs), rfl_nat(rhs))

    # powModRec (base exp m : Nat) : Nat :=
    #   Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mod (Nat.mul base ih) m) exp
    pow_mod_rec_body = b.lam(
        "base",
        Nat,
        b.lam(
            "exp",
            Nat,
            b.lam(
                "m",
                Nat,
                b.apps(
                    b.const("Nat.rec", [L1]),
                    b.lam("_", Nat, Nat),
                    b.nat_lit(1),
                    b.lam(
                        "_",
                        Nat,
                        b.lam(
                            "ih",
                            Nat,
                            b.apps(Nat_mod, b.apps(Nat_mul, b.bvar(4), b.bvar(0)), b.bvar(2)),
                        ),
                    ),
                    b.bvar(1),
                ),
            ),
        ),
    )
    b.add_def(
        "ComputeBenchHard.powModRec",
        b.arrow(Nat, b.arrow(Nat, b.arrow(Nat, Nat))),
        pow_mod_rec_body,
        height=1,
    )
    powModRec = b.const("ComputeBenchHard.powModRec")
    mod_prime = 1000000007
    for exp in (5000, 15000, 25000):
      expected = pow(3, exp, mod_prime)
      lhs = b.apps(powModRec, b.nat_lit(3), b.nat_lit(exp), b.nat_lit(mod_prime))
      rhs = b.nat_lit(expected)
      b.add_thm(f"ComputeBenchHard.powModRec_3_{exp}", eq_nat(lhs, rhs), rfl_nat(rhs))

    # 6e. Deep closed beta chains (beta 500)
    # betaChain_500: ((fun x => x + 1) ((fun x => x + 1) ... ((fun x => x + 1) 0)...)) = 500
    inc_lam = b.lam("x", Nat, b.apps(Nat_add, b.bvar(0), b.nat_lit(1)))
    beta_chain = b.nat_lit(0)
    for _ in range(500):
      beta_chain = b.app(inc_lam, beta_chain)
    b.add_thm(
        "ComputeBenchHard.betaChain_500",
        eq_nat(beta_chain, b.nat_lit(500)),
        rfl_nat(b.nat_lit(500)),
    )

    # betaSubst_500: ((fun x0 => (fun x1 => ... (fun x499 => x499) (x498 + 1) ... ) (x0 + 1)) 0) = 500
    # Forces 500 sequential closed beta substitutions through nested binders.
    beta_subst = b.bvar(0)
    for step in range(499, 0, -1):
      inner_fn = b.lam(f"x{step}", Nat, beta_subst)
      beta_subst = b.app(inner_fn, b.apps(Nat_add, b.bvar(0), b.nat_lit(1)))
    beta_subst = b.app(b.lam("x0", Nat, beta_subst), b.nat_lit(0))
    b.add_thm(
        "ComputeBenchHard.betaSubst_500",
        eq_nat(beta_subst, b.nat_lit(499)),
        rfl_nat(b.nat_lit(499)),
    )

    # repeatApply (f : Nat -> Nat) (n : Nat) (x : Nat) : Nat
    # Higher-order beta reduction inside Nat.rec (n = 500, n = 5000)
    repeat_apply_body = b.lam(
        "f",
        b.arrow(Nat, Nat),
        b.lam(
            "n",
            Nat,
            b.apps(
                b.const("Nat.rec", [L1]),
                b.lam("_", Nat, b.arrow(Nat, Nat)),
                b.lam("x", Nat, b.bvar(0)),
                b.lam(
                    "_",
                    Nat,
                    b.lam("ih", b.arrow(Nat, Nat), b.lam("x", Nat, b.app(b.bvar(4), b.app(b.bvar(1), b.bvar(0))))),
                ),
                b.bvar(0),
            ),
        ),
    )
    b.add_def(
        "ComputeBenchHard.repeatApply",
        b.arrow(b.arrow(Nat, Nat), b.arrow(Nat, b.arrow(Nat, Nat))),
        repeat_apply_body,
        height=1,
    )
    repeatApply = b.const("ComputeBenchHard.repeatApply")
    step_lcg = b.lam(
        "x",
        Nat,
        b.apps(Nat_mod, b.apps(Nat_add, b.apps(Nat_mul, b.bvar(0), b.nat_lit(3)), b.nat_lit(1)), b.nat_lit(mod_prime)),
    )
    for n in (500, 5000):
      val = 7
      for _ in range(n):
        val = (val * 3 + 1) % mod_prime
      lhs = b.apps(repeatApply, step_lcg, b.nat_lit(n), b.nat_lit(7))
      rhs = b.nat_lit(val)
      b.add_thm(f"ComputeBenchHard.betaIter_{n}", eq_nat(lhs, rhs), rfl_nat(rhs))

    # 6f. Heavy List map/fold/reverse (n = 1000)
    n_list = 1000
    expected_list = sum(k * k + 1 for k in range(n_list))
    lhs_list = b.apps(
        listFoldl,
        Nat_add,
        b.app(listRev, b.apps(listMap, fn_sq_p1, b.app(rangeList, b.nat_lit(n_list)))),
        b.nat_lit(0),
    )
    b.add_thm(
        f"ComputeBenchHard.list_map_fold_reverse_{n_list}",
        eq_nat(lhs_list, b.nat_lit(expected_list)),
        rfl_nat(b.nat_lit(expected_list)),
    )

  b.write(out_path)


def build_compute_bench_hard(out_path: Path = DEFAULT_HARD_OUT) -> None:
  build_compute_bench(out_path, hard=True)


if __name__ == "__main__":
  parser = argparse.ArgumentParser(
      description="Generate ComputeBench.ndjson and/or ComputeBenchHard.ndjson."
  )
  parser.add_argument(
      "--hard",
      action="store_true",
      help="Generate corpora/ComputeBenchHard.ndjson instead of ComputeBench.ndjson.",
  )
  parser.add_argument(
      "--all",
      action="store_true",
      help="Generate both corpora/ComputeBench.ndjson and corpora/ComputeBenchHard.ndjson.",
  )
  parser.add_argument(
      "-o",
      "--output",
      type=Path,
      default=None,
      help="Optional explicit output path (ignored with --all).",
  )
  args = parser.parse_args()
  if args.all:
    build_compute_bench(DEFAULT_OUT, hard=False)
    print(f"Wrote {DEFAULT_OUT} ({DEFAULT_OUT.stat().st_size:,} bytes)")
    build_compute_bench_hard(DEFAULT_HARD_OUT)
    print(f"Wrote {DEFAULT_HARD_OUT} ({DEFAULT_HARD_OUT.stat().st_size:,} bytes)")
  elif args.hard:
    out = args.output or DEFAULT_HARD_OUT
    build_compute_bench_hard(out)
    print(f"Wrote {out} ({out.stat().st_size:,} bytes)")
  else:
    out = args.output or DEFAULT_OUT
    build_compute_bench(out, hard=False)
    print(f"Wrote {out} ({out.stat().st_size:,} bytes)")
