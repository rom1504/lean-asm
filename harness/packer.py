#!/usr/bin/env python3
"""Builder & lean4export text-to-binary packer for lean-asm Compact Binary Export Format."""

from __future__ import annotations

import struct
from typing import Iterable, List, Sequence, Tuple

MAGIC = 0x4C45414E  # "LEAN"
VERSION = 1

# Opcodes (spec/ABI.md)
OP_NAME_STR = 1
OP_NAME_NUM = 2
OP_LVL_SUCC = 3
OP_LVL_MAX = 4
OP_LVL_IMAX = 5
OP_LVL_PARAM = 6
OP_EXPR_BVAR = 10
OP_EXPR_SORT = 11
OP_EXPR_CONST = 12
OP_EXPR_APP = 13
OP_EXPR_LAM = 14
OP_EXPR_FORALL = 15
OP_EXPR_LET = 16
OP_EXPR_LIT_NAT = 17
OP_EXPR_LIT_STR = 18
OP_EXPR_PROJ = 19
OP_EXPR_MDATA = 20
OP_EXPR_LIT_NAT_BIG = 21
OP_DECL_AXIOM = 30
OP_DECL_DEF = 31
OP_DECL_THM = 32
OP_DECL_OPAQUE = 33
OP_DECL_QUOT = 34
OP_DECL_IND = 35
OP_DECL_MUTUAL_IND = 36
OP_DECL_VERIFY_EXISTS = 37

# BinderInfo
BI_DEFAULT = 0
BI_IMPLICIT = 1
BI_STRICT_IMPLICIT = 2
BI_INST_IMPLICIT = 3

# ReducibilityHints
HINTS_OPAQUE = 0
HINTS_ABBREV = 0xFFFFFFFF


def _pad4(b: bytes) -> bytes:
  rem = len(b) & 3
  return b if rem == 0 else b + b"\x00" * (4 - rem)


def _u32(*vals: int) -> bytes:
  return struct.pack(f"<{len(vals)}I", *(v & 0xFFFFFFFF for v in vals))


def _int_to_limbs(val: int) -> List[int]:
  if val < 0:
    raise ValueError(f"Nat literal cannot be negative: {val}")
  if val == 0:
    return [0]
  limbs: List[int] = []
  v = val
  while v > 0:
    limbs.append(v & 0xFFFFFFFF)
    v >>= 32
  return limbs


_HEX_CHARS = frozenset("0123456789abcdefABCDEF")


def _decode_els_args(args: List[str]) -> bytes:
  """Decode lean4export #ELS arguments (space-separated hex bytes, contiguous hex, or UTF-8)."""
  if not args:
    return b""
  if all(len(tok) == 2 and all(c in _HEX_CHARS for c in tok) for tok in args):
    return bytes(int(tok, 16) for tok in args)
  if len(args) == 1 and len(args[0]) % 2 == 0 and all(c in _HEX_CHARS for c in args[0]):
    return bytes.fromhex(args[0])
  return " ".join(args).encode("utf-8")


class ExportBuilder:
  """Programmatic builder for lean-asm Compact Binary Export payloads."""

  def __init__(self, dedup: bool = True):
    self.dedup = dedup
    self._cmds: List[bytes] = []
    self._next_name = 1   # 0 = Name.anonymous
    self._next_lvl = 1    # 0 = Level.zero
    self._next_expr = 0   # exprs start at 0 in export map
    self._name_cache: dict = {}
    self._lvl_cache: dict = {}
    self._expr_cache: dict = {}
    self.decl_count = 0

  @property
  def num_cmds(self) -> int:
    return len(self._cmds)

  # --- Names ---
  def name_anon(self) -> int:
    return 0

  def name_str(self, parent: int, s: str) -> int:
    key = ("str", parent, s)
    if self.dedup and key in self._name_cache:
      return self._name_cache[key]
    idx = self._next_name
    self._next_name += 1
    raw = s.encode("utf-8")
    self._cmds.append(_u32(OP_NAME_STR, idx, parent, len(raw)) + _pad4(raw))
    if self.dedup:
      self._name_cache[key] = idx
    return idx

  def name_num(self, parent: int, num: int) -> int:
    key = ("num", parent, num)
    if self.dedup and key in self._name_cache:
      return self._name_cache[key]
    idx = self._next_name
    self._next_name += 1
    self._cmds.append(_u32(OP_NAME_NUM, idx, parent, num))
    if self.dedup:
      self._name_cache[key] = idx
    return idx

  def name(self, dotted: str) -> int:
    """Convenience: 'Nat.succ' -> name_str(name_str(0, 'Nat'), 'succ')."""
    if not dotted:
      return 0
    cur = 0
    for part in dotted.split("."):
      cur = self.name_str(cur, part)
    return cur

  # --- Levels ---
  def lvl_zero(self) -> int:
    return 0

  def lvl_succ(self, l: int) -> int:
    key = ("succ", l)
    if self.dedup and key in self._lvl_cache:
      return self._lvl_cache[key]
    idx = self._next_lvl
    self._next_lvl += 1
    self._cmds.append(_u32(OP_LVL_SUCC, idx, l))
    if self.dedup:
      self._lvl_cache[key] = idx
    return idx

  def lvl_max(self, l1: int, l2: int) -> int:
    key = ("max", l1, l2)
    if self.dedup and key in self._lvl_cache:
      return self._lvl_cache[key]
    idx = self._next_lvl
    self._next_lvl += 1
    self._cmds.append(_u32(OP_LVL_MAX, idx, l1, l2))
    if self.dedup:
      self._lvl_cache[key] = idx
    return idx

  def lvl_imax(self, l1: int, l2: int) -> int:
    key = ("imax", l1, l2)
    if self.dedup and key in self._lvl_cache:
      return self._lvl_cache[key]
    idx = self._next_lvl
    self._next_lvl += 1
    self._cmds.append(_u32(OP_LVL_IMAX, idx, l1, l2))
    if self.dedup:
      self._lvl_cache[key] = idx
    return idx

  def lvl_param(self, name_idx: int) -> int:
    key = ("param", name_idx)
    if self.dedup and key in self._lvl_cache:
      return self._lvl_cache[key]
    idx = self._next_lvl
    self._next_lvl += 1
    self._cmds.append(_u32(OP_LVL_PARAM, idx, name_idx))
    if self.dedup:
      self._lvl_cache[key] = idx
    return idx

  def lvl_nat(self, n: int) -> int:
    l = 0
    for _ in range(n):
      l = self.lvl_succ(l)
    return l

  # --- Exprs ---
  def bvar(self, de_bruijn: int) -> int:
    key = ("bvar", de_bruijn)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_BVAR, idx, de_bruijn))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def sort(self, lvl_idx: int) -> int:
    key = ("sort", lvl_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_SORT, idx, lvl_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def prop(self) -> int:
    return self.sort(0)

  def type_(self, n: int = 0) -> int:
    return self.sort(self.lvl_nat(n + 1))

  def const(self, name_idx: int, lvls: Sequence[int] = ()) -> int:
    lvls_t = tuple(lvls)
    key = ("const", name_idx, lvls_t)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_CONST, idx, name_idx, len(lvls_t), *lvls_t))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def app(self, fn_idx: int, arg_idx: int) -> int:
    key = ("app", fn_idx, arg_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_APP, idx, fn_idx, arg_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def apps(self, fn_idx: int, *args: int) -> int:
    cur = fn_idx
    for a in args:
      cur = self.app(cur, a)
    return cur

  def lam(self, name_idx: int, dom_idx: int, body_idx: int, binfo: int = BI_DEFAULT) -> int:
    key = ("lam", name_idx, binfo, dom_idx, body_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_LAM, idx, name_idx, binfo, dom_idx, body_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def forall(self, name_idx: int, dom_idx: int, body_idx: int, binfo: int = BI_DEFAULT) -> int:
    key = ("forall", name_idx, binfo, dom_idx, body_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_FORALL, idx, name_idx, binfo, dom_idx, body_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def arrow(self, dom_idx: int, cod_idx: int) -> int:
    return self.forall(0, dom_idx, cod_idx, BI_DEFAULT)

  def let(self, name_idx: int, ty_idx: int, val_idx: int, body_idx: int) -> int:
    key = ("let", name_idx, ty_idx, val_idx, body_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_LET, idx, name_idx, ty_idx, val_idx, body_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def lit_nat(self, val: int) -> int:
    if val < 0:
      raise ValueError(f"Nat literal cannot be negative: {val}")
    if val >= (1 << 64):
      return self.lit_nat_big(val)
    lo = val & 0xFFFFFFFF
    hi = (val >> 32) & 0xFFFFFFFF
    key = ("lit_nat", lo, hi)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_LIT_NAT, idx, lo, hi))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def lit_nat_big(self, val: int) -> int:
    """Emit EXPR_LIT_NAT if val < 2^64, else EXPR_LIT_NAT_BIG with little-endian 32-bit limbs."""
    if val < 0:
      raise ValueError(f"Nat literal cannot be negative: {val}")
    if val < (1 << 64):
      return self.lit_nat(val)
    limbs = tuple(_int_to_limbs(val))
    key = ("lit_nat_big", limbs)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_LIT_NAT_BIG, idx, len(limbs), *limbs))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def lit_str(self, s: str) -> int:
    key = ("lit_str", s)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    raw = s.encode("utf-8")
    self._cmds.append(_u32(OP_EXPR_LIT_STR, idx, len(raw)) + _pad4(raw))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def proj(self, sname_idx: int, field_idx: int, expr_idx: int) -> int:
    key = ("proj", sname_idx, field_idx, expr_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_PROJ, idx, sname_idx, field_idx, expr_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  def mdata(self, inner_idx: int) -> int:
    key = ("mdata", inner_idx)
    if self.dedup and key in self._expr_cache:
      return self._expr_cache[key]
    idx = self._next_expr
    self._next_expr += 1
    self._cmds.append(_u32(OP_EXPR_MDATA, idx, inner_idx))
    if self.dedup:
      self._expr_cache[key] = idx
    return idx

  # --- Declarations ---
  def add_axiom(self, name_idx: int, ty_idx: int, lparams: Sequence[int] = ()) -> None:
    lp = tuple(lparams)
    self._cmds.append(_u32(OP_DECL_AXIOM, name_idx, ty_idx, len(lp), *lp))
    self.decl_count += 1

  def add_def(
      self,
      name_idx: int,
      ty_idx: int,
      val_idx: int,
      hints: int = 1,
      lparams: Sequence[int] = (),
  ) -> None:
    lp = tuple(lparams)
    self._cmds.append(_u32(OP_DECL_DEF, name_idx, ty_idx, val_idx, hints, len(lp), *lp))
    self.decl_count += 1

  def add_thm(self, name_idx: int, ty_idx: int, val_idx: int, lparams: Sequence[int] = ()) -> None:
    lp = tuple(lparams)
    self._cmds.append(_u32(OP_DECL_THM, name_idx, ty_idx, val_idx, len(lp), *lp))
    self.decl_count += 1

  def add_opaque(
      self, name_idx: int, ty_idx: int, val_idx: int, lparams: Sequence[int] = ()
  ) -> None:
    lp = tuple(lparams)
    self._cmds.append(_u32(OP_DECL_OPAQUE, name_idx, ty_idx, val_idx, len(lp), *lp))
    self.decl_count += 1

  def add_quot(self) -> None:
    self._cmds.append(_u32(OP_DECL_QUOT))
    self.decl_count += 1

  def add_inductive(
      self,
      name_idx: int,
      ty_idx: int,
      num_params: int,
      ctors: Sequence[Tuple[int, int]],
      is_rec: int = 0,
      lparams: Sequence[int] = (),
  ) -> None:
    lp = tuple(lparams)
    flat_ctors: List[int] = []
    for cn, ct in ctors:
      flat_ctors.append(cn)
      flat_ctors.append(ct)
    self._cmds.append(
        _u32(
            OP_DECL_IND,
            name_idx,
            ty_idx,
            num_params,
            is_rec,
            len(lp),
            *lp,
            len(ctors),
            *flat_ctors,
        )
    )
    self.decl_count += 1

  def add_mutual_inductive(
      self,
      num_params: int,
      inds: Sequence[Tuple[int, int, Sequence[Tuple[int, int]]]],
      is_rec: int = 1,
      lparams: Sequence[int] = (),
  ) -> None:
    """Emit DECL_MUTUAL_IND for a block of mutually inductive types.

    inds: sequence of (ind_name_idx, ind_ty_idx, [(ctor_name_idx, ctor_ty_idx), ...]).
    """
    lp = tuple(lparams)
    payload: List[int] = [OP_DECL_MUTUAL_IND, num_params, is_rec, len(lp), *lp, len(inds)]
    for ind_name, ind_ty, ctors in inds:
      payload.append(ind_name)
      payload.append(ind_ty)
      payload.append(len(ctors))
      for cn, ct in ctors:
        payload.append(cn)
        payload.append(ct)
    self._cmds.append(_u32(*payload))
    self.decl_count += len(inds)

  def verify_exists(self, name_idx: int) -> None:
    """Emit DECL_VERIFY_EXISTS to assert that name_idx is registered in the environment."""
    self._cmds.append(_u32(OP_DECL_VERIFY_EXISTS, name_idx))

  def build(self) -> bytes:
    header = _u32(MAGIC, VERSION, len(self._cmds))
    return header + b"".join(self._cmds)


_BINFO_MAP = {
    "#BD": BI_DEFAULT,
    "#BI": BI_IMPLICIT,
    "#BS": BI_STRICT_IMPLICIT,
    "#BC": BI_INST_IMPLICIT,
}


def _try_parse_real_lean4export_ind(args: List[str]):
  """Try to parse a standard lean4export #IND line.

  Format:
    #IND <name> <ty> <isReflexive> <isRecursive> <numNested> <numParams> <numIndices>
         <numAll> <all_0 ...> <numCtors> <ctor_0 ...> <isUnsafe> <lparams...>

  Returns dict on match, or None if this looks like the compact single-inductive format.
  """
  if len(args) < 10:
    return None
  if args[2] not in ("0", "1") or args[3] not in ("0", "1"):
    return None
  try:
    name_idx = int(args[0])
    ty_idx = int(args[1])
    is_rec = int(args[3])
    num_params = int(args[5])
    num_all = int(args[7])
    if num_all < 1 or 8 + num_all >= len(args):
      return None
    all_names = tuple(int(x) for x in args[8 : 8 + num_all])
    if name_idx not in all_names:
      return None
    pos = 8 + num_all
    num_ctors = int(args[pos])
    pos += 1
    if pos + num_ctors >= len(args):
      return None
    ctor_names = [int(x) for x in args[pos : pos + num_ctors]]
    pos += num_ctors
    if args[pos] not in ("0", "1"):
      return None
    pos += 1
    lparams = [int(x) for x in args[pos:]]
    return {
        "name": name_idx,
        "ty": ty_idx,
        "is_rec": is_rec,
        "num_params": num_params,
        "all_names": all_names,
        "ctor_names": ctor_names,
        "lparams": lparams,
    }
  except ValueError:
    return None


def _emit_pending_ind_group(group: dict, cmds: List[bytes]) -> None:
  """Emit DECL_IND or DECL_MUTUAL_IND for a completed real-lean4export inductive group."""
  all_names = group["all_names"]
  num_params = group["num_params"]
  is_rec = group["is_rec"]
  lps = group["lparams"]
  inds_seen = group["inds"]
  ctor_types = group["ctor_types"]

  if len(all_names) == 1:
    iname = all_names[0]
    ity, cnames = inds_seen[iname]
    ctors_flat: List[int] = []
    for cn in cnames:
      ctors_flat.append(cn)
      ctors_flat.append(ctor_types[cn])
    cmds.append(
        _u32(
            OP_DECL_IND,
            iname,
            ity,
            num_params,
            is_rec,
            len(lps),
            *lps,
            len(cnames),
            *ctors_flat,
        )
    )
  else:
    payload: List[int] = [OP_DECL_MUTUAL_IND, num_params, is_rec, len(lps), *lps, len(all_names)]
    for iname in all_names:
      ity, cnames = inds_seen[iname]
      payload.append(iname)
      payload.append(ity)
      payload.append(len(cnames))
      for cn in cnames:
        payload.append(cn)
        payload.append(ctor_types[cn])
    cmds.append(_u32(*payload))

  for cn in group["deferred_verify_ctors"]:
    cmds.append(_u32(OP_DECL_VERIFY_EXISTS, cn))


def pack_lean4export(text: str) -> bytes:
  """Parse a lean4export text stream into the Compact Binary Export Format."""
  cmds: List[bytes] = []
  # Pending real-lean4export inductive groups keyed by tuple(all_names)
  pending_groups: dict = {}
  # Map from ctor_name_idx -> group key for pending groups
  pending_ctor_to_group: dict = {}

  for raw_line in text.splitlines():
    line = raw_line.strip()
    if not line or line.startswith("--"):
      continue
    parts = line.split()
    if not parts:
      continue
    # Skip version header like "0.1.4" or "3.0.0"
    if not parts[0].startswith("#") and parts[0][0].isdigit() and "." in parts[0]:
      continue

    # Standard lean4export format: "<idx> #TAG ..." or "#DECL ..."
    if parts[0].startswith("#"):
      tag = parts[0]
      args = parts[1:]
      idx = None
    else:
      idx = int(parts[0])
      tag = parts[1]
      args = parts[2:]

    if tag == "#NS":
      parent = int(args[0])
      # String is the rest of the line after parent
      s = " ".join(args[1:]) if len(args) > 1 else ""
      raw = s.encode("utf-8")
      cmds.append(_u32(OP_NAME_STR, idx, parent, len(raw)) + _pad4(raw))
    elif tag == "#NI":
      cmds.append(_u32(OP_NAME_NUM, idx, int(args[0]), int(args[1])))
    elif tag == "#US":
      cmds.append(_u32(OP_LVL_SUCC, idx, int(args[0])))
    elif tag == "#UM":
      cmds.append(_u32(OP_LVL_MAX, idx, int(args[0]), int(args[1])))
    elif tag == "#UIM":
      cmds.append(_u32(OP_LVL_IMAX, idx, int(args[0]), int(args[1])))
    elif tag == "#UP":
      cmds.append(_u32(OP_LVL_PARAM, idx, int(args[0])))
    elif tag == "#EV":
      cmds.append(_u32(OP_EXPR_BVAR, idx, int(args[0])))
    elif tag == "#ES":
      cmds.append(_u32(OP_EXPR_SORT, idx, int(args[0])))
    elif tag == "#EC":
      name_idx = int(args[0])
      lvls = [int(x) for x in args[1:]]
      cmds.append(_u32(OP_EXPR_CONST, idx, name_idx, len(lvls), *lvls))
    elif tag == "#EA":
      cmds.append(_u32(OP_EXPR_APP, idx, int(args[0]), int(args[1])))
    elif tag == "#EL":
      binfo = _BINFO_MAP.get(args[0], int(args[0]) if args[0].isdigit() else 0)
      cmds.append(_u32(OP_EXPR_LAM, idx, int(args[1]), binfo, int(args[2]), int(args[3])))
    elif tag == "#EP":
      binfo = _BINFO_MAP.get(args[0], int(args[0]) if args[0].isdigit() else 0)
      cmds.append(_u32(OP_EXPR_FORALL, idx, int(args[1]), binfo, int(args[2]), int(args[3])))
    elif tag == "#EZ":
      cmds.append(_u32(OP_EXPR_LET, idx, int(args[0]), int(args[1]), int(args[2]), int(args[3])))
    elif tag == "#ELN":
      val = int(args[0])
      if val < 0:
        raise ValueError(f"Negative #ELN literal: {val}")
      if val < (1 << 64):
        cmds.append(_u32(OP_EXPR_LIT_NAT, idx, val & 0xFFFFFFFF, (val >> 32) & 0xFFFFFFFF))
      else:
        limbs = _int_to_limbs(val)
        cmds.append(_u32(OP_EXPR_LIT_NAT_BIG, idx, len(limbs), *limbs))
    elif tag == "#ELS":
      raw = _decode_els_args(args)
      cmds.append(_u32(OP_EXPR_LIT_STR, idx, len(raw)) + _pad4(raw))
    elif tag == "#EJ":
      cmds.append(_u32(OP_EXPR_PROJ, idx, int(args[0]), int(args[1]), int(args[2])))
    elif tag == "#EM":
      # MData: last arg is inner expr idx
      cmds.append(_u32(OP_EXPR_MDATA, idx, int(args[-1])))
    elif tag == "#AX":
      name_idx = int(args[0])
      ty_idx = int(args[1])
      lps = [int(x) for x in args[2:]]
      cmds.append(_u32(OP_DECL_AXIOM, name_idx, ty_idx, len(lps), *lps))
    elif tag == "#DEF":
      name_idx = int(args[0])
      ty_idx = int(args[1])
      val_idx = int(args[2])
      if args[3] == "O":
        hints, lp_start = HINTS_OPAQUE, 4
      elif args[3] == "A":
        hints, lp_start = HINTS_ABBREV, 4
      elif args[3] == "R":
        hints, lp_start = int(args[4]), 5
      else:
        hints, lp_start = int(args[3]), 4
      lps = [int(x) for x in args[lp_start:]]
      cmds.append(_u32(OP_DECL_DEF, name_idx, ty_idx, val_idx, hints, len(lps), *lps))
    elif tag == "#THM":
      name_idx = int(args[0])
      ty_idx = int(args[1])
      val_idx = int(args[2])
      lps = [int(x) for x in args[3:]]
      cmds.append(_u32(OP_DECL_THM, name_idx, ty_idx, val_idx, len(lps), *lps))
    elif tag == "#OPAQ":
      name_idx = int(args[0])
      ty_idx = int(args[1])
      val_idx = int(args[2])
      lps = [int(x) for x in args[3:]]
      cmds.append(_u32(OP_DECL_OPAQUE, name_idx, ty_idx, val_idx, len(lps), *lps))
    elif tag == "#QUOT":
      cmds.append(_u32(OP_DECL_QUOT))
    elif tag == "#MUTIND":
      # #MUTIND <num_params> <is_rec> <n_lp> <lp...> <num_inds>
      #         [<ind_name> <ind_ty> <n_ctors> <c_name c_ty ...>]...
      num_params = int(args[0])
      is_rec = int(args[1])
      n_lp = int(args[2])
      lps = [int(x) for x in args[3 : 3 + n_lp]]
      pos = 3 + n_lp
      num_inds = int(args[pos])
      pos += 1
      payload: List[int] = [OP_DECL_MUTUAL_IND, num_params, is_rec, n_lp, *lps, num_inds]
      for _ in range(num_inds):
        ind_name = int(args[pos])
        ind_ty = int(args[pos + 1])
        n_ctors = int(args[pos + 2])
        pos += 3
        ctors_flat = [int(x) for x in args[pos : pos + 2 * n_ctors]]
        pos += 2 * n_ctors
        payload.extend([ind_name, ind_ty, n_ctors, *ctors_flat])
      cmds.append(_u32(*payload))
    elif tag == "#IND":
      real_ind = _try_parse_real_lean4export_ind(args)
      if real_ind is not None:
        gkey = real_ind["all_names"]
        grp = pending_groups.get(gkey)
        if grp is None:
          grp = {
              "all_names": gkey,
              "num_params": real_ind["num_params"],
              "is_rec": real_ind["is_rec"],
              "lparams": real_ind["lparams"],
              "inds": {},
              "needed_ctors": set(),
              "ctor_types": {},
              "deferred_verify_ctors": [],
          }
          pending_groups[gkey] = grp
        else:
          grp["is_rec"] = grp["is_rec"] or real_ind["is_rec"]
        grp["inds"][real_ind["name"]] = (real_ind["ty"], real_ind["ctor_names"])
        for cn in real_ind["ctor_names"]:
          grp["needed_ctors"].add(cn)
          pending_ctor_to_group[cn] = gkey
        if len(grp["inds"]) == len(gkey) and grp["needed_ctors"].issubset(grp["ctor_types"].keys()):
          _emit_pending_ind_group(grp, cmds)
          for cn in grp["needed_ctors"]:
            pending_ctor_to_group.pop(cn, None)
          del pending_groups[gkey]
      else:
        # Compact format: #IND <name> <ty> <num_params> <is_rec> <n_lp> <lp...> <n_ctors> <c_name c_ty ...>
        name_idx = int(args[0])
        ty_idx = int(args[1])
        num_params = int(args[2])
        is_rec = int(args[3])
        n_lp = int(args[4])
        lps = [int(x) for x in args[5 : 5 + n_lp]]
        pos = 5 + n_lp
        n_ctors = int(args[pos])
        ctors_flat = [int(x) for x in args[pos + 1 : pos + 1 + 2 * n_ctors]]
        cmds.append(
            _u32(
                OP_DECL_IND,
                name_idx,
                ty_idx,
                num_params,
                is_rec,
                n_lp,
                *lps,
                n_ctors,
                *ctors_flat,
            )
        )
    elif tag == "#CTOR":
      ctor_name = int(args[0])
      gkey = pending_ctor_to_group.get(ctor_name)
      if gkey is not None and gkey in pending_groups:
        grp = pending_groups[gkey]
        grp["ctor_types"][ctor_name] = int(args[1])
        grp["deferred_verify_ctors"].append(ctor_name)
        if len(grp["inds"]) == len(gkey) and grp["needed_ctors"].issubset(grp["ctor_types"].keys()):
          _emit_pending_ind_group(grp, cmds)
          for cn in grp["needed_ctors"]:
            pending_ctor_to_group.pop(cn, None)
          del pending_groups[gkey]
      else:
        cmds.append(_u32(OP_DECL_VERIFY_EXISTS, ctor_name))
    elif tag == "#REC":
      cmds.append(_u32(OP_DECL_VERIFY_EXISTS, int(args[0])))
    else:
      raise ValueError(f"Unsupported lean4export tag: {tag} in line: {line}")

  if pending_groups:
    missing = [
        (gkey, sorted(grp["needed_ctors"] - set(grp["ctor_types"].keys())))
        for gkey, grp in pending_groups.items()
    ]
    raise ValueError(f"Incomplete #IND block(s) missing #CTOR definitions: {missing}")

  return _u32(MAGIC, VERSION, len(cmds)) + b"".join(cmds)


def unpack_binary(data: bytes) -> dict:
  """Decode a Compact Binary Export Format buffer back into Python records (for verification)."""
  if len(data) < 12:
    raise ValueError("Buffer too short for header")
  magic, version, num_cmds = struct.unpack_from("<III", data, 0)
  if magic != MAGIC or version != VERSION:
    raise ValueError(f"Bad header: magic={magic:#x}, version={version}")
  pos = 12
  records = []

  def read_u32(n: int = 1):
    nonlocal pos
    end = pos + 4 * n
    if end > len(data):
      raise ValueError(f"Truncated payload at offset {pos}")
    vals = struct.unpack_from(f"<{n}I", data, pos)
    pos = end
    return vals[0] if n == 1 else vals

  def read_u32_list(n: int) -> List[int]:
    nonlocal pos
    if n == 0:
      return []
    end = pos + 4 * n
    if end > len(data):
      raise ValueError(f"Truncated payload at offset {pos}")
    vals = list(struct.unpack_from(f"<{n}I", data, pos))
    pos = end
    return vals

  for _ in range(num_cmds):
    op = read_u32()
    if op == OP_NAME_STR:
      idx, parent, slen = read_u32(3)
      padded = (slen + 3) & ~3
      s = data[pos : pos + slen].decode("utf-8")
      pos += padded
      records.append(("NAME_STR", idx, parent, s))
    elif op == OP_NAME_NUM:
      records.append(("NAME_NUM", *read_u32(3)))
    elif op == OP_LVL_SUCC:
      records.append(("LVL_SUCC", *read_u32(2)))
    elif op == OP_LVL_MAX:
      records.append(("LVL_MAX", *read_u32(3)))
    elif op == OP_LVL_IMAX:
      records.append(("LVL_IMAX", *read_u32(3)))
    elif op == OP_LVL_PARAM:
      records.append(("LVL_PARAM", *read_u32(2)))
    elif op == OP_EXPR_BVAR:
      records.append(("EXPR_BVAR", *read_u32(2)))
    elif op == OP_EXPR_SORT:
      records.append(("EXPR_SORT", *read_u32(2)))
    elif op == OP_EXPR_CONST:
      idx, name_idx, n_lvls = read_u32(3)
      lvls = read_u32_list(n_lvls)
      records.append(("EXPR_CONST", idx, name_idx, lvls))
    elif op == OP_EXPR_APP:
      records.append(("EXPR_APP", *read_u32(3)))
    elif op == OP_EXPR_LAM:
      records.append(("EXPR_LAM", *read_u32(5)))
    elif op == OP_EXPR_FORALL:
      records.append(("EXPR_FORALL", *read_u32(5)))
    elif op == OP_EXPR_LET:
      records.append(("EXPR_LET", *read_u32(5)))
    elif op == OP_EXPR_LIT_NAT:
      records.append(("EXPR_LIT_NAT", *read_u32(3)))
    elif op == OP_EXPR_LIT_STR:
      idx, slen = read_u32(2)
      padded = (slen + 3) & ~3
      s = data[pos : pos + slen].decode("utf-8")
      pos += padded
      records.append(("EXPR_LIT_STR", idx, s))
    elif op == OP_EXPR_PROJ:
      records.append(("EXPR_PROJ", *read_u32(4)))
    elif op == OP_EXPR_MDATA:
      records.append(("EXPR_MDATA", *read_u32(2)))
    elif op == OP_EXPR_LIT_NAT_BIG:
      idx, n_limbs = read_u32(2)
      limbs = read_u32_list(n_limbs)
      records.append(("EXPR_LIT_NAT_BIG", idx, limbs))
    elif op == OP_DECL_AXIOM:
      name_idx, ty_idx, n_lp = read_u32(3)
      lps = read_u32_list(n_lp)
      records.append(("DECL_AXIOM", name_idx, ty_idx, lps))
    elif op == OP_DECL_DEF:
      name_idx, ty_idx, val_idx, hints, n_lp = read_u32(5)
      lps = read_u32_list(n_lp)
      records.append(("DECL_DEF", name_idx, ty_idx, val_idx, hints, lps))
    elif op == OP_DECL_THM:
      name_idx, ty_idx, val_idx, n_lp = read_u32(4)
      lps = read_u32_list(n_lp)
      records.append(("DECL_THM", name_idx, ty_idx, val_idx, lps))
    elif op == OP_DECL_OPAQUE:
      name_idx, ty_idx, val_idx, n_lp = read_u32(4)
      lps = read_u32_list(n_lp)
      records.append(("DECL_OPAQUE", name_idx, ty_idx, val_idx, lps))
    elif op == OP_DECL_QUOT:
      records.append(("DECL_QUOT",))
    elif op == OP_DECL_IND:
      name_idx, ty_idx, num_params, is_rec, n_lp = read_u32(5)
      lps = read_u32_list(n_lp)
      n_ctors = read_u32()
      ctors = [read_u32(2) for _ in range(n_ctors)]
      records.append(("DECL_IND", name_idx, ty_idx, num_params, is_rec, lps, ctors))
    elif op == OP_DECL_MUTUAL_IND:
      num_params, is_rec, n_lp = read_u32(3)
      lps = read_u32_list(n_lp)
      num_inds = read_u32()
      inds = []
      for _ in range(num_inds):
        ind_name, ind_ty, n_ctors = read_u32(3)
        ctors = [read_u32(2) for _ in range(n_ctors)]
        inds.append((ind_name, ind_ty, ctors))
      records.append(("DECL_MUTUAL_IND", num_params, is_rec, lps, inds))
    elif op == OP_DECL_VERIFY_EXISTS:
      records.append(("DECL_VERIFY_EXISTS", read_u32()))
    else:
      raise ValueError(f"Unknown opcode {op} at offset {pos - 4}")

  return {"magic": magic, "version": version, "num_cmds": num_cmds, "records": records}
