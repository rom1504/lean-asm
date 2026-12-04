#!/usr/bin/env python3
"""lean4export v3.0 / v3.1 NDJSON -> lean-asm Compact Binary Export Format packer."""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple, Union

try:
  from .packer import (
      BI_DEFAULT,
      BI_IMPLICIT,
      BI_INST_IMPLICIT,
      BI_STRICT_IMPLICIT,
      ExportBuilder,
      HINTS_ABBREV,
      HINTS_OPAQUE,
  )
except ImportError:
  from packer import (
      BI_DEFAULT,
      BI_IMPLICIT,
      BI_INST_IMPLICIT,
      BI_STRICT_IMPLICIT,
      ExportBuilder,
      HINTS_ABBREV,
      HINTS_OPAQUE,
  )

_BINFO_STR_MAP = {
    "default": BI_DEFAULT,
    "implicit": BI_IMPLICIT,
    "strictImplicit": BI_STRICT_IMPLICIT,
    "instImplicit": BI_INST_IMPLICIT,
}


def _parse_binfo(val: Any) -> int:
  if isinstance(val, str):
    if val in _BINFO_STR_MAP:
      return _BINFO_STR_MAP[val]
    raise ValueError(f"Unknown binderInfo: {val!r}")
  if isinstance(val, int):
    return val
  return BI_DEFAULT


def _parse_hints(val: Any) -> int:
  if val == "opaque":
    return HINTS_OPAQUE
  if val == "abbrev":
    return HINTS_ABBREV
  if isinstance(val, dict) and "regular" in val:
    h = int(val["regular"])
    return max(1, min(h, 0xFFFFFFFE))
  if isinstance(val, int):
    return val
  raise ValueError(f"Unsupported reducibility hints: {val!r}")


def _load_ndjson_text(text_or_path: Union[str, os.PathLike]) -> str:
  if isinstance(text_or_path, os.PathLike):
    return Path(text_or_path).read_text(encoding="utf-8")
  if isinstance(text_or_path, str):
    stripped = text_or_path.lstrip()
    if "\n" not in text_or_path and not stripped.startswith("{"):
      p = Path(text_or_path)
      if p.is_file():
        return p.read_text(encoding="utf-8")
    return text_or_path
  raise TypeError(f"Expected str or PathLike, got {type(text_or_path).__name__}")


def _as_decl_list(val: Any) -> List[Dict[str, Any]]:
  """Normalize v3.0 (list of decls) and v3.1 (single decl dict) representations."""
  if isinstance(val, list):
    return val
  if isinstance(val, dict):
    return [val]
  raise ValueError(f"Expected dict or list for declaration payload, got {type(val).__name__}")


def pack_ndjson(
    text_or_path: Union[str, os.PathLike],
    max_decls: Optional[int] = None,
    *,
    dedup: bool = True,
    verify_recs: bool = False,
) -> Tuple[bytes, Dict[str, Any]]:
  """Pack a lean4export v3.0/v3.1 NDJSON stream or file into lean-asm Compact Binary Export Format.

  Args:
    text_or_path: Raw NDJSON text or path to an `.ndjson` / `export` file.
    max_decls: Optional cap on the number of top-level declaration entries to emit
      (useful for O(log N) bisection of large exports).
    dedup: Whether to enable hash-consing deduplication in ExportBuilder.
    verify_recs: Whether to emit DECL_VERIFY_EXISTS for each recursor listed in
      an inductive block.

  Returns:
    (binary_bytes, metadata_dict) where metadata_dict contains:
      - decl_count: int
      - decl_names: list[str]
      - cmd_count: int
      - format_version: str
      - lean_version: str
      - exporter_version: str
      - lean_githash: str
      - truncated: bool
  """
  text = _load_ndjson_text(text_or_path)

  b = ExportBuilder(dedup=dedup)
  name_map: Dict[int, int] = {0: 0}
  name_str: Dict[int, str] = {0: ""}
  lvl_map: Dict[int, int] = {0: 0}
  expr_map: Dict[int, int] = {}

  decl_names: List[str] = []
  format_version = ""
  lean_version = ""
  exporter_version = ""
  lean_githash = ""
  quot_emitted = False
  truncated = False

  if max_decls is not None and max_decls < 0:
    raise ValueError(f"max_decls must be >= 0, got {max_decls}")

  for line_no, raw_line in enumerate(text.splitlines(), start=1):
    line = raw_line.strip()
    if not line:
      continue
    obj = json.loads(line)
    if not isinstance(obj, dict):
      raise ValueError(f"Line {line_no}: expected JSON object, got {type(obj).__name__}")

    # 1. Metadata header
    if "meta" in obj:
      meta = obj["meta"]
      if isinstance(meta, dict):
        fmt = meta.get("format") or {}
        lean = meta.get("lean") or {}
        exp = meta.get("exporter") or {}
        format_version = str(fmt.get("version", ""))
        lean_version = str(lean.get("version", ""))
        lean_githash = str(lean.get("githash", ""))
        exporter_version = str(exp.get("version", ""))
      continue

    if max_decls is not None and len(decl_names) >= max_decls:
      truncated = True
      break

    # 2. Names ("in")
    if "in" in obj:
      nid = int(obj["in"])
      if "str" in obj:
        s_obj = obj["str"]
        pre = int(s_obj["pre"])
        s = str(s_obj["str"])
        name_map[nid] = b.name_str(name_map[pre], s)
        pre_s = name_str[pre]
        name_str[nid] = f"{pre_s}.{s}" if pre_s else s
      elif "num" in obj:
        n_obj = obj["num"]
        pre = int(n_obj["pre"])
        i_val = int(n_obj["i"])
        name_map[nid] = b.name_num(name_map[pre], i_val)
        pre_s = name_str[pre]
        name_str[nid] = f"{pre_s}.{i_val}" if pre_s else str(i_val)
      else:
        raise ValueError(f"Line {line_no}: unsupported Name object: {obj}")
      continue

    # 3. Levels ("il")
    if "il" in obj:
      lid = int(obj["il"])
      if "succ" in obj:
        lvl_map[lid] = b.lvl_succ(lvl_map[int(obj["succ"])])
      elif "max" in obj:
        l1, l2 = obj["max"]
        lvl_map[lid] = b.lvl_max(lvl_map[int(l1)], lvl_map[int(l2)])
      elif "imax" in obj:
        l1, l2 = obj["imax"]
        lvl_map[lid] = b.lvl_imax(lvl_map[int(l1)], lvl_map[int(l2)])
      elif "param" in obj:
        lvl_map[lid] = b.lvl_param(name_map[int(obj["param"])])
      else:
        raise ValueError(f"Line {line_no}: unsupported Level object: {obj}")
      continue

    # 4. Expressions ("ie")
    if "ie" in obj:
      eid = int(obj["ie"])
      if "bvar" in obj:
        expr_map[eid] = b.bvar(int(obj["bvar"]))
      elif "sort" in obj:
        expr_map[eid] = b.sort(lvl_map[int(obj["sort"])])
      elif "const" in obj:
        c = obj["const"]
        cname = name_map[int(c["name"])]
        us = [lvl_map[int(u)] for u in c.get("us", ())]
        expr_map[eid] = b.const(cname, us)
      elif "app" in obj:
        a = obj["app"]
        expr_map[eid] = b.app(expr_map[int(a["fn"])], expr_map[int(a["arg"])])
      elif "lam" in obj:
        lm = obj["lam"]
        expr_map[eid] = b.lam(
            name_map[int(lm["name"])],
            expr_map[int(lm["type"])],
            expr_map[int(lm["body"])],
            _parse_binfo(lm.get("binderInfo", "default")),
        )
      elif "forallE" in obj:
        fe = obj["forallE"]
        expr_map[eid] = b.forall(
            name_map[int(fe["name"])],
            expr_map[int(fe["type"])],
            expr_map[int(fe["body"])],
            _parse_binfo(fe.get("binderInfo", "default")),
        )
      elif "letE" in obj:
        le = obj["letE"]
        expr_map[eid] = b.let(
            name_map[int(le["name"])],
            expr_map[int(le["type"])],
            expr_map[int(le["value"])],
            expr_map[int(le["body"])],
        )
      elif "natVal" in obj:
        val = int(obj["natVal"])
        expr_map[eid] = b.lit_nat_big(val)
      elif "strVal" in obj:
        expr_map[eid] = b.lit_str(str(obj["strVal"]))
      elif "proj" in obj:
        pr = obj["proj"]
        tname_id = pr["typeName"] if "typeName" in pr else pr["type"]
        expr_map[eid] = b.proj(
            name_map[int(tname_id)],
            int(pr["idx"]),
            expr_map[int(pr["struct"])],
        )
      elif "mdata" in obj:
        md = obj["mdata"]
        expr_map[eid] = b.mdata(expr_map[int(md["expr"])])
      else:
        raise ValueError(f"Line {line_no}: unsupported Expr object: {obj}")
      continue

    # 5. Declarations
    if "axiom" in obj:
      for ax in _as_decl_list(obj["axiom"]):
        if max_decls is not None and len(decl_names) >= max_decls:
          truncated = True
          break
        nid = int(ax["name"])
        lps = [name_map[int(lp)] for lp in ax.get("levelParams", ())]
        b.add_axiom(name_map[nid], expr_map[int(ax["type"])], lparams=lps)
        decl_names.append(name_str[nid])
      continue

    if "def" in obj:
      for df in _as_decl_list(obj["def"]):
        if max_decls is not None and len(decl_names) >= max_decls:
          truncated = True
          break
        nid = int(df["name"])
        lps = [name_map[int(lp)] for lp in df.get("levelParams", ())]
        hints = _parse_hints(df.get("hints", "opaque"))
        b.add_def(
            name_map[nid],
            expr_map[int(df["type"])],
            expr_map[int(df["value"])],
            hints=hints,
            lparams=lps,
        )
        decl_names.append(name_str[nid])
      continue

    if "thm" in obj:
      for th in _as_decl_list(obj["thm"]):
        if max_decls is not None and len(decl_names) >= max_decls:
          truncated = True
          break
        nid = int(th["name"])
        lps = [name_map[int(lp)] for lp in th.get("levelParams", ())]
        b.add_thm(
            name_map[nid],
            expr_map[int(th["type"])],
            expr_map[int(th["value"])],
            lparams=lps,
        )
        decl_names.append(name_str[nid])
      continue

    if "opaque" in obj:
      for opq in _as_decl_list(obj["opaque"]):
        if max_decls is not None and len(decl_names) >= max_decls:
          truncated = True
          break
        nid = int(opq["name"])
        lps = [name_map[int(lp)] for lp in opq.get("levelParams", ())]
        b.add_opaque(
            name_map[nid],
            expr_map[int(opq["type"])],
            expr_map[int(opq["value"])],
            lparams=lps,
        )
        decl_names.append(name_str[nid])
      continue

    if "quot" in obj:
      for qt in _as_decl_list(obj["quot"]):
        nid = int(qt["name"]) if "name" in qt else None
        if not quot_emitted:
          if max_decls is not None and len(decl_names) >= max_decls:
            truncated = True
            break
          b.add_quot()
          quot_emitted = True
          decl_names.append(name_str[nid] if nid is not None else "Quot")
        elif nid is not None:
          b.verify_exists(name_map[nid])
      continue

    if "inductive" in obj:
      ind = obj["inductive"]
      types = ind.get("types")
      if types is None:
        types = ind.get("inductiveVals", [])
      ctors = ind.get("ctors")
      if ctors is None:
        ctors = ind.get("constructorVals", [])
      recs = ind.get("recs")
      if recs is None:
        recs = ind.get("recursorVals", [])

      if not types:
        raise ValueError(f"Line {line_no}: inductive declaration has no types: {obj}")

      ctor_by_name: Dict[int, Dict[str, Any]] = {int(c["name"]): c for c in ctors}
      ctors_by_induct: Dict[int, List[Dict[str, Any]]] = {}
      for c in ctors:
        ctors_by_induct.setdefault(int(c["induct"]), []).append(c)

      def _ctors_for_type(t_obj: Dict[str, Any]) -> List[Tuple[int, int]]:
        t_ctor_ids = t_obj.get("ctors")
        if t_ctor_ids is not None:
          return [
              (name_map[int(cn)], expr_map[int(ctor_by_name[int(cn)]["type"])])
              for cn in t_ctor_ids
          ]
        t_ctors_list = sorted(
            ctors_by_induct.get(int(t_obj["name"]), []),
            key=lambda c: int(c.get("cidx", 0)),
        )
        return [
            (name_map[int(c["name"])], expr_map[int(c["type"])])
            for c in t_ctors_list
        ]

      if len(types) == 1:
        t = types[0]
        nid = int(t["name"])
        lps = [name_map[int(lp)] for lp in t.get("levelParams", ())]
        t_ctors = _ctors_for_type(t)
        b.add_inductive(
            name_map[nid],
            expr_map[int(t["type"])],
            int(t["numParams"]),
            t_ctors,
            is_rec=1 if t.get("isRec", False) else 0,
            lparams=lps,
        )
        decl_names.append(name_str[nid])
      else:
        num_params = int(types[0]["numParams"])
        lps = [name_map[int(lp)] for lp in types[0].get("levelParams", ())]
        is_rec = 1 if any(t.get("isRec", False) for t in types) else 0
        inds_payload = []
        for t in types:
          nid = int(t["name"])
          t_ctors = _ctors_for_type(t)
          inds_payload.append((name_map[nid], expr_map[int(t["type"])], t_ctors))
          decl_names.append(name_str[nid])
        b.add_mutual_inductive(
            num_params,
            inds_payload,
            is_rec=is_rec,
            lparams=lps,
        )

      if verify_recs:
        for r in recs:
          b.verify_exists(name_map[int(r["name"])])
      continue

    raise ValueError(f"Line {line_no}: unrecognized NDJSON object keys: {sorted(obj.keys())}")

  binary = b.build()
  meta_out: Dict[str, Any] = {
      "decl_count": len(decl_names),
      "decl_names": decl_names,
      "cmd_count": b.num_cmds,
      "format_version": format_version,
      "lean_version": lean_version,
      "exporter_version": exporter_version,
      "lean_githash": lean_githash,
      "truncated": truncated,
  }
  return binary, meta_out


def prefix_decls(
    ndjson_path: Union[str, os.PathLike],
    n: int,
    *,
    dedup: bool = True,
    verify_recs: bool = False,
) -> Tuple[bytes, Dict[str, Any]]:
  """Pack only the first `n` declarations from an NDJSON file or string."""
  return pack_ndjson(ndjson_path, max_decls=n, dedup=dedup, verify_recs=verify_recs)


def bisect_ndjson(
    text_or_path: Union[str, os.PathLike],
    runner: Any,
    *,
    dedup: bool = True,
    verify_recs: bool = False,
    fuel: Optional[int] = None,
) -> Dict[str, Any]:
  """Find the first failing declaration in an NDJSON export in O(log N) kernel runs.

  Returns a dict with:
    - ok: bool (True if the full export succeeded)
    - total_decls: int
    - failing_index: Optional[int] (1-based index of the first failing decl, or None)
    - failing_decl: Optional[str] (name of the first failing decl, or None)
    - result: RunResult (for the full export if ok, or for the minimal failing prefix)
    - meta: dict (full export metadata)
  """
  text = _load_ndjson_text(text_or_path)
  full_bin, full_meta = pack_ndjson(text, dedup=dedup, verify_recs=verify_recs)
  full_res = runner.check_binary(full_bin, reinit=True, fuel=fuel)
  total = full_meta["decl_count"]
  if full_res.ok or total == 0:
    return {
        "ok": full_res.ok,
        "total_decls": total,
        "failing_index": None,
        "failing_decl": None,
        "result": full_res,
        "meta": full_meta,
    }

  # Binary search for smallest k in [1, total] where prefix of k decls fails.
  lo, hi = 1, total
  fail_res = full_res
  while lo < hi:
    mid = (lo + hi) // 2
    mid_bin, _ = pack_ndjson(text, max_decls=mid, dedup=dedup, verify_recs=verify_recs)
    res = runner.check_binary(mid_bin, reinit=True, fuel=fuel)
    if res.ok:
      lo = mid + 1
    else:
      hi = mid
      fail_res = res

  # Re-run exact failing prefix `lo` if needed
  if lo != total:
    lo_bin, _ = pack_ndjson(text, max_decls=lo, dedup=dedup, verify_recs=verify_recs)
    fail_res = runner.check_binary(lo_bin, reinit=True, fuel=fuel)

  failing_decl = full_meta["decl_names"][lo - 1] if 1 <= lo <= total else None
  return {
      "ok": False,
      "total_decls": total,
      "failing_index": lo,
      "failing_decl": failing_decl,
      "result": fail_res,
      "meta": full_meta,
  }
