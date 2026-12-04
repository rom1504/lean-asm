#!/usr/bin/env python3
"""Unit & integration tests for lean4export v3.0/v3.1 NDJSON packer and kernel checking."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from harness.ndjson import bisect_ndjson, pack_ndjson, prefix_decls
from harness.packer import unpack_binary
from harness.runner import KernelRunner

CORPORA = ROOT / "corpora"
NAT_ADD_SUCC = CORPORA / "Nat.add_succ.ndjson"
PROJ_FROM_PROP = CORPORA / "nanoda_lib" / "test_resources" / "ProjFromProp" / "export"
EMPTY_EXPORT = CORPORA / "nanoda_lib" / "test_resources" / "Empty" / "export"


def _ndjson_lines(objs: list[dict]) -> str:
  return "\n".join(json.dumps(o) for o in objs) + "\n"


class TestNDJSONPackerUnit(unittest.TestCase):
  """Unit tests covering all NDJSON v3.0/v3.1 constructs and prefix/bisect helpers."""

  def test_empty_export_metadata_and_kernel(self):
    payload, meta = pack_ndjson(EMPTY_EXPORT)
    self.assertEqual(meta["decl_count"], 0)
    self.assertEqual(meta["decl_names"], [])
    self.assertEqual(meta["cmd_count"], 0)
    self.assertEqual(meta["format_version"], "3.1.0")
    self.assertEqual(meta["lean_version"], "4.29.0-rc1")
    self.assertFalse(meta["truncated"])

    runner = KernelRunner()
    res = runner.check_binary(payload)
    self.assertTrue(res.ok, f"Empty export failed: {res}")
    self.assertEqual(res.err_code, 0)
    self.assertTrue(res.canaries_ok)

  def test_all_primitives_and_decls(self):
    big_nat = str((1 << 80) + 123456789)
    ndjson = _ndjson_lines([
        {
            "meta": {
                "exporter": {"name": "lean4export", "version": "3.1.0"},
                "format": {"version": "3.1.0"},
                "lean": {"version": "4.29.0-rc1", "githash": "deadbeef"},
            }
        },
        # Names: str + num
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "A"}},
        {"in": 3, "num": {"pre": 2, "i": 7}},
        {"in": 4, "str": {"pre": 0, "str": "myAx"}},
        {"in": 5, "str": {"pre": 0, "str": "myDef"}},
        {"in": 6, "str": {"pre": 0, "str": "myThm"}},
        {"in": 7, "str": {"pre": 0, "str": "myOpaq"}},
        {"in": 8, "str": {"pre": 0, "str": "Quot"}},
        {"in": 9, "str": {"pre": 8, "str": "mk"}},
        {"in": 10, "str": {"pre": 0, "str": "x"}},
        # Levels: succ, param, max, imax
        {"il": 1, "succ": 0},
        {"il": 2, "param": 1},
        {"il": 3, "max": [1, 2]},
        {"il": 4, "imax": [2, 1]},
        # Exprs: sort, bvar, const, app, lam, forallE, letE, natVal (small & big), strVal, proj, mdata
        {"ie": 0, "sort": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "bvar": 0},
        {"ie": 3, "const": {"name": 4, "us": [2]}},
        {"ie": 4, "forallE": {"name": 10, "type": 0, "body": 0, "binderInfo": "implicit"}},
        {"ie": 5, "lam": {"name": 10, "type": 0, "body": 2, "binderInfo": "strictImplicit"}},
        {"ie": 6, "app": {"fn": 5, "arg": 2}},
        {"ie": 7, "letE": {"name": 10, "type": 1, "value": 0, "body": 2, "nondep": False}},
        {"ie": 8, "natVal": "42"},
        {"ie": 9, "natVal": big_nat},
        {"ie": 10, "strVal": "hello"},
        {"ie": 11, "proj": {"typeName": 3, "idx": 0, "struct": 2}},
        {"ie": 12, "mdata": {"expr": 2, "data": {}}},
        # Decls: axiom, def (regular/abbrev/opaque), thm, opaque, quot (x2)
        {"axiom": {"name": 4, "levelParams": [1], "type": 1, "isUnsafe": False}},
        {
            "def": {
                "name": 5,
                "levelParams": [],
                "type": 4,
                "value": 5,
                "hints": {"regular": 3},
                "safety": "safe",
                "all": [5],
            }
        },
        {"thm": {"name": 6, "levelParams": [], "type": 4, "value": 5, "all": [6]}},
        {
            "opaque": {
                "name": 7,
                "levelParams": [],
                "type": 4,
                "value": 5,
                "isUnsafe": False,
                "all": [7],
            }
        },
        {"quot": {"name": 8, "levelParams": [1], "type": 1, "kind": "type"}},
        {"quot": {"name": 9, "levelParams": [1], "type": 1, "kind": "ctor"}},
    ])

    payload, meta = pack_ndjson(ndjson)
    self.assertEqual(meta["decl_count"], 5)
    self.assertEqual(meta["decl_names"], ["myAx", "myDef", "myThm", "myOpaq", "Quot"])
    self.assertEqual(meta["format_version"], "3.1.0")
    self.assertEqual(meta["lean_version"], "4.29.0-rc1")

    unpacked = unpack_binary(payload)
    ops = [r[0] for r in unpacked["records"]]
    self.assertIn("EXPR_LIT_NAT", ops)
    self.assertIn("EXPR_LIT_NAT_BIG", ops)
    self.assertIn("EXPR_LIT_STR", ops)
    self.assertIn("EXPR_PROJ", ops)
    self.assertIn("EXPR_MDATA", ops)
    self.assertEqual(ops.count("DECL_QUOT"), 1)
    self.assertEqual(ops.count("DECL_VERIFY_EXISTS"), 1)

  def test_mutual_inductive_packing_and_kernel_check(self):
    # Mutual Even/Odd : Prop with Even.zero : Even, Even.succ : Odd -> Even, Odd.succ : Even -> Odd
    ndjson = _ndjson_lines([
        {"in": 1, "str": {"pre": 0, "str": "Even"}},
        {"in": 2, "str": {"pre": 0, "str": "Odd"}},
        {"in": 3, "str": {"pre": 1, "str": "zero"}},
        {"in": 4, "str": {"pre": 1, "str": "succ"}},
        {"in": 5, "str": {"pre": 2, "str": "succ"}},
        {"ie": 0, "sort": 0},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "forallE": {"name": 0, "type": 2, "body": 1, "binderInfo": "default"}},
        {"ie": 4, "forallE": {"name": 0, "type": 1, "body": 2, "binderInfo": "default"}},
        {
            "inductive": {
                "types": [
                    {
                        "name": 1,
                        "levelParams": [],
                        "type": 0,
                        "numParams": 0,
                        "numIndices": 0,
                        "all": [1, 2],
                        "ctors": [3, 4],
                        "numNested": 0,
                        "isRec": True,
                        "isUnsafe": False,
                        "isReflexive": False,
                    },
                    {
                        "name": 2,
                        "levelParams": [],
                        "type": 0,
                        "numParams": 0,
                        "numIndices": 0,
                        "all": [1, 2],
                        "ctors": [5],
                        "numNested": 0,
                        "isRec": True,
                        "isUnsafe": False,
                        "isReflexive": False,
                    },
                ],
                "ctors": [
                    {
                        "name": 3,
                        "levelParams": [],
                        "type": 1,
                        "induct": 1,
                        "cidx": 0,
                        "numParams": 0,
                        "numFields": 0,
                        "isUnsafe": False,
                    },
                    {
                        "name": 4,
                        "levelParams": [],
                        "type": 3,
                        "induct": 1,
                        "cidx": 1,
                        "numParams": 0,
                        "numFields": 1,
                        "isUnsafe": False,
                    },
                    {
                        "name": 5,
                        "levelParams": [],
                        "type": 4,
                        "induct": 2,
                        "cidx": 0,
                        "numParams": 0,
                        "numFields": 1,
                        "isUnsafe": False,
                    },
                ],
                "recs": [],
            }
        },
    ])
    payload, meta = pack_ndjson(ndjson)
    self.assertEqual(meta["decl_count"], 2)
    self.assertEqual(meta["decl_names"], ["Even", "Odd"])
    unpacked = unpack_binary(payload)
    ops = [r[0] for r in unpacked["records"]]
    self.assertIn("DECL_MUTUAL_IND", ops)

    runner = KernelRunner()
    res = runner.check_binary(payload)
    self.assertTrue(res.ok, f"Mutual Even/Odd failed: {res}")

  def test_prefix_decls_truncation(self):
    full_bin, full_meta = pack_ndjson(NAT_ADD_SUCC)
    self.assertGreater(full_meta["decl_count"], 5)

    p3_bin, p3_meta = prefix_decls(NAT_ADD_SUCC, 3)
    self.assertEqual(p3_meta["decl_count"], 3)
    self.assertEqual(p3_meta["decl_names"], full_meta["decl_names"][:3])
    self.assertTrue(p3_meta["truncated"])
    self.assertLess(len(p3_bin), len(full_bin))

    p0_bin, p0_meta = prefix_decls(NAT_ADD_SUCC, 0)
    self.assertEqual(p0_meta["decl_count"], 0)
    self.assertEqual(p0_meta["cmd_count"], 0)


class TestNDJSONCorporaIntegration(unittest.TestCase):
  """Integration tests running real lean4export NDJSON corpora through KernelRunner."""

  @classmethod
  def setUpClass(cls):
    cls.runner = KernelRunner()

  def test_nat_add_succ_ndjson(self):
    payload, meta = pack_ndjson(NAT_ADD_SUCC)
    self.assertEqual(meta["format_version"], "3.0.0")
    self.assertEqual(meta["lean_version"], "4.27.0-rc1")
    self.assertEqual(meta["decl_count"], 19)
    self.assertIn("Nat.add_succ", meta["decl_names"])

    # Prefix of first 11 decls (Nat .. Nat.below) must succeed cleanly.
    p11_bin, p11_meta = prefix_decls(NAT_ADD_SUCC, 11)
    res11 = self.runner.check_binary(p11_bin)
    self.assertTrue(
        res11.ok,
        f"Nat.add_succ prefix(11) failed: {res11.err_name}({res11.err_code})",
    )
    self.assertEqual(p11_meta["decl_names"][-1], "Nat.below")

    report = bisect_ndjson(NAT_ADD_SUCC, self.runner)
    res = report["result"]
    print(
        f"\n[Nat.add_succ.ndjson] decls={meta['decl_count']} cmds={meta['cmd_count']} "
        f"bytes={len(payload)} ok={res.ok} err={res.err_name}({res.err_code}) "
        f"err_a={res.err_a} err_b={res.err_b} canaries={res.canaries_ok} "
        f"wall_ms={res.wall_ms:.2f} failing={report['failing_index']}:{report['failing_decl']}"
    )
    self.assertTrue(res.canaries_ok)

  def test_proj_from_prop_rejected(self):
    payload, meta = pack_ndjson(PROJ_FROM_PROP)
    self.assertEqual(meta["format_version"], "3.1.0")
    self.assertEqual(meta["lean_version"], "4.27.0-rc1")
    self.assertEqual(meta["decl_names"], ["PUnit", "Wrap", "explosion_helper", "explosion"])

    report = bisect_ndjson(PROJ_FROM_PROP, self.runner)
    res = report["result"]
    print(
        f"\n[ProjFromProp/export] decls={meta['decl_count']} cmds={meta['cmd_count']} "
        f"bytes={len(payload)} ok={res.ok} err={res.err_name}({res.err_code}) "
        f"err_a={res.err_a} err_b={res.err_b} canaries={res.canaries_ok} "
        f"wall_ms={res.wall_ms:.2f} failing={report['failing_index']}:{report['failing_decl']}"
    )
    self.assertTrue(res.canaries_ok)
    self.assertFalse(
        res.ok,
        "SOUNDNESS BUG: ProjFromProp/export was accepted by lean-asm!",
    )

  def test_empty_export_accepted(self):
    payload, meta = pack_ndjson(EMPTY_EXPORT)
    report = bisect_ndjson(EMPTY_EXPORT, self.runner)
    res = report["result"]
    print(
        f"\n[Empty/export] decls={meta['decl_count']} cmds={meta['cmd_count']} "
        f"bytes={len(payload)} ok={res.ok} err={res.err_name}({res.err_code}) "
        f"canaries={res.canaries_ok} wall_ms={res.wall_ms:.2f}"
    )
    self.assertTrue(res.ok)
    self.assertTrue(res.canaries_ok)


if __name__ == "__main__":
  unittest.main(verbosity=2)
