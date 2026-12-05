#!/usr/bin/env python3
"""Tests and AOT benchmarks for wat/05_ndjson.wat streaming NDJSON parser."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from harness.build import assemble
from harness.ndjson import pack_ndjson
from harness.runner import INPUT_BUFFER_BASE, KernelRunner

CORPORA = ROOT / "corpora"
EMPTY_EXPORT = CORPORA / "nanoda_lib" / "test_resources" / "Empty" / "export"
PROJ_FROM_PROP = CORPORA / "nanoda_lib" / "test_resources" / "ProjFromProp" / "export"
NAT_ADD_SUCC = CORPORA / "Nat.add_succ.ndjson"
INIT_PRELUDE = CORPORA / "Init.Prelude.ndjson"

WAT_FILES = [
    "00_header.wat",
    "01_core.wat",
    "02_reduce.wat",
    "03_checker.wat",
    "04_io.wat",
    "05_ndjson.wat",
]


def _build_wasm() -> bytes:
  wasm_bytes, _ = assemble(files=WAT_FILES)
  return wasm_bytes


def _run_ndjson(runner: KernelRunner, raw: bytes, reinit: bool = True):
  if reinit:
    runner.init()
  n = runner.write_input(raw)
  ret, fuel_used, wall_ms = runner.call("check_ndjson", INPUT_BUFFER_BASE, n)
  decls, _, _ = runner.call("get_ndjson_decls_checked")
  err_code, err_a, err_b = runner.read_error()
  canaries_ok = runner.check_canaries()
  return {
      "ok": (ret == 1 and err_code == 0 and canaries_ok),
      "ret": ret,
      "decls": decls,
      "err_code": err_code,
      "err_a": err_a,
      "err_b": err_b,
      "canaries_ok": canaries_ok,
      "fuel_used": fuel_used,
      "wall_ms": wall_ms,
  }


def _ndjson_bytes(objs: list[dict]) -> bytes:
  return ("\n".join(json.dumps(o) for o in objs) + "\n").encode("utf-8")


class TestNDJSONWat(unittest.TestCase):
  wasm_bytes: bytes
  runner: KernelRunner

  @classmethod
  def setUpClass(cls):
    cls.wasm_bytes = _build_wasm()
    cls.runner = KernelRunner(wasm_bytes=cls.wasm_bytes, consume_fuel=True)

  def test_empty_export(self):
    raw = EMPTY_EXPORT.read_bytes()
    res = _run_ndjson(self.runner, raw)
    self.assertTrue(res["ok"], f"Empty/export failed: {res}")
    self.assertEqual(res["decls"], 0)
    self.assertEqual(res["err_code"], 0)
    self.assertTrue(res["canaries_ok"])

  def test_proj_from_prop_rejected(self):
    raw = PROJ_FROM_PROP.read_bytes()
    res = _run_ndjson(self.runner, raw)
    self.assertFalse(res["ok"])
    self.assertEqual(res["ret"], 0)
    self.assertEqual(res["err_code"], 10, f"Expected ERR_INVALID_PROJ(10), got {res}")
    self.assertTrue(res["canaries_ok"])

  def test_nat_add_succ(self):
    raw = NAT_ADD_SUCC.read_bytes()
    res = _run_ndjson(self.runner, raw)
    self.assertTrue(res["ok"], f"Nat.add_succ.ndjson failed: {res}")
    self.assertEqual(res["decls"], 19)
    self.assertEqual(res["err_code"], 0)
    self.assertTrue(res["canaries_ok"])

  def test_key_order_escapes_big_nat_and_v30(self):
    # Reversed key order, JSON escapes (\n, \", \\, \u03B1, surrogate pair),
    # large >64-bit natVal, v3.0 list-wrapped decls + inductiveVals/constructorVals without t.ctors.
    big_nat = str((1 << 100) + 9876543210123456789)
    lines = [
        '  { "meta": { "format": { "version": "3.0.0" }, "extra": [1, -2.5e3, true, false, null] } } ',
        # Reversed key order: payload before "in"
        '{"str":{"str":"Even\\u03B1","pre":0},"in":1}',
        '{"str":{"str":"Odd\\n\\"\\\\\\uD83D\\uDE00","pre":0},"in":2}',
        '{"str":{"str":"zero","pre":1},"in":3}',
        '{"str":{"str":"succ","pre":1},"in":4}',
        '{"str":{"str":"osucc","pre":2},"in":5}',
        '{"num":{"i":7,"pre":1},"in":6}',
        '{"str":{"str":"myAx","pre":0},"in":7}',
        '{"str":{"str":"myDef","pre":0},"in":8}',
        '{"str":{"str":"myThm","pre":0},"in":9}',
        '{"str":{"str":"myOpaq","pre":0},"in":10}',
        '{"str":{"str":"Quot","pre":0},"in":11}',
        '{"str":{"str":"mk","pre":11},"in":12}',
        '{"str":{"str":"u","pre":0},"in":13}',
        # Levels (payload before "il")
        '{"succ":0,"il":1}',
        '{"param":13,"il":2}',
        '{"max":[1,2],"il":3}',
        '{"imax":[2,1],"il":4}',
        # Exprs (payload before "ie")
        '{"sort":0,"ie":0}',
        '{"sort":1,"ie":1}',
        '{"bvar":0,"ie":2}',
        '{"const":{"us":[],"name":1},"ie":3}',
        '{"const":{"us":[],"name":2},"ie":4}',
        '{"forallE":{"binderInfo":"default","body":3,"type":4,"name":0},"ie":5}',
        '{"forallE":{"binderInfo":"implicit","body":4,"type":3,"name":0},"ie":6}',
        '{"forallE":{"binderInfo":"strictImplicit","body":0,"type":0,"name":0},"ie":7}',
        '{"lam":{"binderInfo":"instImplicit","body":2,"type":0,"name":0},"ie":8}',
        '{"forallE":{"binderInfo":"default","body":3,"type":3,"name":0},"ie":13}',
        '{"lam":{"binderInfo":"default","body":2,"type":3,"name":0},"ie":14}',
        f'{{"natVal":"{big_nat}","ie":9}}',
        '{"natVal":"18446744073709551615","ie":10}',
        '{"strVal":"hello\\t\\r\\nworld","ie":11}',
        '{"mdata":{"data":{"k":"v"},"expr":8},"ie":12}',
        # v3.0 mutual inductive with inductiveVals/constructorVals & out-of-order cidx
        json.dumps({
            "inductive": {
                "inductiveVals": [
                    {"name": 1, "levelParams": [], "type": 0, "numParams": 0, "isRec": True},
                    {"name": 2, "levelParams": [], "type": 0, "numParams": 0, "isRec": True},
                ],
                "constructorVals": [
                    {"name": 4, "type": 5, "induct": 1, "cidx": 1},
                    {"name": 3, "type": 3, "induct": 1, "cidx": 0},
                    {"name": 5, "type": 6, "induct": 2, "cidx": 0},
                ],
                "recursorVals": [],
            }
        }),
        # v3.0 list-wrapped axiom, def (regular/abbrev/opaque), thm, opaque, quot
        json.dumps({"axiom": [{"name": 7, "levelParams": [13], "type": 1, "isUnsafe": False}]}),
        json.dumps({
            "def": [{
                "name": 8,
                "levelParams": [],
                "type": 7,
                "value": 12,
                "hints": {"regular": 0},
                "safety": "safe",
                "all": [8],
            }]
        }),
        json.dumps({"thm": [{"name": 9, "levelParams": [], "type": 13, "value": 14, "all": [9]}]}),
        json.dumps({"opaque": [{"name": 10, "levelParams": [], "type": 7, "value": 8, "isUnsafe": False}]}),
        json.dumps({"quot": [{"name": 11, "kind": "type"}, {"name": 12, "kind": "ctor"}]}),
    ]
    raw = ("\n".join(lines) + "\n").encode("utf-8")
    res = _run_ndjson(self.runner, raw)
    self.assertTrue(res["ok"], f"v3.0/edge-cases test failed: {res}")
    # 2 mutual inductives + 1 axiom + 1 def + 1 thm + 1 opaque + 1 quot = 7
    self.assertEqual(res["decls"], 7)
    self.assertTrue(res["canaries_ok"])

  def test_malformed_inputs_no_trap(self):
    bad_inputs = [
        b"{",
        b'{"in": 1, "str": {"pre": 0, "str": "unterminated',
        b'{"in": 3000000, "str": {"pre": 0, "str": "oob"}}',
        b'{"ie": 0, "app": {"fn": 99, "arg": 0}}',
        b'{"unknown": 123}',
        b'not json at all',
    ]
    for payload in bad_inputs:
      res = _run_ndjson(self.runner, payload)
      self.assertEqual(res["ret"], 0, f"Expected failure for {payload!r}")
      self.assertEqual(res["err_code"], 12, f"Expected ERR_MALFORMED_INPUT for {payload!r}, got {res}")
      self.assertTrue(res["canaries_ok"], f"Canaries corrupted for {payload!r}")

  def test_streaming_line_by_line_api(self):
    raw_lines = NAT_ADD_SUCC.read_bytes().splitlines()
    self.runner.init()
    self.runner.call("ndj_stream_init")
    for line in raw_lines:
      n = self.runner.write_input(line)
      ret, _, _ = self.runner.call("ndj_process_line", INPUT_BUFFER_BASE, n)
      self.assertEqual(ret, 1, f"ndj_process_line failed: err={self.runner.read_error()}")
    decls, _, _ = self.runner.call("get_ndjson_decls_checked")
    self.assertEqual(decls, 19)
    self.assertEqual(self.runner.read_error()[0], 0)
    self.assertTrue(self.runner.check_canaries())

  def test_swar_string_and_skip_edge_cases(self):
    # Test SWAR 8-byte string scanning across all lengths 0..24, UTF-8 high bytes,
    # escapes at every alignment offset 0..7, and SWAR skip_value on long meta strings.
    lines = [
        json.dumps({
            "meta": {
                "long_ascii": "a" * 64,
                "escaped_meta": "01234567\\\"89abcdef\\\\ghijklmn\\n",
                "utf8_meta": "αβγδεζηθικλμνξοπρστυφχψω🚀🎉",
                "nested": [[1, 2, 3], {"k": "v" * 33}],
            }
        }),
    ]
    idx = 1
    for length in range(0, 25):
      s = "x" * length
      lines.append(json.dumps({"in": idx, "str": {"pre": 0, "str": s}}))
      idx += 1
    # Escapes at every byte offset 0..7 within an 8-byte word
    for off in range(8):
      s = ("a" * off) + '\"\\' + ("b" * (12 - off))
      lines.append(json.dumps({"in": idx, "str": {"pre": 0, "str": s}}))
      idx += 1
    # UTF-8 multibyte strings (bytes >= 0x80) at various lengths
    for u in ["α", "αβγδ", "🚀", "prefix_αβγδεζηθ_suffix"]:
      lines.append(json.dumps({"in": idx, "str": {"pre": 0, "str": u}}))
      idx += 1
    raw = ("\n".join(lines) + "\n").encode("utf-8")
    res = _run_ndjson(self.runner, raw)
    self.assertTrue(res["ok"], f"SWAR edge cases failed: {res}")
    self.assertTrue(res["canaries_ok"])

    # Unescaped control chars (< 0x20) in string, key, or skipped value must be rejected without trapping
    ctrl_inputs = [
        b'{"in":1,"str":{"pre":0,"str":"bad\x01ctrl"}}',
        b'{"in":1,"str":{"pre":0,"str":"01234567\x0bctrl"}}',
        b'{"in":1,"str":{"pre":0,"str":"bad\nnewline"}}',
        b'{"meta":{"k":"01234567\x07bell"}}',
        b'{"in\x01":1}',
    ]
    for payload in ctrl_inputs:
      r = _run_ndjson(self.runner, payload)
      self.assertEqual(r["ret"], 0, f"Expected failure for control char payload {payload!r}")
      self.assertEqual(r["err_code"], 12, f"Expected ERR_MALFORMED_INPUT for {payload!r}, got {r}")
      self.assertTrue(r["canaries_ok"])

  def test_expr_reclamation_hook_bounds_live_exprs(self):
    # Verify high-water transient Expr reclamation policy runs cleanly on Init.Prelude.ndjson
    # without unnecessary cache-epoch flushes, and directly test $expr_mark / $expr_reclaim.
    raw_ndjson = INIT_PRELUDE.read_bytes()
    res = _run_ndjson(self.runner, raw_ndjson)
    self.assertTrue(res["ok"], f"Init.Prelude.ndjson failed: {res}")
    self.assertEqual(res["decls"], 1837)
    live_exprs, _, _ = self.runner.call("expr_mark")
    # Init.Prelude stays well below the 12M high-water mark so caches stay warm
    self.assertGreater(live_exprs, 50000)
    self.assertLess(live_exprs, 300000, f"Unexpected live Expr count on Init.Prelude: {live_exprs}")
    self.assertTrue(res["canaries_ok"])

    # Directly verify $expr_reclaim rewinds $g_expr_cnt cleanly to a saved mark
    reclaim_target = live_exprs - 1024
    self.runner.call("expr_reclaim", reclaim_target)
    after_reclaim, _, _ = self.runner.call("expr_mark")
    self.assertEqual(after_reclaim, reclaim_target)
    self.assertTrue(self.runner.check_canaries())

  def test_init_prelude_full_and_aot_benchmark(self):
    self.assertTrue(INIT_PRELUDE.exists(), f"Missing {INIT_PRELUDE}")
    raw_ndjson = INIT_PRELUDE.read_bytes()

    # 1. Correctness check with fuel metering
    res = _run_ndjson(self.runner, raw_ndjson)
    self.assertTrue(res["ok"], f"Init.Prelude.ndjson failed: {res}")
    self.assertEqual(res["decls"], 1837)
    self.assertEqual(res["err_code"], 0)
    self.assertTrue(res["canaries_ok"])

    # 2. AOT benchmark: pure in-Wasm check_ndjson vs Python pack_ndjson + check_binary
    aot_bytes = KernelRunner.precompile_aot(wasm_bytes=self.wasm_bytes, consume_fuel=False)
    aot_runner = KernelRunner.from_aot(aot_bytes=aot_bytes, consume_fuel=False)

    # Warmup
    _run_ndjson(aot_runner, raw_ndjson)

    # Best-of-3 pure in-Wasm check_ndjson
    ndjson_times = []
    for _ in range(3):
      r = _run_ndjson(aot_runner, raw_ndjson)
      self.assertTrue(r["ok"])
      self.assertEqual(r["decls"], 1837)
      ndjson_times.append(r["wall_ms"])
    best_ndjson_ms = min(ndjson_times)

    # Python pack_ndjson + AOT check_binary
    t0 = time.perf_counter()
    bin_payload, meta = pack_ndjson(INIT_PRELUDE)
    py_pack_ms = (time.perf_counter() - t0) * 1000.0
    self.assertEqual(meta["decl_count"], 1837)

    # Warmup + best-of-3 check_binary
    aot_runner.check_binary(bin_payload)
    bin_times = []
    for _ in range(3):
      br = aot_runner.check_binary(bin_payload)
      self.assertTrue(br.ok)
      bin_times.append(br.wall_ms)
    best_bin_ms = min(bin_times)

    parse_overhead_ms = best_ndjson_ms - best_bin_ms
    print(
        f"\n[Init.Prelude.ndjson AOT Benchmark — {len(raw_ndjson):,} B, 1,837 decls]\n"
        f"  In-Wasm check_ndjson (parse+check): {best_ndjson_ms:7.2f} ms\n"
        f"  AOT check_binary (check only):      {best_bin_ms:7.2f} ms\n"
        f"  In-Wasm NDJSON parse overhead:      {parse_overhead_ms:7.2f} ms\n"
        f"  Python pack_ndjson + check_binary:  {py_pack_ms + best_bin_ms:7.2f} ms "
        f"(pack={py_pack_ms:.2f} ms + check={best_bin_ms:.2f} ms)\n"
        f"  End-to-end speedup:                 {(py_pack_ms + best_bin_ms) / best_ndjson_ms:6.2f}x"
    )
    self.assertLess(best_ndjson_ms, 350.0, f"Too slow: {best_ndjson_ms:.2f} ms >= 350 ms")
    self.assertLess(parse_overhead_ms, 35.0, f"Parse overhead too high: {parse_overhead_ms:.2f} ms >= 35 ms")


if __name__ == "__main__":
  unittest.main(verbosity=2)
