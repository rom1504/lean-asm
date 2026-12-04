#!/usr/bin/env python3
"""Verification tests for the official lean-kernel-arena conformance runner."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from harness import run_arena

RUN_ARENA_SCRIPT = ROOT / "harness" / "run_arena.py"


class TestArenaRunner(unittest.TestCase):
  """Verify run_arena.py discovers all 28 arena tests with zero traps/crashes."""

  def test_cli_json_zero_traps_or_crashes(self) -> None:
    proc = subprocess.run(
        [sys.executable, str(RUN_ARENA_SCRIPT), "--json"],
        capture_output=True,
        text=True,
        timeout=120.0,
        check=False,
    )
    self.assertEqual(proc.returncode, 0, msg=f"stderr={proc.stderr}")
    report = json.loads(proc.stdout)

    self.assertEqual(report["total_tests"], 28)
    self.assertEqual(len(report["results"]), 28)

    # Every test must have a parsed expected verdict from its paired .yaml
    for entry in report["results"]:
      self.assertIn(
          entry["expected"],
          ("ACCEPT", "REJECT", "EITHER"),
          msg=f"Unexpected YAML outcome for {entry['name']}: {entry['expected']}",
      )
      self.assertTrue(entry["lean_asm"]["available"])
      self.assertIn(
          entry["lean_asm"]["verdict"],
          ("ACCEPT", "REJECT"),
          msg=f"Unexpected trap/crash/timeout on {entry['name']}: {entry['lean_asm']}",
      )

    # Assert zero unexpected traps, crashes, or timeouts across all available engines
    for engine_key in ("lean_asm", "nanoda", "nano_lean"):
      summary = report["summary"][engine_key]
      if not summary["available"]:
        continue
      self.assertEqual(
          summary["traps_or_crashes"],
          [],
          msg=f"{engine_key} had unexpected traps/crashes: {summary['traps_or_crashes']}",
      )
      self.assertEqual(
          summary["timeouts"],
          [],
          msg=f"{engine_key} had timeouts: {summary['timeouts']}",
      )

    # lean-asm must pass 28/28 with zero soundness or completeness failures
    lean_summary = report["summary"]["lean_asm"]
    self.assertEqual(
        lean_summary["passed"],
        28,
        msg=f"lean-asm passed {lean_summary['passed']}/28",
    )
    self.assertEqual(
        lean_summary["false_accepts"],
        [],
        msg=f"lean-asm false accepts (soundness failures): {lean_summary['false_accepts']}",
    )
    self.assertEqual(
        lean_summary["false_rejects"],
        [],
        msg=f"lean-asm false rejects (completeness failures): {lean_summary['false_rejects']}",
    )

  def test_yaml_parser(self) -> None:
    tests = run_arena.discover_arena_tests(run_arena.DEFAULT_ARENA_TESTS_DIR)
    self.assertEqual(len(tests), 28)
    by_name = {name: expected for name, _cat, _nd, _yml, expected in tests}
    self.assertEqual(by_name["bugs/closure-level-subst"], "REJECT")
    self.assertEqual(by_name["bugs/nat-log2-not-native"], "ACCEPT")
    self.assertEqual(by_name["corner-cases/proof-param-ok"], "ACCEPT")
    self.assertEqual(by_name["corner-cases/proof-param-swap"], "EITHER")
    self.assertEqual(by_name["other/extra-rec"], "REJECT")


if __name__ == "__main__":
  unittest.main()
