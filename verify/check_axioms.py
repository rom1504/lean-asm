#!/usr/bin/env python3
"""
Strict axiom allowlist checker for lean-asm formal verification (`verify/CheckAxioms.lean`).

Runs `lake env lean CheckAxioms.lean`, parses EVERY `#print axioms` line, and exits
non-zero if:
  1. Lean exits non-zero,
  2. Any theorem depends on an axiom outside the strict standard allowlist
     `{propext, Classical.choice, Quot.sound}`, or
  3. The number of audited theorems is smaller than the number of `#print axioms`
     directives in `verify/CheckAxioms.lean`.
"""

import os
import re
import shutil
import subprocess
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
CHECK_AXIOMS_LEAN = os.path.join(VERIFY_DIR, "CheckAxioms.lean")


def find_lake() -> str:
    env_lake = os.environ.get("LAKE")
    if env_lake:
        return env_lake
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = os.path.expanduser("~/.elan/bin/lake")
    if os.path.exists(elan_lake):
        return elan_lake
    return "lake"


def count_expected_directives() -> int:
    count = 0
    with open(CHECK_AXIOMS_LEAN, "r", encoding="utf-8") as f:
        for line in f:
            stripped = line.strip()
            if stripped.startswith("#print axioms "):
                count += 1
    return count


def main() -> int:
    expected = count_expected_directives()
    if expected == 0:
        print("ERROR: no `#print axioms` directives found in CheckAxioms.lean", file=sys.stderr)
        return 1

    lake = find_lake()
    proc = subprocess.run(
        [lake, "env", "lean", "CheckAxioms.lean"],
        cwd=VERIFY_DIR,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print("ERROR: `lake env lean CheckAxioms.lean` failed!", file=sys.stderr)
        if proc.stdout:
            print(proc.stdout, file=sys.stderr)
        if proc.stderr:
            print(proc.stderr, file=sys.stderr)
        return proc.returncode

    dep_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    none_re = re.compile(r"^'([^']+)' does not depend on any axioms$")

    audited = 0
    violations = []

    # Join Lean pretty-printer continuation lines (indented lines following a long theorem name)
    joined_lines = []
    for raw_line in proc.stdout.splitlines():
        if raw_line and raw_line[0].isspace() and joined_lines:
            joined_lines[-1] += " " + raw_line.strip()
        elif raw_line.strip():
            joined_lines.append(raw_line.strip())

    for line in joined_lines:
        m_none = none_re.match(line)
        if m_none:
            audited += 1
            continue
        m_dep = dep_re.match(line)
        if m_dep:
            thm = m_dep.group(1)
            axioms = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
            if bad:
                violations.append((thm, bad))
            audited += 1
            continue

    if violations:
        print("ERROR: Forbidden axioms detected in CheckAxioms.lean!", file=sys.stderr)
        for thm, bad in violations:
            print(f"  - {thm}: forbidden axioms {bad}", file=sys.stderr)
        return 1

    if audited < expected:
        print(
            f"ERROR: Expected at least {expected} `#print axioms` outputs, got {audited}!",
            file=sys.stderr,
        )
        return 1

    print(
        f"OK: {audited}/{expected} theorems audited; all axioms within strict allowlist "
        f"{sorted(ALLOWED_AXIOMS)}."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
