#!/usr/bin/env bash
# Export the entire `verify/` formal verification suite (module `Verify` and all
# transitive dependencies) to Lean 4 NDJSON 3.x format using `lean4export`.
#
# Usage:
#   scripts/export_verify.sh [OUTPUT_NDJSON] [MODULE]
#
# Defaults:
#   OUTPUT_NDJSON = /tmp/verify_self.ndjson
#   MODULE        = Verify
#
# Environment overrides:
#   LAKE          Path to `lake` binary (default: `lake` in PATH or ~/.elan/bin/lake)
#   LEAN4EXPORT   Path to `lean4export` binary (auto-detected from corpora/lean4export)

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

OUT_PATH="${1:-/tmp/verify_self.ndjson}"
MODULE="${2:-Verify}"

# Locate lake
if [[ -z "${LAKE:-}" ]]; then
  if command -v lake >/dev/null 2>&1; then
    LAKE="$(command -v lake)"
  elif [[ -x "${HOME}/.elan/bin/lake" ]]; then
    LAKE="${HOME}/.elan/bin/lake"
  else
    echo "ERROR: could not locate 'lake'. Set LAKE=/path/to/lake." >&2
    exit 1
  fi
fi

# Locate lean4export (check local repo first, then git common-dir main worktree)
find_lean4export() {
  if [[ -n "${LEAN4EXPORT:-}" && -x "${LEAN4EXPORT}" ]]; then
    echo "${LEAN4EXPORT}"
    return 0
  fi
  local local_bin="${REPO_ROOT}/corpora/lean4export/.lake/build/bin/lean4export"
  if [[ -x "${local_bin}" ]]; then
    echo "${local_bin}"
    return 0
  fi
  local git_common
  if git_common="$(git -C "${REPO_ROOT}" rev-parse --git-common-dir 2>/dev/null)"; then
    local main_root
    main_root="$(cd "${REPO_ROOT}" && cd "${git_common}/.." && pwd)"
    local main_bin="${main_root}/corpora/lean4export/.lake/build/bin/lean4export"
    if [[ -x "${main_bin}" ]]; then
      echo "${main_bin}"
      return 0
    fi
  fi
  return 1
}

if ! LEAN4EXPORT_BIN="$(find_lean4export)"; then
  echo "ERROR: could not locate lean4export binary (checked corpora/lean4export/.lake/build/bin/lean4export)." >&2
  exit 1
fi

VERIFY_DIR="${REPO_ROOT}/verify"
if [[ ! -d "${VERIFY_DIR}" ]]; then
  echo "ERROR: verify directory not found at ${VERIFY_DIR}" >&2
  exit 1
fi

# Ensure module .olean exists (build if missing)
MODULE_PATH="${MODULE//.//}"
if [[ ! -f "${VERIFY_DIR}/.lake/build/lib/lean/${MODULE_PATH}.olean" ]]; then
  echo "[export_verify] Building ${MODULE} in ${VERIFY_DIR}..." >&2
  (cd "${VERIFY_DIR}" && "${LAKE}" build "${MODULE}")
fi

mkdir -p "$(dirname "${OUT_PATH}")"
TMP_OUT="${OUT_PATH}.tmp.$$"
trap 'rm -f "${TMP_OUT}"' EXIT

echo "[export_verify] Exporting ${MODULE} -> ${OUT_PATH}" >&2
echo "[export_verify]   lake        = ${LAKE}" >&2
echo "[export_verify]   lean4export = ${LEAN4EXPORT_BIN}" >&2

T0="$(date +%s%3N)"
(cd "${VERIFY_DIR}" && "${LAKE}" env "${LEAN4EXPORT_BIN}" "${MODULE}" > "${TMP_OUT}")
mv -f "${TMP_OUT}" "${OUT_PATH}"
T1="$(date +%s%3N)"

ELAPSED_MS=$((T1 - T0))
SIZE_BYTES="$(stat -c%s "${OUT_PATH}")"
SIZE_MIB="$(awk -v b="${SIZE_BYTES}" 'BEGIN { printf "%.2f", b / (1024*1024) }')"
LINE_COUNT="$(wc -l < "${OUT_PATH}")"

echo "[export_verify] Done in ${ELAPSED_MS} ms: ${OUT_PATH} (${SIZE_MIB} MiB, ${SIZE_BYTES} bytes, ${LINE_COUNT} lines)" >&2
