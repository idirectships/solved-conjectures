#!/usr/bin/env bash
# ==============================================================================
# Solved Conjectures — Four-Gate Verification Harness
# Beacon Light · iDirect Ships (https://idirectships.com/beacon-light)
#
# Runs Gate 2/3 (Lean 4.33.1 + Mathlib kernel check with -DwarningAsError=true
# and #print axioms audit) and Gate 4 (independent exact-arithmetic Python
# verification) across all repository entries.
#
# Usage:
#   ./scripts/verify_all.sh                     # Auto-detects Lean/Mathlib + runs Python
#   MATHLIB_PROJECT_DIR=/path/to/mathlib-ws ./scripts/verify_all.sh --require-lean
#   ./scripts/verify_all.sh --python-only       # Run Gate 4 exact-arithmetic suite only
# ==============================================================================

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ENTRIES=(
  "lew-simplicial-high-indices"
  "lew-second-index-and-surfaces"
  "lew-triple-junctions-and-suspensions"
  "lew-pseudomanifolds-through-fifteen"
  "generically-weighted-eigenvector-coordinates"
  "laplacian-adjacency-rank-bound"
  "cazenave-featured-spectral-conjectures"
  "six-spectral-graph-counterexamples"
  "one-joined-path-trees"
)

MODE="auto"
for arg in "$@"; do
  case "$arg" in
    --python-only)
      MODE="python-only"
      ;;
    --require-lean)
      MODE="require-lean"
      ;;
    -h|--help)
      sed -n '2,14p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

LEAN_WS="${MATHLIB_PROJECT_DIR:-}"
if [[ -z "$LEAN_WS" && -f "$ROOT_DIR/lakefile.toml" ]]; then
  LEAN_WS="$ROOT_DIR"
fi

HAVE_LEAN=0
if [[ "$MODE" != "python-only" ]] && command -v lake >/dev/null 2>&1 && [[ -n "$LEAN_WS" && -d "$LEAN_WS" ]]; then
  HAVE_LEAN=1
fi

if [[ "$MODE" == "require-lean" && "$HAVE_LEAN" -eq 0 ]]; then
  echo "[ERROR] --require-lean specified, but lake or MATHLIB_PROJECT_DIR (containing a Mathlib Lake workspace) was not found." >&2
  exit 1
fi

echo "========================================================================"
echo "Solved Conjectures — Verification Suite"
echo "Root: $ROOT_DIR"
echo "Entries: ${#ENTRIES[@]}"
echo "========================================================================"

for entry in "${ENTRIES[@]}"; do
  entry_dir="$ROOT_DIR/solves/$entry"
  lean_file="$entry_dir/Proof.lean"
  py_file="$entry_dir/verify.py"

  echo ""
  echo "------------------------------------------------------------------------"
  echo "Entry: $entry"
  echo "------------------------------------------------------------------------"

  if [[ ! -f "$lean_file" ]]; then
    echo "[FAIL] Missing $lean_file" >&2
    exit 1
  fi
  if [[ ! -f "$py_file" ]]; then
    echo "[FAIL] Missing $py_file" >&2
    exit 1
  fi

  # Static hygiene check on all *.lean files in entry_dir: strip comments and check for sorry/admit
  for lf in "$entry_dir"/*.lean; do
    if ! python3 - "$lf" <<'PY'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
prev = None
while prev != src:
    prev = src
    src = re.sub(r"/-((?!/-|-/).)*?-/", " ", src, flags=re.S)
src = re.sub(r"--[^\n]*", " ", src)
if re.search(r"\b(sorry|admit|sorryAx)\b", src):
    sys.exit(1)
PY
    then
      echo "[FAIL] Detected forbidden sorry/admit token in $lf" >&2
      exit 1
    fi
    echo "[PASS] Static hygiene audit: 0 sorry / 0 admit ($lf)"
  done

  # Gate 2 & Gate 3: Lean 4 + Mathlib kernel & axiom verification
  if [[ "$HAVE_LEAN" -eq 1 ]]; then
    for lf in "$entry_dir"/*.lean; do
      echo "[RUN ] Gate 2 & 3: (cd $LEAN_WS && lake env lean -DwarningAsError=true $lf)"
      if ! axiom_out="$(cd "$LEAN_WS" && lake env lean -DwarningAsError=true "$lf")"; then
        printf '%s\n' "$axiom_out" >&2
        exit 1
      fi
      printf '%s\n' "$axiom_out"
      python3 - "$lf" "$axiom_out" <<'PYAX'
import re
import sys
from pathlib import Path

queries = set(re.findall(r"^#print axioms (\S+)", Path(sys.argv[1]).read_text(), re.M))
reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", sys.argv[2])
if not queries or {name for name, _ in reports} != queries:
    sys.exit("Missing or unexpected axiom report")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, dependencies in reports:
    extra = {axiom.strip() for axiom in dependencies.split(",") if axiom.strip()} - allowed
    if extra:
        sys.exit(f"Unexpected axiom dependencies for {name}: {sorted(extra)}")
PYAX
      echo "[PASS] Gate 2 & 3: Lean kernel + standard-axiom audit passed for $lf"
    done
  else
    echo "[SKIP] Gate 2 & 3: Local Mathlib Lake workspace not configured (set MATHLIB_PROJECT_DIR to run live Lean kernel build; recorded transcript in solves/$entry/verification.txt)"
  fi

  # Gate 4: Independent exact-arithmetic Python checker(s)
  for pf in "$entry_dir"/verify*.py; do
    echo "[RUN ] Gate 4: python3 solves/$entry/$(basename "$pf")"
    python3 "$pf"
    echo "[PASS] Gate 4: Exact-arithmetic check passed for $(basename "$pf")"
  done
done

echo ""
echo "========================================================================"
echo "ALL VERIFICATION CHECKS COMPLETED SUCCESSFULLY (${#ENTRIES[@]}/${#ENTRIES[@]} ENTRIES)."
echo "========================================================================"
