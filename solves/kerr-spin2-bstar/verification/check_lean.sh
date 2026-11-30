#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=4 TMPDIR="$PWD/.build/tmp"
mkdir -p "$TMPDIR"
packages=${MATHLIB_PACKAGES:-"$HOME/open-math-agents/.oma/formal-conjectures/.lake/packages"}
if [[ $(cat "$packages/mathlib/lean-toolchain") != $(cat lean-toolchain) ]]; then
    echo 'Set MATHLIB_PACKAGES to a built Lean 4.33.1 mathlib package directory.' >&2
    exit 1
fi
export LEAN_PATH="$PWD/.build"
for dir in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dir"; done
lean_bin=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"}
"$lean_bin" --version | grep -F 'version 4.33.1,'
lean_args=(-j1 -DwarningAsError=true)
if (( $# )); then exec "$lean_bin" "${lean_args[@]}" "$@"; fi

# Re-elaborate all local dependencies in order, even when an old .olean exists.
for module in KerrCore KerrAngular KerrModes KerrPolynomial KerrGroundData KerrHorner KerrResidual \
              KerrTrials KerrTransfer KerrWitness KerrQuadratic KerrGroundBounds KerrFloor; do
    echo "Checking $module"
    "$lean_bin" "${lean_args[@]}" -o ".build/$module.olean" "$module.lean"
done
