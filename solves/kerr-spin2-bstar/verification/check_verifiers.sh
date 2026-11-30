#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD/.build/tmp" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p "$TMPDIR"
python_bin=${PYTHON:-python3}
if ! "$python_bin" -B -c 'import sympy' 2>/dev/null && [[ -z ${PYTHON:-} && -x "$HOME/judge-bench/bin/python" ]]; then
    python_bin="$HOME/judge-bench/bin/python"
fi
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined \
    -fno-sanitize-recover=undefined verify_kerr.cpp -lcrypto -o .build/verify_kerr
"$python_bin" -B seed/verify_kerr.py > .build/seed.stdout
.build/verify_kerr > .build/cpp.stdout
cmp .build/seed.stdout .build/cpp.stdout
cat .build/cpp.stdout

# Both checkers must reach the critical sector and reject the stronger positive
# polynomial. The baseline run also checks a strictly subextremal counterexample.
status=0
.build/verify_kerr --tight-lower > .build/cpp-mutant.stdout 2> .build/cpp-mutant.stderr || status=$?
[[ "$status" == 1 ]]
grep -Fx 'Bernstein certificate failed' .build/cpp-mutant.stderr
status=0
PYTHONPATH="seed${PYTHONPATH:+:$PYTHONPATH}" "$python_bin" -B - <<'PY' > .build/seed-mutant.stdout 2> .build/seed-mutant.stderr || status=$?
import verify_kerr as v
v.lower = v.Q(15057250605, 100000000)
v.main()
PY
[[ "$status" == 1 ]]
grep -Fx 'ArithmeticError: Bernstein certificate failed' .build/seed-mutant.stderr
cmp .build/cpp-mutant.stdout .build/seed-mutant.stdout
[[ $(tail -1 .build/cpp-mutant.stdout) == 'ell=2, m=1: order 10, 1 Bernstein leaves, C2>151' ]]
sha256sum .build/{seed,cpp}.stdout
