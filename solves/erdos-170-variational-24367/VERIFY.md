# Verification Record — Erdős #170 Continuous Autocorrelation Variational Constant

## Requirements

- Python 3.10+ (standard library only: `ast`, `os`, `sys`, `fractions`).
- No third-party packages; run in isolated mode (`-I -S`).

## 1. Integrity Check

```sh
shasum -a 256 -c SHA256SUMS
```

## 2. Exact Certificate Verification (Expected Exit Code: 0)

```sh
python3 -I -S verify_erdos_170_variational.py
```

Expected output:

```text
PRIMAL: OK - squared mass == claim exactly
DUAL:   OK - certified lower bound >= claim
Certified: I* <= 2.436776956562 (exactly 1559537252199946255651135943121/640000000000000000000000000000)
Certified: I* >= 2.434467256422 (Leech cosine kernel, omega=44934094579/10000000000)
Certified gap < 0.002309700139
```

Note: the printed 12-digit decimal strings are truncated to 12 places; the exact certified rational upper bound is `1559537252199946255651135943121/640000000000000000000000000000 = 2.43677695656241602445...`, the exact certified rational lower bound is `2.434467256422443314... > 2.434467256422`, and the certified gap is strictly `< 0.002309700140`.

## 3. Negative-Control Mutation Suite (Expected Exit Code: 1)

```sh
python3 -I -S verify_erdos_170_variational.py --mutate
```

Expected output (exit code `1` = all 5 corrupted claims rejected; exit code `3` would indicate a broken verifier):

```text
MUTANT rejected - primal: density knot lowered by 1e-3 (density < 1 on lag cell 320)
MUTANT rejected - primal: atom lowered by 1 unit (density < 1 on lag cell 1390)
MUTANT rejected - primal: claimed cost lowered (cost 1559537252199946255651135943121/640000000000000000000000000000 != claim)
MUTANT rejected - dual: claimed bound raised by 1e-6 (certified lower bound below claim)
MUTANT rejected - dual: omega moved to 4 (certified lower bound below claim)
```

## 4. What the Verifier Checks

1. **Self-enforced AST gate (`exact_source_gate`):** Parses `verify_erdos_170_variational.py` before any computation and aborts on any `float`/`complex` literal, `/` division operator, negative exponent, transcendental/rounding call, or floating-point library import.
2. **Primal certificate (`primal_check`):** Loads `n = 2000`, `c = 626600000000`, and `2001` nonnegative integer knots from `autocorrelation_v2.txt`, verifies `g(tau) >= 1` on every lag cell `[i/n, (i+1)/n]` via exact integer evaluation at thirds and cubic Bernstein positivity (`min_r 6*B_r >= 6*486*n*S^2`, minimum margin `5832000000000000 > 0` on cell `1680`), and checks exact rational equality of the squared mass.
3. **Dual certificate (`dual_bound`):** Evaluates `sin_upper(omega, terms=30)` at `omega = 44934094579/10**10` using exact rational alternating Taylor partial sums plus the positive 31st term, certifying `2 - 2*s_hi/omega >= 2434467256/10**9` (and in fact `> 2.434467256422`).
