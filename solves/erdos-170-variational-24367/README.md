# Two-Sided Exact-Arithmetic Bounds for the Erdős #170 Continuous Autocorrelation Variational Constant

Exact zero-floating-point primal and dual certificates establishing the unconditional two-sided bracket

$$2.434467256422 \;\le\; I_* \;\le\; \frac{1559537252199946255651135943121}{640000000000000000000000000000} \;=\; 2.43677695656241602445\ldots$$

for the continuous autocorrelation variational constant associated with Erdős Problem #170:

$$I_* \;=\; \inf\Bigl\{\mu([0,1])^2 \;:\; \mu \in \mathcal{M}_+([0,1]),\; \mu * \tilde{\mu} \ge \lambda|_{[-1,1]}\Bigr\}.$$

The certified bracket width is strictly less than `0.002309700140`.

## Scope and Attribution

- **Unconditionally proved here:** The exact two-sided bound on the continuous variational constant $I_*$.
- **Conditional consequence for sparse rulers ($c^2 = \lim_{N\to\infty} F(N)^2/N$):** Lluis Eriksson (`ARR-2026-10K61V251K9NX9NG`, November 30, 2026) established the exact variational equivalence $c^2 = I_*$ via an infinitesimal Ruzsa-split tower (cited here, not re-proved). Under that equivalence, our exact primal certificate improves Eriksson's upper bound `2.4374156320573504` to `2.436776956562416...`, cutting `21.6%` off the remaining gap to Leech's lower bound (`0.002948 -> 0.002310`).

## Contents

- `paper.tex` / `paper.pdf` — Self-contained manuscript proving the primal integer Bernstein certificate and dual rational Leech cosine certificate.
- `verify_erdos_170_variational.py` — Zero-dependency Python 3 verifier with a self-enforced AST gate forbidding all floating-point operations, true division, and non-exact libraries.
- `autocorrelation_v2.txt` — Exact integer primal witness ($n = 2000$ uniform cells, scale $S = 10^{12}$, endpoint atom $c = 626600000000$, and $2001$ nonnegative piecewise-linear density knots).
- `VERIFY.md` — Verification instructions, expected transcripts, and negative-control documentation.
- `SHA256SUMS` — SHA-256 integrity manifest.

## Quick Verification

```sh
python3 -I -S verify_erdos_170_variational.py
python3 -I -S verify_erdos_170_variational.py --mutate
```

The first command exits with status `0` (~4 seconds); the second (`--mutate`) exits with status `1` after rejecting all five corrupted claims.
