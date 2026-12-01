# Erdős Problem #128 — Certified Universal $\frac{2449}{100000}$ Sparse-Half Bound and Exact $\frac{1}{50}$ Families

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)  
**Scope:** `[SUB-PORTION ONLY]` — Certified universal bound $T = 2449/100000 = 0.02449$ (gap $449/100000$ to the open $1/50$ conjecture), plus exact sharp $1/50$ theorems for all weightings of the Andrásfai graph $A_3$ and all convex mixtures of two uniform pentagons.

## Key Results

1. **Certified Universal Sparse-Half Bound ($T = 2449/100000$):** Every finite simple triangle-free graph on $n$ vertices contains an induced subgraph on $\lfloor n/2\rfloor$ vertices spanning at most
   $$\frac{2449}{100000}\,n^2 = 0.02449\,n^2$$
   edges. This improves the $491/20000 = 0.02455$ bound by $3/50000 = 0.00006$ and narrows the gap to the Erdős–Faudree–Pach–Spencer conjectured $1/50 = 0.02$ to $449/100000 = 0.00449$.
   - Certified in exact rational arithmetic (`fractions.Fraction` + outward-rounded `math.isqrt`, zero floats) across **65 dense leaves** and **50,422 general leaves**, using the Balogh–Clemen–Lidický maximum-cut density budgets ($I = 2/47$, $M = 3197/20000$), a 5-position cubic Gram certificate ($\mathbb{E}[C_{vw}^3] \ge 0$) with shifted-square row-variance coupling, 8-bin latent independent-pool partitioning, and one-class densification.
2. **Exact Sharp $1/50$ Families:**
   - **All weightings of the 8-vertex Andrásfai graph $A_3$:** Every probability weighting $w \in \Delta_7$ of $A_3$ satisfies $\beta(A_3, w) \le 1/50$ (sharp on induced $C_5$ faces), certified via a 7-simplex triple-mass decomposition and pairwise-compatible fractional halves across all **5,040** maximal barycentric chains modulo cyclic rotation.
   - **All convex mixtures of two uniform pentagons:** Every convex mixture of two uniform $5$-cycles under any triangle-free crossing relation (including shared vertices) satisfies $\beta \le 1/50$, certified exhaustively across all **25,531** admissible crossing relations.
3. **Two Disproved Maximum-Cut Shortcuts:**
   - On $C_5$ with maximum cut $X=\{0,2\}$, $Y=\{1,3,4\}$, the oriented $Y$-edge cubic sum is $-2/9 < 0$ (so cubic positivity holds only globally via the full Gram matrix, not on $Y$-edges alone).
   - On a 6-vertex triangle-free graph with maximum cut $X=\{0,1,2\}$, $Y=\{3,4,5\}$, the conditional 1-step walk variance satisfies $1/324 > 2/729 = \operatorname{Var}(S)/9$ (refuting naive conditional walk-variance contraction).

**Honest scope:** The universal Erdős–Faudree–Pach–Spencer $1/50$ conjecture remains open in general. The universal bound relies on the published Balogh–Clemen–Lidický cut budgets ($I = 2/47$, $M = 3197/20000$) as external inputs.

## Verification

Requires Python 3.10+ (standard library only; tested in isolated mode `-I -S`):

```sh
python3 -I -S hard_certificate_v2.py           # exit 0 (65 dense + 50,422 general leaves)
python3 -I -S hard_certificate_v2.py --mutate  # exit 1 (negative control: cubic Gram disabled)
```

- **Manuscript:** [`paper.pdf`](./paper.pdf) ([`paper.tex`](./paper.tex))
- **Verification guide, observed transcripts & SHA-256 digests:** [`VERIFY.md`](./VERIFY.md), [`RUN_MAIN.txt`](./RUN_MAIN.txt), [`RUN_MUTATE.txt`](./RUN_MUTATE.txt)
- **Exact verifier & inherited helper modules:** [`hard_certificate_v2.py`](./hard_certificate_v2.py), [`certificate.py`](./certificate.py), [`audit.py`](./audit.py), [`verify.cpp`](./verify.cpp), [`audit.hpp`](./audit.hpp), [`rational.hpp`](./rational.hpp)
