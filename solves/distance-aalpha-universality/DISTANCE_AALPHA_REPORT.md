# Distance A_α rank transitions — report

2026-11-30. Builds on our Nikiforov \(A_\alpha\) variance bound (DOI 10.5281/zenodo.24679485) and distance signless
Laplacian rank-transition theorem (DOI 10.5281/zenodo.24680588). Derivations are in `BLACKBOARD.md`; this file records what was checked and how
to reproduce it.

## Result in one paragraph

For D_α = αT + (1−α)D, normalised by α (D_α/α = T + θD, θ = (1−α)/α), the Brouwer-type excess
E_r(α) = U_r(D_α)/α − W − C(r+2,3) satisfies |E_r − n³F_b(r/n)| ≤ Θ(α)(n² + (n−1)R) with
Θ(α) = max(1, (1−α)/α). Paper 18's estimate is the case α ≥ 1/2; α < 1/2 is the extension. Consequently the
limiting transitions are **independent of α**: first violating rank/n → c(b) = (√(9+18b−3b²) − (3+b))/2 and last → b,
giving 3−√6 (b = 1) and (9−√69)/4 (b = 1/2) for every fixed α ∈ (0,1), so α = 1/2 recovers Paper 18 trivially.
The requested α-dependent closed-form thresholds therefore do not exist in this normalisation. The α-dependence
that is real: the finite-size multiplier Θ(α) (≈ 1/α for small α) and monotone nesting, V(α′) ⊆ V(α) for α < α′.

## Deliverables

| File | Status |
|---|---|
| `BLACKBOARD.md` | §1 interpolation and normalisation; §2 Theorems A–D with proofs; §3 witnesses; §5 gaps |
| `verify_distance_aalpha.py` | exact, zero-float; exit 0 on success, 1 under `--mutate` |
| `Challenge/Basic.lean`, `lakefile.toml`, `lean-toolchain` | algebraic bridge, Lean 4.33.1 + Mathlib v4.33.1 |
| `LEAN_AXIOMS.txt` | `#print axioms` output for 20 theorems |
| `summary.md` | short version |

## Commands and recorded outcomes

```text
$ python3 -I -S verify_distance_aalpha.py          # about 50 s
PASS  AST gate ... (7 probe snippets rejected)
PASS  rank-integral factorisations ... discriminant identity
PASS  c(b) root enclosures (12 values of b) and sign pattern of F_b
PASS  limits 3-sqrt6 (b=1) and (9-sqrt69)/4 (b=1/2) via minimal polynomials
PASS  theta(a)=(1-a)/a, 1+theta=1/a, theta<=1 iff a>=1/2, D_a = a(T+theta D) entrywise
PASS  exact enclosures: 3 witnesses x 7 alphas, extended profile estimate, interval violation sets, Descartes = inertia
PASS  alpha = 1/2 recovers Paper 18 exactly: book n=124 violating ranks are 50, 51, 52
PASS  monotonicity: violation sets nested on every witness
PASS  sharpness of the n^2 term: path full-rank excess = -n(n+1)/2, n = 2..39
PASS  certified windows converge to [c(b), b]*n, alpha in {1/2, 1/4}
ALL CHECKS PASSED                                   exit 0

$ python3 -I -S verify_distance_aalpha.py --mutate  # about 70 s
FAIL  [disc]             discriminant -3b^2 -> -2b^2
FAIL  [swap_theta]       theta = a/(1-a) instead of (1-a)/a
FAIL  [drop_rank]        alpha=1/2 book claimed to violate only ranks 50, 51
FAIL  [reverse_nesting]  nesting direction reversed
FAIL  [flip_branch]      second cubic branch sign flipped
FAIL  [no_theta_growth]  Theta fixed at 1 for every alpha
mutations rejected: 6, escaped: 0                   exit 1
```

Lean (default `lean` on this machine is 4.36.0, so the 4.33.1 binary was invoked explicitly):

```text
$ lean --version                     # 4.33.1 toolchain binary
Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
$ lean -DwarningAsError=true Challenge/Basic.lean     # exit 0, no diagnostics
'DistanceAAlpha.<each of 20 theorems>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep` finds no `sorry`, `native_decide` or `axiom` declaration in `Challenge/Basic.lean`.
Compilation used `LEAN_PATH` pointing at an already-built Mathlib v4.33.1 checkout rather than `lake build`
(no network fetch was done); `lakefile.toml` pins the same revision for a clean `lake build`, which was **not run**.

## Formalised vs. checked vs. assumed

* **Lean:** α-scaling identity, 1+θ = 1/α, θ ≤ 1 ⇔ α ≥ 1/2, θ antitone, Θ(α) case split, both profile
  factorisations, c(b) root/positivity/uniqueness/ordering, sign pattern of F_b, exact radicals for b = 1 and 1/2,
  binomial identity, path full-rank excess, convex-minimised-at-0 ⇒ monotone, nesting (spectral facts as hypotheses).
* **Python (exact):** everything numerical on three graphs (one non-tree, two trees) at α ∈ {1/10, 1/4, 1/3, 1/2, 2/3, 3/4, 9/10},
  every rank, plus integer large-n windows.
* **Assumed / Unverified:** Paper 18's discretisation bound inside Theorem A; real-rootedness behind the Descartes
  count (spot-checked by inertia); α = 0; the large-n windows are conditional on Theorem A.

## Honest limits

* The user-requested α-dependent θ₁(α), θ₂(α) are α-free; the report says so rather than inventing a dependence.
* At n ≈ 120 the finite windows are far from the limit fractions (book: 3 ranks at α = 1/2 against ≈ 21 predicted by
  the limit; comet tree: none at α = 1/2, violations only for α ≤ 1/3). The path (a tree) violates at every tested α.
* Eigenvalue enclosures use Descartes plus Sylvester inertia, not a literal Sturm chain.
* The directory is not a git repository; nothing was committed.

## SHA-256

    d25a17c0f182665d078dc99a2c71450cf7083da1c6d5a0fef948f3f3b801a5fb  BLACKBOARD.md
    1386017495c5c7aa64cacd35406b43df888b1fddc6a25653405becb796e70c10  verify_distance_aalpha.py
    e5fbe931c937318287f67668a8ef217ceafe216052bb3dae8e0af1b56ded3569  Challenge/Basic.lean
    5de1902c789fe1fb32bdaba872117b956cce983a742041ed2e439fa4c6ee574f  LEAN_AXIOMS.txt
    32bb4644b569db6bdd58ed6d6554c33ac892dc99d85ddfd1d222c6f632f0bc93  lakefile.toml
    3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain
