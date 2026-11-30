# GR #14 — Certified Kerr–de Sitter spin-weight hierarchy of quasinormal modes

Status: **machine-checked arithmetic certificate + paper proof sketch.** The analytic lemmas
(Section 3) are argued on paper following `10.5281/zenodo.24680594`; only their finite arithmetic
hypotheses are machine-checked (Python, exact integers) and the integer skeleton of the
conclusions is kernel-checked in Lean. Nothing below is claimed beyond that.

## 1. Result

Units: mean of the horizon radii = 1, `r_+ = 1-e`, `r_c = 1+e`, field dependence
`e^{-iωt+imφ}`, Killing time/azimuth of the Boyer–Lindquist-type KdS chart (matching `10.5281/zenodo.24680594`). Parameter box:

    2^-24 <= e <= 2^-24 + 2^-37,    2^-27 <= a <= 2^-27 + 2^-38,    Q = 0, Λ > 0.

(So `r_c/r_+ = 1 + O(2^-23)` — see BLACKBOARD §0.)

**Theorem (certified).** For every `(e,a)` in the box and every mode
`(s, l, m)` with `s ∈ {-2,-1,0,1,2}`, `l ∈ {1,2}`, `|s| ≤ l`, `m = ±1`
(16 modes), the coupled spin-weighted spheroidal/radial problem has **exactly one**
simple resonance `(λ, ω)` on the continued Nariai branch inside the frequency disk
`|v - v0| ≤ 2^-17` (angular disk `|λ - λ0| ≤ 2^-42`), where `v = (Ξ/e)[(1+a²)ω - a m]`.
Its frequency lies in the enclosures below (numerators over `2^48`, outward rounded):

| class (same for every member) | m | Re ω | -Im ω |
|---|---|---|---|
| l=1, s ∈ {0,±1} | +1 | [24291194, 24295184] | [8388479, 8389761] |
| l=1, s ∈ {0,±1} | −1 | [20095866, 20099856] | [8388479, 8389761] |
| l=2, s = ±2     | +1 | [34585963, 34591210] | [8388479, 8389761] |
| l=2, s = ±2     | −1 | [30390635, 30395882] | [8388479, 8389761] |
| l=2, s ∈ {0,±1} | +1 | [42327374, 42333566] | [8388479, 8389761] |
| l=2, s ∈ {0,±1} | −1 | [38132046, 38138238] | [8388479, 8389761] |

* **Rotational (Zeeman) splitting**, computed on a common metric before rounding:
  `Re(ω(+1) − ω(−1)) ∈ [4194047, 4196609]/2^48` for every certified `(s,l)`
  (scalar dipole `10.5281/zenodo.24680594`, s=0, l=1: `[4194175, 4196481]`; ours is wider because the disk is `2^-17`, not `2^-18`).
* **Spin-weight hierarchy** (disjoint enclosures, each `m`):
  `Re ω(l=1) < Re ω(l=2, |s|=2) < Re ω(l=2, s∈{0,±1})`. At fixed `l = 2` the gravitational
  modes lie strictly *below* the scalar/EM modes (Nariai `c = 4` vs `6`).
* **Unresolved, honestly:** `s = 0, +1, −1` at equal `l` (identical disk centre), `s` vs `−s`
  (isospectral at the Nariai level; both certified in the same disk), and the damping order of
  `m = ±1` (enclosures identical). Widths are dominated by variation across the parameter box
  (~`2^-37`), not by the `2^-48` denominator.

`--alt` repeats the whole certificate on an independent box
(`e ∈ 3·2^-26 + [0,2^-38]`, `a ∈ 5·2^-29 + [0,2^-39]`), different radii/weights
(`H = 2^-16`, `L = 2^-40`, `ρ_ang = 3`, `ρ_rad = 9`) with its own enclosures (see Lean `Alt`).

## 2. Equations and charts

Full derivation, the source erratum and checks are in `BLACKBOARD.md` §2. In brief
(Suzuki–Takasugi–Umetsu Teukolsky equations for KdS):

* radial `Δ^{-s}(Δ^{s+1}R')' + [(Ξ²K² − isΞKΔ')/Δ + 4isΞωr − 2hμ_s r² + 2s(1−α) − λ]R = 0`,
* angular: spin-weighted de Sitter spheroidal equation, `D = 1+αx²`, singular at `x=±1, ±i/√α, ∞`,
* `s = 0` is the **minimally coupled** scalar (`μ_0 = κ_0 = 0`, matching `10.5281/zenodo.24680594`);
  `s ≠ 0` are the genuine Teukolsky fields (`κ = 1`, `μ_s = (s+1)(2s+1)`).
* The printed angular equation (3.1) of the source has a sign typo in `2m(1+α)ξ`;
  the operator form (2.7) and the Kerr limit fix the sign (BLACKBOARD §2).

Taylor charts (all polynomial coefficients, one denominator `G` resp. `D`):

* radial `R = (1+x)^{-s}exp(∫ixU/g) y`, `A=(1−x²)G`, `B=−2(s+x)G+2ixU+(s+1)(1−x²)G'`,
  `C = (s+s²)[G+(x−1)G'] + i(xU)' + 4isW(1+ex) − 2hμ_s(1+ex)² + 2s(1−α) − λ + [U²+is(x−1)G'U]/G`;
* angular `S=(1−x)^{|m+s|/2}(1+x)^{|m−s|/2} y`, `A=D(1−x²)`, explicit `B`, `C=C_p/D`
  (degree-4 `C_p` in the verifier).

Nariai base (`a=e=0`): `C = F(v) = v²+iv−c`, `c = l(l+1)` (`s=0,±1`), `l(l+1)−2` (`|s|=2`), i.e.
`v0 = (√(4c−1) − i)/2` — the Cardoso–Lemos Nariai spectra of scalar/EM/gravitational modes.
Angular base: `λ0 = l(l+1) − s(s−1)`, diagonal `d_n = −(n−k)(n+k+2M+1)`, `M = max(|m|,|s|)`,
pivot `k = l − M` (Jacobi degree).

## 3. Proof structure (paper argument; arithmetic machine-checked)

Weighted algebra `X_ρ`: `‖y‖ = Σ|c_n|ρ^n`, submultiplicative; `ρ_ang = 4`, `ρ_rad = 8`.

**Lemma 1 (kernel = regular solutions).** The next singularities of each chart (zeros of `G`,
`D`) lie at `|x| ≳ 2^24`, far outside `ρ`. A solution analytic at both `x = ±1` continues
analytically to that large disk (monodromy argument as in `10.5281/zenodo.24680594`); conversely kernel
elements are analytic at both ends. Non-resonance of the Frobenius exponents
(`s + 2iw₋`, `−s + 2iw₊`, `w = U/(2G)`) holds because the verifier proves `Re U(±1) > 0`, `G(±1) > 0`.

**Lemma 2 (pivot Schur with triangular cancellation).** Split `L = L_b + L_p` into the exact
base operator (diagonal `d_n` plus the degree-lowering terms `n(n−1)x^{n−2}`, `β n x^{n−1}`) and
a small perturbation. With `T = diag(1/d_n)` off the pivot, `R = (QLT − I)|_{QX}`,
`q = q_b + q_p < 1` is certified column by column (exact for `n ≤ 64`, analytic tail).
Normalizing `c_k = 1`, the kernel equation reduces to `s = [Lx^k]_k − P L T (I+R)^{-1} Q L x^k = 0`.
Because `L_b` only lowers degree, the O(1) base terms cannot feed back into the pivot row;
only `z_{>k}`, of norm `≤ π_k/(1−q) + q_p‖b‖/((1−q)(1−q_b))`, does, giving
`|s − [Lx^k]_k| ≤ ε_s = b_φ‖z_{>k}‖ + q_p‖z‖`. (The naive bound `qη/(1−q)` would fail for `k ≥ 1`.)

**Lemma 3 (angular count).** On `|λ−λ0| = L`, `|s(λ) − (λ−λ0)| < L` (certified for every
mode, worst case `≈ 0.30 L`). Rouché: exactly one simple zero `λ(v)`, holomorphic in `v`.

**Lemma 4 (radial count).** With `λ = λ(v)` inserted (`|λ−λ0| ≤ L` is all that is used), on
`|v−v0| = H`: `|s(v) − F(v)| ≤ |C(0)−F| + ε_s < (H−ε)(√(4c−1)−H−ε) ≤ |F(v)|` (certified for every mode;
worst ratio `0.70` for `s = ±2`). Rouché: exactly one simple zero in the disk.

**Observables.** `ω = (e v/Ξ + a m)/(1+a²) = m·a/(1+a²) + t v`, `t = e/(Ξ(1+a²))`; enclosures
use directed rounding on a `2^-120` grid and are rounded outward to `2^-48`.
Branch continuity: all bounds are proved on the closed rectangle `[0,e1]×[0,a1]`, which contains the
spherical/Nariai limit of the scaled equations (this is continuity in the *scaled* equations).

## 4. What the files do

| file | role |
|---|---|
| `verify_gr14_kds_spin.py` | AST self-gate (float/complex literals, `ast.Div`, `float`/`complex`/`sqrt` names, numeric imports, negative exponents) **before** execution; exact-integer interval certificate. `python3 -I -S … ` → exit 0 (`PASS …`). |
| `… --alt` | independent box, radii, weights, enclosures; exit 0 |
| `… --mutate` | 8 AST probes + 8 corrupted claims (wrong discriminant, wrong `λ0`, conformal s=0, wrong pivot, reversed ordering, `ρ=1`, tiny `H`, sign-flipped angular chart). All rejected → exit 1 (exit 2 if any is wrongly accepted). |
| `Challenge/Basic.lean` | Lean 4.33.1, `import Std` only, `-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`; axioms in `LEAN_AXIOMS.txt` (⊆ `[propext, Classical.choice, Quot.sound]`; `Classical.choice` is not even used). |
| `dev/` | symbolic derivation (sympy), numeric chart checks, independent root-finder, Lean-numeral cross-check. Not part of the certificate. |

Inside the verifier, the **matching-point check** re-derives the radial and angular chart
coefficients from the first-principles Teukolsky forms with exact rational (Gaussian) arithmetic at
three points, for `s = −2..2`, `m = ±1`, and compares them with the very polynomials the
certificate uses (difference `< 2^-90`). This is what catches chart-transcription errors.

## 5. Independent (non-rigorous) numerical cross-check

`dev/numeric_qnm.py` solves the coupled `(λ, v)` problem by truncated Taylor charts in 40-digit
mpmath (a separate code path from the verifier). At the box midpoint every root lies at
`|v − v0| ≈ 10^-14` (far inside the certified `2^-17`), and each resulting `Re ω`, `−Im ω`
numerator falls inside the certified enclosure (main and alt boxes; `dev/numeric_results.txt`).
It also indicates (Unverified, not certified) that the `m=±1` damping difference is ~`10^-9` in
`2^-48` units, so a damping-order theorem would need a first-order-recentred disk.

## 6. Scope limits (read before citing)

1. Regime: `r_c/r_+ − 1 ≈ 2^-23`, `a/r_+ ≈ 2^-27` only. No `17/15` claim.
2. `s = 0` is the minimally coupled scalar. The conformally coupled Teukolsky s=0 field is **not**
   certified (its Nariai constant differs by `2/3`).
3. Boundary conditions: ingoing at `r_+` (`Δ^{-s}e^{-ikr*}`), outgoing at `r_c` (`e^{+ikr*}`),
   the standard Teukolsky/KdS convention. The Nariai isospectrality of `±s` and the
   Cardoso–Lemos values are an independent consistency check, not a proof of the convention.
4. Equations are taken from the literature (with one erratum fixed); they are verified against their
   own operator forms and the Kerr/Nariai limits, not rederived from the Einstein–Maxwell equations.
5. Lemmas 1–2 are paper arguments. Lean covers only the integer skeleton (ordering, positivity,
   widths, Nariai bookkeeping), not Rouché's theorem or the Banach-space estimates.
6. Only `l ≤ 2` and `m = ±1` are covered (`|s| = 2` needs `l ≥ 2`). Modes with `m = 0, ±2`,
   higher overtones and other branches are not covered, and no global spectral-gap statement is made.
7. Degeneracies noted in §1 are genuine non-results, not failures to run.

## 7. Reproduce

    python3 -I -S verify_gr14_kds_spin.py            # exit 0
    python3 -I -S verify_gr14_kds_spin.py --alt      # exit 0
    python3 -I -S verify_gr14_kds_spin.py --mutate   # exit 1
    lean -DwarningAsError=true Challenge/Basic.lean  # exit 0, prints the axiom list
    sh dev/check_lean_numbers.sh                     # Lean numerals == verifier output
