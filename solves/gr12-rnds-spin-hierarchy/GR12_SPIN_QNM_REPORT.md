# Purely damped spin-s modes of Reissner–Nordström–de Sitter: certified ordering of the scalar and gravito-electromagnetic ℓ = 2 branches

Purely damped spin-$s$ quasinormal modes of Reissner–Nordström–de Sitter black holes ($\ell = 2$). Scope is stated at the end; please read it.

## Theorem (certified)

Normalise r₊ = 1. Let the horizons be (r₋, r₊, r_c) = (x, 1, z) with
|x − 57/64| ≤ 2⁻²⁴ and |z − 30| ≤ 2⁻²⁴ (closed box; Λ/3 = h = 1/(S² − B) ≈ 1.0423·10⁻³, S = x+1+z, B = x+z+xz).
Time dependence e^{−iωt}, ω = −is, β := s/κ₋ with κ₋ ≈ 0.068573 the inner-horizon surface gravity.
Consider three radial problems with ingoing condition at r₊ and outgoing condition at r_c:

* **S**: the neutral massless scalar, ℓ = 2;
* **Φ₊, Φ₋**: the vector-type (axial) gravito-electromagnetic Kodama–Ishibashi master fields, ℓ = 2,
  f(fΦ′)′ + (ω² − V±)Φ = 0, V± = (f/r²)[ℓ(ℓ+1) + 4Q²/r² + (−3M ± √(9M² + 4(ℓ−1)(ℓ+2)Q²))/r]
  (Dias–Reall–Santos, arXiv:1808.02895, eq. (4.3)).

Then for **every** parameter in the box:

| mode | bracket for s | certified β = s/κ₋ | ∂ₛ𝒟 | interior Wronskian 𝒥 |
|---|---|---|---|---|
| S, ℓ=2 | [67694, 67718]·2⁻²⁰ | ⊂ [0.941443, 0.941779] | < 0 | ≠ 0 (> 0.22) |
| Φ₊, ℓ=2 | [101548, 101572]·2⁻²⁰ | ⊂ [1.412262, 1.412598] | > 0 | ≠ 0 (> 0.40) |
| Φ₋, ℓ=2 | [101641, 101665]·2⁻²⁰ | ⊂ [1.413555, 1.413892] | > 0 | ≠ 0 (> 0.015) |

1. Each bracket contains **exactly one** purely damped mode (sign change of the exterior matching determinant 𝒟(s) at the endpoints, derivative of fixed sign over the whole bracket). The determinant is analytic on the bracket: no Frobenius index s/κ_j is an integer there (the interval evaluation would otherwise fail).
2. The interior Wronskian 𝒥 between the event-horizon solution continued inward and the inner-horizon solution of exponent −s/(2κ₋) does not vanish, so the mode has a nonzero component on the non-smooth branch at the right Cauchy horizon (the branch with power β).
3. **Strict hierarchy:** β_S < β_Φ₊ < β_Φ₋, all three > 1/2, and
   β_Φ₊ − β_S ≥ 0.470483 > 2/5 (Φ₊/Φ₋ separation ≥ 9.5·10⁻⁴).
4. By DRS (3.15), β > 1/2 is sufficient for a vector-type gravito-EM mode to be a weak solution at the Cauchy horizon (and the scalar criterion matches the KNdS dipole crossing theorem, `10.5281/zenodo.24692440`). So all three certified modes admit finite-energy extension; none of them is a strong-cosmic-censorship violation witness *by itself* (see scope).

Observation (numerical, **not part of the certificate**, `Unverified` as analysis): s/√h = 2.00000, 3.00000, 3.0028 for S, Φ₊, Φ₋ — these are de Sitter-family modes ω ≈ −i n H, n = 2 (scalar ℓ=2, also EM ℓ=1 to 6 digits) and n = 3 (gravito-EM ℓ=2), with the Φ₊/Φ₋ charge splitting being the 10⁻³ effect that is certified.

## What was proved, and how

* **Equations.** With u = 1/r and D(u) = −u⁴Δ = h(1−xu)(1−yu)(1−zu)(1+Su), the Φ± problem is the polynomial system D Φ_u = W, D W_u = (s² − D g)Φ, g = ℓ(ℓ+1) − q u + 4Q²u², with q a root of q² − 6Mq − 4(ℓ−1)(ℓ+2)Q². Φ₊ ↔ smaller root (q ≈ −1.883), Φ₋ ↔ larger root (q ≈ 7.545). The scalar is (Δφ′)′ = (r⁴s²/Δ + L)φ in r. Derivation: `paper.tex` §2.
* **q enclosure without sqrt.** q is enclosed in [q₀ ± 2⁻²⁰]; the verifier checks P(q₀−ε)<0<P(q₀+ε) (or reversed) for the whole box and that the bracket lies on one side of 3M, so exactly one root of the specified branch lies in it (monotonicity: Lean `quadratic_strict_mono/anti`).
* **Frobenius charts with certified tails.** Exterior/interior regions are mapped affinely to ξ ∈ [0,1] with exact zeros at the two moving horizons. Ordinary and horizon charts use the Frobenius and ordinary-point recurrences in `paper.tex`; infinite tails are bounded by the geometric induction (checked per chart; failing charts are halved). Dual numbers give ∂ₛ𝒟. All arithmetic is integer/rational/outward-rounded intervals on a 2⁻¹²⁰ grid.
* **Self-consistency control.** For every mode the exterior determinant is recomputed with matching point 3/4 instead of 1/2; the enclosures must overlap (Wronskian conservation). They do (agreement to within a few units in the 9th digit; see the logs).
* **Lean 4.33.1** (`Challenge/Basic.lean`, `-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`, axioms `[propext, Classical.choice, Quot.sound]`, `LEAN_AXIOMS.txt`): horizon factorisation Δ = −h(r−x)(r−y)(r−z)(r+S) from M = h(SB−C)/2, Q² = hCS; the u-polynomial factorisation; D(1/r)r⁴ = −Δ(r); positivity of the inner slope; KI discriminant and Vieta identities; q-branch monotonicity; `beta_above_half`, `beta_order`; and the exact rational margins `certified_margins` (1/2 < 0.941443, 0.941779 < 1.412262, 1.412598 < 1.413555, 2/5 < 0.470483). Lean does **not** prove the ODE enclosures; those are checked by the Python verifier.

## Reproduce

```sh
python3 -I -S verify_gr12_spin_qnm.py            # exit 0, ~8 s   (run_default.log)
python3 -I -S verify_gr12_spin_qnm.py --alt      # exit 0, ~12 s  (order 24, divisor 16; run_alt.log)
python3 -I -S verify_gr12_spin_qnm.py --mutate   # exit 1         (run_mutate.log)
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean   # exit 0
```
The verifier parses its own source before running anything and exits 3 if it finds a float/complex literal, a true division, or a `float`/`complex`/`sqrt` name (checked by planting `0.5` in a copy: exit 3). `--mutate` rejects 12 corrupted claims: swapped endpoint signs, β_S < 1/2, reversed hierarchy, shared Φ₊/Φ₋ bracket, reversed derivative sign, gap > 1/2, a bracket shifted off the root, and five AST-gate probes (float literal, `/`, `float()`, `math.sqrt`, `1j`).

## Scope and honest limits

* **Not the spectral gap.** We certify existence and uniqueness of one purely damped mode per bracket. We do not exclude other purely damped or complex modes with smaller β, so nothing here proves or disproves SCC for RNdS. A non-rigorous parity-corrected scan (grid 1/30 in β, β ≤ 2) at the nominal point showed no further sign change below these brackets; this is `Unverified`.
* **No β = 1/2 crossing.** In this slab all three branches are above 1/2. We did not locate a parameter slab where Φ± and S lie on opposite sides of 1/2; scans at r₋/r₊ = 0.5, 0.7, 0.8, 0.95 were clouded by resonance poles and were not pursued.
* **Imported, not re-proved:** the Kodama–Ishibashi/DRS potentials (4.3); the regularity criterion (3.15) (DRS state sufficiency); the identification of the non-zero 𝒥 with the β-branch. Only the axial (vector-type) sector is treated; DRS state it is isospectral to the polar sector, which we did not verify.
* **Target (B) not attempted:** Kerr–de Sitter s = ±1, ±2 needs enclosures of spin-weighted spheroidal eigenvalues with Λ; that is future work.
* The first float exploration script disagreed with the exact solver; it was discarded after the direction and matching-point checks described in `paper.tex` §3. The exact solver, not floats, underlies every claim.
* Interval boxes are in (r₋, r_c) with r₊ = 1 fixed by scale; Λ, M, Q are determined by the roots.
