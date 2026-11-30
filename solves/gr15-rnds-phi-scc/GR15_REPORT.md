# GR15 — Gravito-electromagnetic purely damped modes on Reissner–Nordström–de Sitter and the β = 1/2 line

Status: machine-checked arithmetic certificate (exact integers, outward rounding on a 2⁻¹²⁰
grid) plus analytic argument sketch. Analytic lemmas are argued, not formalised; Lean checks
only an algebraic bridge and the transcription of the printed enclosures.

## 0. What is and is not claimed

* The problem is **static Reissner–Nordström–de Sitter (a = 0, Q > 0, Λ > 0)**. It is exact for
  both gravitational and electromagnetic perturbations (two decoupled master fields).
* **Kerr–Newman–de Sitter is not treated.** For a ≠ 0 and Q ≠ 0 the coupled s ≠ 0 system has no
  known exact separation; a Dudley–Finley-type truncation would be an approximation, and none is
  used or claimed here.
* β = s/κ₋ is a **per-mode** quantity (s the decay rate of the mode, κ₋ the Cauchy-horizon surface
  gravity). β > 1/2 for a mode with nonzero Cauchy-horizon transmission means that mode has finite
  H¹ energy at the Cauchy horizon, i.e. it does not by itself force blow-up. **No claim is made about the full spectral gap, nonlinear
  stability or generic data.**
* Inputs taken from the literature, **not re-derived here**: the potentials below
  (Chandrasekhar; Mellor–Moss; Kodama–Ishibashi 4D) with Λ entering only through f; polar/axial
  isospectrality with Λ ≠ 0; the quasinormal-mode boundary condition (regular at r₊, regular at
  r_c on the e^{−st} side).

## 1. Model

f = 1 − 2M/r + Q²/r² − Λr²/3 = −h (r−r₋)(r−r₊)(r−r_c)(r+r₋+r₊+r_c)/r², 
h = Λ/3 = 1/((Σr)² − Σ_{i<j} r_i r_j), M = h(ΣrΣr_ir_j − r₋r₊r_c)/2, Q² = h r₋r₊r_c Σr.

Master fields: (f d/dr)²Φ = (s² + V)Φ with
V = (f/r²)[ℓ(ℓ+1) − q/r + 4Q²/r²], q² − 6Mq − 4μ²Q² = 0, μ² = (ℓ−1)(ℓ+2).

* **Φ+** : smaller root q = 3M − √(9M²+4μ²Q²) (< 0); tends to the electromagnetic potential (q = 0) as Q → 0.
* **Φ−** : larger root q = 3M + √(…); tends to Regge–Wheeler (q = 6M) as Q → 0.
* **Scalar**: neutral massless, (Δφ′)′ = (r⁴s²/Δ + ℓ(ℓ+1))φ, Δ = r²f.

(Lean: `q_partner`, `potential_identity`, `uncharged_branches`, `horizon_factorization`.)

## 2. Certified theorem

Units r₊ = 1, r_c = 30, r₋ = x₀. Slices A: x₀ = 3/4, B: 13/16, C: 57/64 (Q²/M² = 0.980, 0.990, 0.998). Box:
|r₋−x₀|, |r_c−30| ≤ 2⁻⁴⁰ (main), 2⁻⁴⁴ (`--alt`).

**Theorem (certified).** For each slice and each of the 12 modes {scalar, Φ+, Φ−} × {ℓ=2, ℓ=3, ℓ=4
fundamental; ℓ=2 window mode} (36 modes in all), the exterior determinant D(s) takes opposite signs at the
two ends of a bracket of width 2⁻²⁴ (±32 cells of 2⁻³⁰), D is C¹ there with dD/ds of one sign, and the interior Wronskian J
has a fixed nonzero sign. Hence the bracket contains exactly one simple zero of D (a purely damped mode) and its
singular component reaches the Cauchy horizon. For every parameter in the box the following hold.

Enclosures of β = s/κ₋ (numerators over 10⁶, outward rounded; printed by the verifier):

| slice | ℓ | β_scalar | β_Φ+ | β_Φ− |
|---|---|---|---|---|
| A | 2 | [292544, 292545] | [438818, 438820] | [439165, 439166] |
| A | 3 | [438816, 438818] | [585090, 585091] | [585275, 585276] |
| A | 4 | [585089, 585090] | [731362, 731363] | [731486, 731487] |
| B | 2 | [457487, 457488] | [686232, 686234] | [686814, 686816] |
| B | 3 | [686231, 686232] | [914976, 914977] | [915286, 915288] |
| B | 4 | [914975, 914976] | [1143719, 1143721] | [1143927, 1143929] |
| C | 2 | [941615, 941617] | [1412424, 1412425] | [1413725, 1413727] |
| C | 3 | [1412423, 1412425] | [1883231, 1883233] | [1883927, 1883929] |
| C | 4 | [1883231, 1883233] | [2354039, 2354041] | [2354506, 2354507] |

1. **Fundamental hierarchy.** β_S(ℓ) < β_Φ+(ℓ) < β_Φ−(ℓ) with disjoint enclosures for ℓ = 2,3,4 on every slice.
2. **β = 1/2 line.** Slice A: all ℓ = 2 fundamentals have β < 1/2. Slice C: all have β > 1/2.
   **Slice B (window): β_S(ℓ=2) ∈ [457487,457488]/10⁶ < 1/2 < β_Φ+(ℓ=2), β_Φ−(ℓ=2) ≥ 686232/10⁶.**
   On slice B the scalar mode is on the strong-cosmic-censorship side (β < 1/2) while both
   gravito-electromagnetic ℓ = 2 modes, which carry nonzero transmission, are on the other side.
3. **Overtone-window inversion (ℓ = 2).** In the window 4.2–4.36 κ_c the order reverses to
   β_Φ+ < β_S < β_Φ− on all slices (slice C: [1883930,1883932] < [1884275,1884277] < [1887372,1887374]).
4. **Monotonicity in charge.** Every one of the 12 modes has β_A < β_B < β_C with disjoint enclosures.
5. **de Sitter ladder.** On every slice, β_S(ℓ+1) and β_Φ+(ℓ) (ℓ = 2,3) agree within 10⁻⁵ (enclosure
   span < 10⁻⁵). This is a closeness statement about enclosures, not an equality claim.

Cross-ℓ order (e.g. S ℓ=3 below Φ+ ℓ=2) is **not** claimed and is rejected as a negative control.

## 3. Method

Each radial equation is a Fuchsian equation with four regular singular points (roots of Δ,
in r for the scalar and u = 1/r for Φ±). Solutions regular at the two exterior horizons are
normalised by Frobenius at the horizon and continued by Taylor charts with step ≤ (distance to
the nearest singularity)/12 to the matching point ξ = 1/2, with a rigorous tail bound for each
chart (geometric-majorant induction; a failed hypothesis halves the step). D(s) = Wronskian of
the two exterior solutions; J(s) = Wronskian of the event-horizon and inner-horizon solutions in the
interior. Derivatives are enclosed by first-order dual intervals over the bracket. All arithmetic is
integer arithmetic on a 2⁻¹²⁰ grid with outward rounding. The Frobenius normalisation makes D
meromorphic with poles at s ∈ κ_c·ℕ and κ₊·ℕ; each certified bracket is a local statement: D is
finite and C¹ throughout it, so it contains a zero and not a pole (the ℓ = 4 Φ± brackets on slice C lie about 1 % from the pole at 3κ₊).

Paper-level arguments (not machine-checked): (i) a purely damped QNM is a zero of D;
(ii) J ≠ 0 means the interior solution regular at the event horizon has a nonzero component
(r−r₋)^{+s/(2κ₋)} component, as for the scalar dipole case; (iii) β > 1/2 ⇔ that component has finite H¹
energy at the Cauchy horizon.

## 4. Reproduction

```
python3 -I -S verify_gr15_rnds_phi.py            # exit 0, ~1 min
python3 -I -S verify_gr15_rnds_phi.py --alt      # exit 0, order 22, divisor 14, box 2^-44, other matching points
python3 -I -S verify_gr15_rnds_phi.py --mutate   # exit 1, rejects 26 corrupted claims
lean -DwarningAsError=true Challenge/Basic.lean  # Lean 4.33.1, exit 0
```

* AST gate (runs first, exit 3 on violation): no float or complex literal, no true or augmented
  division, no negative power, no `float`/`complex`/`sqrt` names or attributes, imports limited to
  `ast`, `sys`, `fractions`.
* `--mutate` rejects 11 AST probes (float literal, `/`, `float()`, `math.sqrt`, `1j`, `/=`, `2 ** -1`,
  numpy import, decimal import, `1e3`, `.sqrt`) and 15 corrupted claims: swapped bracket signs; scalar
  β claimed above 1/2 on slice B; Φ+ below scalar; Φ+ and Φ− sharing a bracket; reversed derivative sign;
  scalar below Φ+ in the window; reversed charge order; Φ+ on slice B claimed below 1/2; vanishing J;
  cross-ℓ overreach; 10× tighter ladder tolerance; a bracket shifted off the root; Φ+ bracket run with
  the Φ− root; scalar ℓ = 2 bracket run at ℓ = 3; slice C bracket run on slice B geometry.
* Lean: `Std` only; 0 `sorry`, 0 `native_decide`; `LEAN_AXIOMS.txt` lists only
  `propext, Classical.choice, Quot.sound` (algebra) and no axioms for the integer table theorems.
  **Lean does not formalise the Frobenius/tail certificate**; it checks the quartic factorisation,
  the potential identities, the threshold lemmas and that the transcribed enclosures satisfy the
  stated order relations.

## 5. Unverified / limits

* Zero counting: "fundamental" and "window" label the sign-change found by scan in a ratio window; that
  no other zero lies below it is **not proven**. The ℓ = 2 Φ− on slice C has an additional zero near
  s ≈ 0.12306 outside the table whose transmission could not be certified.
* Potentials and polar/axial isospectrality with Λ ≠ 0 are literature inputs, not re-derived here.
* Only three slices at one Λ-ratio, all with Q²/M² ≥ 0.98; the whole weak-charge range is untested.
* Per-mode statements only; nothing about the infimum over all resonances, nonlinear or generic data.
* Python 3.14.4 was used; no cross-check with an independent floating-point solver was run for these
  new brackets beyond the second run with different chart order, box and matching points.
