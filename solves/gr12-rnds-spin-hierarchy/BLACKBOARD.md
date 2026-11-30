# BLACKBOARD — GR Grand Fusion #12: spin-s purely damped modes of RNdS (target A)

Status: working notes. Target chosen: **(A) RNdS coupled gravito-electromagnetic Φ± vs. the
scalar s = 0 mode.** Reason: (B) needs spin-weighted spheroidal eigenvalues with Λ (complex,
frequency-dependent angular operator) enclosed to certified precision — that is a separate
project; (A) reduces to two *exact* radial equations with polynomial coefficients, so every
step can be done in dyadic interval arithmetic.

## 1. Why coupled spin-s / gravito-EM modes are harder than the scalar s = 0 case

1. **Coupling.** For Q ≠ 0 the vector-type Ω (gravitational) and A (Maxwell) master fields
   obey a *coupled* 2×2 system (DRS eq. 3.5). Only after the Kodama–Ishibashi rotation
   Φ± = a± r⁻¹Ω + b± A does it split into two scalar-like equations, and the rotation
   involves the irrational constant √(9M² + 4(ℓ(ℓ+1)−2)Q²). A scalar certificate has no
   irrational constants; here they must be *bracketed* and re-verified inside every parameter box.
2. **Potential has a 1/r⁴ tail.** V± = f/r²[ L + 4Q²/r² + (−3M ± √…)/r ] is not polynomial in r.
   It is polynomial in u = 1/r after multiplying through by D(u) = −u⁴Δ. So the Frobenius
   machinery must run in u, not r, and chart geometry (roots 1/x, 1/y, 1/z, −1/S) is not a rigid
   translation family.
3. **Pole structure of the matching determinant.** The Frobenius-normalised Wronskian has
   poles wherever s/κ_j ∈ ℤ (j = −,+,c). In a spin-s problem *several* branches (Φ+, Φ−,
   scalar) share the same κ's, so their determinant sign changes at the same resonant β — a
   sign change is **not** a root unless it sits between resonances. Every certified bracket
   therefore carries a Frobenius-index non-resonance check s/κ_j ∈ (n, n+1).
4. **Which mode is "the" mode.** Purely damped modes are not automatically the least damped.
   We certify *existence/uniqueness in a bracket* and the ordering of the brackets; we do
   **not** claim any of them is the spectral-gap mode (no complex-ω exclusion).
5. **Regularity translation.** β > 1/2 ⇒ weak solution at the Cauchy horizon for vector-type
   gravito-EM modes is DRS eq. (3.15) (sufficiency). Imported, not re-proved.

## 2. Exact master equations and recurrences

**Background.** f = 1 − 2M/r + Q²/r² − hr², h = Λ/3, Δ = r²f
= −h(r−x)(r−y)(r−z)(r+S), x = r₋, y = r₊, z = r_c, S = x+y+z, B = xy+yz+xz, C = xyz:

    h = 1/(S² − B),  M = h(SB − C)/2,  Q² = h·C·S,
    κ₋ = h(y−x)(z−x)(x+S)/(2x²),  κ₊ = h(y−x)(z−y)(y+S)/(2y²),  κ_c = h(z−x)(z−y)(z+S)/(2z²).

**Vector-type master equation (DRS 4.2–4.3, KI).** f(fΦ')' + (ω² − V±)Φ = 0,

    V± = (f/r²)[ L + 4Q²/r² + (−3M ± √(9M²+4μ²Q²))/r ],  L = ℓ(ℓ+1), μ² = (ℓ−1)(ℓ+2).

Put q = 3M ∓ √(9M²+4μ²Q²), so q² − 6Mq − 4μ²Q² = 0 and V± = (f/r²)[L + 4Q²/r² − q/r]
(**Φ+ ↔ smaller root**, **Φ− ↔ larger root**; Q = 0: Φ+ = EM, Φ− = RW gravity; ℓ ≥ 1 for Φ+, ≥ 2 for Φ−).
Identities proved in Lean: q₁+q₂ = 6M, q₁q₂ = −4μ²Q², and the horizon factorisation.

**Polynomial form.** u = 1/r, D(u) := −u⁴Δ = −Q²(u−1/z)(u−1/y)(u−1/x)(u+1/S), f∂_r = D∂_u.
With Y = (Φ, W), W = DΦ_u:

    D Φ_u = W,   D W_u = [ s² − D·g(u) ] Φ,   g = L − q u + 4Q²u²,     (ω = −i s)

(since V = −D g). **Scalar** (r variable): Δφ' = X, ΔX' = (r⁴s² + LΔ)φ.

**Charts.** Region between horizons a→b: v = a + (b−a)ξ, ξ∈[0,1]. D̂(ξ) = κ₀(b−a)⁴ξ(ξ−1)(ξ−ρ₃)(ξ−ρ₄),
D̂ Y_ξ = (b−a)A Y, A = [[0,1],[E,0]]. Exact zero constants at the two moving horizons.

*Ordinary chart* (w = ρt, d̃_j = d_jρ^j/d₀, B_j = ρ^{j+1}A_j/d₀):
    m v_m = Σ_{j≥0} B_j v_{m−1−j} − Σ_{j≥1} d̃_j (m−j) v_{m−j}.
Tail: if U = Σ2^j‖d̃_j‖ < 1 and (N+1)(1−U) ≥ 2Σ2^j‖B_j‖, then ‖v_m‖ ≤ K2^{−m} for m > N,
K = max over the last window of 2^i‖v_i‖; tail at t = 1 ≤ K2^{−N}.

*Horizon chart* (t H(t) Y_t = B(t) Y, H₀ = 1, H_j = d_{j+1}ρ^j/d₁, B_j = A_jρ^j/d₁), exponent
e = −s·k·|b−a|/|d₁| = −s/(2κ_j), k = 1 (u-model) or r_h² (scalar):

    ((n+e)I − B₀) v_n = Σ_{j=1}^{min(k,n)} [B_j − (n−j+e)H_j I] v_{n−j},
    ((n+e)I − B₀)⁻¹ = (1/((n+e)² − u₀l₀)) [[n+e, u₀],[l₀, n+e]].
Denominator vanishes iff s/κ_j = n ∈ ℤ (resonance; the interval division then fails — by design).
Tail: U<1, N+1 > |e|+‖B₀‖, (N+1)(1−U) ≥ |e|(1+U)+‖B₀‖+W.
Dual numbers (value, 2⁻¹⁶∂_s), norm |u|+|v| (submultiplicative), give ∂_s of the determinant.

**Mode condition & SCC quantity.** Exterior Wronskian 𝒟(s) = W[Φ_event(ingoing), Φ_cosmo(outgoing)];
β = s/κ₋. Interior Wronskian 𝒥(s) = W[Φ_event continued, inner solution with e = −s/(2κ₋)];
𝒥 ≠ 0 ⇒ nonzero coefficient on the non-smooth branch (power ↔ β).

## 3. Findings during the build (kept for the record)
- A first float exploration script (scratch, discarded) disagreed with the exact solver. Resolved:
  the exact solver's chain vectors match an independent RK4 integration in *direction* at the
  matching point to ~1e-7, and the Wronskian is identical for two matching points (1/2, 3/4).
  The determinant zero occurs where the growing coefficient of the cosmological solution
  vanishes — a very narrow feature that coarse float sampling of a normalised angle misses.
- Raw determinant sign changes at s/kappa_j in Z are poles of the Frobenius normalisation, not
  modes; parity-corrected scans (grid 1/30 in beta) found, at the nominal slab, scalar l=2 at
  beta ~ 0.94 and 1.88, Phi+/Phi- l=2 at ~1.41 and ~1.88 (scan only, not certified).
- Certified brackets: see GR12_SPIN_QNM_REPORT.md. Not claimed: spectral-gap status.
