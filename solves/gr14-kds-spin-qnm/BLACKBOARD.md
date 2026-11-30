# BLACKBOARD — GR #14: KdS Teukolsky spin-weight hierarchy (s = 0, ±1, ±2)

Scope notes, derivations and decisions. Everything marked **[checked]** was confirmed by a
script in `dev/`; everything marked **[cert]** is established by `verify_gr14_kds_spin.py`.

## 0. Parameter Regime

The certified KdS scalar dipole certificate (`10.5281/zenodo.24680594`) works in units where the mean of the
horizon radii is 1, `r_+ = 1-e`, `r_c = 1+e`, on the closed box

    2^-24 <= e <= 2^-24 + 2^-37,     2^-27 <= a <= 2^-27 + 2^-38.

Hence `r_c/r_+ = (1+e)/(1-e) ≈ 1 + 2^-23`. The slow-rotation parameter is a/r_+ ≈ 2^-27. The verifier here reuses
that exact closed box (plus the limit rectangle `[0,e1] x [0,a1]` for branch continuity),
so every statement is a near-Nariai, slow-rotation statement.

## 1. Why rotating spin-s Teukolsky QNMs on KdS are structurally harder than RNdS (a = 0)

* **a = 0 (RNdS/SdS).** The angular problem is the spin-weighted *spherical* operator. Its
  eigenvalue is a rational integer, `lambda = l(l+1) - s(s-1)`, independent of omega. The
  radial problem is then a single-parameter (omega) holomorphic root problem. One Rouche
  count suffices (`10.5281/zenodo.24694512` style).
* **a > 0 (KdS).** The angular operator depends on the *complex unknown frequency*:
  `xi = a*omega`, `alpha = (Lambda/3) a^2`, and the spin-weighted de Sitter spheroidal
  operator has five regular singular points (x = ±1, x² = -1/alpha, infinity). Its
  eigenvalue is a holomorphic function `lambda_{s,l,m}(a*omega, a²Lambda)`. The radial
  operator contains `lambda` as its separation constant and ALSO contains omega through
  `K = Xi[(r²+a²)omega - a m]`, the spin-dependent term `4 i s Xi omega r`, and the horizon
  indices. So the problem is a genuinely *coupled* pair: one needs a rigorous dyadic enclosure
  of `lambda(omega)` (inner contour count), then insertion of that holomorphic branch into the
  radial Schur scalar and a second contour count in omega (outer count). Neither can be
  certified separately.
* **Spin makes the Frobenius/Taylor chart non-trivial.** For s ≠ 0 the horizon exponents
  are `-s - iU(-1)/(2G(-1))` (event, ingoing, Delta^-s e^{-i k r*}) and `-iU(1)/(2G(1))`
  (cosmological, outgoing), the first-order coefficient of the radial chart has a base
  off-diagonal `-2s n x^{n-1}` (not present for s = 0), and the angular eigenfunction is a
  degree-`k = l - max(|m|,|s|)` Jacobi polynomial rather than a constant. The elimination
  therefore needs a *pivot* at Taylor degree k and a triangular-structure argument.
* **Convention hazard.** The Teukolsky s = 0 equation on KdS carries a conformal-coupling-type
  mass term `2(Lambda/3)(r² + a² cos²θ)`; it is NOT the minimally coupled scalar of `10.5281/zenodo.24680594`.
  This work certifies s = 0 as the **minimally coupled** scalar (same equations as `10.5281/zenodo.24680594`,
  term removed) and s = ±1, ±2 as true Teukolsky fields. See Section 2.

## 2. Exact KdS Teukolsky system with explicit spin weight

Source: Suzuki–Takasugi–Umetsu (gr-qc/9805064) Eqs. (2.7), (2.8), (3.1), (3.7), field
dependence `e^{-i omega t + i m phi}`, `h = Lambda/3`, `alpha = h a²`, `Xi = 1 + alpha`.

    Delta_r = (r²+a²)(1 - h r²) - 2 M r = h [e² - (r-1)²](r² + 2r + b),
    h = (1 - a²/p)/(4 - p + a²),  p = 1 - e²,  b = -a²/(h p),  M = h (p - b).     [checked: Delta(1±e)=0]

**Radial** (R_s), `K = omega (r²+a²) - a m`:

    Delta^-s d/dr( Delta^{s+1} R' ) + [ (Xi² K² - i s Xi K Delta')/Delta + 4 i s Xi omega r
         - 2 h mu_s r² + 2 s (1 - alpha) - lambda ] R = 0,
    mu_s = (s+1)(2s+1)  for s ≠ 0,    mu_0 = 0 (minimal scalar).

**Angular** (S_s, x = cos θ, D = 1 + alpha x², xi = a omega):

    d/dx[ D (1-x²) S' ] + { lambda - s(1-alpha) + Xi² xi²/alpha - 2 alpha kappa x²
        + (Xi/D)[ 2 s (alpha m - Xi xi) x - Xi² xi²/alpha + 2 m Xi xi + s² ]
        - Xi² m²/(D(1-x²)) - Xi (s² + 2 s m x)/(1-x²) } S = 0,
    kappa = 1 (s ≠ 0),  kappa = 0 (s = 0 minimal).

**Source erratum [checked, dev/ang1.py].** The printed Eq. (3.1) has `-2 m (1+alpha) xi`
inside the bracket. Expanding the operator form (2.7) symbolically (all s) gives
`+2 m (1+alpha) xi`; the Kerr limit (alpha → 0) then reproduces the standard Teukolsky
angular equation with `lambda_STU = A + a²ω² - 2amω + 2s`. We use the corrected sign.
The radial forms (2.8) and (3.7) agree [checked, dev/rad0.py, s = 0,1,2].

**Separation constant at a = 0 [checked].** `lambda_0 = l(l+1) - s(s-1)`.

### 2.1 Charts used by the certificate

*Angular.* `S = (1-x)^p (1+x)^q y(x)`, `p = |m+s|/2`, `q = |m-s|/2`. Then `A y'' + B y' + C y = 0`:

    A = D (1 - x²),
    B = -2[ alpha(p+q+2) x³ + alpha(p-q) x² - alpha x + (p+q+1) x + (p-q) ],
    C = Cp(x)/D,   Cp polynomial of degree 4 (explicit in the verifier; the (1-x²) pole
    cancels exactly, verified by exact division in dev/ang2.py).

Base (alpha = xi = 0): diagonal `d_n = -(n-k)(n+k+2M0+1)` with `M0 = max(|m|,|s|)`,
`k = l - M0` — the Jacobi pivot — and base lowering terms `n(n-1) x^{n-2}`, `-2(p-q) n x^{n-1}`.

*Radial.* `x = (r-1)/e`, `g = Delta/e² = (1-x²) G`, `G = h(3 + 4 e x + e² x²) - a²/p`,
`W = Xi omega = (e v + Xi a m)/(1 + a²)`, `U = v + W(2x + e x²)`,
`v = (Xi/e)[(1+a²) omega - a m]`, `R = (1+x)^{-s} exp(∫ i x U/g) y(x)`:

    A = (1-x²) G,
    B = -2(s+x) G + 2 i x U + (s+1)(1-x²) G',
    C = (s+s²)[G + (x-1)G'] + i (xU)' + 4 i s W (1+e x) - 2 h mu_s (1+e x)²
        + 2 s (1-alpha) - lambda + [U² + i s (x-1) G' U]/G.

Pole cancellation is exact [checked, dev/rad1.py]. Second Frobenius exponents are
`s + 2 i w_-` at x = -1 and `-s + 2 i w_+` at x = +1 (`w = U/(2G)`), non-real iff Re U(±1) ≠ 0.
Both charts are re-verified numerically for s = -2..2 [checked, dev/check_charts.py] and
exactly at rational matching points inside the verifier [cert].

**Nariai limit [checked + cert].** At a = e = 0: `C = F_{s,l}(v) = v² + i v - c_{s,l}` with
`c = l(l+1)` for s = 0, ±1 and `c = l(l+1) - 2` for s = ±2. So
`v0 = (sqrt(4c-1) - i)/2` — the Cardoso–Lemos Nariai spectra for scalar, EM and gravitational
modes — and **s and -s are isospectral** at this order. Only s = 0, ±1 at l = 2 (c = 6) and
s = 0, ±1 at l = 1 (c = 2) coincide; s = ±2 (c = 4) is separated.

## 3. Certificate architecture

Weighted-l1 Taylor algebra `||y|| = Σ |c_n| ρ^n`; base operator is triangular (degree-lowering
off-diagonals + diagonal `d_n`). Schur complement on all degrees ≠ pivot gives a holomorphic
scalar `s(·)`; error `ε_s = b_φ ‖z_{>k}‖ + q_p ‖z‖` uses the triangular structure so the O(1)
lowering terms cancel exactly (naive `q η/(1-q)` would fail for pivot k ≥ 1).

1. Angular Rouché in `λ` on `|λ - λ0| = L` for every `v` in the frequency disk → one simple
   `λ(v)`, holomorphic.
2. Radial Rouché in `v` on `|v - v0| = H` with `λ = λ(v)` inserted → one simple root.
3. Observables: `ω_m = m c + t v_m`, `c = a/(1+a²)`, `t = e/(Xi (1+a²))`.

Regular solutions = kernel in the weighted space because the next singularity of each chart
(zeros of D or G) lies at |x| ≳ 2^20 ≫ ρ.

## 4. What is NOT claimed

* No claim for s=0 conformally coupled Teukolsky scalar, or for modes outside the disks.
* s = 0 and s = ±1 at equal l have the *same* disk centre: their enclosures overlap and the
  ordering between them is **unresolved**. The m = ±1 damping order is also unresolved.
* Boundary conditions (ingoing at r_+, outgoing at r_c) follow the standard Teukolsky/KdS
  convention; the Nariai isospectrality of ±s and the Cardoso–Lemos values are an
  independent consistency check, not a proof of the convention.
* The Lean file formalizes the finite integer arithmetic skeleton, not the analysis.
