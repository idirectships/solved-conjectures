# Five-Dimensional Charged Bartnik Quasi-Local Mass: Exact Dipole–Quadrupole Sandwich and Amplification Factor

## Result

Take a round $S^3$ boundary leaf of radius $R > 0$ with strictly positive outward mean curvature $H > 0$, put $h = RH/3 > 0$, and prescribe constant boundary electric flux $E_\nu = \sqrt{3}\,Q/R^3$ where $Q$ is the charge parameter of the five-dimensional Reissner–Nordström–Tangherlini metric function $f(r) = 1 - 2m/r^2 + Q^2/r^4$ with subextremal charge ratio $q = Q^2/R^4 < 1$. Decompose $h = a + b x + c(4x^2 - 1)$ with $x = \cos\chi$ on the unit $S^3$ (orthogonal pieces $\ell = 0, 1, 2$, where $\langle 1 \rangle = 1$, $\langle x^2 \rangle = 1/4$, and $\langle (4x^2 - 1)^2 \rangle = 1$). In units of $R^2/2$:

* **Upper endpoint (charged quasi-spherical extension mass bound):**
  $$m^* = 1 + q - a^2 - \frac{(1-q)\,b^2}{4(2-q)} - \frac{3(1-q)\,c^2}{11-3q}.$$
* **Conditional lower endpoint (charged $L^2$-averaged Hawking-type):**
  $$m_{\mathrm{low}} = 1 + q - a^2 - \frac{b^2}{4} - c^2.$$
* **Exact sandwich width:**
  $$m^* - m_{\mathrm{low}} = \frac{b^2}{4(2-q)} + \frac{8c^2}{11-3q}.$$
* **Strict improvement over the mean-only static benchmark $B = 1 + q - a^2$:**
  $$B - m^* = \frac{(1-q)\,b^2}{4(2-q)} + \frac{3(1-q)\,c^2}{11-3q} > 0 \quad \text{for } (b, c) \neq (0, 0).$$
* **Dipole resolvent amplification factor:** the charged $\ell = 1$ resolvent exceeds the uncharged one by the exact factor $2/(2-q)$.

For $q = 0$, the endpoints reduce to $1 - a^2 - b^2/4 - c^2 \le m \le 1 - a^2 - b^2/8 - 3c^2/11$. For round data ($b = c = 0$), both endpoints coincide with the Reissner–Nordström–Tangherlini mass.

**Unconditional lower bound remark (McCormick–Miao).** For outer-minimizing asymptotically flat competitors in $n = 4$ spatial dimensions when $\max_{S^3} h < 1$, Theorem 1.2 of McCormick and Miao (*IMRN* 2019, `arXiv:1701.04805`) provides an unconditional lower bound $m_{\mathrm{ADM}} \ge 1 - \max_{S^3} h^2$ (in units of $R^2/2$), which requires no inverse mean curvature flow monotonicity hypothesis `(L1)`.

## What is proved and what is assumed

Proved here (exact algebra, certified by the two artifacts below):

1. The extension $g = u^2 dr^2 + r^2 \sigma$ with $E^r = \sqrt{3}\,Q/(u r^3)$ satisfies the five-dimensional time-symmetric Einstein–Maxwell constraints with $S_g = 2|E|_g^2 = 6Q^2/r^6$, independent of $u$, and constant boundary flux $E_\nu = \sqrt{3}\,Q/R^3$.
2. In $v = 1/u$, the scalar-curvature-plus-charge equation is $r v_r = \frac{1}{3}(3 - \Delta_\sigma - 3Q^2/r^4)u - v$.
3. The monotone leaf functional $M(r) = \frac{1}{2} r^2 \big(1 - 3\langle v, T_r v\rangle\big)$ with $T_r = (3 - \Delta_\sigma - 3Q^2/r^4)^{-1}$ obeys $M'(r) = 18 Q^2 \langle w, w\rangle / r^3 \ge 0$, where $w = T_r v$.
4. Comparison with the spherical Reissner–Nordström–Tangherlini solution yields $M(R) \le m_{\mathrm{ext}} \le m^* = (1-q)M(R) + Q^2/R^2$ (in physical units, equivalently $m^* = (1-q)\widetilde{M}(R) + 2q$ in units of $R^2/2$).
5. The $\ell = 0, 1, 2$ mode algebra above, the ordering $m_{\mathrm{low}} \le m^*$, its strictness for $(b,c) \neq (0,0)$, strict improvement over $B = 1 + q - a^2$, and the dipole amplification factor $2/(2-q)$.

Assumed as explicit analytic hypotheses of the main theorem (not re-proved here):

* **(U1)** Global existence and asymptotically flat decay ($u - 1 = O(r^{-2})$) of the charged quasi-spherical parabolic extension for $h > 0$, adapting the higher-dimensional quasi-spherical existence theory.
* **(U2)** Positive mass with corners and a fill-in/admissibility argument to interpret $m^*$ as an upper bound for the charged Bartnik mass of a bounded region.
* **(L1)** Charged $L^2$-averaged Hawking-type monotonicity under inverse mean curvature flow in $n = 4$ spatial dimensions. Because the classical two-dimensional Gauss–Bonnet argument has no direct analogue on $S^3$, $m_{\mathrm{low}}$ is stated transparently as a conditional lower bound under `(L1)`; unconditionally, outer-minimizing competitors with $\max_{S^3} h < 1$ obey the McCormick–Miao bound $m_{\mathrm{ADM}} \ge 1 - \max_{S^3} h^2$.

The upper bound $m^*$ is an upper bound for the charged quasi-spherical extension mass, tight on round data ($b = c = 0$). Sharpness over all admissible exteriors remains open.

## Reproduction

```sh
python3 -I -S verify_5d_charged_bartnik.py            # exit 0
python3 -I -S verify_5d_charged_bartnik.py --mutate   # exit 1
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean
```

The verifier first parses its own source via an AST gate and rejects float or complex literals, division operators, non-natural exponents, `float`/`complex`/`sqrt` calls, and non-standard imports; only exact `fractions` arithmetic remains. It checks the Einstein–Maxwell constraints, the $S^3$ spectrum $\ell(\ell+2)$ and positivity of $3 + \ell(\ell+2) - 3q$, the dipole amplification $2/(2-q)$ at 40 rational values of $q$, the spherical balance law and comparison ODE, and sandwich ordering, exact width, and strict improvement at 720 rational points. With `--mutate`, corrupted amplification ($2/(2+q)$) and corrupted charge terms are rejected and the run exits `1`.

The Lean file `Challenge/Basic.lean` uses core Lean 4.33.1 only (rational arithmetic and `grind`; Mathlib is not needed) and compiles cleanly with `-DwarningAsError=true`. It contains `0 sorry` and `0 native_decide`, and all nine theorems (`dipole_amplification`, `mode_gap`, `mode_gap_nonneg`, `mode_gap_pos`, `dipole_gap`, `quadrupole_gap`, `dipole_improves`, `quadrupole_improves`, `spherical_no_gap`) depend solely on `[propext, Classical.choice, Quot.sound]` (recorded in `LEAN_AXIOMS.txt`).
