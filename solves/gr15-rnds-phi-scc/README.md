# Exact Coupled Gravito-Electromagnetic ($\Phi_\pm$) Purely Damped Quasinormal Modes and Strong Cosmic Censorship on Reissner–Nordström–de Sitter Black Holes

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)

This bundle certifies the existence, local simplicity, nonzero Cauchy-horizon transmission, and Strong Cosmic Censorship ($\beta = s/\kappa_-$ vs. $1/2$) ordering of **36 purely damped quasinormal modes** across the neutral massless scalar field and the exact Kodama–Ishibashi / Chandrasekhar coupled gravito-electromagnetic master fields $\Phi_+$ and $\Phi_-$ on static Reissner–Nordström–de Sitter (RNdS, $a = 0$, $Q > 0$, $\Lambda > 0$) black holes for $\ell \in \{2, 3, 4\}$ across three near-extremal charge slices ($r_+ = 1$, $r_c = 30$, $r_- \in \{3/4, 13/16, 57/64\}$, corresponding to $Q^2/M^2 \approx 0.980, 0.990, 0.998$).

## Key Results

- **36 Certified Transmitted Modes:** On each of the three parameter boxes ($|r_- - x_0|, |r_c - 30| \le 2^{-40}$; and an independent `--alt` box of radius $2^{-44}$ with higher series order and shifted matching points), each of the 12 modes $\{S, \Phi_+, \Phi_-\} \times \{\ell=2, 3, 4\text{ fundamental};\, \ell=2\text{ overtone window}\}$ has an isolated simple zero of the exterior Wronskian $D(s)$ within width $2^{-24}$ ($\mathrm{d}D/\mathrm{d}s \ne 0$) and a certified nonzero interior Wronskian $J \ne 0$ proving transmission to the Cauchy horizon.
- **Fundamental Spin Hierarchy:** On every slice and every angular degree $\ell \in \{2, 3, 4\}$,
  $$\beta_S(\ell) < \beta_{\Phi_+}(\ell) < \beta_{\Phi_-}(\ell)$$
  with strictly disjoint outward-rounded $10^{-6}$ enclosures.
- **Explicit $\beta = 1/2$ Strong Cosmic Censorship Window (Slice B):**
  - Slice A ($r_- = 3/4$): all $\ell = 2$ fundamentals satisfy $\beta < 1/2$.
  - **Slice B ($r_- = 13/16$):** $\beta_S(\ell=2) \in [457487, 457488]/10^6 < 1/2 < \beta_{\Phi_+}(\ell=2) \in [686232, 686234]/10^6 < \beta_{\Phi_-}(\ell=2) \in [686814, 686816]/10^6$. On this slice the $\ell=2$ scalar mode remains on the Strong Cosmic Censorship side ($\beta < 1/2$), while both transmitted gravito-electromagnetic $\ell = 2$ modes lie strictly above $1/2$ (finite $H^1$ energy at the Cauchy horizon).
  - Slice C ($r_- = 57/64$): all $\ell = 2$ fundamentals satisfy $\beta > 1/2$.
- **Overtone-Window Inversion ($\ell = 2$):** In the $4.2\text{--}4.36\,\kappa_c$ window, the ordering strictly inverts to $\beta_{\Phi_+} < \beta_S < \beta_{\Phi_-}$ on all three slices.
- **Charge Monotonicity & de Sitter Ladder:** Every mode satisfies $\beta_A < \beta_B < \beta_C$, and $\beta_S(\ell+1)$ agrees with $\beta_{\Phi_+}(\ell)$ ($\ell = 2, 3$) to within $10^{-5}$ on every slice.

**Honest scope:** Static RNdS ($a = 0$) only; rotating Kerr–Newman–de Sitter ($a \ne 0$, $Q \ne 0$) is not treated and no Dudley–Finley approximation is used. Results are per-mode statements on the 36 certified brackets; no claim is made regarding the global spectral gap, absence of lower zeros outside the brackets, nonlinear stability, or generic initial data.

## Verification

```sh
python3 -I -S verify_gr15_rnds_phi.py           # exit 0 (main box, order 18, radius 2^-40)
python3 -I -S verify_gr15_rnds_phi.py --alt     # exit 0 (alt box, order 22, radius 2^-44)
python3 -I -S verify_gr15_rnds_phi.py --mutate  # exit 1 (26/26 negative controls rejected)
```

- **Lean 4.33.1 (`Challenge/Basic.lean`):** 11 theorems (`Std` only, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`; `LEAN_AXIOMS.txt` uses solely `[propext, Classical.choice, Quot.sound]` for the rational algebra bridge and zero axioms for the 5 `decide +kernel` enclosure-ordering theorems). Lean checks the quartic factorization, Chandrasekhar potential identities, threshold lemmas, and transcribed enclosure inequalities rather than the Frobenius/tail ODE analysis.
- Full verification instructions and SHA-256 digests are in [`VERIFY.md`](./VERIFY.md) and [`GR15_REPORT.md`](./GR15_REPORT.md).
