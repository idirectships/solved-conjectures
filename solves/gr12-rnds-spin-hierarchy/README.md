# Purely Damped Spin-$s$ Modes of Reissner--Nordström--de Sitter Black Holes

**Author:** Drew Garman (BeaconLight Research)

This bundle proves a certified spectral-ordering theorem comparing neutral massless scalar ($s = 0$) and axial (vector-type) Kodama--Ishibashi gravito-electromagnetic ($\Phi_+, \Phi_-$) purely damped quasinormal modes at $\ell = 2$ across the closed Reissner--Nordström--de Sitter (RNdS) box $|r_- - 57/64| \le 2^{-24}$, $|r_c - 30| \le 2^{-24}$ ($r_+ = 1$).

## Certified Hierarchy

| Mode ($\ell = 2$) | Frequency Bracket $s$ | Certified $\beta = s/\kappa_-$ | Interior Wronskian $\mathcal{J}$ |
|---|---|---|---|
| Scalar ($s=0$) | $[67694, 67718] \cdot 2^{-20}$ | $[0.941443, 0.941779]$ | $> 0.22$ ($\ne 0$) |
| $\Phi_+$ (gravito-EM) | $[101548, 101572] \cdot 2^{-20}$ | $[1.412262, 1.412598]$ | $> 0.40$ ($\ne 0$) |
| $\Phi_-$ (gravito-EM) | $[101641, 101665] \cdot 2^{-20}$ | $[1.413555, 1.413892]$ | $> 0.015$ ($\ne 0$) |

- Strict ordering: $1/2 < \beta_S < \beta_{\Phi_+} < \beta_{\Phi_-}$, with $\beta_{\Phi_+} - \beta_S \ge 0.470483 > 2/5$.
- Scope note: certifies existence, uniqueness inside each bracket, and nonzero Cauchy-horizon transmission $\mathcal{J} \ne 0$ (not a global spectral-gap exclusion).

## Verification

```sh
python3 -I -S verify_gr12_spin_qnm.py          # exit 0 (~8 s, order=18, divisor=12)
python3 -I -S verify_gr12_spin_qnm.py --alt    # exit 0 (~12 s, order=24, divisor=16)
python3 -I -S verify_gr12_spin_qnm.py --mutate # exit 1 (12/12 negative controls rejected)
lean -DwarningAsError=true Challenge/Basic.lean # Lean 4.33.1, 0 sorry, 0 native_decide
```
