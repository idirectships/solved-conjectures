# Coupled Spin-Weight Quasinormal Mode Hierarchy and Zeeman Splitting on Rotating Kerr–de Sitter Black Holes

**Author:** Drew Garman (BeaconLight Research / iDirectShips Consulting)

This bundle certifies the existence, local uniqueness, rotational Zeeman splitting, and spin-weight real-frequency ordering of $16$ coupled quasinormal modes ($s \in \{0, \pm 1, \pm 2\}$, $\ell \in \{1, 2\}$, $|s| \le \ell$, $m = \pm 1$) on a rotating slow-rotation near-Nariai Kerr–de Sitter (KdS) parameter box ($2^{-24} \le \epsilon \le 2^{-24} + 2^{-37}$, $2^{-27} \le a \le 2^{-27} + 2^{-38}$), plus an independent control box (`--alt`).

## Key Results

- **Simultaneous Coupled Enclosures:** Inner angular Rouché contraction ($|\lambda - \lambda_0| \le 2^{-42}$) nested inside outer radial Rouché contraction ($|v - v_0| \le 2^{-17}$) over weighted-$\ell^1$ Schur charts ($2^{-120}$ directed-rounding arithmetic).
- **Uniform Rotational Zeeman Splitting:** $\operatorname{Re}(\omega(+1) - \omega(-1)) \in [4194047, 4196609]/2^{48}$ uniformly across all certified $(s, \ell)$.
- **Strict Spin-Weight Hierarchy:** For each $m \in \{\pm 1\}$,
  $$\operatorname{Re}\omega(\ell = 1,\, s \in \{0,\pm 1\}) < \operatorname{Re}\omega(\ell = 2,\, s = \pm 2) < \operatorname{Re}\omega(\ell = 2,\, s \in \{0,\pm 1\}).$$
- **Source Erratum Fix:** Corrects the printed sign typo in the $2m(1+\alpha)\xi$ term of Eq. (3.1) in Suzuki–Takasugi–Umetsu (`gr-qc/9805064`), verified directly against the operator form, Kerr limit, and 3-point exact rational chart matching ($< 2^{-90}$).

**Honest scope:** $s = 0$ denotes the minimally coupled scalar field (not the conformally coupled Teukolsky scalar). $s \in \{0, +1, -1\}$ at equal $(\ell, m)$, $\pm s$ partners, and $m = \pm 1$ damping order share common disk centers and remain unresolved.

## Verification

```sh
python3 -I -S verify_gr14_kds_spin.py           # exit 0 (main box)
python3 -I -S verify_gr14_kds_spin.py --alt     # exit 0 (independent box & radii)
python3 -I -S verify_gr14_kds_spin.py --mutate  # exit 1 (16/16 controls rejected)
```

- **Lean 4.33.1 (`Challenge/Basic.lean`):** 20 finite bookkeeping, discriminant, transfer, width, Zeeman, and hierarchy theorems (`Std` only, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`; 11 checked `#print axioms` declarations in `LEAN_AXIOMS.txt` use solely `[propext, Quot.sound]`).
