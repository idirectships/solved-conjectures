# GR12 summary

**Result (target A, RNdS, ℓ = 2, axial sector).** On the closed box |r₋ − 57/64| ≤ 2⁻²⁴, |r_c − 30| ≤ 2⁻²⁴ (r₊ = 1), the neutral scalar and the two Kodama–Ishibashi gravito-electromagnetic master fields Φ₊, Φ₋ each have exactly one purely damped mode in an explicit bracket, with a nonzero interior (non-smooth-branch) Wronskian:

| mode | β = s/κ₋ |
|---|---|
| scalar | [0.941443, 0.941779] |
| Φ₊ | [1.412262, 1.412598] |
| Φ₋ | [1.413555, 1.413892] |

Strict ordering β_S < β_Φ₊ < β_Φ₋, all > 1/2, gap β_Φ₊ − β_S ≥ 0.4704 > 2/5.

**Checks.** `python3 -I -S verify_gr12_spin_qnm.py` exit 0 (also `--alt`); `--mutate` exit 1 with 12 corrupted claims rejected; AST gate exit 3 on a planted float. Lean 4.33.1 `Challenge/Basic.lean`: warnings-as-errors clean, 0 sorry, 0 native_decide, axioms [propext, Classical.choice, Quot.sound] (`LEAN_AXIOMS.txt`).

**Not claimed.** These are not shown to be the least-damped modes, so this is not an SCC verdict. No β = 1/2 crossing found; all three branches sit above 1/2. Potentials and the β > 1/2 regularity criterion are imported from arXiv:1808.02895. Polar sector and target (B) (Kerr–de Sitter) not done. Details: `GR12_SPIN_QNM_REPORT.md`.
