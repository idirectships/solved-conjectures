# Burnside's Lemma, Unweighted Pólya Enumeration, and Cyclic Necklace Counting

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05A15` (Exact enumeration problems, generating functions), `05E18` (Group actions on combinatorial structures), `11A07` (Congruences; primitive roots; residue systems), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`218` LOC, `15` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`BurnsidePolyaNecklaceCore.lean`](./BurnsidePolyaNecklaceCore.lean)

## Summary of Verified Results

Formalizes finite group orbit counting, unweighted Pólya colorings, and cyclic necklace enumeration:

- **Burnside's Lemma & Unweighted Pólya Theorem:** Packages Burnside's orbit-counting formula (`burnside`), proves that fixed colorings descend to permutation cycles (`fixed_iff_constant_on_orbits`, `card_fixedColoring`), and deduces unweighted Pólya enumeration (`polya`).
- **Cyclic Necklace Divisor Sum & Fermat's Little Theorem:** Determines rotation orders and cycle counts on `ZMod n` (`rotation_order`, `numCycles_rotation`, `card_rotation_order`), proves the cyclic necklace formula `n · N(n, k) = ∑_{d ∣ n} φ(d) k^{n/d}` (`necklace_formula`), and derives the prime-length specialization and Fermat's little theorem (`prime_necklace_formula`, `fermat_modEq`, `fermat_dvd`).
- **Concrete Binary Necklace Counts:** Verifies exact binary necklace counts for lengths `4`, `5`, and `6` (`numNecklaces_four_two` = `6`, `numNecklaces_five_two` = `8`, `numNecklaces_six_two` = `14`).

## Honest Scope Notice

This module formalizes unweighted Pólya enumeration and cyclic necklaces under rotational symmetry (`ZMod n`). Multivariate cycle-index generating functions (weighted Pólya–Redfield theorem) and dihedral bracelets (reflection symmetry) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true BurnsidePolyaNecklaceCore.lean
```
