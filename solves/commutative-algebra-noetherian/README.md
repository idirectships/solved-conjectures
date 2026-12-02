# Noetherian Rings, Hilbert Basis, Prime Avoidance, Chinese Remainder Theorem, and Nakayama's Lemma

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `13E05` (Commutative Noetherian rings and modules), `13A15` (Ideals and multiplicative ideal theory in commutative rings), `13C05` (Structure, classification theorems for modules and ideals in commutative rings), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`287` LOC, `30` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`CommutativeAlgebraNoetherianCore.lean`](./CommutativeAlgebraNoetherianCore.lean)

## Summary of Verified Results

Formalizes foundational commutative algebra results over arbitrary commutative rings `R` and finitely generated `R`-modules:

- **Noetherian Characterizations & Stability:** Equivalent characterizations via finite generation of ideals (`isNoetherianRing_iff_ideal_fg`), ascending chain condition on ideals (`isNoetherianRing_iff_acc_ideals`), and maximal elements of nonempty sets of ideals (`isNoetherianRing_iff_max_ideal_element`, combined in `isNoetherianRing_iff_characterizations`), together with Hilbert's Basis Theorem for univariate and finitely generated multivariate polynomial rings (`hilbert_basis_univariate`, `hilbert_basis_multivariate`) and closure under quotients and surjective ring homomorphisms (`isNoetherianRing_quotient`, `isNoetherianRing_of_surjective`).
- **Krull's Maximal Ideal Existence & Radicals:** Existence of maximal ideals containing any proper ideal, in any nontrivial ring, and containing any non-unit (`krull_exists_le_maximal`, `exists_maximal_ideal_of_nontrivial`, `exists_maximal_ideal_mem_of_not_isUnit`), plus prime-intersection characterizations of the nilradical and ideal radicals (`mem_nilradical_iff_forall_prime`, `nilradical_eq_sInf_primes`, `mem_radical_iff_forall_prime`).
- **Self-Contained Prime Avoidance Lemma:** Direct elementary proofs of the two-ideal union lemma (`ideal_subset_union_two`), the general at-most-two non-prime ideal avoidance theorem (`prime_avoidance_at_most_two_nonprime`), and its all-prime `Fin n` and `Finset` specializations (`prime_avoidance_fin`, `prime_avoidance_finset`).
- **Chinese Remainder Theorem for Comaximal Ideals:** Equality of intersections and products for pairwise comaximal ideals (`inf_eq_mul_of_comaximal`, `comaximal_finset_prod`, `finset_inf_eq_prod_of_pairwise_comaximal`, `iInf_eq_prod_of_pairwise_comaximal`) and the corresponding ring isomorphisms (`quotientInfEquivProdOfComaximal`, `quotientMulEquivProdOfComaximal`, `quotientInfEquivPiOfPairwiseComaximal`, `quotientProdEquivPiOfPairwiseComaximal`).
- **Nakayama's Lemma & Concrete Witnesses:** Submodule-generation, subsingleton, and zero-module forms of Nakayama's Lemma for ideals inside the Jacobson radical (`nakayama_sup_eq_top`, `nakayama_subsingleton`, `nakayama_eq_zero`), plus concrete witnesses for `ℤ[X]`, `MvPolynomial (Fin 3) ℚ`, `ℤ / (15) ≃+* (ℤ / (3)) × (ℤ / (5))`, and `nilradical ℤ = ⊥` (`isNoetherianRing_int_poly`, `isNoetherianRing_mvPoly_fin3_rat`, `int_span_3_5_comaximal`, `int_span_3_5_inf_eq_15`, `int_quotient_15_equiv_3_prod_5`, `nilradical_int_eq_bot`).

## Honest Scope Notice

Prime Avoidance (`ideal_subset_union_two`, `prime_avoidance_at_most_two_nonprime`, `prime_avoidance_fin`, `prime_avoidance_finset`) is proved self-contained in this module, while the remaining sections (Noetherian characterizations, Hilbert Basis, Krull's theorem, radical intersections, Chinese Remainder Theorem, and Nakayama's Lemma) wrap Mathlib's underlying commutative algebra library into a unified interface. In `prime_avoidance_at_most_two_nonprime`, the hypothesis is stated in WLOG positional form with the at-most-two non-prime ideals placed at indices `0` and `1` (`∀ i, 2 ≤ i.val → (P i).IsPrime`). Primary decomposition, Krull's principal ideal theorem, and Artin–Rees are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true CommutativeAlgebraNoetherianCore.lean
```
