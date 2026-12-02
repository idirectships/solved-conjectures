# Chromatic Polynomial: Whitney Expansion, Inclusion–Exclusion, Deletion–Contraction, and Classic Families

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C15` (Coloring of graphs and hypergraphs), `05C31` (Graph polynomials), `05A19` (Combinatorial identities, bijective combinatorics), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`472` LOC, `23` public theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`ChromaticPolynomialCore.lean`](./ChromaticPolynomialCore.lean)

## Summary of Verified Results

Formalizes the chromatic polynomial of a finite simple graph over `ℤ[X]` from Whitney's spanning-subgraph expansion and establishes its enumerative, algebraic, structural, and closed-form properties:

- **Whitney Expansion & Inclusion–Exclusion Evaluation:** Defines `properColoringCount`, `spanningSubgraph`, `numComponents`, and `chromPoly G = ∑ F ⊆ E(G), (-1)^|F| * X^{c(V, F)}`, and proves `chromPoly_eval_nat` via `Finset.inclusion_exclusion_card_inf_compl` showing `(chromPoly G).eval (k : ℤ) = (properColoringCount G k : ℤ)` for every `k : ℕ`.
- **Invariance, Multiplicativity & Zero Vanishing:** Uses infinite-evaluation polynomial extensionality to prove graph-isomorphism invariance (`chromPoly_congr`), disjoint-union multiplicativity (`chromPoly_disjointUnion`), and vanishing at zero for nonempty graphs (`chromPoly_eval_zero`, `chromPoly_coeff_zero`).
- **Deletion–Contraction Recurrence:** Defines `deleteEdge` and `contractEdge` and proves `chromPoly_delete_contract` (`chromPoly G = chromPoly (G \ e) - chromPoly (G / e)`) by partitioning proper colorings of `G \ e` according to whether the endpoints of `e` receive equal or distinct colors.
- **Degree & Top Two Coefficients:** Establishes by lexicographic induction on `(|V|, |E|)` that `chromPoly G` has degree `|V|` (`chromPoly_natDegree`), is monic (`chromPoly_monic`, `chromPoly_leadingCoeff`), and has subleading coefficient `-|E(G)|` for `|V| ≥ 1` (`chromPoly_coeff_pred`).
- **Classic Graph Families:** Derives exact closed forms for edgeless graphs (`chromPoly_bot`), complete graphs `K_n` via the falling factorial (`chromPoly_top`), trees via leaf-pruning induction (`chromPoly_of_isTree`), paths `P_n` (`pathGraph_isTree`, `chromPoly_pathGraph`), and cycles `C_n` for `n ≥ 3` (`chromPoly_cycleGraph`, `chromPoly_cycleGraph_smul`).
- **Concrete Controls:** Verifies explicit evaluations and polynomial identities for `K_3`, `C_4`, and `P_4` (`chromPoly_K3`, `properColoringCount_K3_two`, `properColoringCount_K3_three`, `chromPoly_C4`, `properColoringCount_C4_two`, `chromPoly_P4`).

## Honest Scope Notice

All definitions and theorems apply to finite simple graphs (`SimpleGraph V` with `[Fintype V]`). Higher chromatic-polynomial properties—such as sign alternation of all coefficients, Broken-Circuit Theorem, Read–Hoggar log-concavity (Huh's theorem), and zero-free regions in `ℂ`—are out of scope.

## Reproduction

```bash
lake env lean -DwarningAsError=true ChromaticPolynomialCore.lean
```
