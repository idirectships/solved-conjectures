# The Erdős–Rényi–Sós Friendship Theorem via Adjacency Eigenvalues

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `05C50` (Graphs and linear algebra), `05C35` (Extremal problems in graph theory), `15A18` (Eigenvalues, singular values, and eigenvectors), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`401` LOC, `24` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`FriendshipTheoremCore.lean`](./FriendshipTheoremCore.lean)

## Summary of Verified Results

Formalizes the Erdős–Rényi–Sós (1966) Friendship Theorem for finite simple graphs via a self-contained Hermitian-spectrum proof, together with the complete windmill structure corollaries:

- **Combinatorial Regularity Dichotomy:** Proves that every friendship graph is `C_4`-free (`no_four_cycle`), that nonadjacent vertices have equal degrees (`degree_eq_of_nonadjacent`), and that any friendship graph without a universal vertex must be `k`-regular on `k² - k + 1` vertices (`regular_card`, `two_le_degree`, `regularity_dichotomy`).
- **Spectral Trace Contradiction:** Establishes the adjacency matrix identity `A² = (k - 1) I + J` (`adjacency_square`), determines the eigenvalues `k` and `±√(k - 1)` via `Matrix.IsHermitian.eigenvalues` (`regular_eigenvalues`), and uses `tr(A) = 0` to prove `√(k - 1) ∣ k` (`regular_multiplicities`, `square_root_dvd_degree`), forcing `k = 2` and `n = 3` (`regular_degree_and_order`, `universal_of_degree_two_order_three`).
- **Friendship Theorem & Windmill Structure:** Concludes that every finite nonempty friendship graph has a universal vertex (`friendship_theorem`), every non-universal vertex has a unique partner and degree `2` (`windmill_partner`, `windmill_degree`), and the graph has odd order (`windmill_odd_card`).

## Honest Scope Notice

Mathlib's archive already contains a formalization of the Friendship Theorem (`Archive/Wiedijk100Theorems/Friendship.lean`). This standalone module presents an independent, self-contained Hermitian-spectrum route via `Matrix.IsHermitian.eigenvalues` along with the windmill structural corollaries. Infinite friendship graphs and generalized `λ`-friendship graphs (`λ ≥ 2`) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true FriendshipTheoremCore.lean
```
