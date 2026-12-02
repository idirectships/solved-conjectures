# Lagrange Interpolation, Vandermonde Invertibility, Reed–Solomon Codes, and Shamir Secret Sharing

- **Author:** Drew Garman (BeaconLight Research)
- **MSC2020:** `41A05` (Interpolation in approximation theory), `94B35` (Decoding), `94A62` (Authentication, secret sharing and key distribution), `15A15` (Determinants), `68V20` (Formalization of mathematics)
- **Lean 4.35.0 + Mathlib Module (`334` LOC, `26` theorems/lemmas, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):**
  - [`LagrangeInterpolationCore.lean`](./LagrangeInterpolationCore.lean)

## Summary of Verified Results

Formalizes a unified polynomial-interpolation API over arbitrary fields `F` on `n` distinct nodes, together with its Vandermonde, Reed–Solomon, and Shamir secret-sharing consequences:

- **Lagrange & Barycentric Interpolation:** Proves Kronecker-delta evaluation and exact degree bounds for Lagrange basis polynomials (`lagrangeBasis_eval`, `natDegree_lagrangeBasis`), existence and uniqueness of degree-`< n` interpolation (`existsUnique_degree_lt_interpolation`, `existsUnique_lagrange_interpolation`), partition of unity (`sum_lagrangeBasis_eq_one`), and the first and second barycentric evaluation formulas (`lagrangeInterpolant_eval_first_barycentric`, `lagrangeInterpolant_eval_second_barycentric`).
- **Vandermonde Invertibility & Evaluation Equivalence:** Proves the Vandermonde determinant and invertibility criterion (`det_vandermonde_eq`, `isUnit_vandermonde_iff`) and constructs the evaluation linear equivalence `(Fin n → F) ≃ₗ[F] degreeLT F n` (`evalLinearEquiv_apply_eval`).
- **Reed–Solomon Distance & Unique Decoding:** Proves the exact minimum Hamming distance `n - k + 1` of degree-`< k` Reed–Solomon evaluation codes with an explicit minimum-weight witness (`reedSolomon_hammingDist_ge`, `reedSolomon_minDist_attained`, `reedSolomon_exact_min_distance`) and unique decoding within radius `⌊(n - k) / 2⌋` (`reedSolomon_unique_decoding`).
- **Shamir `(k, n)` Threshold Secret Sharing:** Proves unique secret reconstruction from any `k` shares via explicit Lagrange weights (`shamir_reconstruct_unique`, `shamir_reconstruct_formula`) and establishes the combinatorial bijection core of perfect secrecy (`shamir_perfect_secrecy`): any `k - 1` shares extend uniquely to a degree-`< k` polynomial for every candidate secret.

## Honest Scope Notice

This module builds on Mathlib's `Lagrange` and `Matrix.vandermonde` libraries. For Shamir secret sharing, `shamir_perfect_secrecy` formalizes the exact combinatorial bijection (equicardinality of consistent polynomials across all candidate secrets) rather than a measure-theoretic or probabilistic-channel security game; efficient decoding algorithms (Berlekamp–Welch, Guruswami–Sudan) are outside scope here.

## Reproduction

```bash
lake env lean -DwarningAsError=true LagrangeInterpolationCore.lean
```
