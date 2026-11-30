# Verification Record — Unextendible Four-Ray Quartet in $\mathbb{C}^{10}$

Drew Garman · BeaconLight Research · November 30, 2026

## File integrity

SHA-256 digests cover the exact bytes of the manuscript, release overview, technical report, Python verifier, standalone Lean 4 statement file, and compiled PDF. From this directory, compare the output of `shasum -a 256 paper.tex README.md MUB10_REPORT.md verify_mub10.py Challenge/Basic.lean paper.pdf` with this manifest.

```text
042c3c0d4cd61b70980e2bee01d7c343257a06eb58ba1ea666f2f643a8291acb  paper.tex
cdd43093c42042762c6d0ad2c9f6cda760c757f209fe3341f53f89635cf33e6c  README.md
5470f32e7ec91398538f9899ca7b94b14e44fefab451d4aa2feacb90e34a1af7  MUB10_REPORT.md
d6df42875192e313c400e06191be49e20cdafaab647f7c78a6d56fc1c92fe05c  verify_mub10.py
236f6bab533defd441fc041085892bee35c7f7d1f579e1a6ff1324df34f6ff79  Challenge/Basic.lean
c712c8ae0871c44228a812e69aca040272221145587d1ca333fca1e89c76bfa4  paper.pdf
```

## Scope of verification

- `verify_mub10.py` (Python 3.10+ standard library only, AST-verified on startup to reject floating-point/complex literals, calls to `float`, `complex`, or `round`, and true division `/`) checks:
  - the `220 × 220` 11-basis mixed projector Gram relaxation (PSD on invariant subspaces of dimensions `99`, `10`, `1`; degree-3 frame potential `1/100` vs Haar value `1/220`);
  - the `91`-character `S_10`-symmetric 11-basis mixed phase moment relaxation (`6` difference-charge orbits; cross-basis Gram `[1]` plus a `72`-regular graph Laplacian divided by `72`);
  - exact orthogonality and unbiasedness of the seed Hadamard `H`, the four-ray anchor quartet `S`, and the full ten-ray third basis at `t = 1`;
  - circle-family eigenline conditions, cross-ratio `±i` separation from Fourier and direct `2 × 5` Kronecker product matrices, parameter invariant `(0, 2; 3, 5) ↦ t`, and the 5-row parity witness ruling out any `5 × 5` complex Hadamard submatrix;
  - strict positive definiteness of all `33` Hermitian Gaussian integer matrices (`k_j G ± C_j` for `j = 1..16` with `∑ k_j = 240`, and `4 ∑ L(F_j, C_j) - 3 L(G, G)`) via fraction-free Hermitian Bareiss elimination, certifying the uniform probability gap `> 1/3200` and independent ray perturbation radius `1/10000`;
  - independent algebraic non-extendability via the `576 × 441` bidegree-`(2, 2)` Gaussian integer Macaulay matrix achieving full rank `441` modulo `101` (`i ↦ 10`).
- `Challenge/Basic.lean` is a standalone Lean 4 / Mathlib statement file containing `3` open `sorry` proof obligations (`family_and_anchors`, `uniform_gap`, and `perturbation_obstruction`); `no_fifth_ray` follows from the open `uniform_gap` statement. The computational and analytic proofs are carried by `verify_mub10.py`, `paper.tex`, and `MUB10_REPORT.md`.

## Default certificate run

Recorded with Python 3.15.2 (`-I -S`, isolated mode, no site packages). Standard error was empty. Exit status was **0**.

```sh
python3 -I -S verify_mub10.py
```

```text
11-basis mixed projector Gram: PSD on modes of dimensions 99, 10, 1
11-basis phase SDP: 91 charges, 6 difference orbits; cross Gram = [1] plus a graph Laplacian divided by 72
Uniform probability gap > 1/3200; ray perturbation radius 1/10000
Partial frame: B columns [0, 1, 2, 3, 4, 5], Macaulay 576 x 441, rank 441
PASS
```

## Negative control (`--mutate`)

Substitutes columns `0..3` of the independently verified full third basis at `t = 1` (for which column `4` provides a known fifth unbiased ray). Both independent obstruction checks reject the mutant: the Macaulay rank drops to `434 < 441` and the 33-matrix PD check fails on a nonpositive leading principal minor of order `5`. Exit status was **1**, as expected.

```sh
python3 -I -S verify_mub10.py --mutate
```

```text
11-basis mixed projector Gram: PSD on modes of dimensions 99, 10, 1
11-basis phase SDP: 91 charges, 6 difference orbits; cross Gram = [1] plus a graph Laplacian divided by 72
Mutation: substituting columns 0..3 of the verified full third basis at t=1
Partial frame: B columns [0, 1, 2, 3, 4, 6], Macaulay 576 x 441, rank 434
Macaulay rank rejected mutant: bidegree (2,2) rank 434 < 441
33-matrix PD rejected mutant: nonpositive leading principal minor of order 5
```
