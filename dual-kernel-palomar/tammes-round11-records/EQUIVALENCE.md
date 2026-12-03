# Spherical-code bounds and the exact Paley contact

[Challenge.lean](Challenge.lean) states two existence results for finite sets of unit vectors in Euclidean space. One identifies the maximum inner product of a specific 80-point construction. The other gives strict improvements over 30 listed comparison values from Henry Cohn’s Table of Spherical Codes. These comparisons use the spherical-code framework of Cohn and Kumar, Hardin and Sloane, and their collaborators.

## Meaning of a code

For a code $X$, let $M(X)=\max_{i\ne j}\langle X_i,X_j\rangle$. All instances here have at least two points. Minimizing $M(X)$ maximizes the minimum angular separation.

| Lean expression | Geometric meaning |
|---|---|
| `Fin N → Fin d → ℝ` | An indexed family of $N$ vectors in $\mathbb R^d$. |
| `eucDot u v` | The ordinary inner product $\sum_{k=0}^{d-1} u_k v_k$. |
| `IsSphericalCode d N t X` | Every vector has squared norm one, and every distinct pair has inner product at most $t$. When $t<1$ this also implies distinct points, since repeated vectors would have inner product one. |
| `BeatsBound d N b` | Some code satisfies $M(X)\le t<b$. Conversely, for any code with $M(X)<b$ one can take $t=M(X)$. |

## What the two theorems certify

**Paley contact.** `paleyGW10_s30_code` exhibits one code $X$ on $S^{30}$ with $M(X)\le 1/19$ and two distinct indices in that same code whose inner product equals $1/19$. Thus $M(X)=1/19$. The proof uses the lower-layer vertices in blocks 0 and 1, taking tetrahedron vertex 0 in each. In the lower-layer dot-product formula the block contribution vanishes between different blocks, leaving $t(3,9)=1/19$. The bijection with `Fin 80` preserves the distinction between these vertices. For the optimum over **all** 80-point codes in dimension 31, the conclusion is an upper bound of $1/19$. Certifying the full set of Gram entries would require a separate statement.

**Table comparisons.** Each conjunct of `all_30_spherical_code_records` certifies a maximum strictly below its displayed rational baseline $p/10^{12}$. The witness $t$ may exceed the actual maximum of its code. The table values are fixed inputs to Lean. Their provenance and registry status can be checked separately in the [registry submission](https://spherical-codes.org/submissions/98D7gkWmtyts2_M1TKIJFw).

## Verification boundary

[Challenge.lean](Challenge.lean) imports only Mathlib. It defines the inner product, the two code predicates, and the closed targets `TammesChallenge.PaleyGW10S30Contact` and `TammesChallenge.ThirtyTableBounds`. The target definitions can be read and built independently of the construction.

The comparator requires named theorems on both sides. Its reference module and solution module import the specification and separately supply proofs of those exact target types. Both use the checked construction in `TammesRound11Records.lean`, so that file belongs to the reference module’s trusted import closure. [Reference module](ChallengeReference.lean) · [Solution module](Solution.lean) · [Construction](TammesRound11Records.lean)

The verification receipt distinguishes the checks on the attained maximum from the earlier run on the pairwise upper bound. [Verification receipt](../DUAL_KERNEL_RECEIPT.md)
