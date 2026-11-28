# Lew's inequality for pseudomanifolds through dimension fifteen

Drew Garman · Beacon Light · iDirect Ships

**Every finite family of $r$-simplices with ridge degree at most two satisfies Lew's Conjecture 1.5 at every positive index for $2\le r\le15$.** In particular this covers every finite triangulation of a 4- or 5-manifold, with or without boundary. Connectivity and orientability are unrestricted. The operator is the simplicial upper Laplacian on ridges.

For $m$ facets, alternating boundary matrix $B$, and eigenvalues of $BB^T$ in decreasing order with zero padding, the bound is

$$
\sum_{i=1}^k \lambda_i(BB^T)\le m+rk+\binom{k}{2}\qquad(k\ge1).
$$

[Manuscript](paper.pdf) · [Standalone Lean proof](Proof.lean) · [Independent Python verifier](verify.py) · [Four-Gate receipt](verification.txt) · [arXiv source archive](arxiv-lew-four-dimensional-manifolds-math-CO-submission.tar.gz) · [Lew's conjecture](https://arxiv.org/html/2508.04209v1)

## What closes the middle indices

For $r=4$ and $5$, only the third index lies between the inherited low- and high-index theorems. At $r=4$, a third-index failure with $m=6,7,8,9,10$ facets would need at least $13,15,18,21,24$ unordered adjacency edges, respectively. The geometric partition count rules out every one of these possibilities under the support and minimum-degree conditions. It also closes $r=5$.

The signed proof reaches further. Let $c$ be the largest number of facets in a common $(r+2)$-vertex set. An exterior facet has at most one neighbor among those facets. Distinct nonadjacent facets have at most two common neighbors. These facts bound the number of ordered walks of length two. Meanwhile the signed adjacency block on the $c$ facets has the form $I-ss^T$, forcing a centered eigenvalue at most $1-c$. Reserving the second moment required by that eigenvalue bounds the sum of the top modes.

| Exact scalar test | All-index range reached | First remaining case |
| --- | --- | --- |
| Clique partitions, support, sparse deletion and the triangle-free walk bound | $r\le5$ starting at $r=4$ | $r=6$, $k=3$, one 7-facet clique and 3 or 4 residual facets |
| Signed mode and walk count | $2\le r\le9$ | $r=10$, $k=4$ |
| One clique removal and the signed test | $2\le r\le13$ | $r=14$, $k=5$ |
| Two clique removals and the signed test | **$2\le r\le15$** | $r=16$, $k=6$ |

At $r=16$ the last test permits $m=48$, $c=16$ and 408 unordered edges. Whether any facet family realizes these parameters remains undetermined here. The finite kernel calculation enumerates integer parameters. It uses no list of isomorphism classes, triangulations or numerically approximated spectra.

## Lean declarations

All declarations below are in the namespace `LewAllDimensions`.

| Declaration | Conclusion |
| --- | --- |
| `lew_four_pseudomanifold_all_indices` | Five-vertex facets, ridge degree at most two, every $k\ge1$. |
| `lew_five_pseudomanifold_all_indices` | Six-vertex facets under the same hypotheses. |
| `lew_pseudomanifold_all_indices_through_fifteen` | One theorem for $2\le r\le15$, arbitrary ambient size and every positive index. |
| `sphere_clique_triangle`, `sphere_clique_outside` | The common neighbor of an adjacent pair lies in its union. An exterior facet has at most one neighbor in a simplex clique. |
| `two_common_neighbors` | Distinct nonadjacent facets have at most two common neighbors, in any dimension. |
| `clique_path_bound`, `simplex_peel_bound`, `simplex_least_mode` | Ordered walk count, cross-edge bound and least-eigenvalue estimate. |
| `four_sphere_witness`, `glued_four_balls_sharp` | The boundary of the 5-simplex has six facets, all ridge degrees two, and $S_5=30$. Two glued 4-simplices attain $S_1=6=2+4$. |

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="lew-four-dimensional-manifolds-dark.svg">
  <img src="lew-four-dimensional-manifolds-light.svg" alt="Facet graphs of the boundary of a 5-simplex and two glued 4-simplices, with Gram spectra (6,6,6,6,6,0) and (6,4)." width="830">
</picture>

## Reproduction

The verifier uses Python 3.9 or later and the standard library. An optional positional argument supplies the canonical `LewAllDimensions.lean` for a direct byte comparison. A detached bundle checks the eight recorded SHA-256 hashes.

```sh
python3 verify.py
tectonic paper.tex
```

For the kernel run, use a Lake workspace with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the bundle directory run

```sh
proof_file="$(pwd)/Proof.lean"
(cd "$MATHLIB_WORKSPACE" && lake env lean -DwarningAsError=true "$proof_file")
```

The standalone build took 11.42 seconds in the pinned workspace. All 23 exported theorems report exactly `propext`, `Classical.choice` and `Quot.sound`. Both the arithmetic table and the concrete examples reduce in the Lean kernel. [Verification record](verification.txt)
