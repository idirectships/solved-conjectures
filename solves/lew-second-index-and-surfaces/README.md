# The two largest eigenvalues of a simplicial upper Laplacian

Drew Garman · Beacon Light · iDirect Ships

For every family of $m$ distinct $r$-simplices with $r\ge 2$, the two largest eigenvalues of the upper Laplacian on the ridges satisfy

$$S_2(\partial_r\partial_r^{\mathsf T})\le m+2r+1.$$

Equality occurs in every dimension. For triangle families in which each edge belongs to at most two triangles, the full bound $S_k\le m+\binom{k}{2}+2k$ holds for every positive index. These results address the second index and a class of complexes at all indices in [Lew's Conjecture 1.5](https://arxiv.org/abs/2508.04209v1).

[Manuscript](paper.pdf) · [Lean proof](Proof.lean) · [Exact verifier](verify.py) · [Verification record](verification.txt)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="lew-k2-surfaces-dark.svg">
  <img src="lew-k2-surfaces-light.svg" alt="Coning the five edges of the diamond graph gives a sharp second sum of ten. The tetrahedron boundary has second sum eight against an upper bound of nine." width="760">
</picture>

## Formal results

All declarations below belong to the namespace `LewAllDimensions`. Let $m=|F|$, and let $e$ count unordered pairs of facets sharing a ridge. The Lean quantity `twiceRidgePairs F` is the integer $2e=\sum_\rho d_\rho(d_\rho-1)$.

| Declaration | Kernel-checked statement |
| --- | --- |
| `lew_index_one_general` | $S_1\le m+r$ for every $r\ge1$ and $n\ge r+1$. |
| `lew_second_index_general` | $S_2\le m+2r+1$ for every $r\ge2$ and $n\ge r+1$. |
| `lew_ridge_moment_criterion` | $2ek(m-k)\le m(m-k+\binom{k}{2})^2$ implies $S_k\le m+\binom{k}{2}+rk$. For $k\ge m$ the proof uses trace saturation. |
| `lew_from_ridge_density` | The division-free condition $2e\le2m(k-1)$ implies the same spectral bound. |
| `lew_from_ridge_density_ratio` | For $m>0$, the same conclusion follows from $k\ge1+e/m$, with real division. |
| `lew_pseudomanifold_all_indices` | For any triangle family with every edge degree at most two, $S_k\le m+\binom{k}{2}+2k$ for all $k\ge1$. |
| `referee_face_spectrum` | Restriction to any lower-face set containing every facet ridge preserves the descending spectrum up to trailing zeros. |
| `sharp_cone_sum`, `diamond_cone_sharp` | Coning the triangle and diamond graphs gives $S_2=8=3+5$ and $S_2=10=5+5$, respectively. |

The tetrahedron boundary also instantiates the all-index surface theorem in Lean. For arbitrary complexes, the higher-index result applies at indices meeting the stated moment or density condition.

## The two-plane calculation

In a two-plane, choose an orthonormal basis $u=(c,sw)$, $v=(0,y)$ with $w,y$ orthonormal and $c^2+s^2=1$. For the old matrix $H_0$, put $W=\langle w,H_0w\rangle$, $Y=\langle y,H_0y\rangle$, $p=\langle a,w\rangle$, $q=\langle a,y\rangle$ and $d=\lVert a\rVert^2$. The new plane trace $Q$ obeys

$$m+1-Q=s^2(m-W-Y)+c^2(m-d+q^2-Y)+c^2(d-p^2-q^2)+(s-cp)^2.$$

The old plane bound, the deletion hypothesis on $y$, and Bessel's inequality make the first three terms nonnegative. In a minimal counterexample, counting outside a maximum-degree facet then forces every facet degree to equal $m/2$. This gives $4e=m^2$, and the centered moment estimate gives $S_2(A)^2\le(m-1)^2-1$ for signed facet adjacency $A$. The proof works directly on the two-plane and uses neither a graph Brouwer theorem nor a finite census.

## Four verification gates

| Gate | Evidence |
| --- | --- |
| Statement | The five requested definitions are byte-identical to their declarations in the high-index development. The lower-face theorem covers dangling or unused ridges. |
| Kernel | Lean 4.33.1 accepted the standalone file with warnings treated as errors. The source contains zero proof placeholders. |
| Axioms | All 16 printed theorem reports contain exactly `[propext, Classical.choice, Quot.sound]`. |
| Exact arithmetic | SymPy 1.14.0 passed eight exhaustive censuses covering 3,179,760 labeled families in 3,396 vertex-permutation orbits, together with checks on sharp joins, surfaces, and deletion blocks. |

## Reproduction

With this directory as the current directory, run the verifier and rebuild the manuscript with

```sh
python3 verify.py
tectonic paper.tex
```

For Lean, save the absolute proof path from this directory, then change to the Lake workspace named by `MATHLIB_WORKSPACE`. Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The file imports Mathlib directly.

```sh
proof_file="$(pwd)/Proof.lean"
cd "$MATHLIB_WORKSPACE"
lake env lean -DwarningAsError=true "$proof_file"
```

The verification record includes the build output, exact census counts and artifact hashes. The census is exhaustive at the eight listed pairs of dimension and ambient vertex count. The universal theorems are proved by the Lean kernel independently of those computations.
