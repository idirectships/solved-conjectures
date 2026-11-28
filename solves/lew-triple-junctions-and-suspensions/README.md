# Triple junctions and equal-link suspensions

Drew Garman · Beacon Light · iDirect Ships

For a family of $m$ triangles, let $S_k$ be the sum of the $k$ largest eigenvalues of its upper Laplacian on edges, padded with zeros. If every edge lies in at most three triangles, then for every $k\ge1$,

$$S_k\le m+2k+\binom{k}{2}.$$

The same bound holds for every triangle family on at most six **supporting** vertices. The ambient vertex set may be arbitrarily large. In dimension three ($r=3$), **every tetrahedral $3$-pseudomanifold** (triangle ridge degree at most two, including all triangulated $3$-manifolds with or without boundary) satisfies Lew's bound at every $k\ge1$, and every $r$-pseudomanifold satisfies it whenever $2k\ge r+3$. Finally, adding any positive number of apices with identical links preserves the base inequalities through a given index in every dimension. These are cases of [Lew’s Conjecture 1.5](https://arxiv.org/abs/2508.04209v1).

[Manuscript](paper.pdf) · [Lean proof](Proof.lean) · [Exact verifier](verify.py) · [Four-Gate receipt](verification.txt) · [arXiv source archive](arxiv-lew-triple-junctions-math-CO-submission.tar.gz)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="lew-triple-junctions-dark.svg">
  <img src="lew-triple-junctions-light.svg" alt="Three triangles sharing one edge attain the first-index bound of five. The cone over the diamond graph attains the second-index bound of ten." width="760">
</picture>

## Statements checked by Lean

The declarations belong to the namespace `LewAllDimensions`. An edge degree is the number of selected triangles containing that edge.

| Declaration | Statement |
| --- | --- |
| `lew_six_vertices_all_indices` | The support-size hypothesis is $|\bigcup F|\le6$. Every positive index satisfies the displayed bound. |
| `lew_third_index_edge_degree_three` | Edge degrees at most three imply $S_3\le m+9$. |
| `lew_edge_degree_three_all_indices` | Under the same edge-degree hypothesis, the inequality holds at every positive index. |
| `lew_pseudomanifold_high_indices_general` | Every $r$-pseudomanifold (ridge degree at most two) satisfies $S_k\le m+rk+\binom{k}{2}$ whenever $2k\ge r+3$. |
| `lew_three_pseudomanifold_all_indices` | Every tetrahedral $3$-pseudomanifold ($r=3$, triangle ridge degree at most two, including all triangulated $3$-manifolds with or without boundary) satisfies $S_k\le m+3k+\binom{k}{2}$ for all $k\ge1$. |
| `lew_equal_link_suspension` | For a base of $s$ facets of dimension $r$, `multiSusp h G` has $hs$ facets of dimension $r+1$. Assuming $h\ge1$ and the base inequalities at $1,\ldots,k$, its top sum is at most $hs+(r+1)k+\binom{k}{2}$. |
| `three_page_book_witness` | The common edge has degree three. The first three sums are $5,7,9$. |
| `diamond_triple_junction` | The five-triangle cone has maximum edge degree three and $S_2=10$. |
| `exceptional_signed_third_sums` | For each of the three exceptional eight-triangle families, $S_3(A)=S_3(-A)=7$ for the centered facet Gram matrix $A=B^TB-3I$. |

The suspension theorem applies directly to either triangle class above. For a graph base, its hypothesis is the graph inequality through the requested index.

## How the third-index proof closes

Write $e$ for the number of unordered pairs of triangles sharing an edge. The centered second moment gives $S_3(A)^2\le6e(m-3)/m$ for $m\ge3$. Under the degree cap, $e\le3m$, which suffices for $m\ge15$. Reinserting a facet with at most two neighbors preserves the third-index bound. In a minimal counterexample every supporting vertex therefore belongs to at least two triangles.

Local degree counts then force seven vertices, a $K_4$ link, and $m\in\{9,10,11\}$. Label the link vertex and its four neighbors. Its six triangles are fixed, leaving twenty possible triangles on the other six vertices. Lean proves that the Boolean test for the remaining incidence conditions yields zero on all $2^{20}$ assignments. The independent Python verifier uses sorted vertex degrees and realizes degree lists recursively.

## Verification

| Gate | Evidence |
| --- | --- |
| Statement | All eight canonical declarations match the high-index and second-index developments byte for byte. The proof includes the comparison with the operator on the actual lower faces. |
| Kernel | The standalone source imports Mathlib and compiles with Lean 4.33.1 and warnings treated as errors. |
| Axioms | The receipt records the dependencies of every exported theorem. Each uses exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Exact arithmetic | SymPy checks every fixed-ambient orbit at $n=4,5,6$ for $k=1,\ldots,10$, the seven-vertex windows, both signed exceptional sums, the sharp examples and twelve suspension identities. |

The three fixed-ambient censuses contain 5, 34 and 2,136 orbits. Their total of 2,175 includes one empty-family orbit per ambient size, giving 2,172 nonempty entries. Isolated vertices can make the same supporting family appear in several ambient sizes.

## Reproduction

From the bundle directory, run the exact verifier with Python 3 and SymPy. The optional argument to `verify.py` is a path to `LewAllDimensions.lean`. Inside the showcase layout the verifier locates that file automatically. A detached copy checks the recorded declaration hashes.

```sh
python3 verify.py
tectonic paper.tex
```

Use a Lake workspace with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the bundle directory run

```sh
proof_file="$(pwd)/Proof.lean"
(cd "$MATHLIB_WORKSPACE" && lake env lean -DwarningAsError=true "$proof_file")
```
