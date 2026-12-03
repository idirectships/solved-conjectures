# The rank-five facet cutoff

`AlanLewN5.n5_ge_27` states that for every dimension $r\ge1$ and every family of $m\le27$ distinct $r$-simplices, the sum of the five largest eigenvalues of the oriented up-Laplacian is at most $m+5r+10$. The facet cutoff $N(5)\ge27$ means the inequality holds for **every** such $m$, including families with fewer than five facets. The right side specializes Alan Lew's $f_r(X)+rk+\binom{k}{2}$ to $k=5$. [Challenge statement](Challenge.lean) · [Lew, Conjecture 1.5](https://arxiv.org/html/2508.04209v1)

## From a complex to the Lean statement

Label the vertices by `Fin n` and take `F` to be the set of all $r$-simplices. In the opposite direction, closing any such family under taking subsets gives a simplicial complex with exactly these $r$-simplices. For a facet $t$ and ridge $e$, `incidence e t` is zero unless deleting one vertex gives $e$. Deleting the vertex in position $j$, counted from zero, gives $(-1)^j$. Thus the matrix in the challenge is $BB^{\mathsf T}$ for the ordinary oriented boundary matrix $B$. Indexing its rows by all $r$-element vertex sets adds only zero rows and columns for missing ridges. [Boundary and Laplacian definitions](Challenge.lean)

Mathlib's `eigenvalues₀` lists eigenvalues in decreasing order, with multiplicity. The definition of `topFive` reads indices $0$ through $4$ and supplies zeros beyond the end. Lew states the inequality when the complex has at least five ridges. A nonempty family with fewer ridges can be extended by disjoint $(r-1)$-simplices until there are five, which adds zero eigenvalues and preserves $m$. The empty family has zero Laplacian. These observations give both directions of the equivalence with the rank-five cutoff. [Lew, §§1–2](https://arxiv.org/html/2508.04209v1)

## From the cutoff to the certificates

The positive semidefinite matrices $BB^{\mathsf T}$ and $G=B^{\mathsf T}B$ have the same nonzero eigenvalues with multiplicity. The earlier formalization proves the padded-sum identity in `sum_gram`. For $m\ge5$, writing $A=G-(r+1)I$ subtracts $r+1$ from each of the top five eigenvalues. The desired inequality becomes $S_5(A)\le m+5$, hence $S_5(A)\le32$ at $m=27$. For $m<5$ the padded sum is the trace $(r+1)m$, already within budget. [Gram identity](../../solves/alan-lew-conjecture-1-5/verification/lean4_lab46r/Base10.lean)

The 26- and 27-facet files use `global_variance_matrix` for the sparse case. If $A$ has trace zero, the leading and trailing sums of its eigenvalues cancel. With block sizes $k,l$ and $k+l>0$, Cauchy–Schwarz on each block gives $(k+l)S_k(A)^2\le kl\,\operatorname{tr}(A^2)$. The same files also specialize the signed clique vectors and the integer recurrence for the edge caps. [Shared engine](../../solves/alan-lew-conjecture-1-5/AlanLewEngine.lean)

The starting rank-five table in `smallFamilyArithmetic` covers $5\le m\le15$. The individual certificates then treat each size from $16$ through $27$. At $m=27$, let $e$ count pairs of facets sharing a ridge and let $h$ be the maximum clique size of that adjacency graph. The specific Lean conclusion of `cutoff_branch_coverage_m27` is `cutoffBranchM27 h` for every $1\le h\le27$. Its branches are as follows. [Starting table](../../solves/alan-lew-conjecture-1-5/AlanLewPhase2.lean) · [Endpoint certificate](../../solves/alan-lew-conjecture-1-5/AlanLewM27K5.lean)

| Largest clique $h$ | Checked endpoint condition |
| --- | --- |
| 1–2 | The edge cap passes the variance test. The matrix estimate needs $e\le125$, $\operatorname{tr}A=0$ and $\operatorname{tr}(A^2)=2e$. |
| 3–5 | The recurrence or coordinate cuts give at most 144 edges, within the cubic-moment bound for these clique sizes. |
| 6 | Four coface-size cases give edge caps within their respective cubic-moment bounds. |
| 7–17 | Row-partition checks and sign-case checks both pass. |
| 18–20 | The signed clique energy tests pass. |
| 21–27 | Rank-one subtraction passes at the recurrence edge cap. |

The remaining proof obligation is to take an arbitrary family from the challenge, perform the minimal-counterexample and clique reductions, and establish the hypotheses of the relevant matrix or arithmetic theorem. The case files use the companion argument for steps including the clique classification, signed block decomposition and coordinate-cut induction. The `sorry` on `n5_ge_27` marks the Palomar specification awaiting that end-to-end Lean proof. A kernel check of the shared engine or of the branch table certifies its own theorems. A dual-kernel receipt for the challenge would require a solution proving the stated inequality. [Scope of the certificates](../../solves/alan-lew-conjecture-1-5/README.md#honest-scope-notice)
