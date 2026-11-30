# A ten-triangle counterexample to the signless higher-dimensional analogue of Lew's Conjecture 1.5

**[WHOLE PROBLEM SOLVED] The signless higher-dimensional analogue of Conjecture 1.5 suggested in Lew (`arXiv:2508.04209v1`, Section 7.2) is false in every dimension $r \ge 2$.** Take the boundary of a tetrahedron and add six triangles along one of its edges, each with a fresh third vertex. There are ten triangles on ten vertices. At rank two,
$$
 S_2(Q_1^+)\ \ge\ \frac{646}{43}
 =15+\frac{1}{43}
 > 10+2\cdot 2+\binom22=15.
$$
The strict inequality has a short rational proof, and repeated coning carries the same strict gap into every dimension $r \ge 2$. For $r = 2$ (triangle complexes), the finite certificates establish that **ten is the minimum number of facets at any rank**, and **ten is the minimum number of vertices at rank two**, even allowing arbitrarily many facets on those vertices. Rank one always satisfies the bound.

## The statement in Lew's paper

Conjecture 1.5 of Lew (`arXiv:2508.04209v1`) concerns the **oriented** upper Laplacian. Section 7.1 gives the right-hand side $f_r+rk+\binom{k}{2}$ for $1\le k\le f_{r-1}$. Section 7.2 does not state a numbered conjecture for the signless case, but remarks: *"It is plausible that a signless version of Conjecture 1.5 may hold as well."* The matrix in that suggested signless analogue is the unsigned ridge–facet incidence product $Q_{r-1}^+ = N N^T$. Our counterexample disproves this suggested signless analogue in every dimension $r \ge 2$. Lew's Theorem 7.5 gives a different signless bound in terms of ridge degrees. By contrast, in the graph case ($r = 1$), Yuan and Zhang (`arXiv:2609.31355`, September 2026) proved the signless Brouwer conjecture for all ranks. [Lew, §§7.1–7.2](https://arxiv.org/html/2508.04209v1#S7.SS1) · [Yuan and Zhang](https://arxiv.org/abs/2609.31355)

## The witness and its certificate

Use $ijk$ for the triangle with vertices $i,j,k$. The facets, in three groups, are
$$
 E=\bigl\{\{1,2,j\}:5\le j\le10\bigr\},
 \qquad C=\{123,124\},
 \qquad T=\{134,234\}.
$$
Let $N$ be the unsigned edge–triangle incidence matrix. Two distinct columns have inner product one exactly when their triangles share an edge. With $A$ the adjacency matrix of this overlap graph,
$$
 G=N^TN=3I+A=2I+B,\qquad B=I+A.
$$
The positive eigenvalues of $G$ and $NN^T=Q_1^+$ agree with multiplicity. Adding unused ridges gives extra zero eigenvalues. In the overlap graph, $E\cup C$ and $C\cup T$ are cliques. There are no edges from $E$ to $T$.

The three-dimensional space $U$ of vectors constant on each group is invariant. On the orthogonal complement, $B=0$. Writing $t=|E|$, the row-sum quotient of $B$ on $U$ is
$$
 D_t=\begin{pmatrix}t&2&0\\t&2&2\\0&2&2\end{pmatrix}.
$$
For the witness $t=6$, so $\operatorname{tr}(G|_U)=6+\operatorname{tr}D_6=16$. Let $x\in U$ take the values $-2,7,-5$ on $E,C,T$, respectively. Using group sizes $6,2,2$ in the inner product gives
$$
 x^Tx=172,\qquad x^T(G-I)x=-4,\qquad
 \frac{x^TGx}{x^Tx}=\frac{42}{43}.
$$
The two-plane $U\cap x^\perp$ therefore has compression trace $16-42/43=646/43$. The variational characterization of the two largest eigenvalues proves the stated lower bound.

**The threshold is exact.** For $t\ge1$, $D_t$ is similar to a real symmetric matrix by group-size normalization. In the group-size inner product its quadratic form is positive definite on the two coordinates supported on $E,T$, and $\det D_t=-4t$. Thus it has two positive eigenvalues and one negative eigenvalue $\mu$. Since $\det(I+D_t)=5-t$, one has $\mu<-1$ exactly when $t>5$. The two largest eigenvalues of $G$ sum to $m+4-\mu$, where $m=t+4$. Five extra pages give equality and six give the first violation in the family.

**Every dimension $r\ge2$ inherits the violation.** Add the same $r-2$ new vertices to each of the ten triangles. Distinct enlarged facets share a ridge exactly when the original triangles shared an edge. Their facet Gram matrix is $G+(r-2)I$. At rank two, both the eigenvalue sum and the proposed right-hand side increase by $2(r-2)$, preserving the strict gap.

## How minimality was certified for $r=2$ (triangle complexes)

For $1\le k\le m$, the spectral comparison on the facet side is equivalent to
$$
 S_k(A)\le T(m,k),\qquad T(m,k)=m-k+\binom{k}{2}.
$$
When necessary, spectra are padded by zeros on the incidence-product side. At $k=1$, the maximum row sum of $A$ is at most $m-1$. For $k\ge m$, the trace $3m$ suffices. An empty complex also passes.

1. **Discard graph sizes and densities by an exact inequality.** For an overlap graph with $e$ edges, write $A=c(J-I)+R$, where $c=j/16$ for $j=0,\ldots,16$. Then $\operatorname{tr}R=0$ and $\|R\|_F^2=2e(1-2c)+m(m-1)c^2$. For any rank-$k$ orthogonal projector $P$, $\operatorname{tr}(PR)=\langle P-kI/m,R\rangle$. Cauchy–Schwarz and the spectrum of $J-I$ give
   $$
   S_k(A)\le c(m-k)+\sqrt{k(m-k)\|R\|_F^2/m}.
   $$
   A single successful value of $c$ suffices. The programs clear denominators and square a nonnegative margin.
2. **Enumerate a superset of realizable overlap graphs.** For adjacent triangles $abc,abd$, their common neighbors are pages $abx$ and the two possible triangles $acd,bcd$. These form two cliques with no edges between the groups. For nonadjacent triangles with one common vertex, the four possible common neighbors induce a four-cycle. Disjoint triangles have no common neighbor. These hereditary constraints discard impossible graphs. With at most nine ground vertices, a clique has size at most seven. Indeed, after fixing two of its triangles, all its other members must lie in one of the two common-neighbor cliques just described.
3. **Preserve every potentially failing graph during generation.** Delete a minimum-degree vertex of the overlap graph. A child with $m$ vertices and $e$ edges has a parent with at least $e-\lfloor2e/m\rfloor$ edges. This expression is nondecreasing in $e$ for $m\ge2$. The programs propagate necessary edge counts backwards, then generate all permitted extensions forwards. Partition refinement, individualization and canonical relabeling remove isomorphic copies. The only branches skipped as twins are related by a transposition preserving the graph.
4. **Decide every surviving spectral comparison.** On the exterior power $\bigwedge^k\mathbb R^m$, the additive compound $A^{[k]}$ applies $A$ to each factor in turn and sums the results. Wedges of eigenvectors show that its largest eigenvalue is $S_k(A)$. The test is positive semidefiniteness of the integer matrix $T(m,k)I-A^{[k]}$. Both implementations use fraction-free symmetric elimination, verify exact divisions and handle a zero pivot by testing its remaining row. This detects equality exactly.

For $m\le10$ the search admits any number of ground vertices and tests every rank. The moment bound and generation rules leave 160 graph classes at $m=10$. Only the witness graph fails, only at $k=2$. No smaller facet count fails. Its eight-clique must consist of pages on one common edge, so any realization of this ten-facet obstruction uses at least ten ground vertices.

### All rank-two instances on at most nine vertices

Pad the ground set to nine by adding isolated vertices. For each $m$, the programs compute the largest possible overlap edge count by enumerating shifted triple families. In an $i\leftarrow j$ shift with $i<j$, move a triangle containing $j$ but not $i$ to its $i$-replacement whenever that replacement is absent. The overlap edge count is $e=\sum_{p}\binom{d_p}{2}$, with $p$ ranging over ground pairs. For each $v\notin\{i,j\}$, the pair of degrees $d_{iv},d_{jv}$ has constant sum and its new $d_{iv}$ is at least both old degrees. Other ridge degrees stay fixed. Hence $e$ can only increase. The sum of the labels in all triangles strictly decreases at every nontrivial shift, so the procedure terminates at a down-set of triples in componentwise order. Both programs enumerate all these down-sets.

With these exact maxima, the moment inequality certifies all $m\ge17$ at $k=2$. For $11\le m\le16$, the census also applies the nine-vertex clique cap. The numbers of candidate graph classes are $169,62,37,16,4,1$, respectively, all passing. The smaller facet counts were covered above. This proves the rank-two vertex minimum.

## Exact checks on the requested families

The table lists the smallest slack **right-hand side minus $S_k$** over all ridge ranks for each instance. A vertex-star contains all triples through one vertex. A book contains all triples through one edge.

| Ground vertices | Complete | Vertex-star | Book | Steiner triple system |
|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | — |
| 5 | 2 | 1 | 0 | — |
| 6 | 4 | 2 | 0 | — |
| 7 | 7 | 3 | 0 | 6 |
| 8 | 12 | 4 | 0 | — |
| 9 | 21 | 5 | 0 | 11 |
| 10 | 35 | 6 | 0 | — |
| 11 | 55 | 7 | 0 | — |
| 12 | 82 | 8 | 0 | — |

For the complete complex, let $C$ be the edge–vertex incidence matrix of $K_n$. Then $Q_1^+=(n-4)I+CC^T$, and $C^TC=(n-2)I+J$. Its eigenvalues are $3(n-2),2(n-3),n-4$, with multiplicities $1,n-1,\binom n2-n$. The oriented upper Laplacian has positive eigenvalue $n$ with multiplicity $\binom{n-1}{2}$. The programs construct both matrices, check annihilating polynomials, and verify multiplicities by traces.

The star's facet Gram matrix is $I+D^TD$, where $D$ is the unsigned vertex–edge incidence of $K_{n-1}$. The book's is $2I+J$. Every Steiner triple system has Gram matrix $3I$, since distinct blocks share at most one vertex. Orders seven and nine are the admissible orders in the test range, realized by the Fano plane and the affine plane over the field of three elements. The verifiers check that each pair lies in exactly one block.

### Other small hypergraphs and the scope of the vertex claim

The all-rank search covers every labeled family at $n=4,5,6$, respectively $16,1024,1048576$ families in $5,34,2136$ vertex-permutation orbits. A further 32 reproducible families at each $n=7,\ldots,12$ cover a range of densities. All passed. The tetrahedron-plus-pages family was checked separately at every order in the range.

For these tests the complete facet Gram matrix $G_*$ supplies an additional bound. At $t\ge0$, $G_*\preceq tI+(G_*-tI)_+$. The positive part has constant diagonal by permutation symmetry. Compressing to $m$ facets gives
$$
 S_k(G)\le kt+\frac{m}{\binom n3}\operatorname{tr}(G_*-tI)_+.
$$
For comparisons left undecided by the simple bounds, the programs compute the integer characteristic polynomial of the overlap adjacency matrix and count its real roots above dyadic cutoffs by sign variations after translation. Upper endpoints are rounded outwards. Any unresolved grid comparison goes to the exact additive compound test.

This also limits the question of **minimizing vertices ahead of facets at arbitrary rank for $r=2$**. On nine vertices, take $t=5$ in the compression bound to get $S_k(G)\le5k+6m/7$. This suffices for $k\ge7$, and for $k=6$ when $m\ge21$. The finite moment test covers $k=6,m\le20$. Thus, for $r=2$, the only unexcluded way to beat ten vertices would use **seven to nine vertices, at least eleven facets, and rank three, four or five**. For $r=2$, the minimum by facet count (10 facets over all ranks and vertex counts) and the minimum by vertex count at rank two (10 vertices) are both certified; minimality for $r\ge3$ is not claimed.

## Reproduce the verified result

Run `./verify.sh` in this directory with Python 3.10 or later, a C++17 compiler supporting UBSan, and the Boost.Multiprecision headers. The script builds in a temporary directory, runs both verifiers, compares their entire stdout streams with `cmp`, then prints the verified transcript. The C++ build uses `-fsanitize=undefined -fno-sanitize-recover=all`. Set `BOOST_INCLUDE` if the headers are outside the compiler's include path. Both implementations construct their own instances and use integer arithmetic throughout.

[Python verifier](verify.py) · [Python census](census.py) · [Exact spectral tests](spectral.py) · [C++17 verifier](verify.cpp) · [Build and comparison script](verify.sh)

The Python run, the sanitized C++ run and the byte comparison all exited zero. The matching stdout contained 67 lines and 2,812 bytes, with SHA-256 `f47cd090137984a32885c9b3a8a05da4725f549fccd444207aac0dd3b6c52b2f`.
