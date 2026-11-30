**[WHOLE PROBLEM SOLVED] The signless higher-dimensional analogue of Conjecture 1.5 suggested in Lew (`arXiv:2508.04209v1`, Section 7.2) is false in every dimension \(r\ge 2\), beginning at \(r=2,\ k=2\).**

Section 7.2 of Lew (`arXiv:2508.04209v1`) does not state a numbered conjecture for the signless case, but remarks: *"It is plausible that a signless version of Conjecture 1.5 may hold as well."* By contrast, in the graph case (\(r=1\)), Yuan and Zhang (`arXiv:2609.31355`, September 2026) proved the signless Brouwer conjecture for all ranks.

Take the four triangular faces of a tetrahedron on vertices \(1,2,3,4\), and add the six triangles \(\{1,2,j\}\) for \(5\le j\le10\). This gives ten facets on ten vertices, with
\[
S_2(Q_1^+)\ \ge\ \frac{646}{43}
=15+\frac1{43}
>10+2\cdot2+\binom22=15.
\]

The strict violation can be checked by hand. Group the facets into the six added triangles, the two tetrahedron faces containing edge \(12\), and the other two faces. On vectors constant within each group, the facet Gram matrix has quotient
\[
M=\begin{pmatrix}8&2&0\\6&4&2\\0&2&4\end{pmatrix}.
\]
Its eigenvalues are real, \(\operatorname{tr}M=16\), and \(\det(M-I)=-1\). Thus its smallest eigenvalue is below one, so its two largest sum to more than fifteen. These are eigenvalues of \(Q_1^+\).

**For \(r=2\) (triangle complexes), ten facets is minimal over all ranks and all vertex counts.** At \(r=2,\ k=2\), ten vertices is also minimal. If vertex count is minimized first across *all* ranks for \(r=2\), the only remaining possibilities below ten vertices have seven to nine vertices, at least eleven facets, and rank three through five. Minimality for \(r\ge 3\) is not claimed.

The complete complexes, vertex-stars, books, and admissible Steiner triple systems through twelve vertices all passed. For \(K_n^{(3)}\), the signless Perron eigenvalue is indeed \(3(n-2)\), while the oriented upper Laplacian has largest eigenvalue \(n\). Coning the counterexample preserves the strict gap in every dimension \(r\ge2\), disproving the signless higher-dimensional analogue suggested in [Lew §7.2](https://arxiv.org/html/2508.04209v1#S7.SS2) (in contrast to the resolved graph case \(r=1\) of [Yuan and Zhang](https://arxiv.org/abs/2609.31355)).

The exact Python and UBSan C++17 verifiers both exited zero and produced byte-identical output. [Full proof and minimality certificate](SIGNLESS_R2_REPORT.md) · [Run both verifiers](verify.sh) · [Final summary](summary.md)