# An unextendible partial third basis (four-ray quartet) in \(\mathbb C^{10}\)

**Theorem.** For every \(|t|=1\), the non-Fourier Hadamard pair \(E,H(t)/\sqrt{10}\) has an unextendible partial third basis consisting of the four columns of \(S(t)/\sqrt{10}\). An exact 33-matrix positive-definiteness (PD) certificate gives the quantitative statement. Every unit vector orthogonal to the quartet has a measurement probability differing from \(1/10\) by **more than \(1/3200\)** on at least one of sixteen outcomes. This excludes a fifth common unbiased ray and, by the perturbation estimate below, still excludes one when each prescribed normalized ray moves independently by up to \(1/10000\) in phase-aligned Euclidean distance. A rank-441 Macaulay certificate modulo 101 independently verifies exact nonextension.

At \(t=1\) the same pair admits a full third basis through a different choice of rays. The verifier exhibits all ten. The existence of eleven unrestricted bases in dimension ten remains open. [Dimension-ten frontier, v2](https://arxiv.org/abs/2611.21188v2)

## Construction

Use zero-based indices. In the following table every digit \(a\) represents the entry \(i^a\). Read each string down a **column**, with the first digit in row zero. Omit the blank cells in \(S\).

| Column | \(H\) | \(S\) |
|---:|:---|:---|
| 0 | 0111331331 | 0000002231 |
| 1 | 1013133131 | 0010323023 |
| 2 | 1103313311 | 0212011122 |
| 3 | 1330111331 | 0221202320 |
| 4 | 3131013131 | |
| 5 | 3311103311 | |
| 6 | 1331330111 | |
| 7 | 3133131011 | |
| 8 | 3313311101 | |
| 9 | 1111111110 | |

Let \(E\) be the coordinate basis. Let \(U(t)\) fix coordinates 2 through 9 and act on the first two by
\[
 U(t)_{[0,1]}=\frac12
 \begin{pmatrix}1+t&1-t\\1-t&1+t\end{pmatrix}.
 \qquad H(t)=U(t)HU(t)^*,\qquad S(t)=U(t)S.
\]
The eigenvalues on the symmetric and antisymmetric lines are \(1,t\). The central two-by-two block of \(H\) commutes with \(U(t)_{[0,1]}\). Each two-entry margin outside that block lies on one of these eigenlines. Thus each entry of \(H(t)\) is its original value times \(1,t\), or \(\bar t\), and \(H(t)^*H(t)=10I\). The same eigenline test on the first two entries of each column of \(S\) and of \(H^*S\) proves flatness of \(S(t)\) and unbiasedness to \(H(t)\), using \(H(t)^*S(t)=U(t)H^*S\). The verifier checks these conditions, \(S^*S=10I_4\), and all forty mixed squared moduli at the seed.

The family is of conference-matrix type. Parametrizing order-ten Hadamards this way and searching quaternary orthogonality cliques both have precedents. Our result concerns all complex extension vectors along the circle and in a quantified neighborhood. The cited quaternary search tests a finite phase alphabet. I found no statement of this four-ray family obstruction or its quantitative bound in the sources checked. Equivalence to Szöllősi’s family and priority for the quartet result remain unverified. [Szöllősi](https://arxiv.org/abs/math/0610297) · [Prior quaternary search, §6.2](https://www.cs.uleth.ca/~hadi/research/regular-quat-2025-f-1.pdf)

### Separation from the Fourier and product cases

Write \(K=H(t)\). In every pair of distinct rows \(a,b\), the checker finds columns \(c,d\) with \(K_{ac}K_{bd}\overline{K_{ad}K_{bc}}=\pm i\) independent of \(t\). These cross ratios are invariant as a set under row and column permutations and rephasings. Fourier cross ratios are tenth roots of unity. A direct \(2\)-by-\(5\) Kronecker product has a pair of rows whose cross ratios are all real, obtained by fixing the order-five row. The certificate excludes both equivalences. The cross ratio on rows \(0,2\) and columns \(3,5\) equals \(t\). Every fixed matrix has a finite cross-ratio set, so varying \(t\) gives infinitely many inequivalent matrices.

In fact, \(K\) has no \(5\times5\) Hadamard submatrix. For every choice of five rows there are two whose exponents of \(t\) agree in every column. For those two rows any restricted inner product on five columns is a sum of five fourth roots of unity. A zero sum would contain equally many \(+1,-1\) and equally many \(+i,-i\), requiring an even total. The published result treats strong unextendibility of product triples and Fourier-pair triples. The result here concerns a specified quartet for a non-Fourier pair. A comparison based on the block structure of every pair in the product-triple normal form remains unverified. [Product-triple normal form, §2.1](https://arxiv.org/html/2611.21188v2#S2.SS1)

## Exact 33-matrix PD certificate

1. **Remove the parameter.** Let \(x\) be any unit vector orthogonal to the quartet. Put \(y=U(t)^*x\). Then \(S^*y=0\). For \(k=2,\ldots,9\), the pulled-back tests use \(e_k\) and \(h_k/\sqrt{10}\), where \(h_k\) is column \(k\) of \(H\). These sixteen fixed tests suffice for the proof.
2. **Parametrize the complement.** Form \(Q=10I-SS^*\). The columns of \(Q\) lie in \(\ker S^*\), of complex dimension six. Choose columns \(2,3,4,5,6,8\) to give a matrix \(B\) of rank six. The checker establishes independence by a nonzero minor modulo 101 under \(i\mapsto10\), so \(y=Bz\) with \(z\in\mathbb C^6\). Set \(G=B^*B\) and \(g=z^*Gz\).
3. **Write homogeneous equations.** Write \(f_j(z)=z^*F_jz\). The sixteen centered measurement forms are
   \[
   10|(Bz)_k|^2-g,\qquad |h_k^*Bz|^2-g
   \quad (k=2,\ldots,9 \text{ in each group}).
   \]

For Hermitian matrices \(A,B'\), let \(L(A,B')\) be the \(21\times21\) coefficient matrix of \((z^*Az)(z^*B'z)\) in the holomorphic monomial vector \(w=(z_a z_b)_{a\le b}\). Thus the product is \(w^*L(A,B')w\), with no square-root factors in this monomial convention.

The verifier stores sixteen Hermitian Gaussian integer matrices \(C_j\) and positive integers \(k_j\) with \(\sum_j k_j=240\). It checks strict positive definiteness of all 33 matrices
\[
 k_jG+C_j,\qquad k_jG-C_j,\qquad
 4\sum_j L(F_j,C_j)-3L(G,G).
\]
The first two expressions each give sixteen matrices. Fraction-free Hermitian elimination checks positivity of every leading principal minor. For \(z\ne0\) this yields
\[
 \frac34 g^2 <
 \sum_j f_j(z)(z^*C_jz)
 \ \le\ 240g\,\max_j |f_j(z)|.
\]
A normalized measurement probability differs from \(1/10\) by \(|f_j|/(10g)\). The maximum deviation therefore exceeds \(3/(4\cdot240\cdot10)=1/3200\). The coefficients of the \(C_j\) were found by least-squares fitting and integer rounding. Their validity is checked entirely by integer arithmetic.

For the perturbation statement, take \(\epsilon=1/10000\). Suppose a unit \(x\) is orthogonal to the four moved anchors and unbiased to the moved measurements. Let \(P\) project onto the span of the four original normalized anchors at the same \(t\). Each original anchor has overlap of modulus at most \(\epsilon\) with \(x\), so \(s=\|Px\|\le2\epsilon\). Let \(y=(I-P)x/\|(I-P)x\|\). The operator norm of the difference of the ray projectors of \(x,y\) is \(\sqrt{1-|\langle x,y\rangle|^2}=s\). This formula follows by diagonalizing on the span of the two rays. The corresponding difference for any original and moved measurement ray is at most their phase-aligned Euclidean distance. Hence each original test probability on \(y\) differs from its moved probability on \(x\) by at most \(s+\epsilon\le3/10000<1/3200\). This contradicts the gap. Orthogonality and unbiasedness among the perturbed inputs themselves are unnecessary for this implication.

## Independent algebraic cross-check

For the Macaulay certificate choose columns \(0,1,2,3,4,5\) of \(Q\) and form the same sixteen polynomials in this chart. An extension would satisfy \(f_j(z)=0\) for every \(j\). Multiply each form by each of the 36 monomials \(\bar z_u z_v\). Collect coefficients by the 441 monomials \(\bar z_a\bar z_b z_c z_d\), with \(a\le b,\ c\le d\).
The resulting \(576\times441\) Gaussian integer matrix has rank **441 modulo 101**. A maximal minor with nonzero residue has nonzero determinant over \(\mathbb C\). Consequently all 441 monomials must vanish at any common zero. They include \(|z_j|^4\) for every \(j\), forcing \(z=0\). This contradicts the unit norm. Only polynomial coefficients are reduced modulo the prime. The extension coordinates range over all complex numbers.

## Low-order symmetric relaxations for eleven bases

Both truncations admit feasible moments. Whether eleven bases realize those moments remains open.

A complete MUB in dimension \(d\) obeys \(\sum_v P_v^{\otimes2}=2\Pi_{\rm sym}\), with \(P_v=vv^*\) for normalized \(v\). One derivation compares the trace and squared Hilbert–Schmidt norm of the left side against those of \(2\Pi_{\rm sym}\), using the specified overlaps. Its third frame potential in dimension ten would be \(1/100\), while the projective 3-design value is \(1/220\). Imposing a third-design equality would discard an admissible second-moment model on an unjustified premise.

**Mixed projector Gram.** In \(\mathrm{Sym}^2(\mathbb C^{10})\) use the operators \(L_v=\Pi_{\rm sym}[(P_v-I/10)\otimes I]\Pi_{\rm sym}\) and \(R_v=P_v^{\otimes2}-I_{\rm sym}/55\). For \(p=\operatorname{tr}(P_vP_w)\), their Hilbert–Schmidt products in order \(LL,LR,RR\) are \(3(p-1/10),\ p-1/10,\ p^2-1/55\). These follow by expanding \(\Pi_{\rm sym}=(I+\mathrm{swap})/2\). Each block has three orbit values given by identical columns, distinct columns of the same basis, and columns of different bases. The \(220\times220\) matrix reduces to the following blocks.

| Subspace of column labels | Multiplicity | Gram block |
|---|---:|---|
| Sum zero within individual bases | 99 | \(\left(\begin{smallmatrix}3&1\\1&1\end{smallmatrix}\right)\) |
| Constant in each basis, total sum zero | 10 | \(\operatorname{diag}(0,9/10)\) |
| Constant on every column | 1 | Zero |

Positive semidefiniteness is automatic in every dimension \(d\ge2\) for these three overlap orbits \(p=1,0,1/d\). The corresponding blocks are \(\left(\begin{smallmatrix}(d+2)/4&1\\1&1\end{smallmatrix}\right)\), \(\operatorname{diag}(0,1-1/d)\), and zero. The first has determinant \((d-2)/4\). At \(d=3\) the orbit formulas match the values from a genuine complete set of MUBs. The last zero implements the two-design sum for the centered tensor projectors.

**Mixed phase moments.** Fix \(E\) as one basis. The other ten hypothetical bases give 100 unimodular columns after rescaling. For two uniformly and independently sampled columns \(u,v\), put \(r_k=\bar u_kv_k\). Test the 91 characters \(1,r_i\bar r_j\) for \(i\ne j\). Their unconditional Gram is the identity. Indeed, a nondiagonal entry is the squared modulus of a single-column character mean with nonzero balanced charge of positive order at most two. Such means vanish by the first and second design identities after removing \(E\). For order two the coordinate basis gives zero on a nonzero charge, and the two-design tensor has only paired indices. The same argument at order one uses basis orthogonality.

The weights of identical columns, different columns from one basis, and columns from different bases are \(1,9,90\) divided by 100. For the first conditional Gram use the all-ones matrix \(J\). For the second use \(M\), the Gram from a uniformly permuted list of the ten roots of unity. This choice models same-basis phase ratios for the witness. Orthogonality requires their sum to vanish, which the permuted roots satisfy. For the cross-basis Gram take \(C=(100I-J-9M)/90\). The checker computes six difference-charge orbits by exact sums over distinct roots. The constant block of \(C\) is \(1\), and the remaining block is the Laplacian of a 72-regular graph divided by 72. Its null vector of ones enforces \(\sum_{i\ne j}r_i\bar r_j=0\), which expresses \(|\sum r_i|^2=10\) at this order. All three conditional matrices are PSD and satisfy the mixing equations. This gives an exact feasible point for this \(S_{10}\)-symmetric truncation. Higher charges and consistency among three or more columns remain available for a stronger test.

## Replay and audit scope

From this folder run

~~~sh
python3 -I -S verify_mub10.py
python3 -I -S verify_mub10.py --mutate
~~~

The first command exits **0**. The second exits **1** after substituting four columns of the independently verified full third basis at \(t=1\). A fifth column then supplies a known solution. Both negative controls reject the quartet. The Macaulay rank drops to **434**, and the PD check finds a nonpositive leading principal minor of order **5**. The verifier includes its data and rejects float or complex literals, calls to `float`, `complex` or `round`, and true division in its own AST. It uses integer pairs for Gaussian arithmetic and `Fraction` for rationals. Both commands run offline with the Python standard library.

`Challenge/Basic.lean` is a standalone Mathlib statement file with three open `sorry` proof obligations for the family and anchors, the uniform gap, and the perturbation theorem. Its no-fifth-ray corollary depends on the open gap statement. The proofs above use the exact Python verifier.
