# Specification audit of the five Lean proofs

November 28, 2026. The release contains seven Lew inequalities, four operator-specific refutations answering the three parts of Question 7.5, the inequality for registry entry #239534, and six graph refutations. This audit records the domains, the translation from the published operators, and the proof of each claim.

## 1. Statements, domains and spectral indices

Lew asks about the top $k$ eigenvalues of the upper Laplacian on the **actual** lower faces, for $1\le k\le f_{r-1}(X)$. The result here covers the high-index range for $r\ge2$. The moment bound holds for $1\le k\le R$, where $R=\binom{n-1}{r}$. A sparse complex may have fewer than $R$ lower faces and fewer positive modes. Its published index range is the intersection with $k\le f_{r-1}(X)$. [Lew, Conjecture 1.5](https://arxiv.org/abs/2508.04209v1)

Question 7.5 asks for analogues of a theorem about the combinatorial Laplacian. Here weak separation requires simplicity and distinct coordinates on each nonconstant real right eigenvector. Each of four declarations gives a fixed admissible support on which **every positive weighting** fails. The operators are symmetric normalized, random-walk normalized, symmetric adjacency and the row-sum directed in-Laplacian. The directed star has real triangular spectrum, so restricting to real eigenvectors does not create its obstruction. Transposition exchanges right and left modes. The out-Laplacian has its own convention check. [Question 7.5 and Definition 1.1](https://arxiv.org/abs/2611.21979v1)

The seven registry statements concern finite simple connected graphs of order at least two. Mathlib's `eigenvalues₀` lists signed eigenvalues in descending order with multiplicity. Index 1 is the second value, including when the largest value is repeated. Connectivity makes every distance finite. Radius and diameter are positive, and an edge gives adjacency rank at least two, so logarithms and powers are evaluated on their ordinary domains. [Cazenave, sections 1, 7–8](https://arxiv.org/abs/2611.03879v1) · [Mathlib spectrum at the verified revision](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Matrix/Spectrum.lean)

## 2. Definitions inventory

The five files contain 61 definitions, five abbreviations, one structure and one inductive reachability type. The inventory includes private definitions. The eight anonymous instances decide adjacency on the concrete supports.

| Source | Definitions, abbreviations and types | Interpretation checked |
|---|---|---|
| [General Lew proof](solves/lew-simplicial-high-indices/LewAllDimensions.lean) | `KSub`, `Rdim`, `posIn`, `Cmat`, `Bmat`, `lapSimp`, `sumTopEigs`, `Wmat`, `threshA`, `threshB` | One increasing orientation per subset. Signed deletion columns define the upper Laplacian. Unsigned incidences enter the estimate. Top sums extend by zero. Threshold coefficients use real subtraction. |
| [Triangle proof](solves/lew-simplicial-high-indices/Proof.lean) | `Edge`, `Triple`, `triE0`, `triE1`, `triE2`, `Dmat`, `Bmat`, `Dabs`, `Babs`, `lapTri`, `sumTopEigs`, `Wmat`, `Rdim` | The boundary of $abc$ is $bc-ac+ab$. The complete projector has rank $(n-1)(n-2)/2$. |
| [Weighted operators](solves/generically-weighted-eigenvector-coordinates/Proof.lean) | `PosWeights`, `adjW`, `degW`, `normLapSym`, `normLapRW`, `IsEigenvector`, `IsNonconstant`, `HasNoZeroCoord`, `OrthogonalToTrivialSym`, `HasSimpleRealSpectrum`, `IsSeparatingHermitian`, `IsWeaklySeparatingHermitian`, `IsWeaklySeparatingGeneral` | Only weights on support enter the matrices. Connectedness, positive weights and order at least two give positive degrees. General simplicity asks for an independent real eigenbasis with distinct values. |
| [Weighted supports](solves/generically-weighted-eigenvector-coordinates/Proof.lean) | `K13`, `P5`, `K23`, `K23PlusEdge`, `IsTwoVertexConnected`, `Digraph`, `DirReachable`, `HasSpanningDivergingTree`, `PosDirWeights`, `dirLapIn`, `dirLapOut`, `S3Plus`, `S3Minus` | Deleting each vertex tests two-connectivity. A diverging tree requires reachability from its root along its arcs. For $A_{uv}=w(u\to v)$ the directed operators are $D_{\rm in}-A^\mathsf T$ and $D_{\rm out}-A$, both with zero row sum. |
| [Rank bound](solves/laplacian-adjacency-rank-bound/Proof.lean) | `eqv`, `ev`, `lapEig` | The cardinality equivalence selects a basis vector for each sorted index. Rank is over the reals, and each undirected edge is counted once. |
| [Six refutations](solves/six-spectral-graph-counterexamples/Proof.lean) | `adjEig`, `lapEig`, `ecc`, `rad`, `dia`, `eqv`, `ev`, `wAdjBool`, `W7_2`, `bBlk`, `Bt`, `rep0`–`rep3`, `blkVecR` | Eccentricity is maximum distance, radius its minimum and diameter its maximum. Block sizes $(2t,t,t,2t)$ specify a simple, unweighted graph. The four representatives exist for $t\ge1$. |

## 3. Kernel and axiom dependencies

All five files compiled with Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and `-DwarningAsError=true`. Expanded `#print axioms` queries on scratch copies covered all 246 named source declarations, including private helpers and all 55 exported theorems and lemmas. The union of dependencies was `propext`, `Classical.choice` and `Quot.sound`. A separate scan of executable Lean source with nested comments removed found no proof placeholders, added axioms, opaque declarations, foreign implementations or native decision procedures.

The repository harness checks the dependencies printed by the queries shipped in each file against that three-axiom allowlist. To repeat the expanded audit, append a query for each additional named declaration inside its namespace in the same source copy. This also resolves the names of private helpers.

## 4. Hypotheses, circularity and non-vacuity

* **Lew.** The projector comes from positive modes among the first $k$. Its rank is bounded by $\min(k,R)$. The polynomial premise depends only on $n,r,k$. Two checked `example`s use the complete triangle family on four vertices, where $P(k)=(k-2)(k+3)$. At $k=2$ the weak premise holds with equality. At $k=3$ the strict premise holds. The complete family also tests the full-rank cap: its excess is $8$.
* **Question 7.5.** Two checked `example`s give constant positive weights on every undirected or directed support. A third gives $S_3^+$ pairwise-distinct positive arc weights $2,3,4$. Each sink of positive indegree supplies a right coordinate eigenvector. A leaf of a spanning subtree satisfies that argument only if it is also a sink of the digraph. On the distinct-weight out-star the left zero line is spanned by $e_0$, and the three nonzero left lines by $e_i-e_0$. The latter have exactly two zeros.
* **Rank bound.** Connectedness and the trace bound reduce the remaining case to a nonsingular tree. Leaf pruning then constructs its perfect matching. Examples of the branches are $K_3$ (cyclic), $P_3$ (singular tree), and $P_2,P_4,P_6,P_8$ (nonsingular even orders). Two disjoint edges would violate the inequality, so the source's connectivity hypothesis matters.
* **Six refutations.** The existential conclusions include connectivity and order. The windmill on 13 vertices violates both log bounds. The four blowups use $t=17,65,82,257$. Their metric and rank statements are parametric proofs. These thresholds are the first within this family. The global minimum orders are outside the result.

## 5. Lew's lower-face spectrum bridge

Let $F$ be the selected top faces and $H$ any set of lower faces containing every facet of each member of $F$. Incidence rows outside $H$ vanish. With $A$ the restriction to $H$ and $q$ the number of missing ambient faces, `referee_face_charpoly` proves $\chi_{L_F}=\chi_A x^q$. Positive semidefiniteness places the extra zeros at the end of the descending list. `Referee.sorted_pad` makes this step explicit, and `referee_face_spectrum` identifies the two lists with multiplicities. Taking prefixes gives equal top sums, also under zero extension. Present lower faces with no cofaces retain their own zero modes.

For example, on vertices $0,1,2,3$ take triangle $012$ and the extra edge $23$. The actual four-edge operator has characteristic polynomial $x^3(x-3)$. The six-edge ambient operator has $x^5(x-3)$. The extra factor counts the two absent edges. [Bridge and examples](solves/lew-simplicial-high-indices/LewAllDimensions.lean)

## 6. The Cazenave archive comparison

The reference ZIP has SHA-256 `aa113f4a64c0a05260e381987de19c8ad7d66f8c372639f2543f1dd08c6ed500`. Its CSV gives the seven predicates and its `SpectralLean/Invariants.lean` supplies the definitions. Compiling the archive module alongside the two graph proofs in one scratch file gave six definitional equalities by `rfl`. Five compare `SpectralRefutations.{adjEig,lapEig,ecc,rad,dia}` with the corresponding `Spectral` functions. The sixth compares `Conjecture239534.lapEig` with `Spectral.lapEig`. For #239534 the handshake identity $\operatorname{tr}L=2|E|$ then turns the proved inequality into the archive's literal $\operatorname{rank}A\le\operatorname{tr}L-\mu_2$. [Original corpus archive](https://www.lamsade.dauphine.fr/~cazenave/papers/preuves_spectrales.zip)

## 7. Independent computations and corrected specifications

At full rank Lew's excess is $S_R-|F|=r|F|$. The complete family attains $M_{n,r}(R)=nrR/(r+1)=r\binom{n}{r+1}$. The general checker compares this value directly with the complete boundary Gram trace. For $k>R$ the sum stays fixed and $H_r(k)>H_r(R)\ge M_{n,r}(R)$.

At generic adjacency corank one, the symmetric adjugate is $cff^\mathsf T$ for a kernel generator $f$ and $c\ne0$. Its vanishing diagonal cofactors identify the forced-zero coordinates. Differentiating the identically zero determinant with respect to each edge weight gives $2cf_i f_j=0$. Normalized generic kernel vectors have a convergent subsequence at any positive specialization. The limit retains the forced zeros and unit norm, including when rank drops. For atlas graph G100, up to labeling, edges $01,02,03,34,35,45$ force zeros at $0,3,4,5$. The ordinary matching barrier is just $\{0\}$.

The Q7.5 checker tests $A$ and $D^{-1}A$ at consecutive primes in atlas edge order. Both characteristic polynomials satisfy $\deg\gcd(p,p')=0$ on G30, G31, G34, G35, G37, G40, G44, G46, G100, G114 and G133. One such weighting certifies a generically nonzero discriminant. Similarity transfers simplicity to symmetric normalization. For the strong three-vertex digraph, the checker verifies $x(x^2-12x+24)$ and tests both sides with exact Krylov determinants. [Q7.5 checker](solves/generically-weighted-eigenvector-coordinates/verify.py)

## 8. Scope of the evidence

| Submission | Lean kernel | Manuscript proof | Finite or symbolic checks |
|---|---|---|---|
| Lew | Seven moment and high-index inequalities, including polynomial strictness and the cone-index range, plus three lower-face comparison theorems | Real root and ceiling, asymptotics, cone saturation, triangle endpoint equality classification | Symbolic identities and 17 admissible grid points. Triangle orbits through six vertices, representing 1,048,576 labeled families at order six. |
| Question 7.5 | Four universal-existence refutations, directed convention checks and both kernel correspondences. `referee_sym_kernel_iff` includes the zero vector. For $u=D^{1/2}f$, the symmetric mode is orthogonal to $D^{1/2}\mathbf1$. | The random-walk mode satisfies $d^\mathsf T f=0$. Diagonal similarity gives random-walk simplicity on $P_5$. Adjugate specialization and exact star eigenlines supply the further statements above. | Five census strata of sizes 102, 11, 1, 11 and 16. The positive classification beyond order six remains a conjecture. |
| #239534 | $\mu_2+\operatorname{rank} A\le2\lvert E\rvert$ on every connected simple graph of order at least two | Proposition 7 characterizes equality up to isomorphism as $K_2,K_3,P_4$. | 995 connected graph classes through order seven, 200 trees through order ten, plus 16 path and comb test cases. |
| Six refutations | Six strict violations, with variational spectral bounds and metric and rank proofs for the blowups | Exact windmill spectrum and $\lambda_2(B_t)=t$ from the block quotient and its zero complement | Full windmill and $B_1,B_2,B_3$ matrix checks, symbolic quotient, exact arithmetic at the four larger parameters. |

From a workspace with the recorded Mathlib revision and Python with SymPy and NetworkX, run `MATHLIB_PROJECT_DIR=/path/to/workspace bash scripts/verify_all.sh --require-lean`. The flag makes a missing Lean installation a failure. [Verification harness](scripts/verify_all.sh)
