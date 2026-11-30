# [SUB-PORTION ONLY] LAB-46R · Cone invariance and vertex-link induction

**The build and clean audit passed with zero proof placeholders.** Lean 4.33.1 proves cone invariance at every padded rank and a dimension induction that strips common vertices. It also proves a spectral inequality for the links of an arbitrary family. The optional codimension tail and third triangle rank have the hypotheses recorded below. Their unrestricted forms remain open in this development.

Write \(F\) for a family of \(m\) distinct facets of size \(r+1\) on \(n\) labels, and \(S_k(F)\) for the sum of the first \(k\) eigenvalues of its signed upper ridge Laplacian, in decreasing order with zero padding. The existing predicate `WithinBudget F k` means \(S_k(F)\le m+rk+\binom{k}{2}\). [Definitions](LewBounds.lean)

## Cone invariance

For an apex inserted at any position in the ordered ground set, Lean proves

\[
  |v*F|=m,\qquad S_k(v*F)=S_k(F)+\min(k,m),\qquad
  \mathrm{WithinBudget}(v*F,k)\iff\mathrm{WithinBudget}(F,k).
\]

The proof completes LAB-46’s original complement argument. The complement of a coned facet is the increasing image of its original complement. Complementary spectral duality and invariance under increasing relabeling then give the shift when \(k<m\) and there is room for a complement. Trace saturation handles \(k\ge m\). In the remaining ambient boundary case there is at most one facet. The results include \(k=0\) and the empty family. [Cone construction, complement identity and budget equivalence](LewVertexLink.lean)

The theorem `iterated_cone` constructs a family after any \(j\) cones, retains its facet count and codimension, and proves the exact shift \(j\min(k,m)\) simultaneously for all \(k\). Thus a strict failure at a specified rank lifts to every higher dimension. [Iterated cone theorem](LewVertexLink.lean)

## Vertex-link induction

- **Descent at a common vertex.** Coning `reducedLink F v` recovers exactly the facets through \(v\). Relabeling that link into the original ground set gives the project’s existing `vertexLink F v`. If every facet contains \(v\), `common_vertex_iff` transfers the budget in both directions while removing one label and lowering the dimension by one. At fixed codimension and rank, `vertex_link_induction` therefore reduces all higher dimensions to a base dimension and higher-dimensional families in which every vertex is missed by some facet. [Construction and induction](LewVertexLink.lean)
- **A vertex with an exterior.** Let \(s_v\) count the incident facets and \(D_v\) be the family avoiding \(v\). The star has top sum exactly \(S_k(\operatorname{lk}_v F)+\min(k,s_v)\). Ky Fan subadditivity then bounds \(S_k(F)\) by that quantity plus \(S_k(D_v)\). If a single facet lies outside the star and has at most \(j\) neighbors in it, `one_exterior_link_step` proves the rank-\(j+1\) budget from the link budgets at \(j\) and \(j+1\). [Star and deletion steps](LewVertexLink.lean) · [Facet reinsertion lemma](LewFacetDeletion.lean)
- **All vertex links.** For \(r\ge1\), `vertex_link_sum` proves \(rS_k(F)\le\sum_v S_k(\operatorname{lk}_v F)\) for arbitrary \(F\) and \(k\). In facet coordinates, orient each link column by its apex sign and extend by zero on facets missing the vertex. The resulting link Gram matrices sum to \(rG_F\) because each ridge has exactly \(r\) vertices. Testing the identity against one maximizing projector for \(G_F\) gives the inequality. [Signed Gram identity and Ky Fan bound](LewVertexLink.lean)

## Optional rank ranges

| Scope | Kernel-checked bound |
|---|---|
| \(c=n-r-1\ge5\), \(k=c-1\) | The budget holds if \(2m+3c\le c^2\) or \(2m\ge(c-1)(c+4)\). |
| \(c\ge5\), every \(k\ge c-1\) | The whole tail holds for the same family if \(2m+3c\le c^2\) or \(2m\ge c(c+3)\). |
| Triangles, \(k=3\) | If each vertex lies in at most \(s\) triangles and \(9(s-1)_+(m-3)_+\le2m^2\), then \(S_3(F)\le m+9\). Here \(x_+=\max(x,0)\). |
| Triangles, \(k=3\), all facet counts | Either of two local hypotheses suffices for \(S_3(F)\le m+9\). Every vertex lies in at most four triangles, or every edge lies in at most two triangles. |

The endpoint \(c-1\) uses the existing trimmed-moment bound at small facet counts and the simplex cap at large counts. The tail combines this endpoint with the existing diagonal estimate and the universal cutoff at \(c+1\). For triangles, each neighbor of a root triangle meets it in exactly two vertices. A vertex-degree cap \(s\) therefore gives \(2\deg(t)\le3(s-1)\), and the centered moment bound pays the third rank under the displayed size condition. The edge-degree proof uses the total of the edge degrees, \(3m\). [New range theorems](LewVertexLink.lean) · [Inherited cutoff](LewUniversalCutoff.lean) · [Contact estimate](LewRankCutoff.lean)

## Verification

The default Lake library now includes `LewVertexLink` as a root. Lake’s generated setup for that module records `"warningAsError": true`. The pinned compiler is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The installed mathlib commit matches the manifest at `0df444a360eaa60ab8c11dca51a86af692955474`. All 42 inherited Lean source files match the LAB-30 copy byte for byte. [Build configuration](lakefile.toml) · [Dependency manifest](lake-manifest.json)

To reproduce from this directory with the staged dependencies available, run

```sh
lake build
lake env lean -DwarningAsError=true LewVertexLink.lean
python3 verify.py
```

The verifier compiles local modules in dependency order in a fresh directory with `lean -DwarningAsError=true`. It scans their source for proof placeholders and axiom declarations, issues `#print axioms` in each declaring module so private proofs are covered, and checks the transitive axiom set of each declaration. [Verifier](verify.py)

All three commands exited 0. The default build reported 8,749 Lake jobs. The independent audit reported the following results, and all 43 audited SHA-256 digests matched the delivered Lean files.

```text
PASS LewVertexLink: 28 declarations
PASS: 43 clean modules, 427 receipts, zero proof placeholders
Axiom union: Classical.choice, Quot.sound, propext
```

Audited SHA-256 for `LewVertexLink.lean` is `8fe0606e01940b1803b92d47876bb65d4a43f6e2cc69c7e8b73a249bad58e8fa`.
