# Which trees are chains of one-joined paths?

Drew Garman · Beacon Light · iDirect Ships

This bundle answers the tree classification question in the final section of Pinzon, Pragel, Roberts, Marshall, and Strain, submitted November 25, 2026. The object being classified is the finite tree after forgetting its labels. The witnesses construct an actual labeling and a nonempty chain. [Version 1 of the paper](https://arxiv.org/abs/2611.34794v1) · [Official source tarball](https://arxiv.org/e-print/2611.34794v1)

## Result

Choose a simple path in the tree. At each path vertex permit one side arm, itself a path of arbitrary length. The spine and arms must exhaust the tree. Count the spine vertices starting at index zero.

- **Strict convention.** The tree is generated exactly when some such spine has even order, or has odd order and an empty arm at an odd index. For even order, pair consecutive vertices. For odd order, form a triple around the indicated vertex and pair the vertices on each side. Each group together with its arms is one path factor.
- **Singleton extension.** Existence of the spine suffices. Equivalently, the tree is a subdivision of a subcubic caterpillar. The two forbidden topological subtrees are the four-leaf star and the tree obtained by attaching two new leaves to each leaf of the three-leaf star. The manuscript proves the forbidden-subtree corollary in prose. Lean proves the equivalent spine criterion. The exact verifier checks the forbidden patterns independently.
- **Cut criterion.** Delete a set of edges to leave path components in a linear order. Each consecutive pair has one joining edge. At an internal nonsingleton component the two joining edges attach to distinct vertices. The strict convention requires every component to have at least two vertices.

Here the path's *order* means its number of vertices. The four-vertex claw separates the conventions. The singleton tree itself has a one-factor presentation in the extended convention. If an isolated path of order one is counted separately as a zero-join object under the strict convention, add that single tree at order one.

## Gate 1 · Statement correspondence

Line references are to the complete official `main.tex` from arXiv:2611.34794v1. The freshly downloaded tarball has SHA-256 `18f6f7963757cd2678e03f8a4f3b21fd721f006b8654aa4f18042b7513d31010`, matching its harvest card.

| Source | Lean representation and check |
| --- | --- |
| Lines 143–165, standard labels and path permutation | `LabelledPath` has separate lists for label order and path order. `List.Perm` relates them. `edges` uses each consecutive pair of path vertices. Line 145 prints an upper bound that would evaluate the permutation at (n+1). The consecutive pairs on the stated path run from 1 through (n-1), as in the paper's drawing. |
| Line 193, edge and label shift | `join` retains all old vertices and edges and adds exactly the unordered pair of the left exit and right entry. `LabelledChain.append` concatenates the label lists. `join_label_offsets` proves the old left indices and shifted right indices. `chain_labels` identifies the first and last entries as the two ports. |
| Lines 265, 455–477, minimum order and degenerate operands | The Boolean parameter is `false` for order at least two and `true` when singleton factors are admitted. Only a singleton can reuse its own vertex for both ports. |
| Line 708, classification of trees | `Generated` quantifies over label lists for the given graph. `Represents` requires equality of the entire vertex multiset to the input finite set, and equality of all unordered edges. `labels_span` proves that the label list has distinct entries, spans exactly that vertex set, and has the right length. |
| Lines 145–161 and 195–249, worked examples | `paper_path_example` checks the displayed five-vertex path. `paper_example` constructs the displayed nine-vertex join with its actual eight edges. At line 218 the caption inverts the second permutation relative to line 196. Both edge drawings and the prose give the path order (4,1,2,3,5) before the shift. |
| Lines 294–298, matrix control | `verify.py` computes the determinant and its three deletion minors on the nine-vertex graph by fraction-free elimination, recovering the displayed matrix. |

`generated_iff_cuts` quantifies independently over path pieces, their internal edges, and all bridges. `generated_iff_spine` eliminates the partition and tests only the arms and parity. `singleton_extended_iff` eliminates the parity test in the extended convention. `finite_graph_classification` specializes the two equivalences to a Mathlib `SimpleGraph` on any finite vertex type with injective natural-number names, and `ofSimple_adj` proves exact agreement on adjacency.

The other primary candidate inspected was Perez and Flores, arXiv:2611.33804v1. Its invariant counts one less than the minimum number of contiguity domains on the ordered product, at subdivision level zero. Both complete author packages are retained in the workspace's `sources` directory. [Topology source](https://arxiv.org/e-print/2611.33804v1)

## Gates 2 and 3 · Kernel and axioms

In a Lake project using Lean `4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, place the standalone proof in the project root and run

```sh
lake env lean -DwarningAsError=true Proof.lean
```

All public theorem declarations have an explicit `#print axioms` diagnostic. The exact output and source hashes are in [verification.txt](verification.txt).

## Gate 4 · Exact enumeration

With Python 3.9 or newer and NetworkX (tested with 3.2.1), run

```sh
python3 verify.py
```

The forward generator retains the exit vertex when canonicalizing a partial chain. The cut recognizer tries every terminal path component and remembers the incoming port of the remainder. A third recognizer enumerates spines and replays the reconstructed labeled graphs against the input edges. For the extended convention the verifier also checks both forbidden topological subtrees. Rooted tree codes are sorted tuples of their child codes, with the empty tuple for a leaf. Counts, edge masks, indices, and determinant operations use exact integers.

Every one of the 5,447 unlabeled trees through order 14 was checked in both conventions. At order 14 the verifier accepts 467 strict and 480 extended trees among 3,159.

## Manuscript and figures

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Light figure](spine-light.svg) · [Dark figure](spine-dark.svg)

Build with `tectonic paper.tex`. The submission archive contains the standalone TeX source at its root and the proof, verifier, and diagrams under `anc/`.
