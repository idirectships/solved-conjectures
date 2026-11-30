# Verifying Erdős #610 (Lean 4 Sub-Portion)

## Check the release files

From the directory containing this file, run the following command before building.

```sh
shasum -a 256 -c SHA256SUMS
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` performs the same check. Expect 12 lines ending in `OK`. The manifest covers the paper, both guides, six Lean modules and three Lake/toolchain inputs. Its own SHA-256 is supplied separately with the release to avoid a self-referential digest.

## Replay the formalization

Use Elan with Lake and Git available. A first build needs access to obtain the pinned toolchain and dependencies. Keep the supplied manifest in place. Lean 4.33.1 uses toolchain commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The release checksums identify this project's revision by content.

```sh
lake build
lake env lean -DwarningAsError=true Erdos610.lean
lake env leanchecker --verbose Erdos610
```

1. The build completes successfully.
2. Elaborating the root file with warnings treated as errors prints 19 axiom reports. Each lists exactly `[propext, Classical.choice, Quot.sound]`. The queries are at lines 201–219 of [Erdos610.lean](Erdos610.lean).
3. The kernel checker exits successfully after replaying six modules. Their names are Erdos610 and its Basic, BoundedDegreeSet, TriangleFree, MaximalEdges and Recoloring modules. Replay order can vary.

The independent audit recorded zero Lean errors and a PASS-WITH-FIXES verdict for the documentation. Lake warned of local changes in the audit's Mathlib checkout. They affected the top-level Counterexamples.lean and two benchmark scripts. The audit found no changes under Mathlib's library source directory. The manifest records the pinned upstream revision.

## Locate the results

| Statement | Source |
| --- | --- |
| All-graphs square-root bound | `exists_transversal_sqrt`, Erdos610/Basic.lean:131 |
| Triangle-free logarithmic saving | `exists_transversal_triangleFree`, Erdos610/TriangleFree.lean:256 |
| Equivalence of witness and minimum-size statements | `cliqueTransversalNumber_le_iff`, Erdos610/Basic.lean:29 |
| Middle-range reductions and conditional degree-coloring deduction | Erdos610.lean |
| Modified lists, forward preservation and counterexample | Erdos610/Recoloring.lean |

The project supplies a conditional proof of the unrestricted transversal bound. It contains no unconditional declaration named `erdos_610`.
