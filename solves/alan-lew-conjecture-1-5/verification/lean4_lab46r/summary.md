**[SUB-PORTION ONLY]** Completed cone invariance and vertex-link induction in [LewVertexLink.lean](/tmp/lew-lab46-lean4-expansion/LewVertexLink.lean). Coning shifts the padded top-\(k\) sum by exactly \(\min(k,|F|)\) and preserves Lew’s inequality at every rank. The proof also gives dimension descent at a common vertex and a spectral bound from the vertex links of an arbitrary family.

**Verification passed.** `lake build` succeeded on Lean 4.33.1 with warnings treated as errors. A fresh audit checked all 43 local modules and 427 declarations, including all 28 in `LewVertexLink.lean`. It found zero `sorry` and exactly the axiom union `{propext, Classical.choice, Quot.sound}`.

The optional \(k\ge c-1\) tail is proved under explicit facet-count conditions. For \(r=2,\ k=3\), the bound holds, among other cases, when every vertex belongs to at most four triangles or every edge belongs to at most two. Both unrestricted optional claims remain open in this development.

[LAB46_LEAN4_EXPANSION_REPORT.md](/tmp/lew-lab46-lean4-expansion/LAB46_LEAN4_EXPANSION_REPORT.md) contains the exact bounds and verification commands. `summary.md` remains reserved for final output.