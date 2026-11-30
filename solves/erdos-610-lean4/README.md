# Paper #21 · Clique transversals in Erdős problem #610

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

**SUB-PORTION ONLY.** The unrestricted Erdős #610 bound remains open in this formalization. The literature derives it from the JMRS clique-coloring theorem. The release proves the triangle-free bound, a weaker bound for all graphs, and a reduction to the middle range of maximum degrees. It also proves the implication from the eventual JMRS degree estimate, supplied as a hypothesis. [Erdős Problem #610](https://www.erdosproblems.com/610)

The Lemma 7 example concerns the proof recipe that uses Molloy's COLOURS log verbatim with the modified lists. Lean proves that the old assignment falls outside the lists and that every allowed replacement clears both flaws at the center. Identifying those facts with a missing log index requires inspection of the log definition. The example leaves the statement of Lemma 7 and JMRS Theorem 1 intact.

Read [the paper](paper.tex) for the bounds, construction and proof. The six Lean modules comprise the root file and five files in the Erdos610 directory. The root imports the development and contains all 19 axiom queries.

Run these commands from the directory containing this README with the pinned Lean toolchain and dependencies available.

```sh
lake build
lake env lean -DwarningAsError=true Erdos610.lean
lake env leanchecker --verbose Erdos610
```

[Verification instructions](VERIFY.md) give the expected output and dependency revisions. [SHA-256 receipts](SHA256SUMS) identify the manuscript, documentation, configuration and Lean sources.
