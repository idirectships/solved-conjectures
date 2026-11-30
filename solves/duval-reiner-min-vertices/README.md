# Minimum vertex counts for Duval–Reiner counterexamples

**Paper 14 · Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026**

The minimum vertex counts are **7, 7 and 8** in dimensions 2, 3 and 4. The witnesses are Huang’s 15-triangle seed and its complements. Zhang, Song and Fan independently constructed counterexamples for every dimension $r\ge2$ on every $n\ge r+5$ vertices, including dimension 2 on seven vertices. [Huang](https://arxiv.org/abs/2607.20051) · [Zhang, Song and Fan](https://arxiv.org/abs/2607.20910)

The paper proves the lower bounds, including the general formula $r+4$ in dimensions $r\ge3$. It directly certifies that all 32,767 proper facet subfamilies of each of the three witnesses satisfy every partial-sum inequality. Among seven-vertex triangle families with interchangeable vertices sharing no triangle, Huang’s seed is the sole violating orbit. Huang’s distinct 16-facet seed lies outside this class. The unrestricted minimum facet count remains open in this analysis.

## Read and reproduce

- [Manuscript](paper.tex) — definitions, proofs, census tables and references.
- [Exact verifier](verify_duval_reiner.py) — a standalone Python 3 program using the standard library.
- [Verification record](VERIFY.md) — observed exit statuses, expected diagnostics and SHA-256 receipts.
- [Technical report](DUVAL_REINER_REPORT.md) and [short summary](summary.md) — Markdown versions of the supporting argument and results.

Run the exhaustive verification from the directory containing the source files.

```sh
python3 -I verify_duval_reiner.py
```

The successful run ends with `PASS`. To exercise the deletion check with a known violating input, run the built-in negative control. Its expected exit status is 1.

```sh
python3 -I verify_duval_reiner.py --mutate
```

To typeset the manuscript with a standard LaTeX installation, run pdfLaTeX twice to resolve citations and table references.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```
