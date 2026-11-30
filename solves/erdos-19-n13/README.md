# Paper 13 · Erdős problem 19

**Edge-coloring linear hypergraphs on thirteen points: large lines and refinements of the projective plane**  
Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

Every 13-point linear hypergraph containing an edge of size at least five admits a proper 13-edge-coloring. The marked-line computation covers sizes five and six. For sizes seven and above, Section 3 of the paper gives the earlier argument using Hall's theorem, the Borodin–Kostochka–Woodall theorem, and 4,546 archived exceptional-case certificates.

All 13,060,694,016 labeled refinements of PG(2,3) also admit a proper 13-edge-coloring. By restriction this covers rank-four spaces whose larger lines lie in parent lines of one PG(2,3). The general order-thirteen problem remains open in this work.

## Read the paper

Build the manuscript with pdfLaTeX. The second pass resolves its citation.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

## Reproduce the computation

Run the following command in this directory. The reference run took about seven minutes. The script builds the programs and removes its working directory on exit.

```sh
./replay_overnight.sh
```

The marked-line sweep regenerates and checks individual colorings in memory for 579,284,315 canonical representative completions. The archived seven-line certificates and binary plane-split witnesses can also be checked separately. Dependencies, expected counts, and file integrity receipts are in [VERIFY.md](VERIFY.md).
