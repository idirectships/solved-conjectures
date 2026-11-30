# Paper 12 · Support bounds for AME(8,4) and a four-site deformation obstruction

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

Any absolutely maximally entangled state on eight ququarts has at least 512 nonzero amplitudes in every local product basis. A second result concerns the explicit graph tensor in the manuscript. It attains 34 of 35 balanced cuts, and every pointwise complex multiplier on any four sites leaves at least one cut defective. Existence of an unrestricted AME(8,4) state remains open.

[Manuscript and proofs](paper.tex) · [Checksums and recorded runs](VERIFY.md)

| Certificate | What it checks |
|---|---|
| [Product support](verify_ame_support.py) | Exact moment bound and binary affine dimension at least ten |
| [Graph tensor](verify_ame_graph.py) | Balanced-cut Gram matrices, Fourier restrictions, and all 70 choices of four sites |
| [Logical Pauli support](verify_ame_logical.py) | Stabilizer completion for two logical qubits, an auxiliary result used with the classification cited in the paper |

Run the certificates in this directory with Python 3.10 or later and assertions enabled. All three use only the standard library.

~~~sh
python3 verify_ame_graph.py
python3 verify_ame_logical.py
python3 verify_ame_support.py
~~~

To typeset the manuscript and resolve its citations, run `pdflatex paper.tex` twice.
