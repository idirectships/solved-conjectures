# Paper 11 · Five-ball covers of diameter-one sets in four dimensions

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

For a diameter-one set in Euclidean four-space, let R denote the radius of its smallest enclosing ball. If R² ≥ 123/320, five closed balls of squared radius 2499/10000 cover the set. Assigning points to covering balls yields parts of squared diameter at most 2499/2500. The regular four-simplex requires five parts. Optimality of the threshold remains open.

[Manuscript and geometric proof](paper.tex) · [Exact rational certificate](verify_borsuk.py) · [Checksums and recorded run](VERIFY.md)

Run the certificate in this directory with Python 3.10 or later and assertions enabled. It uses only the standard library. The threshold gain printed by the verifier is the numerical difference 83/209 − 123/320.

~~~sh
python3 verify_borsuk.py
~~~

To typeset the manuscript and resolve its citations, run `pdflatex paper.tex` twice.
