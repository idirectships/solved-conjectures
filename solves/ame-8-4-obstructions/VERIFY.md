# Verification record

## SHA-256

Digests cover the manuscript, README, and executable certificates.

~~~text
8c916d0c716a012c24c9ad274eb9cb88a6f61d671a4c186889d2d91d40445249  README.md
4a79bf203681011ab80c0be201b65bc85c2fe101f6d5d46bed53d50fb45ad004  paper.tex
701aedfa51f210bba050c891d674b7ef076cd14b4f07cf3ef5b9190aa2a685de  verify_ame_graph.py
aa52fe6bc7fcd5ef78f9f809701392a11663468fef2791a20cb76571b91718ae  verify_ame_logical.py
070d942cb346e7f13cf5f674882ae5a7ce4450f0c998c8f1bae6d7ba8b0e580c  verify_ame_support.py
~~~

## Recorded runs

Python 3.15.2 with assertions enabled, invoked from this bundle directory.

~~~console
$ python3 verify_ame_graph.py
Direct sign Gram check: {256: 34, 16: 1} (Schmidt rank: cut count).
Failed cut (zero-based): (0, 1, 5, 7) | (2, 3, 4, 6).
Positive controls passed for 256 one-ququart phases and one four-site nonquadratic phase.
All 56 three-site complex deformations have an inherited low-weight Pauli.
Four-site complex multipliers: {'mixed difference': 23, 'identity': 40, 'second difference': 2, 'empty spectrum': 4, 'sumset': 1}.
All 70 choices excluded, including unrestricted continuous phases.
~~~

Exit status 0.

~~~console
$ python3 verify_ame_logical.py
Checked 32767 nonempty Pauli supports; 3263 pass the necessary purity test.
Every passing support contains a full commuting triple (a stabilizer completion).
~~~

Exit status 0.

~~~console
$ python3 verify_ame_support.py
Product probability <= 7/2560; at least two entries per four-site fibre, support >= 512.
Six sites: 45 extendible points, 8 possible seventh lines.
Each seventh line leaves zero possible eighth points. Binary affine dimension >= 10.
~~~

Exit status 0.
