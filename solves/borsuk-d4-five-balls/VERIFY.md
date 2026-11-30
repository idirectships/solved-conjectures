# Verification record

## SHA-256

Digests cover the manuscript, README, and executable certificates.

~~~text
d211af9f1372944a601f3ed488def224a5373ba825f38683e3ac3b734ea30962  README.md
b683544594840d4bb964bd436e1aa2451319d2c2a7dc88215e14f01d23bd2d2b  paper.tex
346892c71ea9ddb50509d6df07f8c12d61293f958bcb9fa5b78bc9a1a91f6bc5  verify_borsuk.py
~~~

## Recorded runs

Python 3.15.2 with assertions enabled, invoked from this bundle directory.

~~~console
$ python3 verify_borsuk.py
Five balls for 123/320 <= R^2 <= 2/5.
Squared part diameter <= 2499/2500. Threshold gain 853/66880.
Four completed-square minima positive; smallest = 7805339425095624111119/69521805088372742400000000.
~~~

Exit status 0.
