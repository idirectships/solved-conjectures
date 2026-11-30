# A sharp rank threshold for the distance-Laplacian Brouwer inequality

**Paper 10 · Drew Garman · November 30, 2026**  
BeaconLight Research / iDirectShips Consulting

For a connected graph on n vertices, let h = n − 1 − diameter. When h = o(n), the distance-Laplacian Brouwer inequality changes from strict satisfaction to strict violation at relative rank √6 − 2 (about 44.95%). The number of violating ranks is (3 − √6)n + O(h + 1), so their limiting share is **55.05%** to two decimal places. The paper gives a uniform finite error bound, proves that its order is sharp, and exhibits a 16-vertex tree whose eight largest distance-Laplacian eigenvalues sum to more than the proposed bound.

## Read and reproduce

- `paper.tex` contains the complete proof and references. Build the manuscript with `tectonic paper.tex` to produce `paper.pdf`.
- `verify_spectral.py` checks the algebra and finite spectral examples with exact arithmetic. Run `python3 -I verify_spectral.py` with Python 3.8 or later.
- `VERIFY.md` contains the SHA-256 digests, expected results, and a negative control for the transition root.
