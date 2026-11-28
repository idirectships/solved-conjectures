# Six Spectral Graph Counterexamples (`#1053896`, `#2637105`, `#767395`, `#767400`, `#767422`, `#3580`)

**Status:** **DISPROVED** (All 6 Refutations Machine-Verified in Lean 4.33.1 + Mathlib)  
**Author:** Drew Garman (*Beacon Light · iDirect Ships*, [`https://idirectships.com/beacon-light`](https://idirectships.com/beacon-light))  
**Primary Source Corpus:** Duhamel–Cazenave Spectral Graph Theory Conjecture Corpus (`arXiv:2611.03879v1`, `index_conjectures.csv`, `statut = ouverte`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/six-spectral-counterexamples-dark.svg">
    <img alt="Six Spectral Graph Counterexamples — Windmill W(7,2) and Weighted P4-Blowup Bt" src="../../assets/figures/six-spectral-counterexamples-light.svg" width="100%">
  </picture>
</p>

---

## Conjectures Settled (Refuted)

| Registry ID | Open Conjecture (`enonce`) | Counterexample Graph | $n$ | Exact Violation Certificate | Lean 4 Theorem |
|---|---|---|---:|---|---|
| `#1053896` | $\lambda_2 \le \lambda_1 \ln(\operatorname{diam})$ | Windmill $W(7,2)$ | $13$ | $\lambda_2 = 5 > \frac{49}{10} > \lambda_1 \ln 2$ | `refute_1053896` |
| `#2637105` | $\lambda_2 \le \ln(\operatorname{diam})\,\mu_2$ | Windmill $W(7,2)$ | $13$ | $\lambda_2 = 5 > \frac{49}{10} > \mu_2 \ln 2$ | `refute_2637105` |
| `#767395` | $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{rad}}$ | $B_{17} = P_4(34,17,17,34)$ | $102$ | $\lambda_2 = 17 > 16 = 4^2$ | `refute_767395` |
| `#767400` | $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{diam}}$ | $B_{65} = P_4(130,65,65,130)$ | $390$ | $\lambda_2 = 65 > 64 = 4^3$ | `refute_767400` |
| `#767422` | $\lambda_2 \le \operatorname{diam}^{\operatorname{rk}(A)}$ | $B_{82} = P_4(164,82,82,164)$ | $492$ | $\lambda_2 = 82 > 81 = 3^4$ | `refute_767422` |
| `#3580` | $\lambda_2 \le \operatorname{rk}(A)^{\operatorname{rk}(A)}$ | $B_{257} = P_4(514,257,257,514)$ | $1542$ | $\lambda_2 = 257 > 256 = 4^4$ | `refute_3580` |

The manuscript derives the exact spectra in the table. Lean proves the strict violations using variational bounds, including $\lambda_2(B_t)\ge t$. The four listed $t$ values are the first violations within this blowup family. Minimum order among all connected graphs is a separate question.

---

## Artifacts in This Directory

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) / [`paper.tex`](./paper.tex) | 5-page mathematical paper detailing the variational SOS/Courant–Fischer certificates and bounded-rank blowup mechanism. |
| [`Proof.lean`](./Proof.lean) | 818-line Lean 4.33.1 + Mathlib formalization proving all six refutations using invariants definitionally equal to those in `SpectralLean/Invariants.lean`. |
| [`verify.py`](./verify.py) | Standalone exact SymPy + `Fraction` checker checking full matrices and distances on the windmill and $B_1,B_2,B_3$, the symbolic blowup quotient, and the four large parameter substitutions. |
| [`verification.txt`](./verification.txt) | Complete Four-Gate verification receipt and SHA-256 digests. |

---

## Reproduction

```bash
# Gate 2 & 3: Lean 4.33.1 + Mathlib kernel & axiom verification
lake env lean -DwarningAsError=true solves/six-spectral-graph-counterexamples/Proof.lean

# Gate 4: Independent exact-arithmetic verification
python3 solves/six-spectral-graph-counterexamples/verify.py

# Optional: Recompile paper.pdf from LaTeX source
cd solves/six-spectral-graph-counterexamples && tectonic paper.tex
```
