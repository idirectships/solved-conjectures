# Paper 19 · A sharp two-spin Sorce–Wald comparison bound in five dimensions

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

For a five-dimensional Myers–Perry black hole, let $B$ denote the stationary comparison term, $K=A/(8\pi G_5)$ the background area scale, and $q$ a nonzero angular-momentum increment. The smallest constant in $B\ge -CM\lVert q\rVert^2/K^2$ is **$C=(4-\sqrt{15})/6$**. The sharp limit occurs at an unequal spin ratio of approximately 0.241678. A regular background with spin ratio 1/6 already beats the single-spin minimum when the increment direction is (9, −1). Sharpness concerns the stationary term. Physical flux attainability and equivalence with the four-dimensional optimization in Paper 7 remain open.

The manuscript derives the bound from the five-dimensional comparison inequality and gives both sharp endpoints in area and ADM spin units. [Manuscript](paper.tex) · [Five-dimensional comparison by An, Shan, Zhang and Zhao](https://arxiv.org/abs/1711.04310)

## Build the manuscript

Run twice to resolve citations and cross-references. The bibliography is included in the source.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Reproduce the checks

Run from the package directory with Python 3. The verifier uses the standard library. The normal run exits 0. The negative-control run exits 1 when all four mutations are detected.

```sh
python3 -I -S verify_wcc_higher.py
python3 -I -S verify_wcc_higher.py --mutate
```

The verification record contains the release checksums and exact output of both commands. [Verification record](VERIFY.md) · [Verifier source](verify_wcc_higher.py)
