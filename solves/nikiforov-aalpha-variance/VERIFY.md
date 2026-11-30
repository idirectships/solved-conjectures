# Verification record

## Exact arithmetic

The verifier constructs the edge sets of each graph and its complement. For every sampled equality parameter $\alpha=p/q$, it computes the full characteristic polynomial of the integer matrix $qA_\alpha$ by Newton identities. The power traces come from exact walk recurrences. Before using one starting vertex per degree class, the verifier checks an edge-preserving permutation that cycles each class.

Separately, it checks the two quotient row sums at every vertex and computes the characteristic polynomial of the resulting equitable quotient. After rescaling, this quadratic must divide the full characteristic polynomial with zero remainder. Its larger root gives the full matrix's spectral radius because the class-constant subspace contains the projection of a nonnegative top eigenvector, and that projection has positive inner product with the all-ones vector. This argument also covers the diagonal endpoint.

In the centered variable $z=\rho_\alpha-d$, the computed polynomial for each member of an equality pair must equal $z^2+(K/2)z-V$. Both excesses therefore coincide, giving $S(S+K)=4V$ exactly, including when the spectral radii are irrational.

| Construction | Checks |
|---|---|
| Four-vertex path | Both radii at 0, 1/4, 1/2, 5/8 and 1. At 5/8 a positive eigenvector independently certifies both radii as 7/4. |
| Clique and independent set of size $2m$ with cross degree $m$ | For $1\le m\le4$, solve the vertex equations for the full interval and check spectra at the same five parameters. |
| Rational singleton construction | For all $1\le q\le8$ and $0\le p<q$, solve for the unique parameter and check spectra there. |
| Clique of order four with four matched leaves | Solve for the unique parameter 1 and check both radii there. |
| Five-vertex path | Solve the vertex equations and verify that the equality set is empty. |

The construction tests check connectivity of both graphs. Rational interpolation verifies the listed polynomial identities. The manuscript proves the spectral arguments, the parameter classification and the unrestricted families. The earlier independent floating-point audit reported approximately 685,000 graph–parameter pairs with zero violations. The runs below are the exact certificate.

## Observed transcripts

```text
$ python3 -I -S verify_net.py
PASS coefficient 4; P4 radii 7/4, 7/4; excess 1/2; variance 1/4
PASS exact characteristic polynomials for graph and complement: P4 at 0, 1/4, 1/2, 5/8, 1
PASS split families and rational singletons for 1 <= q <= 8
PASS universal polynomial identities and equality-family certificates
$ echo $?
0
```

```text
$ python3 -I -S verify_net.py --mutate
FAIL P4 violates mutated bound: 1 < 4097/4096
$ echo $?
1
```

The negative control stops at the first violated inequality. At $\alpha=5/8$, the path has $S=1/2$, $K=3/2$ and $V=1/4$.

## SHA-256 receipts

Compute the digests from the package directory.

```sh
shasum -a 256 paper.tex verify_net.py README.md OPEN_NET_REPORT.md summary.md CLAUDE_AUDIT_58.md
```

```text
eb8866f002e279349ea2b88492e5879e47696bb13faf41049125a62efcc3947c  paper.tex
6680e5053fcd068aee1a4a53817fd8a75279cf2168335d8e094daa572498a699  verify_net.py
a2e5cd8ce6c36eb2a61551f3641d196556024e1cd9c14c248b3572397504b507  README.md
be2cbbd18dbb05423b0aad55b75dd79b781338870534922f76f56be003a32a75  OPEN_NET_REPORT.md
cb877e9f5d0473143e347bc089407836705ec0242e6060fc491469257fda5752  summary.md
12d12c2277d650431b7859e9c23bf3e879012948a595e900236ad7f9c4118793  CLAUDE_AUDIT_58.md
```
