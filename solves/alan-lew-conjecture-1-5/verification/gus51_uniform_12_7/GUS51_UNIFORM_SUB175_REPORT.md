# [SUB-PORTION ONLY] A floor-free uniform cutoff below seven quarters

For every integer dimension \(r\ge2\),
\[
\boxed{K(r)\le \frac{12}{7}(r+1)}\qquad\text{and}\qquad \frac{12}{7}<\frac74<2.
\]
The largest ratio of the **certified starts** occurs at \(r=13\). The small-dimensional bounds are **\(K(6)\le11,\ K(7)\le12,\ K(8)\le12\)**. The coefficient applies from dimension 2, with no additive constant or minimum-dimension exception. The all-dimension \(3/2\) target remains open.

| Dimension $r$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Certified start | 1 | 1 | 1 | 10 | 11 | 12 | 12 | 14 | 18 | 20 | 22 | 24 | 25 |

| Dimension $r$ | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Certified start | 27 | 29 | 30 | 32 | 34 | 35 | 37 | 38 | 40 | 41 | 44 | 46 | 47 |

## What the cutoff proves

Put \(s=r+1\). For a simplicial complex with \(m\) distinct faces of size \(s\), let \(B\) be the oriented boundary matrix on those faces. Write \(S_k\) for the sum of the largest \(k\) eigenvalues of \(BB^*\), padding by zeros. The asserted inequality at a covered rank is
\[
S_k-m\le T_s(k),\qquad T_s(k)=(s-1)k+\binom{k}{2}.
\]
Here \(K(r)\) is the least positive integer from which this inequality holds at **every** integer rank in dimension \(r\). A finite ledger records allowances above \(T_s(k)\) in units of \(1/256\). If its last positive entry is at \(k=n\), its certified start is \(n+1\). An empty row gives start 1. Positive allowances bound the possible excess from above.

The theorem inputs are the supplied all-rank results in dimensions 2, 3 and 4, the dimension-five result from rank 10, the universal sharp first three ranks, and the unconditional GUS-49 bound from rank \(2s\). The supplied codimension result also covers \(c\le8, k\ge c-2\). Every transfer here permits arbitrary codimension and facet count. The replay pins the GUS-49, GUS-43R and primary GUS-39 numerical ledgers and reconstructs the initial prefix clamps from those inputs. The public proofs of those inputs are upstream of this replay. [Initial clamps](finite/inputs.py) · [GUS-49](../lew-gus49-k3closed-sub22/GUS49_K3CLOSED_SUB22_REPORT.md) · [GUS-43R](../lew-gus43-allr-uncond-sub3/GUS43_UNCOND_SUB3_REPORT.md) · [GUS-39](../lew-gus39-allr-sub25/GUS39_ALLR_SUB25_REPORT.md)

## How the finite certificates work

Induct on order, then rank, then number of faces. At order \(s\), a cone shifts the corresponding link eigenvalues by one. At index \(i\) this gives the cone excess cap \(i+W_{s-1}(i)\), where \(W\) is an established excess bound. A proper exterior may use the proposed current-rank bound by induction on face count. Previous ranks in the current order and all used link ranks are checked before each transfer. If a leading rank-\(k\) projection were to violate the proposed bound, averaging over supporting vertices selects a vertex at which the exterior energy minus its face count strictly exceeds
\[
W_s(k)\frac{s z-k}{(s-1)k},
\]
where \(z\) is the projection trace on ridge coordinates missing that vertex. Interpolation of the current rows bounds the same exterior expense from above. This gives the closed trace intervals used by both finite comparisons. [Deletion and cone argument](../lew-gus39-allr-sub25/GUS39_ALLR_SUB25_REPORT.md)

**Low ranks.** Both languages rebuild conditional spectral bounds through 160 faces from the largest ridge book, its degree and the residual family. The raw table has 24 nonzero rank columns. Beyond rank 24 the comparison can use \(S_j\le\min(sm,jS_{24}/24)\), rounded upwards. The weighted tables bound supporting cuts on the link and exterior spectra. For a fixed exterior count \(t\) and incident count \(b\) with \(b+t\le160\), the bound at the **total** count can already pay the target on the original family. The remaining small counts use the signed-pencil bound with squared comparison cost \(\lfloor s^2/4\rfloor t/[W_s(k)-W_s(k-1)]\). For unbounded counts the checkers construct the polyhedra in spectral gaps and count, check the recession rays, and price each finite vertex against the opposite ordered spectrum. With link value \(x\) and tilted nonnegative exterior value \(y\) the paired price is
\[
\frac{x+1+y+\sqrt{(x+1-y)^2+4y}}{2}.
\]
All trace cells outside the paired blocks pass the interpolated deletion inequality at their endpoints. [Prefix witnesses](poly/certificate.json) · [Python replay](poly/verify.py) · [C++17 replay](poly/verify.cpp) · [Paired-spectrum derivation](../lew-gus37-r4-r5-sub15/GUS37_R4_R5_REPORT.md)

**Scalar transfers.** For each supporting cone index \(n\), let \(h\) be the supporting price, \(C_0\) the cone operator, \(R=\min(C_0/h,I)\) and \(e=\operatorname{tr}P(I-R)\). The cone leaves exterior budget at least
\[
B_0+h e,\qquad B_0=W_s(k)-[n+W_{s-1}(n)]-(k-n)h.
\]
Any positive nondecreasing reference price sequence covers all possible supports by bracketing \(h\) between adjacent prices for some \(n\). In addition to the five predecessor schedules, a transfer may give its own price sequence. The readers check every bracket in half-unit increments, using the low price for loss and the high price for the constant budget. They verify both single-price endpoints. This allows a different schedule at each rank. [Scalar rows](rows.txt) · [Method ledger](methods.txt) · [Explicit price sequences](price_paths.txt) · [Scalar comparison](finite/bridge.py)

**Count-conditioned refinement.** On each improved entry the second finite comparison records the exact rank bounds it needs, separately for the current family and the shifted link. The readers verify that the available bounds imply each one. The 576-face, 54-rank largest-book recurrence uses the independently certified scalar row as a cap at each actual count. Through 160 faces it also uses the corresponding degree-conditioned ordinary table *before* taking a maximum over degrees. Thus a sharper bound on one residual family can improve bounds at larger counts. For each allowed trace band, the replay tests every supporting index and price in its recorded schedule. The count intervals include the unbounded final interval. Each claimed zero has either this comparison, the scalar transfer, a verified prefix, or an input theorem behind it. [Refinement witnesses](paired.json) · [Final finite rows](polished_rows.txt) · [Python comparison](paired.py) · [C++17 comparison](paired.cpp)

**Orders 89 through 255.** This bridge starts independently at the published GUS-49 order-88 row. The GUS-43R ledger supplies bounds through order 103, the GUS-39 primary ledger through order 127, and the GUS-39 envelope \((13/32)j(2s-j)_+\) supplies later allowances. The direct GUS-39 estimate gives allowance \(j(25j-2)/8\). Each improvement through rank \(2s\) is checked at that order. GUS-49 covers every higher rank. [Upper rows](upper_rows.txt) · [Upper schedules](upper_modes.txt) · [Python bridge](upper.py) · [C++17 bridge](upper.cpp)

## Why the infinite tail covers every integer order

For \(s\ge256\), take \(c=103/64\), \(t=99/64\), \(b=15/64\), and \(a=1/2-b\). Define \(A=2atc/(c+t)\), \(D=at^2/(c^2-t^2)\) and
\[
f(x)=
\begin{cases}
 Ax+bx^2 & 0\le x\le t,\\
 x^2/2+D(c-x)^2 & t\le x\le c,\\
 x^2/2 & x\ge c.
\end{cases}
\qquad W_s(j)=(s-3/2)j+s^2 f(j/s).
\]
At order 255 the readers check every stored rank against this profile. At higher ranks the GUS-49 theorem supplies the handoff. The profile and its first derivative agree at both joins. The function \(f(x)-bx^2\) is convex, \(f(x)/x\) increases at rate at least \(b\), and \(g(x)=2f(x)-xf'(x)\) is nonnegative. Its three branches are \(Ax\), \(2Dc(c-x)\), and zero. Thus the minimum of \(g\) on any closed interval occurs at an endpoint.

Use the nondecreasing increments of **the current** \(W_s\) as reference cone prices. For a support index \(n\le j\), convexity leaves a physical credit of at least \(b(j-n)(j-n-1)\) in addition to the saving between the current profile and the shifted link at \(n\). Differentiating \(u^2 f(n/u)\) in \(u\) gives \(u g(n/u)\). Integrating from \(s-1\) to \(s\) gives a lower bound for the link saving. The independent direct estimate \(n(s+29n/8)\) for the shifted link gives another lower bound.

In a rectangle \(x\le j/s\le X,\ y\le n/s\le Y\), put \(S=256\), \(v=(x-Y)_+\), and \(q(w)=f(w)/w\) with \(q(0)=A\). The following lower bounds on price \(h/s\) and credit \(B_0/s\) are used throughout that rectangle:
\[
\begin{aligned}
H&=1-3/(2S)+f'((y-1/S)_+),\\
C&= b(Sv^2-v)_+ +\max\big\{
 (1-1/S)\min[g(y),g(YS/(S-1))],\,
 Sy[q(y)-3/(2S)-29Y/8]_+\big\}.
\end{aligned}
\]
The interpolation and deletion inequality give \(z\le1+[1+q(X)]S/[b(S-1)]\). Indeed the interpolant of \(i(j-i)\) at \(z\) is at least \((z-1)(j-z)\). The average slope growth of \(W_s\) is at least \(b\), so comparison to the strict deletion line yields this trace cap. The supplied low ranks give normalized fractional slope at most 1 through trace 3. Thereafter the GUS-39 bound gives \(1+(29z-6)/(8S)\).

On a trace interval \([l,u]\), the implementation first compares the possible exterior expense with the deletion line and the cone loss. It then partitions the largest principal occupation into 32 closed intervals \([a_0,b_0]\). The largest direction alone gives normalized loss at least \(F=[\sqrt{(H-1/S)a_0}-\sqrt{(1-a_0)/S}]_+^2\). The other directions give at least \(H[\sqrt{(l-b_0)_+}-\sqrt{X/H}]_+^2\). The code also tests the small-defect and residual-contraction bounds from GUS-39.

For a cap \(v_0\ge b_0\), let \(p\) be the normalized fractional slope valid through \(u/v_0\). The part of the exterior spectrum above \(sp\) costs at most \(v_0m_o\) for exterior count \(m_o\). To see this, stop at the positive part of the shifted spectrum and interpolate its prefix at the occupied trace, at most \(u/v_0\). The fractional prefix estimate bounds its excess above price by \(m_o\). For \(p<H\), the remaining regular part after cone loss, divided by \(s\), costs at most
\[
\min\left(M,\gamma m_o/s\right),\quad
M=Xp/(H-p)+\min(0,pb_0-F),\quad
\gamma=\frac{[(1+1/S)/2]^2}{H(H-p)}.
\]
These are the singular-plane and signed-contact estimates of GUS-43R. Maximizing over \(m_o\ge0\) after deducting the face charge gives \(M_+[1-(1-v_0)/\gamma]_+\). A second test uses the GUS-39 partial face charge. All numerical endpoints round outwards. The two readers independently cover the closed square \([0,2]^2\) with 531 accepted rectangles. GUS-49 covers \(j\ge2s\). Since \(W_s(j)=T_s(j)\) for \(j/s\ge c\), this proves \(K(s-1)\le\lceil103s/64\rceil\) for every \(s\ge256\). [Profile and bridge check](tail/verify.py) · [Directed interval payments](tail/intervals.py) · [Independent rational C++17 verifier](tail/verify.cpp)

To audit an exact uniform coefficient, the readers enumerate all finite starts, then check one complete period \(256\le s<320\). In each residue class, replacing \(s\) by \(s+64\) adds exactly 103 to the tail cutoff. Its new ratio is a weighted average of the old ratio and \(103/64\). This proves the maximum calculation for infinitely many orders.

## Coverage and rank-four audit

The prefix comparison verifies 327 entries, 538 trace blocks and 370,107,593 finite vertex pairs. The lower scalar sweep uses 5,985 transfers, including 607 explicit price sequences. The count-conditioned refinement uses 159 transfers and 1,252 trace cells. The order-89 through order-255 bridge uses 55,805 scalar transfers. Every rank through \(2s\) receives an established allowance or a verified transfer in the finite sweeps. [Prefix ledger](poly/rows.txt) · [Refined ledger](polished_rows.txt) · [Upper ledger](upper_rows.txt)

Rank four has a positive allowance for every \(r\ge5\). For dimensions 5, 6 and 7 the final allowances are respectively \(15/8\), \(17/8\), and \(157/64\). Beyond the finite rows the smooth profile gives \(4As+16b-8>0\) at rank four. The supplied rank-four closure in dimension 4 is used in the all-zero order-5 row. At dimension 5, rank 9 retains allowance \(1/32\). A global coefficient of \(3/2\) would already require that rank to be covered. As a negative control, both readers rejected a copy of the scalar ledger altered to claim a zero rank-four allowance in dimension five.

On orders \(89\le s\le255\) the largest recorded ratio is \(143/90\) at \(s=90\). On \(s\ge256\) the largest ratio of the stated ceiling bound is \(421/261\) at \(s=261\). The maximizing order of the uniform certificate lies in the lower finite ledger. For the maximizing order \(14\), rank \(23\) retains allowance \(1\). All ranks starting at \(24\) are covered.

## Reproduction

From this directory run

```sh
python3 -B reproduce.py --jobs 5
```

The replay requires Python with NumPy 2 or later, a C++17 compiler with 128-bit integers and undefined-behavior sanitization, Boost.Multiprecision and nlohmann/json. The two implementations use integers, rationals, and directed integer square roots for proof decisions. They rebuild and compare 102 ordinary and weighted tables, then compare the proof transcript byte for byte. The driver also supports individual stages using a common `--work` directory. [Reproduction driver](reproduce.py)

Both implementations exited **0**. All 102 table comparisons and the complete proof transcript matched byte for byte. The common transcript has 39,749 bytes and SHA-256 `ed27f6957bab6cff8d6abcd2364b5117d5bd2fc2c3038b5dd4c54f7c1be9a8a7`. [Verification receipt](verification.log)
