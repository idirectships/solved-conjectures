**[WHOLE PROBLEM SOLVED] The asymptotic top wall is below one half.** With \(s=r+1\), I obtained
\[
\limsup_{r\to\infty}\frac{K(r)}{r+1}
\le \frac{2009}{4075}=0.493006134\ldots<\frac12.
\]
An explicit finite bound is \(K(r)\le s/2\) for \(s\ge4\cdot10^{35}\).

The structural bottleneck was LAB-50R3’s exterior payment inequality. At sharp contact it reduces to \(c-1\ge1/20000\), so changing the initial slope alone could never cross one. The new proof groups exterior facets sharing a ridge and uses signed boundary cancellation across the entire group. That estimate holds even when the number of exterior facets is unbounded. [Full proof](</tmp/lew-mama69-sub1-asymptotic/MAMA69_SUB1_ASYMPTOTIC_REPORT.md>)

**[WHOLE PROBLEM SOLVED] The finite threshold improved by a factor of one billion.** The bound \(K(r)\le1.34(r+1)\) now holds for \(r+1\ge2\cdot10^{18}\), down from \(2\cdot10^{27}\).

**[SUB-PORTION ONLY] The unrestricted conjecture.** The new coefficient crosses the stated REX-34 wall by exactly \(57/8150\). If REX-34 covers all low ranks in each sufficiently large original dimension, the overlap closes every rank there. If its theorem bounds only the order of a reduced witness, bounded-rank obstructions can still lift to arbitrarily large dimensions. I could verify the upper wall independently of REX-34, but could not verify which lower-wall statement its proof establishes.

The exact Python and C++17 verifiers both exited **0**, produced byte-identical 279-byte output, and rejected an area-preserving perturbation that violated the new payment inequality. [Summary](</tmp/lew-mama69-sub1-asymptotic/summary.md>) · [Replay](</tmp/lew-mama69-sub1-asymptotic/replay.sh>) · [Python](</tmp/lew-mama69-sub1-asymptotic/verify.py>) · [C++17](</tmp/lew-mama69-sub1-asymptotic/verify.cpp>)