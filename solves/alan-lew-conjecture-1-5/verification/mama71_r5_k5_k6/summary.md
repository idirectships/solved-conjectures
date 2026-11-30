**[WHOLE r=5 k=5 RANK CLOSED]** For every finite family of \(m\) five-dimensional simplices, the sum of the five largest facet Gram eigenvalues satisfies \(S_5\le m+35\). Equality is attained on 15 facets.

**[WHOLE r=5 k=6 RANK CLOSED]** The corresponding six-eigenvalue sum satisfies \(S_6\le m+45\). Equality is attained on 21 facets.

The sharpened angular comparisons cleared the previous gaps by \(2771/4096\) at order 24 and \(965/4096\) at order 31. The full certificate covers 5,256 count cells per rank, including the unbounded ranges. The exact Python and UBSan C++17 verifiers exited 0 and produced byte-identical output in all eight comparisons. [Verification receipt](/tmp/lew-mama71-r5-k5-k6-kill/verification.txt) · [Replay script](/tmp/lew-mama71-r5-k5-k6-kill/verify_all.sh)

The rank-five proof uses the established rank-four upper bound \(26+\tfrac14\). Rank six then uses sharp rank five. With the other ranks established in the handoff, **only sharp rank four remains for \(K(5)=1\)**. [Full proof](/tmp/lew-mama71-r5-k5-k6-kill/MAMA71_R5_K5_K6_REPORT.md) · [Summary](/tmp/lew-mama71-r5-k5-k6-kill/summary.md)