# Verification record

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

Both commands ran under Python 3.15.2 in isolated mode. The verifier uses integer polynomial arithmetic and rational enclosures for the ordered eigenvalues. Any unresolved partial-sum comparison stops the run.

| Command | Observed exit | Last line |
|---|---:|---|
| `python3 -I verify_duval_reiner.py` | 0 | `PASS` |
| `python3 -I verify_duval_reiner.py --mutate` | 1 | `FAIL: r=3, n=7, deletion mask 32767: failures (6, 7)` |

## Deletion coverage

Each witness has fifteen facets. Masks 0 through 32766 select all proper subfamilies, including the empty family. For each mask the verifier selects the principal Gram submatrix from the actual witness and recounts degrees from the selected facets. It tests every index through the selected facet count. Larger indices attain equality by the trace identity.

The negative control changes the dimension-3 loop bound to include mask 32767. This selects the full complement witness and sends it through the same comparison as the proper subfamilies. A successful negative-control test requires the diagnostic above as well as status 1.

## Observed normal output

```text
r=2, n=7, m=15: failures (8, 9), bounds (41, 43), 1/5200 < defect < 1/5000
r=2, n=7: 32,767 proper subfamilies, zero violations
r=3, n=7, m=15: failures (6, 7), bounds (40, 45), 1/5200 < defect < 1/5000
r=3, n=7: 32,767 proper subfamilies, zero violations
r=4, n=8, m=15: failures (6, 7), bounds (46, 52), 1/5200 < defect < 1/5000
r=4, n=8: 32,767 proper subfamilies, zero violations
r=2, n=6: 1,048,576 labeled families, 2,136 orbits, zero violations
r=3, n=6: 32,768 labeled families, 156 orbits, zero violations
r=4, n=7: 2,097,152 labeled families, 1,044 orbits, zero violations
Twin search: 1,048,576 choices, 10,688 core orbits, one violating orbit (Huang F15)
PASS
```

## SHA-256 receipts

The following digests cover the manuscript, verifier and accompanying expository files. Run `shasum -a 256 paper.tex verify_duval_reiner.py README.md DUVAL_REINER_REPORT.md summary.md` to compare them.

```text
531ef81040b04bf1bf5fab7edab85ee1af4ecda56c0bd4e674b882dbd073f6fc  paper.tex
60a90c3efe10f6dd24c819051783dd135de72bae94b85f16be98eb547a2d94de  verify_duval_reiner.py
02549769817bd24854d39957bc1ab3f618f47e4da5a20e951c696ab00050e725  README.md
9b517f7bf81fb8dfa00fbe56cd88b84bca1ec82b4a45e964d9fba2b1149a8bb4  DUVAL_REINER_REPORT.md
aedc8d75ac35eefdb8a04dc8e718b3e816871d64c1de52f5e5c44732f8c73d4d  summary.md
```

The run receipts hash combined standard output and standard error, including the final newline. To reproduce them, capture each command separately and inspect its exit status before hashing the logs.

```sh
python3 -I verify_duval_reiner.py > normal.log 2>&1
echo "$?"
python3 -I verify_duval_reiner.py --mutate > mutant.log 2>&1
echo "$?"
shasum -a 256 normal.log mutant.log
```

```text
83046ee177c8fffbdf1973aed7a8d9c5dae8a0385135710d14d68bd906cd4177  normal.log
73c2c2766667b25c53811970157dc057f833bb188f6bf40f7b214462043d05f7  mutant.log
```
