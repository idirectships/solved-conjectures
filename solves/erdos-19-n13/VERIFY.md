# Verification

Run these commands from the unpacked release directory. The replay requires Bash, a GCC-compatible C++17 compiler with the undefined-behavior sanitizer, Python 3.10 or later, gzip, awk, and standard Unix command-line utilities. The recorded environment used GCC 15.2.0 and Python 3.14.4. Set `CXX` to select another compatible compiler. Python uses only the standard library.

## Integrity

Check the SHA-256 receipts before starting the computation. Each receipt covers the exact distributed bytes, including compression for `seven.txt.gz`. The block covers every other file in this directory.

```sh
sed -n '/^[0-9a-f]\{64\}  /p' VERIFY.md | sha256sum -c -
```

## Replay

```sh
./replay_overnight.sh
```

Exit status zero means every witness check, count comparison, and transcript comparison passed. The script writes its compiler outputs and intermediate results in a fresh directory beside the sources. Allow write access there. For a quick check of the archived binary plane-split witnesses alone, run `python3 -B verify_plane_indices.py`.

| Computation | What the replay checks | Expected transcript |
|---|---|---|
| Five- and six-point marked lines | 572,363,936 and 6,920,379 representative completions, respectively. The independent recurrence matches the weighted totals for every possible number of active anchors. | `marked_verification.txt` |
| All plane refinements | 160,751,616 direct checks on representative supports. Orbit weights recover 13,060,694,016 labeled refinements. | `plane_refinement_verification.txt` |
| Plane certificates | All 8,192 binary split masks attain their lower bound. The verifier also checks the fixed coloring for a family of 1,594,323 refinements and a 50-line example of index nine. | `plane_split_verification.txt` |
| Exceptional seven-point lines | The Python and C++ verifiers independently read the archive, check colorings and orbit coverage, and reproduce the three representative counts of 371, 3,468, and 707. | `seven_verification.txt` |
| One-line and interval constructions | All 496 one-line parameters through order 32, plus the cyclic interval checks for orders 2 through 32. | `one_line_verification.txt` |

For the seven-point check alone, decompress the archive and pass its text to the verifier.

```sh
gzip -dc seven.txt.gz | python3 -B seven.py /dev/stdin
```

The marked-line and full plane-refinement transcripts record aggregate counts. Replaying the searches reconstructs their individual color assignments. The hand argument for edges of size at least seven and the statement of the bipartite list-edge-coloring theorem used there appear in Section 3 of the manuscript.

The packaged replay exited with status zero in 5 minutes 46 seconds on November 30, 2026. Its complete standard output matched the five transcripts above in replay order and has SHA-256 `20258e77fd92946ce4ce4001fcadc80a28afee7ab58392db579ea3f545bf2c14`. Plane support progress goes to standard error.

## SHA-256 receipts

```text
801feef6e58bb39c8ff9aa936289efd21f679b223d06bb2f613dc84ee9cee323  README.md
7c69c61c21cb8f5c19597c1148afd37e6bb931eb4772084bab463f2918edec49  color13.hpp
888dd952dc69c41047cdd626f129ee6abf3876bec0ea72fafb41a5379710448e  marked_count.cpp
a027de7de0782009edd81af73ba7e969625c58669129303781f046352b353f7a  marked_line.cpp
5f362b26943dc80648d451427a7c7daa16c7720241543e5b8f560ddde1205e34  marked_verification.txt
01c72eaf64a3b41366591cf408646e04d1cfedc745d6c40f667d156d2ad7435a  one_line.py
2996364883f8e21d4e34dc886bd189ec8f7952ee1e184bba6336cffaf35f8015  one_line_verification.txt
a02ca437fb1d2931536838ffa8ec9e638d7b8b8c504f02a055964069f2f557b0  paper.tex
6217c4356c433406fe06ec4ce1b4be6036dc364b1c3ddf55f3c0fa497365109b  plane-templates.txt
fef8bcf654f2728620f0ee922a42217eb721bec8665c7fec59e06d7178689727  plane_refinement_verification.txt
824142301f6969c531166e6f589ed57ff6307999528ef3246fae60e1bf8911d0  plane_refinements.cpp
3d5ac1a4564f2e59d5d9802e97963199b3d500a7f38ff19f594aa53c89e53efc  plane_split_indices.txt
4b284e06f4fcacd8019ebd99570279422404e1ad45e1bb1ae33e77829ccd293b  plane_split_verification.txt
ad63bcd4863f4b8909acc6cc0341a852d83418503519f124237b6d3915f7f314  replay_overnight.sh
5f0f0d7afb777d8dede1840c4c2389654a09a301cef6744d1e60bd9a0a012b9d  seven.cpp
da744adca9e50b0d4df8043e1a74acb9d9c14ce5fe4f59b27d28fb86207ced6b  seven.py
bd90b1f322eadada019d4804b2a15b7679d79aec3d446f0b2eaaaf0669d28f5f  seven.txt.gz
f6a6f43be4c99a50e679182d4531df81dfd50cd961f1f98f764c34d96d57036f  seven_verification.txt
abeb79bc3d55c4f5da465d96cb302dba81e7d356dc0af187fda751dddc55db93  verify_plane_indices.py
```
