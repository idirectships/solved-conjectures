# Verification for Paper 10

From the directory containing the release files, check the original bytes with the following command. Each entry should print `OK`.

```sh
shasum -a 256 -c <<'SHA256'
aaf205c75d23470fab662cb83c5255f83709f98270094a0c67d5e5e19bf98478  paper.tex
f2edf952f7c86f873850d375ad5201644efd4f49bcca856f74ec2ba4df2e1c91  verify_spectral.py
4ace5f50dbd9a16149cfcc777a49833aee3486c075763d3ef52296c3b5aa884e  README.md
SHA256
```

## Exact checks

```sh
python3 -I verify_spectral.py
```

Expected exit status is 0. The four output lines begin with `PASS`. They cover the polynomial identities and constants, path cuts and transmissions, the branching-tree witness, and the finite graph sweep. For the witness the verifier obtains W = 667, a diagonal sum of 790, and the enclosure 54007/64 < U₈ ≤ 54011/64. The proposed bound is 787. The sweep includes every rank of all 771 connected labelled graphs of orders two through five. The manuscript supplies the proof for arbitrary order.

## Mutation negative control

This command changes √6 to √5 in the transition-root check in memory and executes the altered program. The expected result is exit status 1 with the final line `ArithmeticError: transition`. The release files retain their original bytes.

```sh
python3 -I - <<'PY'
from pathlib import Path

source = Path("verify_spectral.py").read_text(encoding="utf-8")
original = "polynomial_at([1, 4, -2], (-2, 1), 6)"
mutant = "polynomial_at([1, 4, -2], (-2, 1), 5)"
if source.count(original) != 1:
    raise SystemExit("Expected exactly one transition-root check")
exec(compile(source.replace(original, mutant), "<mutation>", "exec"))
PY
```
