# Verification Guide

## 1. AST-Gated Zero-Float Python Verifier

Requires Python 3.10+ (standard library only: `ast`, `sys`, `fractions`; tested under isolated mode `-I -S`):

```sh
python3 -I -S verify_gr15_rnds_phi.py
python3 -I -S verify_gr15_rnds_phi.py --alt
```

Expected exit status: `0` (`PASS RNdS Phi+- l=2,3,4: 36 certified simple purely damped modes on 3 charge slices; beta_S < beta_Phi+ < beta_Phi- at every l; window slice B has beta_S(l=2) < 1/2 < beta_Phi+(l=2)`). Outputs match `RUN_MAIN.txt` and `RUN_ALT.txt` byte-for-byte.

### Negative Control (`--mutate`)

```sh
python3 -I -S verify_gr15_rnds_phi.py --mutate
```

Expected exit status: `1`, rejecting all 26 negative controls (11 AST syntax/import probes and 15 falsified physical/mathematical claims), matching `RUN_MUTATE.txt` byte-for-byte. The AST self-gate executes on the source file prior to importing `fractions` and exits with code `3` on any violation.

## 2. Lean 4.33.1 Algebraic Bridge & Enclosure Skeleton

`Challenge/Basic.lean` uses only Lean `Std` (`v4.33.1`, pinned in `lean-toolchain`) with `0 sorry` and `0 native_decide`:

```sh
lean -DwarningAsError=true Challenge/Basic.lean
```

The 6 rational algebra theorems depend solely on `[propext, Classical.choice, Quot.sound]`, and the 5 `decide +kernel` enclosure-ordering theorems depend on zero axioms, matching `LEAN_AXIOMS.txt`.

## 3. SHA-256 Digests

```text
8babb50446ba1befa62d7d11af2cd7b9905bff6e0527c66cf2de4213ae5a303d  Challenge/Basic.lean
c49dd29b2815e5d95d0caf35a8473df319901dd12dbf21b613ea17269ad46c96  GR15_REPORT.md
729d6dd35ce7652b244b2195fb713a93b5a43017eb47134bb4d7b4101042bed2  LEAN_AXIOMS.txt
0e0b4cd0371eec3d043c6d771302631d777c8233acde9c4782fd4645b4cae1c6  README.md
b3162bcd26f85a9b96ade1a3ff79340d4e31f7fbcfbc0139524a8fb87b9b3139  RUN_ALT.txt
25094fd284e715c5ba69092c08bf23c7efec238e55fd7d59e3fca967a5e5ca34  RUN_MAIN.txt
cc4885f9b4bfd5951f643dc41c274b2785965fe44e270127f4460d24127445c7  RUN_MUTATE.txt
3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain
44d61108b4d82afec6a61bfd0ee05784190a6a1ef4b7d362eaab671e99c7dd54  paper.pdf
ab926d71eb60440f1300a7f6d89c6a8d580a4ba8b20c9652018abbac16a24fa2  paper.tex
6f82e4a12ed408843c9fd2597378e739641b001934fc35bc1c9245a541666372  verify_gr15_rnds_phi.py
```
