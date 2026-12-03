# Palomar kernel verification receipts

## Revised mixture and Paley statements

The native checks used Lean 4.35.0, its bundled `leanexport` (format 3.1.0) and `nanoda_bin` 0.4.19 on arm64 macOS. For each bundle, the configured reference and solution modules were built and exported separately with all names in `theorem_names`. Both kernels replayed the resulting declarations. A separate comparison of the two Lean environments matched all eight configured theorem types and the types and bodies of the seven Erdős and five Tammes definitions in the two specifications. The Linux comparator and Landlock run is recorded under the archived revision below.

| Bundle | Module | Declarations accepted | Export SHA-256 |
|---|---|---:|---|
| Erdős | `Challenge` | 3,455 | `e8bb2a8d1c7396bfab6c7e55d45ae774c26d33c511709990d3303a092d37cc51` |
| Erdős | `Solution` | 3,455 | `e8bb2a8d1c7396bfab6c7e55d45ae774c26d33c511709990d3303a092d37cc51` |
| Tammes | `ChallengeReference` | 16,675 | `8e1ac0275c814d6b39290c359484e4eca6316a855bff0832889fe517aa8aa135` |
| Tammes | `Solution` | 16,674 | `cf46e02b045955c34b27a9c3d3eff4e3478f14b57c5a340491cc249eba9dc445` |

Run the following in each bundle directory with Bash and `jq` to reproduce the native kernel checks. The primitive export roots and their order are included so the output digests can be compared.

```bash
set -eu
lake build
export PATH="$(lean --print-prefix)/bin:$PATH"
out=$(mktemp -d)
cat > "$out/nanoda.json" <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true,"pp_output_path":"/dev/null"}
JSON
roots=(Nat String String.mk Char Quot Quot.mk Quot.lift Quot.ind
       propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow
       Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
       Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce)
while IFS= read -r name; do roots+=("$name"); done < <(jq -r '.theorem_names[]' comparator.json)
for module in $(jq -r '.challenge_module,.solution_module' comparator.json); do
  file="$out/$module.ndjson"
  lake env leanexport "$module" -- "${roots[@]}" > "$file"
  nanoda_bin "$out/nanoda.json" < "$file"
  leanchecker --from-export "$file"
  shasum -a 256 "$file"
done
```

## Archived Linux comparator run

The tables and logs below cover the original mixture identity and the one-sided Paley bound at commit `6b6e020`. [Archived sources](https://github.com/idirectships/solved-conjectures/tree/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar)

**Date:** 2026-12-02  
**Platform:** `Linux x86_64` (kernel 7.0 with Landlock LSM)  
**Lean Toolchain:** `leanprover/lean4:v4.35.0` (`Lean version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release`)

---

## 1. Executive Summary

Both flagship formalizations are packaged in the Palomar submission layout (`Challenge.lean` + `Solution.lean` + `comparator.json` + `formalization.yaml` + `lakefile.toml` + `lean-toolchain`) and pass dual-kernel verification with `comparator`, `lean4export`, `nanoda`, and `landrun`:

| Bundle | Headline Claim(s) | `Challenge.lean` | Axioms Permitted | Dual-Kernel Result |
| --- | --- | --- | --- | --- |
| **`Erdos128Witness`** | Universal constant `487/20000 = 0.024350`, dense branch `76/3125 = 0.024320`, pentagon & $A_3$ witnesses, two-pentagon mass identity, envelope thresholds (6 theorems) | 47 lines (`Std`-only) | `[propext, Quot.sound, Classical.choice]` | **`Your solution is okay!`** (`nanoda` + Lean 4.35.0 + `landrun`) |
| **`TammesRound11Records`** | **30/30 live `spherical-codes.org` world records** across $S^{24}\text{--}S^{31}$ ($d=25\text{--}32$) + exact rational-Gram 80-point $S^{30}$ code with pairwise inner products at most $1/19$ (2 master theorems) | 39 lines (`Mathlib`-only) | `[propext, Quot.sound, Classical.choice]` | **`Your solution is okay!`** (`nanoda` + Lean 4.35.0 + `landrun`) |

Zero `sorry` in `Solution` or proof libraries, zero `native_decide`, zero custom axioms, and full Landlock (`landrun`) sandboxing enabled.

---

## 2. Pinned Dual-Kernel Verifier Toolchain

Built from source at the exact Palomar verifier commit pins:

| Tool | Repository | Pinned Commit / Tag |
| --- | --- | --- |
| `comparator` | `leanprover/comparator` | `575674928e239f5bc452aab72d1dd7b0f1326494` |
| `lean4export` | `leanprover/lean4export` | `5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe` (`v4.35.0`) |
| `nanoda_bin` | `robsimmons/nanoda_lib` | `68d5ca9db226849b41a6fff59d796ff19d0a8840` (`v0.4.6-beta`) |
| `landrun` | `zouuup/landrun` | `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4` |

---

## 3. Bundle 1: `Erdos128Witness` (`487/20000 = 0.024350`)

### File Inventory & SHA-256

| File | SHA-256 | Role |
| --- | --- | --- |
| [`Challenge.lean`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/Challenge.lean) | `f12c95e6d19fbb6125b24890720d8b5e2276c7bdc06b0790359a901465a6a20d` | 47-line trusted statement file (`import Std`, 6 headline theorems with `sorry`) |
| [`Solution.lean`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/Solution.lean) | `9dfd5a4ed32d44233d3972ba5f8dbdb801ba756ee1b5df1e3269ff264e50ccbb` | Untrusted entry point (`import Erdos128Witness`) |
| [`Erdos128Witness.lean`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/Erdos128Witness.lean) | `953e5f80a72da0cdac033e4cece280a134f7cede76c12baeface13a9fb43ca63` | Verified witness proof library (`0 sorry`, `0 native_decide`, `decide +kernel`) |
| [`comparator.json`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/comparator.json) | `860f2e54ecac8372ad0e57a64a421de048d86a821b1c5a997ca4bf5256adbc67` | Comparator config (`enable_nanoda: true`, standard axioms only) |
| [`formalization.yaml`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/formalization.yaml) | `7a394a9c5e2b003ff2c9402eb0c457770aa01251e4a1a749645b13ea5a4f761d` | Palomar v0.4 metadata |
| [`lakefile.toml`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/lakefile.toml) | `a20064fed0363b7497c758069986839e83db69c29ea3fa8850eafa7f9320beda` | Lake config (`Challenge`, `Erdos128Witness`, `Solution`) |
| [`lean-toolchain`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/erdos-128-witness/lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | `leanprover/lean4:v4.35.0` |

### Verified `theorem_names`
- `Erdos128Witness.pentagon_witness`
- `Erdos128Witness.a3_face_witness`
- `Erdos128Witness.two_pentagon_mixture`
- `Erdos128Witness.universal_487_20000_comparison`
- `Erdos128Witness.universal_487_20000_margins`
- `Erdos128Witness.universal_487_20000_thresholds`

### Verbatim Dual-Kernel Receipt Log

```text
== Running lake build ==
⚠ [2/7] Built Challenge (880ms)
✔ [4/7] Built Erdos128Witness (979ms)
✔ [6/7] Built Solution (236ms)
Build completed successfully (7 jobs).
== Running Palomar comparator + lean4export + nanoda + landrun ==
Building Challenge
⚠ [2/3] Replayed Challenge
Build completed successfully (3 jobs).
Exporting #[Nat, String, String.mk, Char, Quot, Quot.mk, Quot.lift, Quot.ind, Erdos128Witness.pentagon_witness, Erdos128Witness.a3_face_witness, Erdos128Witness.two_pentagon_mixture, Erdos128Witness.universal_487_20000_comparison, Erdos128Witness.universal_487_20000_margins, Erdos128Witness.universal_487_20000_thresholds, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce] from Challenge
Building Solution
Build completed successfully (4 jobs).
Exporting #[Nat, String, String.mk, Char, Quot, Quot.mk, Quot.lift, Quot.ind, Erdos128Witness.pentagon_witness, Erdos128Witness.a3_face_witness, Erdos128Witness.two_pentagon_mixture, Erdos128Witness.universal_487_20000_comparison, Erdos128Witness.universal_487_20000_margins, Erdos128Witness.universal_487_20000_thresholds, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce] from Solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

---

## 4. Bundle 2: `TammesRound11Records` (30/30 Live `spherical-codes.org` World Records)

### File Inventory & SHA-256

| File | SHA-256 | Role |
| --- | --- | --- |
| [`Challenge.lean`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/Challenge.lean) | `42ff9176f4a6f7d1a1c5dc291e73525f852b86b4ce4380424a538edf851d63c9` | 39-line Mathlib-only trusted statement file (`paleyGW10_s30_code` + `all_30_spherical_code_records`) |
| [`Solution.lean`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/Solution.lean) | `167e58467199d68ed0b58a79f6b49c940c236590db47775945cfb3c091522a7a` | Proves all 30/30 records from `TammesRound11Records` (`bh12_s24_code`, `paley14_s28_code`, `all_21_round11_records`) |
| [`TammesRound11Records.lean`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/TammesRound11Records.lean) | `56b215289c530982851d8694a290bb984a2ed90e36be6970ac7618bbb3a1fc52` | Verified proof library (`0 sorry`, `0 native_decide`, standard axioms only) |
| [`comparator.json`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/comparator.json) | `fc749bfe9ed4372549367d0d29248bfac864d2f756325de74d203f468182ac91` | Comparator config (`enable_nanoda: true`, standard axioms only) |
| [`formalization.yaml`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/formalization.yaml) | `64909ca39dc4e6d8cf2a51780a111fa464d28a566228f22e07bd4180657520e4` | Palomar v0.4 metadata |
| [`lakefile.toml`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/lakefile.toml) | `8e9b2cf8241fb036d637d411887efcf0c22f5fe2a311765463d3c479d96e3eed` | Lake config (Mathlib `v4.35.0`, `Challenge`, `TammesRound11Records`, `Solution`) |
| [`lean-toolchain`](https://github.com/idirectships/solved-conjectures/blob/6b6e02029e8b36ee825eb5bcb441f31e45350d81/dual-kernel-palomar/tammes-round11-records/lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | `leanprover/lean4:v4.35.0` |

### Verified `theorem_names`
- `TammesRound11Records.paleyGW10_s30_code`: $\exists X : \mathrm{Fin}\,80 \to \mathrm{Fin}\,31 \to \mathbb{R},\ \mathrm{IsSphericalCode}\ 31\ 80\ (1/19)\ X$
- `TammesRound11Records.all_30_spherical_code_records`: Strict improvement (`BeatsBound d N benchmark`) for all **30/30** live `spherical-codes.org` world records:
  - 4 base records from `BH(12, 3)` on $S^{24}$: $(25, 69\text{--}72)$
  - 5 base records from Paley-3 `CW(14, 13)` on $S^{28}$: $(29, 80\text{--}84)$
  - 5 lifted records from `BH(12, 3) ⊕ O_r`: $(26, 72\text{--}74)$, $(27, 75\text{--}76)$
  - 7 lifted records from `CW(14, 13) ⊕ O_r`: $(30, 83\text{--}86)$, $(31, 87\text{--}88)$, $(32, 90)$
  - 6 records from Paley `GW(10, 9; Z_4)` & `⊕ O_1`: $(31, 78\text{--}80)$, $(32, 80\text{--}82)$
  - 3 records from `CW(15, 12)` & `⊕ O_1`: $(31, 89\text{--}90)$, $(32, 92)$

### Verbatim Dual-Kernel Receipt Log

```text
== Running lake build ==
⚠ [9047/9052] Built Challenge (19s)
⚠ [9049/9052] Built TammesRound11Records (25s)
✔ [9051/9052] Built Solution (2.5s)
Build completed successfully (9052 jobs).
== Running Palomar comparator + lean4export + nanoda + landrun ==
Building Challenge
⚠ [9047/9048] Replayed Challenge
Build completed successfully (9048 jobs).
Exporting #[Nat, String, String.mk, Char, Quot, Quot.mk, Quot.lift, Quot.ind, TammesRound11Records.paleyGW10_s30_code, TammesRound11Records.all_30_spherical_code_records, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce] from Challenge
Building Solution
⚠ [9047/9049] Replayed TammesRound11Records
Build completed successfully (9049 jobs).
Exporting #[Nat, String, String.mk, Char, Quot, Quot.mk, Quot.lift, Quot.ind, TammesRound11Records.paleyGW10_s30_code, TammesRound11Records.all_30_spherical_code_records, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce] from Solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

---

## 5. Independent Reproduction

With `comparator`, `lean4export`, `nanoda_bin`, and `landrun` built at the pinned commits above (on Linux with Landlock support):

```bash
export COMPARATOR_LANDRUN=/path/to/landrun
export COMPARATOR_LEAN4EXPORT=/path/to/lean4export
export COMPARATOR_NANODA=/path/to/nanoda_bin
export LEAN_ABORT_ON_PANIC=1

for proj in erdos-128-witness tammes-round11-records; do
  (
    cd "dual-kernel-palomar/$proj"
    export PATH="$(lean --print-prefix)/bin:$PATH"
    lake env /path/to/comparator comparator.json
  )
done
```
