# Dual-Kernel Verification Bundles (`Lean 4.35.0` + `nanoda` + `landrun`)

This directory contains self-contained Palomar-format verification packages for flagship open-problem breakthroughs. Each verified package separates a **30–50 line trusted statement file (`Challenge.lean`)** from its **untrusted proof implementation (`Solution.lean`)** and is verified end-to-end by **two independent type-checking kernels**:

1. **Lean 4.35.0 default kernel** (`leanprover/lean4:v4.35.0`)
2. **`nanoda` independent Rust kernel** (`robsimmons/nanoda_lib`, `v0.4.6-beta`) via `leanprover/comparator` + `leanprover/lean4export` inside a Linux Landlock (`landrun`) sandbox.

Zero `sorry`, zero `native_decide`, and zero custom axioms are permitted; only `[propext, Quot.sound, Classical.choice]` are allowed in `comparator.json`.

## Verified Bundles

Each bundle builds directly on published conjectures, frameworks, and benchmark tables by human mathematicians, offered as a self-contained, reproducible formalization for independent inspection.

| Bundle | Credit & Mathematical Context | Trusted Statement (`Challenge.lean`) | Proof Roadmap | Dual-Kernel Result |
|---|---|---|---|---|
| [`tammes-round11-records/`](./tammes-round11-records/) | Building on Henry Cohn, Abhinav Kumar, R. H. Hardin, and N. J. A. Sloane's [`spherical-codes.org`](https://spherical-codes.org) table and Butson–Paley weighing constructions: 30 sharpened spherical-code constructions across $S^{24}$–$S^{31}$ ($d = 25\text{--}32$), including an exact rational-Gram 80-point $S^{30}$ code at $t^* = 1/19$. | [`Challenge.lean`](./tammes-round11-records/Challenge.lean) *(39 lines, `Mathlib`-only)* | Constructs $m$-simplex generalized-weighing antiprisms over Paley $GW(10,9;\mathbb{Z}_4)$, $CW(15,12)$, $BH(12,3)$, and Paley-3 $CW(14,13)$, together with orthogonal direct-sum lifts $X \oplus O_r$, verifying unit norms and exact inner-product bounds over $\mathbb{R}$. | **`Your solution is okay!`** (`Lean 4.35.0` + `nanoda`) |
| [`erdos-128-witness/`](./erdos-128-witness/) | Building on Erdős–Faudree–Pach–Spencer (1988), Razborov (2022), and Balogh–Clemen–Lidický (2021) on Erdős Problem #128: witness arithmetic for the universal sparse-half bound $487/20000 = 0.024350$, dense-branch bound $76/3125 = 0.024320$, pentagon/$A_3$ witnesses, and two-pentagon mixture identity. | [`Challenge.lean`](./erdos-128-witness/Challenge.lean) *(47 lines, `Std`-only)* | Certifies exact rational arithmetic for the pentagon and Andrásfai $A_3$ $1/50$ sparse-half witnesses, the two-pentagon mixture identity, and the threshold/margin inequalities supporting the universal $487/20000$ envelope. | **`Your solution is okay!`** (`Lean 4.35.0` + `nanoda`) |

See [`DUAL_KERNEL_RECEIPT.md`](./DUAL_KERNEL_RECEIPT.md) for pinned verifier commits, file SHA-256 digests, verbatim dual-kernel logs, and reproduction instructions.

## Open challenge

The rank-five Alan Lew challenge states the up-Laplacian bound through 27 facets. Its equivalence note identifies which reductions still need Lean proofs before dual-kernel verification. [Statement](./alan-lew-n5-27/Challenge.lean) · [Equivalence](./alan-lew-n5-27/EQUIVALENCE.md)
