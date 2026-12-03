# Dual-Kernel Verification Bundles (`Lean 4.35.0` + `nanoda` + `landrun`)

Each Palomar package states its claims in `Challenge.lean` and identifies its proof entry point in `comparator.json`. The verification receipt records which revisions and tool versions were checked.

1. **Lean 4.35.0 default kernel** (`leanprover/lean4:v4.35.0`)
2. **`nanoda` independent Rust kernel** for checking Lean exports. The historical Linux run used the Palomar comparator with Landlock.

Zero `sorry`, zero `native_decide`, and zero custom axioms are permitted; only `[propext, Quot.sound, Classical.choice]` are allowed in `comparator.json`.

## Verified Bundles

Each bundle builds directly on published conjectures, frameworks, and benchmark tables by human mathematicians, offered as a self-contained, reproducible formalization for independent inspection.

| Bundle | Credit & Mathematical Context | Trusted Statement (`Challenge.lean`) | Proof Roadmap | Dual-Kernel Result |
|---|---|---|---|---|
| [`tammes-round11-records/`](./tammes-round11-records/) | Building on Henry Cohn, Abhinav Kumar, R. H. Hardin, and N. J. A. Sloane's [`spherical-codes.org`](https://spherical-codes.org) table and Butson–Paley weighing constructions: 30 sharpened spherical-code constructions across $S^{24}$–$S^{31}$ ($d = 25\text{--}32$), including an 80-point $S^{30}$ code whose maximum inner product between distinct points is $1/19$. | [`Challenge.lean`](./tammes-round11-records/Challenge.lean) | Constructs $m$-simplex generalized-weighing antiprisms over Paley $GW(10,9;\mathbb{Z}_4)$, $CW(15,12)$, $BH(12,3)$, and Paley-3 $CW(14,13)$, together with orthogonal direct-sum lifts $X \oplus O_r$, verifying unit norms and exact inner-product bounds over $\mathbb{R}$. | [Verification receipt](./DUAL_KERNEL_RECEIPT.md) |
| [`erdos-128-witness/`](./erdos-128-witness/) | Building on Erdős–Faudree–Pach–Spencer (1988), Razborov (2022), and Balogh–Clemen–Lidický (2021) on Erdős Problem #128: witness arithmetic for the universal sparse-half bound $487/20000 = 0.024350$, dense-branch bound $76/3125 = 0.024320$, pentagon/$A_3$ witnesses, and a conditional two-pentagon mixture bound. | [`Challenge.lean`](./erdos-128-witness/Challenge.lean) | Certifies exact rational arithmetic for the pentagon and Andrásfai $A_3$ $1/50$ sparse-half witnesses, the mixture bound given a crossing cost of at most $1/25$, and the threshold/margin inequalities supporting the universal $487/20000$ envelope. | [Verification receipt](./DUAL_KERNEL_RECEIPT.md) |

See [`DUAL_KERNEL_RECEIPT.md`](./DUAL_KERNEL_RECEIPT.md) for pinned verifier commits, file SHA-256 digests, verbatim dual-kernel logs, and reproduction instructions.

## Open challenge

The rank-five Alan Lew challenge states the up-Laplacian bound through 27 facets. Its equivalence note identifies which reductions still need Lean proofs before dual-kernel verification. [Statement](./alan-lew-n5-27/Challenge.lean) · [Equivalence](./alan-lew-n5-27/EQUIVALENCE.md)
