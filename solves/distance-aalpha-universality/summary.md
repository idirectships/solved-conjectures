# Summary — distance A_α rank transitions

* **Normalisation:** D_α/α = T + θD, θ = (1−α)/α; excess E_r(α) = U_r(D_α)/α − W − C(r+2,3). α = 1/2 is Paper 18 exactly.
* **Main finding:** |E_r − n³F_b(r/n)| ≤ Θ(α)(n² + (n−1)R), Θ = max(1,(1−α)/α) (Paper 18's estimate extended to θ > 1).
  Limiting transitions are **α-free**: c(b) = (√(9+18b−3b²) − (3+b))/2 and b; 3−√6 at b = 1, (9−√69)/4 at b = 1/2.
  The requested α-dependent closed forms do not exist; α enters only through Θ(α) (finite-size window ≈ 1/α) and
  through monotone nesting V(α′) ⊆ V(α) for α < α′ (convexity + coordinate projection).
* **Witnesses (exact):** book n=124, comet tree n=122, path P₆₄ at 7 rational α. α = 1/2 book: ranks 50–52 (Paper 18).
  Large-n windows (n up to 10⁶) converge to [c(b), b]n (conditional on the estimate).
* **Verifier:** `python3 -I -S verify_distance_aalpha.py` → exit 0 (~50 s); `--mutate` → exit 1, 6 of 6 corruptions rejected; AST gate bans floats, `/`, float/complex/sqrt.
* **Lean 4.33.1:** `Challenge/Basic.lean` compiles with `-DwarningAsError=true`, 0 sorry, 0 native_decide, axioms `[propext, Classical.choice, Quot.sound]` (`LEAN_AXIOMS.txt`). `lake build` not run; spectral facts are hypotheses.
* **Gaps:** Paper 18's discretisation bound inherited; Descartes real-rootedness argued not scripted; α = 0 untreated; finite n ≈ 120 far from limits.
