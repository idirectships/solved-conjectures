import Mathlib

/-!
# Gale–Shapley Stable Matching Core

Formalizes the classical Gale–Shapley (1962) deferred-acceptance algorithm for
one-to-one stable matching on equal-sized sides (`Fin n`) with complete, strict
preference rankings (`Equiv.Perm (Fin n)`, where rank `0` is best), executed in
simultaneous proposal rounds.

Main results:
* `State.terminates`: termination within `n ^ 2` simultaneous rounds (a valid,
  non-tight upper bound).
* `gale_shapley_stable` / `gale_shapley_exists_stable_matching`: the resulting
  bijection `galeShapleyMatching` has no blocking pairs.
* `gale_shapley_proposer_optimal`: every proposer obtains their best valid
  stable partner.
* `gale_shapley_receiver_pessimal`: every receiver obtains their worst valid
  stable partner.

Out of scope: preference ties (indifference), incomplete preference lists,
unequal market sizes, and many-to-one markets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace GaleShapleyStableMatchingCore

variable {n : ℕ}

/-- Each row is a permutation assigning strict ranks to all partners, with rank `0` best. -/
abbrev Profile (n : ℕ) := Fin n → Equiv.Perm (Fin n)

/-- A pair `(p, r)` blocks a matching `μ` if `p` strictly prefers `r` to `μ p`
and `r` strictly prefers `p` to `μ.symm r`. -/
def IsBlockingPair (rankP rankR : Profile n) (μ : Equiv.Perm (Fin n)) (p r : Fin n) : Prop :=
  rankP p r < rankP p (μ p) ∧ rankR r p < rankR r (μ.symm r)

/-- A matching is stable if it admits no blocking pair. -/
def IsStableMatching (rankP rankR : Profile n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p r, ¬ IsBlockingPair rankP rankR μ p r

/-- A receiver `r` is a valid partner for proposer `p` if some stable matching pairs them. -/
def IsValidPartner (rankP rankR : Profile n) (p r : Fin n) : Prop :=
  ∃ μ, IsStableMatching rankP rankR μ ∧ μ p = r

/-- An engaged proposer is held at their target. A free proposer will offer there
in the next round. In both cases all receivers ranked ahead of the target have rejected them. -/
structure State (n : ℕ) where
  target : Fin n → Fin n
  engaged : Fin n → Bool

namespace State

def nextIdx (s : State n) (rankP : Profile n) (p : Fin n) : ℕ :=
  (rankP p (s.target p)).val

theorem nextIdx_lt (s : State n) (rankP : Profile n) (p : Fin n) : s.nextIdx rankP p < n :=
  (rankP p (s.target p)).isLt

def Holds (s : State n) (r p : Fin n) : Prop := s.target p = r ∧ s.engaged p = true

theorem holds_injective {s : State n} {r t p : Fin n} (hr : s.Holds r p) (ht : s.Holds t p) :
    r = t := hr.1.symm.trans ht.1

theorem holds_rank {s : State n} (rankP : Profile n) {r p : Fin n} (h : s.Holds r p) :
    (rankP p r).val = s.nextIdx rankP p := by rw [← h.1]; rfl

/-- `p` wins the current round if `p` is the most-preferred proposer (under `rankR`)
among all proposers currently targeting `s.target p`, incumbent and new offers alike. -/
def Wins (s : State n) (rankR : Profile n) (p : Fin n) : Prop :=
  ∀ q, s.target q = s.target p → rankR (s.target p) p ≤ rankR (s.target p) q

instance (s : State n) (rankR : Profile n) (p : Fin n) : Decidable (s.Wins rankR p) :=
  inferInstanceAs (Decidable (∀ q, s.target q = s.target p → _ ≤ rankR (s.target p) q))

theorem winner_unique {s : State n} {rankR : Profile n} {p q : Fin n}
    (hp : s.Wins rankR p) (hq : s.Wins rankR q) (he : s.target p = s.target q) : p = q := by
  apply (rankR (s.target p)).injective
  exact le_antisymm (hp q he.symm) (he ▸ hq p he)

theorem exists_winner (s : State n) (rankR : Profile n) (p : Fin n) :
    ∃ q, s.target q = s.target p ∧ s.Wins rankR q := by
  let candidates := Finset.univ.filter (fun q ↦ s.target q = s.target p)
  have hp : p ∈ candidates := by simp [candidates]
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image candidates (rankR (s.target p)) ⟨p, hp⟩
  have he : s.target q = s.target p := (Finset.mem_filter.mp hq).2
  refine ⟨q, he, fun a ha ↦ ?_⟩
  rw [he]
  exact hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans he⟩)

def initial (rankP : Profile n) : State n where
  target p := (rankP p).symm ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  engaged _ := false

/-- Advance a rejected proposer's rank. The fallback makes the operation total on
arbitrary states. The exhaustion lemma below rules it out in every reachable round. -/
def advance (s : State n) (rankP : Profile n) (p : Fin n) : Fin n :=
  if h : s.nextIdx rankP p + 1 < n then (rankP p).symm ⟨_, h⟩ else s.target p

def step (s : State n) (rankP rankR : Profile n) : State n where
  target p := if s.Wins rankR p then s.target p else s.advance rankP p
  engaged p := decide (s.Wins rankR p)

theorem winner_holds {s : State n} {rankP rankR : Profile n} {p : Fin n}
    (h : s.Wins rankR p) : (s.step rankP rankR).Holds (s.target p) p := by
  simp [Holds, step, h]

/-- Loop invariant maintained after every round:
`unique` ensures at most one proposer is held per receiver;
`rejected` ensures every receiver ranked ahead of a proposer's target holds someone they strictly prefer;
`valid` ensures no proposer has been rejected by a valid stable partner. -/
structure Invariant (s : State n) (rankP rankR : Profile n) : Prop where
  unique : ∀ {r p q}, s.Holds r p → s.Holds r q → p = q
  rejected : ∀ p r, (rankP p r).val < s.nextIdx rankP p →
    ∃ q, s.Holds r q ∧ rankR r q < rankR r p
  valid : ∀ p r, IsValidPartner rankP rankR p r → s.nextIdx rankP p ≤ (rankP p r).val

theorem initial_invariant (rankP rankR : Profile n) : (initial rankP).Invariant rankP rankR := by
  constructor
  · simp [Holds, initial]
  · simp [nextIdx, initial]
  · simp [nextIdx, initial]

/-- If a loser were at the last rank, all earlier receivers would have holders.
Every receiver would thus have a candidate. Surjectivity of the target map
would force injectivity, although two candidates are competing at the loser's target. -/
theorem room_after_rejection {s : State n} {rankP rankR : Profile n}
    (inv : s.Invariant rankP rankR) {p : Fin n} (hl : ¬ s.Wins rankR p) :
    s.nextIdx rankP p + 1 < n := by
  by_contra! hlast
  have onto : Function.Surjective s.target := by
    intro r
    by_cases he : r = s.target p
    · exact ⟨p, he.symm⟩
    · have hne : rankP p r ≠ rankP p (s.target p) := fun h ↦ he ((rankP p).injective h)
      have hval := (rankP p r).isLt
      have hlt : (rankP p r).val < s.nextIdx rankP p := by
        have := Fin.val_ne_of_ne hne
        unfold nextIdx at *
        omega
      obtain ⟨q, hq, _⟩ := inv.rejected p r hlt
      exact ⟨q, hq.1⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  exact hl (fun q hq ↦ by rw [inj hq])

theorem nextIdx_step {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR)
    (p : Fin n) : (s.step rankP rankR).nextIdx rankP p =
      if s.Wins rankR p then s.nextIdx rankP p else s.nextIdx rankP p + 1 := by
  by_cases h : s.Wins rankR p
  · simp [step, nextIdx, h]
  · have hroom := room_after_rejection inv h
    unfold nextIdx at hroom
    simp [step, advance, h, hroom, nextIdx]

/-- The current round never rejects a proposer at a valid stable partner. -/
theorem no_valid_rejection {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR)
    {p : Fin n} (hl : ¬ s.Wins rankR p) : ¬ IsValidPartner rankP rankR p (s.target p) := by
  rintro ⟨μ, hμ, hm⟩
  obtain ⟨q, he, hw⟩ := s.exists_winner rankR p
  have hne : q ≠ p := fun h ↦ hl (h ▸ hw)
  have hle := inv.valid q (μ q) ⟨μ, hμ, rfl⟩
  have hdiff : s.target q ≠ μ q := fun h ↦ hne (μ.injective (h.symm.trans (he.trans hm.symm)))
  have hq : rankP q (s.target q) < rankP q (μ q) :=
    lt_of_le_of_ne (show rankP q (s.target q) ≤ rankP q (μ q) from hle)
      (fun h ↦ hdiff ((rankP q).injective h))
  have hp := hw p he.symm
  have hr := lt_of_le_of_ne hp (fun h ↦ hne ((rankR _).injective h))
  apply hμ q (s.target q)
  refine ⟨hq, ?_⟩
  simpa only [he, ← hm, μ.symm_apply_apply] using hr

theorem step_invariant {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR) :
    (s.step rankP rankR).Invariant rankP rankR := by
  constructor
  · intro r p q hp hq
    have wp : s.Wins rankR p := of_decide_eq_true hp.2
    have wq : s.Wins rankR q := of_decide_eq_true hq.2
    exact winner_unique wp wq ((winner_holds wp (rankP := rankP)).1.symm.trans
      (hp.1.trans (hq.1.symm.trans (winner_holds wq (rankP := rankP)).1)))
  · intro p r hr
    rw [nextIdx_step inv] at hr
    by_cases hold : (rankP p r).val < s.nextIdx rankP p
    · obtain ⟨q, hq, hbetter⟩ := inv.rejected p r hold
      obtain ⟨a, ha, wa⟩ := s.exists_winner rankR q
      have hat := ha.trans hq.1
      have hle := wa q ha.symm
      rw [hat] at hle
      exact ⟨a, hat ▸ winner_holds wa, hle.trans_lt hbetter⟩
    · have hl : ¬ s.Wins rankR p := fun hw ↦ hold (by simpa [hw] using hr)
      simp only [hl, ite_false] at hr
      have he : r = s.target p := (rankP p).injective (Fin.ext (by
        change (rankP p r).val = s.nextIdx rankP p
        omega))
      subst r
      obtain ⟨q, ht, hw⟩ := s.exists_winner rankR p
      have hne : q ≠ p := fun h ↦ hl (h ▸ hw)
      have hle := hw p ht.symm
      rw [ht] at hle
      exact ⟨q, ht ▸ winner_holds hw, lt_of_le_of_ne hle (fun h ↦ hne ((rankR _).injective h))⟩
  · intro p r hv
    rw [nextIdx_step inv]
    split_ifs with h
    · exact inv.valid p r hv
    · have hle := inv.valid p r hv
      have hne : s.nextIdx rankP p ≠ (rankP p r).val := by
        intro he
        have ht : s.target p = r := (rankP p).injective (Fin.ext he)
        exact no_valid_rejection inv h (ht ▸ hv)
      omega

/-- Number of distinct proposals so far. A held proposer's current target
has already received their offer, while a free proposer's target has not. -/
def proposalCount (s : State n) (rankP : Profile n) : ℕ :=
  ∑ p, (s.nextIdx rankP p + if s.engaged p then 1 else 0)

def heldReceivers (s : State n) : Finset (Fin n) :=
  (Finset.univ.filter (fun p ↦ s.engaged p = true)).image s.target

theorem proposalCount_eq {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR) :
    s.proposalCount rankP = (∑ p, s.nextIdx rankP p) + s.heldReceivers.card := by
  have hinj : Set.InjOn s.target (Finset.univ.filter (fun p ↦ s.engaged p = true) : Finset _) := by
    intro p hp q hq he
    exact inv.unique ⟨he, (Finset.mem_filter.mp hp).2⟩ ⟨rfl, (Finset.mem_filter.mp hq).2⟩
  simp [proposalCount, Finset.sum_add_distrib, heldReceivers, Finset.card_image_of_injOn hinj]

theorem proposalCount_le (s : State n) (rankP : Profile n) : s.proposalCount rankP ≤ n ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin n, n := by
      apply Finset.sum_le_sum
      intro p _
      have := s.nextIdx_lt rankP p
      split <;> omega
    _ = _ := by simp [pow_two]

@[simp] theorem initial_count (rankP : Profile n) : (initial rankP).proposalCount rankP = 0 := by
  simp [proposalCount, nextIdx, initial]

/-- Each free proposer submits exactly one new proposal in a round. -/
theorem proposalCount_step {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR) :
    (s.step rankP rankR).proposalCount rankP =
      s.proposalCount rankP + (Finset.univ.filter (fun p ↦ s.engaged p = false)).card := by
  unfold proposalCount
  have hfree : (∑ p, if s.engaged p = false then 1 else 0 : ℕ) =
      (Finset.univ.filter (fun p ↦ s.engaged p = false)).card := by simp
  rw [← hfree, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [nextIdx_step inv]
  cases s.engaged p <;> by_cases hw : s.Wins rankR p <;> simp [step, hw]

def Finished (s : State n) : Prop := ∀ p, s.engaged p = true

theorem count_increases {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR)
    (hf : ¬ s.Finished) : s.proposalCount rankP < (s.step rankP rankR).proposalCount rankP := by
  obtain ⟨p, hp⟩ := Classical.not_forall.mp hf
  rw [proposalCount_step inv]
  have hmem : p ∈ Finset.univ.filter (fun q ↦ s.engaged q = false) := by simpa using hp
  exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr ⟨p, hmem⟩)

theorem finished_injective {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR)
    (hf : s.Finished) : Function.Injective s.target :=
  fun p q he ↦ inv.unique ⟨he, hf p⟩ ⟨rfl, hf q⟩

theorem finished_step {s : State n} {rankP rankR : Profile n} (inv : s.Invariant rankP rankR)
    (hf : s.Finished) : (s.step rankP rankR).Finished := by
  intro p
  apply decide_eq_true
  intro q he
  rw [finished_injective inv hf he]

/-- State after exactly the specified number of simultaneous rounds. -/
def run (rankP rankR : Profile n) : ℕ → State n
  | 0 => initial rankP
  | k + 1 => (run rankP rankR k).step rankP rankR

theorem run_invariant (rankP rankR : Profile n) (k : ℕ) :
    (run rankP rankR k).Invariant rankP rankR := by
  induction k with
  | zero => exact initial_invariant rankP rankR
  | succ k ih => exact step_invariant ih

theorem never_rejected_by_valid_partner (rankP rankR : Profile n) (k : ℕ) (p : Fin n)
    (h : IsValidPartner rankP rankR p ((run rankP rankR k).target p)) :
    (run rankP rankR k).Wins rankR p := by
  by_contra hl
  exact no_valid_rejection (run_invariant rankP rankR k) hl h

private theorem rounds_le_count (rankP rankR : Profile n) (k : ℕ)
    (hf : ¬ (run rankP rankR k).Finished) : k ≤ (run rankP rankR k).proposalCount rankP := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have inv := run_invariant rankP rankR k
    have hprev := fun h ↦ hf (finished_step inv h)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) (count_increases inv hprev))

/-- Simultaneous deferred acceptance terminates within `n ^ 2` rounds (a valid, non-tight bound). -/
theorem terminates (rankP rankR : Profile n) : (run rankP rankR (n ^ 2)).Finished := by
  by_contra hf
  have hlow := rounds_le_count rankP rankR _ hf
  have hinc := count_increases (run_invariant rankP rankR _) hf
  have hmax := ((run rankP rankR (n ^ 2)).step rankP rankR).proposalCount_le rankP
  omega

end State

/-- At termination, targets are distinct and exhaust the receivers. -/
noncomputable def galeShapleyMatching (rankP rankR : Profile n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (State.run rankP rankR (n ^ 2)).target
    (Finite.injective_iff_bijective.mp
      (State.finished_injective (State.run_invariant rankP rankR _) (State.terminates rankP rankR)))

/-- The Gale–Shapley matching has no blocking pairs. -/
theorem gale_shapley_stable (rankP rankR : Profile n) :
    IsStableMatching rankP rankR (galeShapleyMatching rankP rankR) := by
  intro p r hb
  let μ := galeShapleyMatching rankP rankR
  obtain ⟨q, hq, hbetter⟩ := (State.run_invariant rankP rankR (n ^ 2)).rejected p r hb.1
  have hm : μ q = r := hq.1
  have he : μ.symm r = q := by rw [← hm, μ.symm_apply_apply]
  exact (not_lt_of_gt hbetter) (he ▸ (show rankR r p < rankR r (μ.symm r) from hb.2))

/-- Every instance with equal sides and complete strict preferences admits a stable matching. -/
theorem gale_shapley_exists_stable_matching (rankP rankR : Profile n) :
    ∃ μ, IsStableMatching rankP rankR μ :=
  ⟨_, gale_shapley_stable rankP rankR⟩

/-- Proposer optimality: every proposer receives their best valid stable partner under Gale–Shapley. -/
theorem gale_shapley_proposer_optimal (rankP rankR : Profile n) (μ : Equiv.Perm (Fin n))
    (hμ : IsStableMatching rankP rankR μ) (p : Fin n) :
    rankP p (galeShapleyMatching rankP rankR p) ≤ rankP p (μ p) :=
  (State.run_invariant rankP rankR (n ^ 2)).valid p (μ p) ⟨μ, hμ, rfl⟩

/-- Receiver pessimality: every receiver receives their worst valid stable partner under Gale–Shapley. -/
theorem gale_shapley_receiver_pessimal (rankP rankR : Profile n) (μ : Equiv.Perm (Fin n))
    (hμ : IsStableMatching rankP rankR μ) (r : Fin n) :
    rankR r (μ.symm r) ≤ rankR r ((galeShapleyMatching rankP rankR).symm r) := by
  let gs := galeShapleyMatching rankP rankR
  let p := gs.symm r
  have hgs : gs p = r := gs.apply_symm_apply r
  by_contra! hr
  have hne : r ≠ μ p := by
    rintro he
    have he' : μ.symm r = p := by rw [he, μ.symm_apply_apply]
    exact (ne_of_lt hr) (congrArg (rankR r) he'.symm)
  have hle := gale_shapley_proposer_optimal rankP rankR μ hμ p
  change rankP p (gs p) ≤ _ at hle
  rw [hgs] at hle
  exact hμ p r ⟨lt_of_le_of_ne hle (fun h ↦ hne ((rankP p).injective h)), hr⟩

end GaleShapleyStableMatchingCore
