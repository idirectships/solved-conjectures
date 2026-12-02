import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CommutativeAlgebraNoetherianCore

open Polynomial

variable {R : Type*} [CommRing R]

section Noetherian

theorem isNoetherianRing_iff_ideal_fg :
    IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG :=
  isNoetherian_def

theorem isNoetherianRing_iff_acc_ideals :
    IsNoetherianRing R ↔ ∀ f : ℕ →o Ideal R, ∃ n, ∀ m, n ≤ m → f m = f n := by
  simpa only [eq_comm] using (monotone_stabilizes_iff_noetherian (R := R) (M := R)).symm

theorem isNoetherianRing_iff_max_ideal_element :
    IsNoetherianRing R ↔ ∀ S : Set (Ideal R), S.Nonempty →
      ∃ I ∈ S, ∀ J ∈ S, I ≤ J → J = I := by
  refine (set_has_maximal_iff_noetherian (R := R) (M := R)).symm.trans ?_
  constructor
  · intro h S hS
    obtain ⟨I, hI, hmax⟩ := h S hS
    exact ⟨I, hI, fun J hJ hIJ => (eq_of_le_of_not_lt hIJ (hmax J hJ)).symm⟩
  · intro h S hS
    obtain ⟨I, hI, hmax⟩ := h S hS
    exact ⟨I, hI, fun J hJ hlt => hlt.ne (hmax J hJ hlt.le).symm⟩

theorem isNoetherianRing_iff_characterizations :
    IsNoetherianRing R ↔ (∀ I : Ideal R, I.FG) ∧
      (∀ f : ℕ →o Ideal R, ∃ n, ∀ m, n ≤ m → f m = f n) ∧
      (∀ S : Set (Ideal R), S.Nonempty → ∃ I ∈ S, ∀ J ∈ S, I ≤ J → J = I) :=
  ⟨fun h => ⟨isNoetherianRing_iff_ideal_fg.mp h, isNoetherianRing_iff_acc_ideals.mp h,
    isNoetherianRing_iff_max_ideal_element.mp h⟩, fun h => isNoetherianRing_iff_ideal_fg.mpr h.1⟩

theorem hilbert_basis_univariate [IsNoetherianRing R] : IsNoetherianRing R[X] :=
  inferInstance

theorem hilbert_basis_multivariate {σ : Type*} [IsNoetherianRing R] [Finite σ] :
    IsNoetherianRing (MvPolynomial σ R) :=
  inferInstance

theorem isNoetherianRing_quotient [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (R ⧸ I) :=
  inferInstance

theorem isNoetherianRing_of_surjective {S : Type*} [CommRing S] [IsNoetherianRing R]
    (f : R →+* S) (hf : Function.Surjective f) : IsNoetherianRing S :=
  _root_.isNoetherianRing_of_surjective R S f hf

theorem krull_exists_le_maximal (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M :=
  I.exists_le_maximal hI

theorem exists_maximal_ideal_of_nontrivial [Nontrivial R] : ∃ M : Ideal R, M.IsMaximal :=
  Ideal.exists_maximal R

theorem exists_maximal_ideal_mem_of_not_isUnit (x : R) (hx : ¬ IsUnit x) :
    ∃ M : Ideal R, M.IsMaximal ∧ x ∈ M :=
  exists_max_ideal_of_mem_nonunits hx

theorem mem_nilradical_iff_forall_prime (x : R) :
    x ∈ nilradical R ↔ ∀ P : Ideal R, P.IsPrime → x ∈ P :=
  mem_nilradical.trans nilpotent_iff_mem_prime

theorem nilradical_eq_sInf_primes : nilradical R = sInf {P : Ideal R | P.IsPrime} :=
  nilradical_eq_sInf R

theorem mem_radical_iff_forall_prime (I : Ideal R) (x : R) :
    x ∈ I.radical ↔ ∀ P : Ideal R, I ≤ P → P.IsPrime → x ∈ P := by
  rw [I.radical_eq_sInf, Submodule.mem_sInf]
  simp only [Set.mem_ofPred_eq, and_imp]

end Noetherian

section PrimeAvoidance

theorem ideal_subset_union_two (I J₁ J₂ : Ideal R)
    (h : (I : Set R) ⊆ (J₁ : Set R) ∪ (J₂ : Set R)) : I ≤ J₁ ∨ I ≤ J₂ := by
  classical
  by_cases h₁ : I ≤ J₁
  · exact Or.inl h₁
  right
  by_contra h₂
  obtain ⟨a, ha, ha₁⟩ := Set.not_subset.mp h₁
  obtain ⟨b, hb, hb₂⟩ := Set.not_subset.mp h₂
  have ha₂ := (h ha).resolve_left ha₁
  have hb₁ := (h hb).resolve_right hb₂
  rcases h (I.add_mem ha hb) with hab | hab
  · exact ha₁ ((J₁.add_mem_iff_left hb₁).mp hab)
  · exact hb₂ ((J₂.add_mem_iff_right ha₂).mp hab)

-- Deleting one index preserves the order of the remaining ideals, so an index
-- at least two in the shorter family still points to a prime ideal.
private theorem avoidance_step {n : ℕ} (hn : 2 ≤ n) (I : Ideal R)
    (ih : ∀ Q : Fin n → Ideal R, (∀ j, 2 ≤ j.val → (Q j).IsPrime) →
      (I : Set R) ⊆ ⋃ j, (Q j : Set R) → ∃ j, I ≤ Q j)
    (P : Fin (n + 1) → Ideal R) (hp : ∀ i, 2 ≤ i.val → (P i).IsPrime)
    (cover : (I : Set R) ⊆ ⋃ i, (P i : Set R)) : ∃ i, I ≤ P i := by
  classical
  by_contra h
  have witness (k : Fin (n + 1)) : ∃ x ∈ I, ∀ j, j ≠ k → x ∉ P j := by
    have shorter : ¬ (I : Set R) ⊆ ⋃ j, (P (k.succAbove j) : Set R) := by
      intro hc
      have primes (j : Fin n) (hj : 2 ≤ j.val) : (P (k.succAbove j)).IsPrime := by
        apply hp
        by_cases hjk : j.castSucc < k
        · simpa only [Fin.succAbove_of_castSucc_lt _ _ hjk, Fin.val_castSucc] using hj
        · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hjk)]
          exact hj.trans (Nat.le_succ _)
      obtain ⟨j, hj⟩ := ih _ primes hc
      exact h ⟨k.succAbove j, hj⟩
    obtain ⟨x, hx, hmiss⟩ := Set.not_subset.mp shorter
    refine ⟨x, hx, ?_⟩
    intro j hj hxj
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hmiss (Set.mem_iUnion.mpr ⟨i, hxj⟩)
  choose x hx outside using witness
  have inside (k) : x k ∈ P k := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (cover (hx k))
    by_cases heq : j = k
    · exact heq ▸ hj
    · exact (outside k j heq hj).elim
  let last := Fin.last n
  let product := ∏ j : Fin n, x j.castSucc
  have first : Fin n := ⟨0, by omega⟩
  have hprod : product ∈ I :=
    I.prod_mem (Finset.mem_univ first) (hx first.castSucc)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover (I.add_mem (hx last) hprod))
  -- At the last index primality excludes the product. At each earlier index
  -- its own factor puts the product in the ideal, but the last summand is outside.
  refine Fin.lastCases (motive := fun i => x last + product ∈ P i → False) ?_ ?_ i hi
  · intro hsum
    have hmem := ((P last).add_mem_iff_right (inside last)).mp hsum
    have : (P last).IsPrime := hp last hn
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact outside j.castSucc last (Fin.castSucc_ne_last j).symm hj
  · intro j hsum
    have hmem : product ∈ P j.castSucc :=
      (P j.castSucc).prod_mem (Finset.mem_univ j) (inside j.castSucc)
    exact outside last j.castSucc (Fin.castSucc_ne_last j)
      (((P j.castSucc).add_mem_iff_left hmem).mp hsum)

theorem prime_avoidance_at_most_two_nonprime (n : ℕ) (P : Fin n → Ideal R) (I : Ideal R)
    (hp : ∀ i, 2 ≤ i.val → (P i).IsPrime) (cover : (I : Set R) ⊆ ⋃ i, (P i : Set R)) :
    ∃ i, I ≤ P i := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp (cover I.zero_mem)
    exact Fin.elim0 i
  | succ n ih =>
    match n with
    | 0 =>
      refine ⟨0, fun {x} hx => ?_⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover hx)
      fin_cases i
      exact hi
    | 1 =>
      have two : (I : Set R) ⊆ (P 0 : Set R) ∪ (P 1 : Set R) := by
        intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover hx)
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      have h := ideal_subset_union_two I (P 0) (P 1) two
      exact h.elim (fun h₀ => ⟨0, h₀⟩) (fun h₁ => ⟨1, h₁⟩)
    | m + 2 => exact avoidance_step (by omega) I ih P hp cover

theorem prime_avoidance_fin (n : ℕ) (P : Fin n → Ideal R) (I : Ideal R)
    (hp : ∀ i, (P i).IsPrime) (cover : (I : Set R) ⊆ ⋃ i, (P i : Set R)) :
    ∃ i, I ≤ P i :=
  prime_avoidance_at_most_two_nonprime n P I (fun i _ => hp i) cover

theorem prime_avoidance_finset {ι : Type*} (s : Finset ι) (P : ι → Ideal R) (I : Ideal R)
    (hp : ∀ i ∈ s, (P i).IsPrime) (cover : (I : Set R) ⊆ ⋃ i ∈ s, (P i : Set R)) :
    ∃ i ∈ s, I ≤ P i := by
  classical
  let e := (Fintype.equivFin ↥s).symm
  obtain ⟨j, hj⟩ := prime_avoidance_fin _ (fun j => P (e j)) I (fun j => hp _ (e j).property) (by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (cover hx)
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨j, by simpa only [hj] using hxi⟩)
  exact ⟨_, (e j).property, hj⟩

end PrimeAvoidance

section ChineseRemainder

variable {ι : Type*}

theorem inf_eq_mul_of_comaximal {I J : Ideal R} (h : I ⊔ J = ⊤) : I ⊓ J = I * J :=
  (Ideal.mul_eq_inf_of_coprime h).symm

noncomputable def quotientInfEquivProdOfComaximal (I J : Ideal R) (h : I ⊔ J = ⊤) :
    R ⧸ (I ⊓ J) ≃+* (R ⧸ I) × (R ⧸ J) :=
  Ideal.quotientInfEquivQuotientProd I J (Ideal.isCoprime_iff_sup_eq.mpr h)

noncomputable def quotientMulEquivProdOfComaximal (I J : Ideal R) (h : I ⊔ J = ⊤) :
    R ⧸ (I * J) ≃+* (R ⧸ I) × (R ⧸ J) :=
  (Ideal.quotEquivOfEq (inf_eq_mul_of_comaximal h).symm).trans
    (quotientInfEquivProdOfComaximal I J h)

theorem comaximal_finset_prod (s : Finset ι) (I : Ideal R) (J : ι → Ideal R)
    (h : ∀ i ∈ s, I ⊔ J i = ⊤) : I ⊔ (∏ i ∈ s, J i) = ⊤ :=
  Ideal.sup_prod_eq_top h

theorem finset_inf_eq_prod_of_pairwise_comaximal (s : Finset ι) (I : ι → Ideal R)
    (h : (s : Set ι).Pairwise fun i j => I i ⊔ I j = ⊤) : s.inf I = ∏ i ∈ s, I i := by
  rw [Finset.inf_eq_iInf]
  exact (Ideal.prod_eq_iInf_of_pairwise_isCoprime fun _ hi _ hj hij =>
    Ideal.isCoprime_iff_sup_eq.mpr (h hi hj hij)).symm

theorem iInf_eq_prod_of_pairwise_comaximal [Fintype ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => I i ⊔ I j = ⊤) : (⨅ i, I i) = ∏ i, I i := by
  rw [← Finset.inf_univ_eq_iInf]
  exact finset_inf_eq_prod_of_pairwise_comaximal _ I (fun _ _ _ _ hij => h hij)

noncomputable def quotientInfEquivPiOfPairwiseComaximal [Fintype ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => I i ⊔ I j = ⊤) :
    R ⧸ (⨅ i, I i) ≃+* ∀ i, R ⧸ I i :=
  Ideal.quotientInfRingEquivPiQuotient I (fun _ _ hij => Ideal.isCoprime_iff_sup_eq.mpr (h hij))

noncomputable def quotientProdEquivPiOfPairwiseComaximal [Fintype ι] (I : ι → Ideal R)
    (h : Pairwise fun i j => I i ⊔ I j = ⊤) :
    R ⧸ (∏ i, I i) ≃+* ∀ i, R ⧸ I i :=
  (Ideal.quotEquivOfEq (iInf_eq_prod_of_pairwise_comaximal I h).symm).trans
    (quotientInfEquivPiOfPairwiseComaximal I h)

end ChineseRemainder

section Nakayama

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem nakayama_sup_eq_top (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) (N : Submodule R M)
    (h : N ⊔ I • (⊤ : Submodule R M) = ⊤) : N = ⊤ :=
  top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hI h.ge)

theorem nakayama_subsingleton (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (h : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  have hbot := nakayama_sup_eq_top I hI (⊥ : Submodule R M) (by simpa only [bot_sup_eq] using h)
  have hz (x : M) : x = 0 :=
    (Submodule.mem_bot R).mp (hbot.ge (Submodule.mem_top : x ∈ (⊤ : Submodule R M)))
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem nakayama_eq_zero (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (h : I • (⊤ : Submodule R M) = ⊤) : ∀ m : M, m = 0 :=
  fun m => (nakayama_subsingleton I hI h).allEq m 0

end Nakayama

section Examples

theorem isNoetherianRing_int_poly : IsNoetherianRing ℤ[X] :=
  hilbert_basis_univariate

theorem isNoetherianRing_mvPoly_fin3_rat : IsNoetherianRing (MvPolynomial (Fin 3) ℚ) :=
  hilbert_basis_multivariate

theorem int_span_3_5_comaximal :
    Ideal.span ({(3 : ℤ)} : Set ℤ) ⊔ Ideal.span ({(5 : ℤ)} : Set ℤ) = ⊤ :=
  (Ideal.sup_eq_top_iff_isCoprime _ _).mpr ⟨2, -1, by norm_num⟩

theorem int_span_3_5_inf_eq_15 :
    Ideal.span ({(3 : ℤ)} : Set ℤ) ⊓ Ideal.span ({(5 : ℤ)} : Set ℤ) =
      Ideal.span ({(15 : ℤ)} : Set ℤ) := by
  rw [inf_eq_mul_of_comaximal int_span_3_5_comaximal, Ideal.span_singleton_mul_span_singleton]
  norm_num

noncomputable def int_quotient_15_equiv_3_prod_5 :
    ℤ ⧸ Ideal.span ({(15 : ℤ)} : Set ℤ) ≃+*
      (ℤ ⧸ Ideal.span ({(3 : ℤ)} : Set ℤ)) × (ℤ ⧸ Ideal.span ({(5 : ℤ)} : Set ℤ)) :=
  (Ideal.quotEquivOfEq int_span_3_5_inf_eq_15.symm).trans
    (quotientInfEquivProdOfComaximal _ _ int_span_3_5_comaximal)

theorem nilradical_int_eq_bot : nilradical ℤ = ⊥ :=
  nilradical_eq_zero ℤ

end Examples

end CommutativeAlgebraNoetherianCore
