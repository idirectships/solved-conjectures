import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic

/-!
# Kraft, McMillan, and noiseless source coding

Codes are indexed by source symbols, so assigning the same word to distinct symbols
violates prefix-freeness. The prefix-free Kraft inequality and prefix-free-to-uniquely-decodable
bridge (`kraft_inequality_prefixFree`, `isPrefixFree_isUniquelyDecodable`) delegate to Mathlib's
`InformationTheory.IsPrefixFree` API (`finsetSum_one_div_card_pow_length_le_one` and
`isUniquelyDecodable`). The converse (`kraft_converse`) is a classical existence proof by
counting available words at each requested depth, rather than a computable algorithm.

Edge cases:
- For a single symbol, the empty-word code `c i = []` is prefix-free but not uniquely decodable
  (since `[]` and `[i]` both flatten to `[]`), so `isPrefixFree_isUniquelyDecodable` requires
  nonempty codewords.
- The entropy lower bound `entropyD_le_avgLength_of_kraft` depends only on the Kraft sum, so it
  handles zero probabilities and also covers the singleton empty-word prefix-free code.
-/

set_option autoImplicit false

namespace KraftShannonCoding

open Finset
open scoped BigOperators

variable {ι : Type*} {D : ℕ}

/-- No codeword is a prefix of the codeword of a different symbol. -/
def IsPrefixFree (c : ι → List (Fin D)) : Prop :=
  ∀ i j, i ≠ j → ¬ (c i <+: c j)

/-- The concatenation determines the entire list of source symbols. -/
def IsUniquelyDecodable (c : ι → List (Fin D)) : Prop :=
  Function.Injective (fun ws : List ι => (ws.map c).flatten)

private theorem range_prefixFree {c : ι → List (Fin D)} (h : IsPrefixFree c) :
    InformationTheory.IsPrefixFree (Set.range c) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hp
  exact congrArg c (by_contra fun hn => h i j hn hp)

private theorem injective_of_prefixFree {c : ι → List (Fin D)} (h : IsPrefixFree c) :
    Function.Injective c := by
  intro i j hij
  by_contra hn
  exact h i j hn (by rw [hij])

/-- Every prefix-free code with nonempty codewords is uniquely decodable (delegating to
Mathlib's `InformationTheory.IsPrefixFree.isUniquelyDecodable`). The hypothesis `hnonempty`
is necessary: for a singleton alphabet, `c i = []` is prefix-free but not uniquely decodable. -/
theorem isPrefixFree_isUniquelyDecodable (c : ι → List (Fin D)) (hpf : IsPrefixFree c)
    (hnonempty : ∀ i, c i ≠ []) : IsUniquelyDecodable c := by
  have hr := (range_prefixFree hpf).isUniquelyDecodable (by
    rintro ⟨i, hi⟩
    exact hnonempty i hi)
  intro xs ys he
  apply List.map_injective_iff.mpr (injective_of_prefixFree hpf)
  apply hr _ _ _ _ he <;> simp_all [Set.mem_range]

theorem kraft_inequality_prefixFree [Fintype ι] (hD : 2 ≤ D) (c : ι → List (Fin D))
    (hpf : IsPrefixFree c) : ∑ i, (D : ℝ) ^ (-(c i).length : ℤ) ≤ 1 := by
  classical
  have : NeZero D := ⟨by omega⟩
  let S := univ.image c
  have hs : InformationTheory.IsPrefixFree (S : Set (List (Fin D))) := by
    simpa [S] using range_prefixFree hpf
  simpa [S, sum_image (injective_of_prefixFree hpf).injOn, one_div, zpow_neg, inv_pow]
    using hs.finsetSum_one_div_card_pow_length_le_one

/-- Group concatenations of exactly `k` codewords by output length. Each length
contributes at most one, since the concatenations in that group are distinct.
The `+ 1` term covers length `0` (including `k = 0`); it is slightly weaker than
the textbook `k * L` bound for `k ≥ 1`, and suffices for the asymptotic argument. -/
theorem mcmillan_power_bound [Fintype ι] (hD : 2 ≤ D) (c : ι → List (Fin D))
    (hud : IsUniquelyDecodable c) (k : ℕ) :
    (∑ i, (D : ℝ) ^ (-(c i).length : ℤ)) ^ k ≤
      (k * (univ.sup fun i => (c i).length) + 1 : ℝ) := by
  classical
  let L := univ.sup fun i => (c i).length
  let enc (w : Fin k → ι) := ((List.ofFn w).map c).flatten
  have hinj : Function.Injective enc := fun _ _ he => List.ofFn_injective (hud he)
  have hlen (w : Fin k → ι) : (enc w).length = ∑ j, (c (w j)).length := by
    simp [enc, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  let T := univ.image enc
  let r : ℝ := (D : ℝ)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hmem (x : List (Fin D)) (hx : x ∈ T) : x.length ∈ range (k * L + 1) := by
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    rw [mem_range, hlen]
    apply Nat.lt_succ_of_le
    exact (sum_le_sum fun j _ => le_sup (s := univ) (f := fun i => (c i).length)
      (mem_univ (w j))).trans_eq (by simp [L])
  have hfiber (n : ℕ) :
      (∑ x ∈ T.filter (fun x => x.length = n), r ^ x.length) ≤ 1 := by
    calc
      _ = ∑ _x ∈ T.filter (fun x => x.length = n), r ^ n :=
        sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]
      _ = ((T.filter fun x => x.length = n).card : ℝ) * r ^ n := by simp
      _ ≤ (D : ℝ) ^ n * r ^ n := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
        exact_mod_cast (by simpa using
          (card_filter_length_eq_le (T := T) (s := n)) :
          (T.filter fun x => x.length = n).card ≤ D ^ n)
      _ = 1 := by simp [r, hD']
  calc
    _ = (∑ i, r ^ (c i).length) ^ k := by simp [r, zpow_neg]
    _ = ∑ w : Fin k → ι, ∏ j, r ^ (c (w j)).length := Fintype.sum_pow _ k
    _ = ∑ w, r ^ (enc w).length := by
      apply Fintype.sum_congr
      intro w
      rw [hlen, prod_pow_eq_pow_sum]
    _ = ∑ x ∈ T, r ^ x.length := (sum_image (f := fun x => r ^ x.length) hinj.injOn).symm
    _ = ∑ n ∈ range (k * L + 1), ∑ x ∈ T with x.length = n, r ^ x.length :=
      (sum_fiberwise_of_maps_to hmem _).symm
    _ ≤ ∑ _n ∈ range (k * L + 1), (1 : ℝ) := sum_le_sum fun n _ => hfiber n
    _ = _ := by simp [L]

/-- Exponential growth would contradict the linear power bound. -/
theorem mcmillan_inequality [Fintype ι] (hD : 2 ≤ D) (c : ι → List (Fin D))
    (hud : IsUniquelyDecodable c) : ∑ i, (D : ℝ) ^ (-(c i).length : ℤ) ≤ 1 := by
  let K := ∑ i, (D : ℝ) ^ (-(c i).length : ℤ)
  let L : ℝ := (univ.sup fun i => (c i).length : ℕ)
  change K ≤ 1
  by_contra! h
  have hK : 0 < K := by linarith
  have hi : |K⁻¹| < 1 := by rw [abs_of_pos (inv_pos.mpr hK)]; exact inv_lt_one_of_one_lt₀ h
  have ht : Filter.Tendsto (fun k : ℕ => ((k : ℝ) * L + 1) / K ^ k)
      Filter.atTop (nhds 0) := by
    simpa [add_mul, div_eq_mul_inv, mul_right_comm, mul_assoc, mul_left_comm] using
      (((tendsto_self_mul_const_pow_of_abs_lt_one hi).const_mul L).add
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hi))
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hlt := (div_lt_iff₀ (pow_pos hK k)).mp hk
  have hb : K ^ k ≤ k * L + 1 := mcmillan_power_bound hD c hud k
  linarith

/-- All words of a given length, enumerated without repetition. -/
private def words (D n : ℕ) : Finset (List (Fin D)) :=
  univ.map (⟨Subtype.val, Subtype.val_injective⟩ :
    List.Vector (Fin D) n ↪ List (Fin D))

private theorem mem_words {n : ℕ} {w : List (Fin D)} : w ∈ words D n ↔ w.length = n := by
  constructor
  · rintro h
    obtain ⟨v, _, rfl⟩ := mem_map.mp h
    exact v.property
  · intro h
    exact mem_map.mpr ⟨⟨w, h⟩, mem_univ _, rfl⟩

private theorem card_words (D n : ℕ) : (words D n).card = D ^ n := by
  simp [words]

/-- At depth `n`, each old word rules out at most one extension for each suffix
of the remaining length. A strict bound on their total leaves a free word. -/
private theorem exists_free_word (s : Finset ι) (c : ι → List (Fin D)) (n : ℕ)
    (hcount : ∑ i ∈ s, D ^ (n - (c i).length) < D ^ n) :
    ∃ w : List (Fin D), w.length = n ∧ ∀ i ∈ s, ¬ (c i <+: w) := by
  classical
  let extns (i : ι) := (words D (n - (c i).length)).image (c i ++ ·)
  have hcard (i : ι) : (extns i).card ≤ D ^ (n - (c i).length) :=
    card_image_le.trans_eq (card_words ..)
  have hlt : (s.biUnion extns).card < (words D n).card := by
    rw [card_words]
    exact (card_biUnion_le.trans (sum_le_sum fun i _ => hcard i)).trans_lt hcount
  obtain ⟨w, hw, hfree⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨w, mem_words.mp hw, ?_⟩
  rintro i hi ⟨u, rfl⟩
  apply hfree
  apply mem_biUnion.mpr ⟨i, hi, ?_⟩
  apply mem_image.mpr ⟨u, mem_words.mpr ?_, rfl⟩
  have hlen := mem_words.mp hw
  rw [List.length_append] at hlen
  omega

private theorem kraft_converse_finset (hD : 2 ≤ D) (ℓ : ι → ℕ) (s : Finset ι)
    (hk : ∑ i ∈ s, (D : ℝ) ^ (-(ℓ i : ℤ)) ≤ 1) :
    ∃ c : ι → List (Fin D), (∀ i ∈ s, (c i).length = ℓ i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (c i <+: c j) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => [], by simp, by simp⟩
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image ℓ hs
    let t := s.erase a
    have ht : t ⊂ s := erase_ssubset ha
    have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hsplit : (∑ i ∈ t, (D : ℝ) ^ (-(ℓ i : ℤ))) + (D : ℝ) ^ (-(ℓ a : ℤ)) ≤ 1 := by
      simpa only [t, sum_erase_add _ _ ha] using hk
    have hstrict : ∑ i ∈ t, (D : ℝ) ^ (-(ℓ i : ℤ)) < 1 := by
      have := zpow_pos hd (-(ℓ a : ℤ))
      linarith
    obtain ⟨c, hc, hpf⟩ := ih t ht hstrict.le
    have hcount : ∑ i ∈ t, D ^ (ℓ a - (c i).length) < D ^ ℓ a := by
      have he (i : ι) (hi : i ∈ t) :
          (D : ℝ) ^ (ℓ a - (c i).length) =
          (D : ℝ) ^ (-(ℓ i : ℤ)) * (D : ℝ) ^ ℓ a := by
        rw [hc i hi, ← zpow_natCast, Nat.cast_sub (hmax i (ht.le hi)),
          ← zpow_natCast (D : ℝ) (ℓ a), ← zpow_add₀ hd.ne']
        congr 1
        omega
      have hreal := mul_lt_mul_of_pos_right hstrict (pow_pos hd (ℓ a))
      rw [sum_mul, one_mul] at hreal
      exact_mod_cast (lt_of_eq_of_lt (sum_congr rfl he) hreal)
    obtain ⟨w, hw, hfree⟩ := exists_free_word t c (ℓ a) hcount
    refine ⟨Function.update c a w, ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hw
      · simpa [Function.update_of_ne h] using hc i (mem_erase.mpr ⟨h, hi⟩)
    · intro i hi j hj hij hp
      by_cases hj' : j = a
      · subst j
        rw [Function.update_self, Function.update_of_ne hij] at hp
        exact hfree i (mem_erase.mpr ⟨hij, hi⟩) hp
      have hjt : j ∈ t := mem_erase.mpr ⟨hj', hj⟩
      rw [Function.update_of_ne hj'] at hp
      by_cases hi' : i = a
      · subst i
        rw [Function.update_self] at hp
        have he := hp.eq_of_length_le (by rw [hc j hjt, hw]; exact hmax j hj)
        exact hfree j hjt (by rw [he])
      rw [Function.update_of_ne hi'] at hp
      exact hpf i (mem_erase.mpr ⟨hi', hi⟩) j hjt hij hp

theorem kraft_converse [Fintype ι] (hD : 2 ≤ D) (ℓ : ι → ℕ)
    (hkraft : ∑ i, (D : ℝ) ^ (-(ℓ i : ℤ)) ≤ 1) :
    ∃ c : ι → List (Fin D), IsPrefixFree c ∧ ∀ i, (c i).length = ℓ i := by
  obtain ⟨c, hc, hpf⟩ := kraft_converse_finset hD ℓ univ hkraft
  exact ⟨c, fun i j => hpf i (mem_univ i) j (mem_univ j), fun i => hc i (mem_univ i)⟩

/-- A probability mass function on a finite source alphabet. -/
@[ext] structure FinDist (ι : Type*) [Fintype ι] where
  pmf : ι → ℝ
  nonneg : ∀ i, 0 ≤ pmf i
  sum_eq_one : ∑ i, pmf i = 1

variable [Fintype ι]

/-- Base-`D` Shannon entropy of a finite distribution, using Mathlib's `Real.log 0 = 0`
convention so that `0 * log_D 0 = 0`. -/
noncomputable def entropyD (D : ℕ) (p : FinDist ι) : ℝ :=
  -(∑ i, p.pmf i * Real.logb (D : ℝ) (p.pmf i))

/-- Expected codeword length under a finite source distribution. -/
noncomputable def avgLength (p : FinDist ι) (ℓ : ι → ℕ) : ℝ :=
  ∑ i, p.pmf i * (ℓ i : ℝ)

/-- The logarithm tangent inequality, in a form valid at zero source mass. -/
private theorem log_weight_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * Real.log q - p * Real.log p ≤ q - p := by
  rcases hp.eq_or_lt with hz | hp
  · simpa [← hz] using hq.le
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [Real.log_div hq.ne' hp.ne', mul_sub, mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne', mul_one] at h
  exact h

/-- The entropy lower bound depends only on the Kraft sum of the lengths. -/
theorem entropyD_le_avgLength_of_kraft (hD : 2 ≤ D) (p : FinDist ι) (ℓ : ι → ℕ)
    (hk : ∑ i, (D : ℝ) ^ (-(ℓ i : ℤ)) ≤ 1) : entropyD D p ≤ avgLength p ℓ := by
  have hd : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hlog := Real.log_pos hd
  let q (i : ι) := (D : ℝ) ^ (-(ℓ i : ℤ))
  have hi (i : ι) :
      -(p.pmf i * Real.log (p.pmf i)) - (p.pmf i * ℓ i) * Real.log D ≤ q i - p.pmf i := by
    have h := log_weight_bound (p.nonneg i) (zpow_pos (zero_lt_one.trans hd) (-(ℓ i : ℤ)))
    rw [Real.log_zpow] at h
    push_cast at h
    dsimp [q]
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_sub_distrib, sum_neg_distrib, ← sum_mul, sum_sub_distrib, p.sum_eq_one] at hs
  change ∑ i, q i ≤ 1 at hk
  unfold entropyD avgLength
  simp only [Real.logb, ← mul_div_assoc, ← sum_div, ← neg_div]
  apply (div_le_iff₀ hlog).mpr
  linarith

theorem shannon_source_coding_lower_bound (hD : 2 ≤ D) (p : FinDist ι)
    (c : ι → List (Fin D)) (hud : IsUniquelyDecodable c) :
    entropyD D p ≤ avgLength p (fun i => (c i).length) :=
  entropyD_le_avgLength_of_kraft hD p _ (mcmillan_inequality hD c hud)

theorem shannon_fano_kraft (hD : 2 ≤ D) (p : FinDist ι) (hpos : ∀ i, 0 < p.pmf i) :
    ∑ i, (D : ℝ) ^ (-(Nat.ceil (-Real.logb (D : ℝ) (p.pmf i)) : ℤ)) ≤ 1 := by
  rw [← p.sum_eq_one]
  apply sum_le_sum
  intro i _
  have hd : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  apply (Real.le_logb_iff_rpow_le hd (hpos i)).mp
  linarith [Nat.le_ceil (-Real.logb (D : ℝ) (p.pmf i))]

private theorem shannon_lengths_avg_lt (hD : 2 ≤ D) (p : FinDist ι) (hpos : ∀ i, 0 < p.pmf i) :
    avgLength p (fun i => Nat.ceil (-Real.logb (D : ℝ) (p.pmf i))) < entropyD D p + 1 := by
  have hd : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hi (i : ι) : (Nat.ceil (-Real.logb (D : ℝ) (p.pmf i)) : ℝ) <
      -Real.logb (D : ℝ) (p.pmf i) + 1 := by
    apply Nat.ceil_lt_add_one
    apply neg_nonneg.mpr
    apply Real.logb_nonpos hd (p.nonneg i)
    exact (single_le_sum (fun j _ => p.nonneg j) (mem_univ i)).trans_eq p.sum_eq_one
  have hne : (univ : Finset ι).Nonempty := by
    by_contra! h
    have he := p.sum_eq_one
    rw [h, sum_empty] at he
    norm_num at he
  have hs := sum_lt_sum_of_nonempty hne (fun i _ => mul_lt_mul_of_pos_left (hi i) (hpos i))
  simpa [avgLength, entropyD, mul_add, sum_add_distrib, sum_neg_distrib, p.sum_eq_one] using hs

/-- Existence of a prefix-free code achieving average length strictly below `H_D(p) + 1`.
For a singleton source (`p = 1`), the Shannon-Fano length is `0`, yielding the empty-word
prefix-free code (not uniquely decodable); for two or more symbols, all codewords are nonempty
and `isPrefixFree_isUniquelyDecodable` gives unique decodability. -/
theorem shannon_source_coding_upper_bound (hD : 2 ≤ D) (p : FinDist ι) (hpos : ∀ i, 0 < p.pmf i) :
    ∃ c : ι → List (Fin D), IsPrefixFree c ∧
      avgLength p (fun i => (c i).length) < entropyD D p + 1 := by
  obtain ⟨c, hpf, hl⟩ := kraft_converse hD _ (shannon_fano_kraft hD p hpos)
  exact ⟨c, hpf, by simpa only [hl] using shannon_lengths_avg_lt hD p hpos⟩

/-- Shannon's noiseless source coding theorem for strictly positive distributions:
every uniquely decodable code has average length at least `H_D(p)`, and there exists
a prefix-free code with `H_D(p) ≤ E[ℓ] < H_D(p) + 1`. (As in `shannon_source_coding_upper_bound`,
for a singleton source the witnessing prefix-free code assigns the empty word.) -/
theorem shannon_noiseless_source_coding (hD : 2 ≤ D) (p : FinDist ι) (hpos : ∀ i, 0 < p.pmf i) :
    (∀ c : ι → List (Fin D), IsUniquelyDecodable c →
      entropyD D p ≤ avgLength p (fun i => (c i).length)) ∧
    (∃ c : ι → List (Fin D), IsPrefixFree c ∧
      entropyD D p ≤ avgLength p (fun i => (c i).length) ∧
      avgLength p (fun i => (c i).length) < entropyD D p + 1) := by
  obtain ⟨c, hpf, hu⟩ := shannon_source_coding_upper_bound hD p hpos
  exact ⟨shannon_source_coding_lower_bound hD p, c, hpf,
    entropyD_le_avgLength_of_kraft hD p _ (kraft_inequality_prefixFree hD c hpf), hu⟩

private theorem sum_positiveSupport (p : FinDist ι) (f : ι → ℝ)
    (hf : ∀ i, p.pmf i = 0 → f i = 0) :
    ∑ i : {i : ι // 0 < p.pmf i}, f i = ∑ i, f i := by
  classical
  let s := univ.filter (fun i => 0 < p.pmf i)
  rw [← sum_subtype s (fun _ => by simp [s]) f]
  apply sum_filter_of_ne
  intro i _ hn
  exact lt_of_le_of_ne (p.nonneg i) fun he => hn (hf i he.symm)

/-- Restricting a finite law to its positive support preserves its total mass. -/
noncomputable def positiveSupportDist (p : FinDist ι) : FinDist {i : ι // 0 < p.pmf i} where
  pmf i := p.pmf i
  nonneg i := i.property.le
  sum_eq_one := (sum_positiveSupport p p.pmf (fun _ h => h)).trans p.sum_eq_one

theorem entropyD_positiveSupport (D : ℕ) (p : FinDist ι) :
    entropyD D (positiveSupportDist p) = entropyD D p := by
  unfold entropyD
  congr 1
  exact sum_positiveSupport p (fun i => p.pmf i * Real.logb (D : ℝ) (p.pmf i))
    (fun i hi => by simp [hi])

/-- For arbitrary finite laws, code only the symbols of positive probability (zero-probability
symbols are omitted from the domain and receive no codeword). The entropy in both bounds is
that of the original law. -/
theorem shannon_noiseless_source_coding_on_support (hD : 2 ≤ D) (p : FinDist ι) :
    (∀ c : {i : ι // 0 < p.pmf i} → List (Fin D), IsUniquelyDecodable c →
      entropyD D p ≤ avgLength (positiveSupportDist p) (fun i => (c i).length)) ∧
    (∃ c : {i : ι // 0 < p.pmf i} → List (Fin D), IsPrefixFree c ∧
      entropyD D p ≤ avgLength (positiveSupportDist p) (fun i => (c i).length) ∧
      avgLength (positiveSupportDist p) (fun i => (c i).length) < entropyD D p + 1) := by
  simpa only [entropyD_positiveSupport] using
    shannon_noiseless_source_coding hD (positiveSupportDist p) (fun i => i.property)

end KraftShannonCoding
