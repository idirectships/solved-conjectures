import Base10

namespace LewLab
open LewScissorsAndBookCovers
open scoped Matrix

abbrev vertices {n d : ℕ} (f : KSub n d) := f.val.orderEmbOfFin f.property

/-- Componentwise lower ideal in the increasing vertex tuples. -/
def Shifted {n d : ℕ} (F : Finset (KSub n d)) : Prop :=
  ∀ f ∈ F, ∀ g, (∀ i, vertices g i ≤ vertices f i) → g ∈ F

def lastVertex {n r : ℕ} (f : KSub n (r+1)) := vertices f (Fin.last r)

def endingAt {n r : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n) :=
  F.filter fun f => lastVertex f = v

private theorem index_le_label {n d : ℕ} (f : Fin d ↪o Fin n) (i : Fin d) :
    i.val ≤ (f i).val := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := f.strictMono (show (⟨i, by omega⟩ : Fin d) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
    exact (ih (by omega)).trans_lt h

/-- If a vertex of a shifted family occurs before the end of a facet,
at least v-s facets end there (zero-based labels, facet size s+2). -/
theorem shifted_ending_lower {n s : ℕ} (F : Finset (KSub n (s+2))) (shift : Shifted F)
    (v : Fin n) (f : KSub n (s+2)) (hf : f ∈ F) (hit : v ∈ f.val) (inner : lastVertex f ≠ v) :
    v.val - s ≤ (endingAt F v).card := by
  classical
  obtain ⟨j, hj⟩ := (f.val.range_orderEmbOfFin f.property).ge hit
  have jne : j ≠ Fin.last (s+1) := fun eq => inner (by simpa [lastVertex, eq] using hj)
  let pen : Fin (s+2) := ⟨s, by omega⟩
  have jle : j ≤ pen := by
    have h : j.val ≠ s+1 := fun h => jne (Fin.ext h)
    change j.val ≤ s
    omega
  have vpen : v ≤ vertices f pen := hj ▸ (vertices f).monotone jle
  let value (u : Fin (v.val-s)) (i : Fin (s+2)) : ℕ :=
    if i.val < s then i.val else if i.val = s then s+u.val else v.val
  have ult (u : Fin (v.val-s)) : s + u.val < v.val := by omega
  let emb (u : Fin (v.val-s)) : Fin (s+2) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => ⟨value u i, by
      dsimp [value]; split <;> (try split) <;> have := ult u <;> omega⟩) (by
      intro i j hij
      change value u i < value u j
      have lt := hij
      change i.val < j.val at lt
      dsimp [value]
      split <;> (try split) <;> (try split) <;> (try split) <;> have := ult u <;> omega)
  let facet (u : Fin (v.val-s)) : KSub n (s+2) :=
    ⟨Finset.univ.map (emb u).toEmbedding, by simp⟩
  have sorted (u) : emb u = vertices (facet u) :=
    Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have mem (u) : facet u ∈ endingAt F v := by
    apply Finset.mem_filter.mpr
    constructor
    · apply shift f hf
      intro i
      rw [← sorted]
      change value u i ≤ (vertices f i).val
      dsimp [value]
      split
      · exact index_le_label _ i
      · rename_i h
        have hle : pen ≤ i := by change s ≤ i.val; omega
        have hvi := vpen.trans ((vertices f).monotone hle)
        split
        · exact (ult u).le.trans hvi
        · exact hvi
    · unfold lastVertex
      rw [← sorted]
      apply Fin.ext
      change value u (Fin.last (s+1)) = v.val
      simp [value]
  let pack (u : Fin (v.val-s)) : endingAt F v := ⟨facet u, mem u⟩
  have inj : Function.Injective pack := by
    intro u w eq
    have fe : facet u = facet w := congrArg Subtype.val eq
    have ordered : emb u = emb w := (sorted u).trans (fe ▸ (sorted w).symm)
    have vals := congrArg (fun e : Fin (s+2) ↪o Fin n => (e pen).val) ordered
    change value u pen = value w pen at vals
    simpa [value, pen, Fin.ext_iff] using vals
  simpa using Fintype.card_le_of_injective pack inj

/-- At level j+1 of the conjugate vertex-degree partition, all but at
most r+j vertices already have more than j facets ending there. -/
theorem shifted_column {n s : ℕ} (F : Finset (KSub n (s+2))) (shift : Shifted F) (j : ℕ) :
    (Finset.univ.filter fun v => j < (through F v).card).card ≤
      s+1+j + (Finset.univ.filter fun v => j < (endingAt F v).card).card := by
  classical
  let D := Finset.univ.filter fun v => j < (through F v).card
  let E := Finset.univ.filter fun v => j < (endingAt F v).card
  let early := Finset.univ.filter fun v : Fin n => v.val < s+1+j
  have sub : D ⊆ early ∪ E := by
    intro v hv
    by_contra! hn
    have late : s+1+j ≤ v.val := by simpa [early] using (Finset.notMem_union.mp hn).1
    have few : (endingAt F v).card ≤ j := by simpa [E] using (Finset.notMem_union.mp hn).2
    have many : j < (through F v).card := (Finset.mem_filter.mp hv).2
    have witness : ¬ through F v ⊆ endingAt F v := fun h => (many.trans_le (Finset.card_le_card h)).not_ge few
    obtain ⟨f, hf, hg⟩ := Finset.not_subset.mp witness
    obtain ⟨inF,hit⟩ := Finset.mem_filter.mp hf
    have inner : lastVertex f ≠ v := fun h => hg (Finset.mem_filter.mpr ⟨inF,h⟩)
    have low := shifted_ending_lower F shift v f inF hit inner
    omega
  have count : early.card ≤ s+1+j := by
    simpa using Finset.card_le_card_of_injOn (t := Finset.range (s+1+j)) Fin.val
      (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp (show v ∈ early from hv)).2)
      Fin.val_injective.injOn
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right count _))

/-- Exact Lew budget for the first k columns of the conjugate vertex-degree
partition of a shifted family. -/
theorem shifted_degree_bound {n s : ℕ} (F : Finset (KSub n (s+2))) (shift : Shifted F) (k : ℕ) :
    ∑ j ∈ Finset.range k, (Finset.univ.filter fun v => j < (through F v).card).card ≤
      F.card + (s+1)*k + k.choose 2 := by
  classical
  have bound := Finset.sum_le_sum (s := Finset.range k) (fun j _ => shifted_column F shift j)
  rw [Finset.sum_add_distrib] at bound
  have triangle : ∑ j ∈ Finset.range k, (s+1+j) = (s+1)*k + k.choose 2 := by
    clear bound
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Nat.choose_succ_succ, Nat.choose_one_right]; ac_rfl
  have total : ∑ j ∈ Finset.range k, (Finset.univ.filter fun v => j < (endingAt F v).card).card ≤ F.card := by
    simp_rw [Finset.card_filter (fun v => _ < (endingAt F v).card)]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ v, (endingAt F v).card := by
           apply Finset.sum_le_sum
           intro v _
           rw [← Finset.card_filter]
           simpa using Finset.card_le_card (t := Finset.range (endingAt F v).card)
             (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
         _ = F.card := by
           simpa [endingAt] using Finset.sum_card_fiberwise_eq_card_filter F Finset.univ lastVertex
  omega

/-- Exact deletion/link matrix for a near-cone (hence for a shifted family
at its least vertex). D is the boundary of the link, B is the boundary of
the deletion in link coordinates. Orient the two ridge blocks consistently. -/
theorem nearCone_charpoly {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq κ] [DecidableEq η] (D : Matrix ι κ ℝ) (B : Matrix κ η ℝ)
    (chain : D * B = 0) :
    let J := Matrix.fromBlocks D (0 : Matrix ι η ℝ) (1 : Matrix κ κ ℝ) B
    (Jᵀ * J).charpoly = Polynomial.X ^ Fintype.card η *
      ((1 : Matrix κ κ ℝ) + Dᵀ * D + B * Bᵀ).charpoly := by
  let P := Matrix.fromRows D (1 : Matrix κ κ ℝ)
  let Q := Matrix.fromCols (1 : Matrix κ κ ℝ) B
  have fac : Matrix.fromBlocks D (0 : Matrix ι η ℝ) 1 B = P * Q := by
    simp [P, Q, chain]
  have pp : Pᵀ * P = Dᵀ * D + 1 := by
    simp [P, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  have qq : Q * Qᵀ = 1 + B * Bᵀ := by
    simp [Q, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have ortho : Dᵀ * D * (B * Bᵀ) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Dᵀ D B, chain, Matrix.mul_zero, Matrix.zero_mul]
  dsimp only
  rw [fac, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Qᵀ Pᵀ P, pp,
    Matrix.charpoly_mul_comm_of_le _ Q (by simp), ← Matrix.mul_assoc, qq,
    Matrix.charpoly_mul_comm, Matrix.add_mul, Matrix.mul_add, ortho]
  simp [Fintype.card_sum, add_comm, add_left_comm]

/-- The link of vertex zero in a shifted family contains the whole boundary
of its deletion. The completed facet uses the same signed-model vertex labels. -/
theorem shifted_apex_completion {n d : ℕ} (F : Finset (KSub (n+1) (d+1)))
    (shift : Shifted F) (f : KSub (n+1) (d+1)) (hf : f ∈ F) (off : 0 ∉ f.val) (v : Fin (n+1)) (hit : v ∈ f.val) :
    ∃ g ∈ F, g.val = insert 0 (f.val.erase v) := by
  obtain ⟨j,hj⟩ := (f.val.range_orderEmbOfFin f.property).ge hit
  let e := vertices f
  let a : Fin (d+1) → Fin (n+1) := Fin.cons (α := fun _ => Fin (n+1)) 0 (fun i => e (j.succAbove i))
  have mono : StrictMono a := Fin.strictMono_cons.mpr ⟨fun i =>
    lt_of_le_of_ne (Fin.zero_le _) (fun h => off (h ▸ f.val.orderEmbOfFin_mem f.property _)),
    e.strictMono.comp (Fin.strictMono_succAbove j)⟩
  let g : KSub (n+1) (d+1) := ⟨Finset.univ.image a, by simp [Finset.card_image_of_injective _ mono.injective]⟩
  have sorted : a = vertices g := Finset.orderEmbOfFin_unique g.property
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) mono
  refine ⟨g, shift f hf g ?_, ?_⟩
  · rw [← sorted]
    intro i
    refine Fin.cases (Fin.zero_le _) (fun p => ?_) i
    apply e.monotone (a := j.succAbove p) (b := p.succ)
    simp only [Fin.succAbove]
    split
    · exact Fin.castSucc_lt_succ.le
    · exact le_rfl
  · ext x
    change x ∈ Finset.univ.image a ↔ _
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine Fin.cases (by simp [a]) (fun p => ?_) i
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, f.val.orderEmbOfFin_mem _ _⟩)
      change e (j.succAbove p) ≠ v
      rw [← hj]
      exact e.injective.ne (Fin.succAbove_ne j p)
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | rest
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      obtain ⟨hne,hin⟩ := Finset.mem_erase.mp rest
      obtain ⟨i,hi⟩ := (f.val.range_orderEmbOfFin f.property).ge hin
      have ij : i ≠ j := by rintro rfl; exact hne (hi ▸ hj)
      obtain ⟨p,hp⟩ : i ∈ Set.range j.succAbove := by simpa [Fin.range_succAbove] using ij
      exact Finset.mem_image.mpr ⟨p.succ, Finset.mem_univ _, by simpa [a, hp, e] using hi⟩

/-- `Bmat n r * Bmat n (r + 1) = 0` for all `r : ℕ`. -/
theorem boundary_squared_zero (n r : ℕ) :
    Bmat n r * Bmat n (r + 1) = 0 := by
  ext f t
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hsub : f.1 ⊆ t.1
  · have hcard : (t.1 \ f.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, t.2, f.2]; omega
    obtain ⟨u, v, huv, hsdiff⟩ := Finset.card_eq_two.1 hcard
    have hu_sdiff : u ∈ t.1 \ f.1 := by rw [hsdiff]; simp
    have hv_sdiff : v ∈ t.1 \ f.1 := by rw [hsdiff]; simp
    have hu_t : u ∈ t.1 := (Finset.mem_sdiff.1 hu_sdiff).1
    have hv_t : v ∈ t.1 := (Finset.mem_sdiff.1 hv_sdiff).1
    have hu_nf : u ∉ f.1 := (Finset.mem_sdiff.1 hu_sdiff).2
    have hv_nf : v ∉ f.1 := (Finset.mem_sdiff.1 hv_sdiff).2
    let eu : KSub n (r + 1) := ⟨t.1.erase u, by rw [Finset.card_erase_of_mem hu_t, t.2]; omega⟩
    let ev : KSub n (r + 1) := ⟨t.1.erase v, by rw [Finset.card_erase_of_mem hv_t, t.2]; omega⟩
    have heu_ne : eu ≠ ev := fun h => huv (erase_eq_iff_unique hu_t hv_t (congrArg Subtype.val h))
    have hfu : eu.1.erase v = f.1 := by
      ext x; simp only [eu, Finset.mem_erase]
      constructor
      · rintro ⟨hxv, hxu, hxt⟩
        by_contra hxf
        have hxs : x ∈ t.1 \ f.1 := Finset.mem_sdiff.2 ⟨hxt, hxf⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl <;> contradiction
      · intro hxf
        refine ⟨?_, ?_, hsub hxf⟩
        · rintro rfl; exact hv_nf hxf
        · rintro rfl; exact hu_nf hxf
    have hfv : ev.1.erase u = f.1 := by
      ext x; simp only [ev, Finset.mem_erase]
      constructor
      · rintro ⟨hxu, hxv, hxt⟩
        by_contra hxf
        have hxs : x ∈ t.1 \ f.1 := Finset.mem_sdiff.2 ⟨hxt, hxf⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl <;> contradiction
      · intro hxf
        refine ⟨?_, ?_, hsub hxf⟩
        · rintro rfl; exact hu_nf hxf
        · rintro rfl; exact hv_nf hxf
    have hterm : ∀ e : KSub n (r + 1), Bmat n r f e * Bmat n (r + 1) e t =
        if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t
        else if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0 := by
      intro e
      by_cases h1 : e = eu
      · subst h1; simp
      · rw [if_neg h1]
        by_cases h2 : e = ev
        · subst h2; simp
        · rw [if_neg h2]
          by_cases hfe : f.1 ⊆ e.1
          · by_cases het : e.1 ⊆ t.1
            · obtain ⟨w, hw_t, hwe⟩ := exists_erase_of_subset e t het
              have hw_nf : w ∉ f.1 := fun h => (Finset.notMem_erase w t.1) (hwe.symm ▸ hfe h)
              have hw_sdiff : w ∈ t.1 \ f.1 := Finset.mem_sdiff.2 ⟨hw_t, hw_nf⟩
              rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hw_sdiff
              rcases hw_sdiff with rfl | rfl
              · exact absurd (Subtype.ext hwe.symm) h1
              · exact absurd (Subtype.ext hwe.symm) h2
            · rw [Bmat_eq_zero_of_not_sub e t het, mul_zero]
          · rw [Bmat_eq_zero_of_not_sub f e hfe, zero_mul]
    rw [Finset.sum_congr rfl fun e _ => hterm e]
    have hsum2 : ∑ e : KSub n (r + 1), (if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t
        else if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0) =
        Bmat n r f eu * Bmat n (r + 1) eu t + Bmat n r f ev * Bmat n (r + 1) ev t := by
      have hsplit : ∀ e : KSub n (r + 1),
          (if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t
           else if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0) =
          (if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t else 0) +
          (if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0) := by
        intro e; by_cases h1 : e = eu
        · subst h1; simp [heu_ne]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum2]
    have hv_eu : v ∈ eu.1 := Finset.mem_erase.2 ⟨Ne.symm huv, hv_t⟩
    have hu_ev : u ∈ ev.1 := Finset.mem_erase.2 ⟨huv, hu_t⟩
    rw [Bmat_of_erase t eu u hu_t rfl, Bmat_of_erase t ev v hv_t rfl,
      Bmat_of_erase eu f v hv_eu hfu, Bmat_of_erase ev f u hu_ev hfv]
    exact sign_flip_sum hu_t hv_t huv
  · apply Finset.sum_eq_zero; intro e _
    by_cases hfe : f.1 ⊆ e.1
    · have het : ¬(e.1 ⊆ t.1) := fun h => hsub (hfe.trans h)
      rw [Bmat_eq_zero_of_not_sub e t het, mul_zero]
    · rw [Bmat_eq_zero_of_not_sub f e hfe, zero_mul]

/-- Add the least vertex to an off-apex facet as a formal coface in the
ambient simplex. Its coefficient at the original facet is +1. -/
def apexCoface {n r : ℕ} (f : KSub (n+1) (r+1)) (off : 0 ∉ f.val) : KSub (n+1) (r+2) :=
  ⟨insert 0 f.val, by rw [Finset.card_insert_of_notMem off, f.property]⟩

def apexCoefficients {n r : ℕ} (F : Finset (KSub (n+1) (r+1))) :
    Matrix (through F 0) F ℝ := fun a f =>
  if off : 0 ∉ f.val.val then -Bmat _ (r+1) a.val (apexCoface f.val off)
  else if a.val = f.val then 1 else 0

/-- Factor the signed boundary through the facets at the apex. The argument
uses the simplex boundary squared identity on each off-apex facet. -/
theorem shifted_boundary_factor {n r : ℕ} (F : Finset (KSub (n+1) (r+1))) (shift : Shifted F) :
    boundary F = boundary (through F 0) * apexCoefficients F := by
  classical
  ext e f
  let A := through F 0
  rw [Matrix.mul_apply]
  by_cases off : 0 ∉ f.val.val
  · let t := apexCoface f.val off
    let term (a : KSub (n+1) (r+1)) := Bmat _ r e a * Bmat _ (r+1) a t
    have co : Bmat _ (r+1) f.val t = 1 := by
      rw [Bmat_of_erase t f.val 0 (Finset.mem_insert_self ..) (by simp [t, apexCoface, off])]
      simp [posIn]
    have full : ∑ a, term a = 0 :=
      congrFun (congrFun (boundary_squared_zero (n+1) r) e) t
    have inside : A ⊆ Finset.univ.erase f.val := by
      intro a ha
      apply Finset.mem_erase.mpr
      exact ⟨fun h => off (h ▸ (Finset.mem_filter.mp ha).2), Finset.mem_univ _⟩
    have eqsum : ∑ a ∈ A, term a = ∑ a ∈ Finset.univ.erase f.val, term a := by
      apply Finset.sum_subset inside
      intro a ha hn
      have ne := Finset.ne_of_mem_erase ha
      suffices ¬a.val ⊆ t.val by simp [term, Bmat_eq_zero_of_not_sub a t this]
      intro sub
      obtain ⟨v,hv,ev⟩ := exists_erase_of_subset a t sub
      have nz : v ≠ 0 := by
        rintro rfl
        apply ne
        exact Subtype.ext (by simpa [t, apexCoface, off] using ev.symm)
      have hit : v ∈ f.val.val := (Finset.mem_insert.mp hv).resolve_left nz
      obtain ⟨g,hg,eg⟩ := shifted_apex_completion F shift f.val f.property off v hit
      have ae : a = g := Subtype.ext (by rw [← ev, eg]; exact Finset.erase_insert_of_ne nz.symm)
      apply hn
      exact Finset.mem_filter.mpr ⟨ae ▸ hg, by rw [ae, eg]; exact Finset.mem_insert_self ..⟩
    rw [← Finset.add_sum_erase _ term (Finset.mem_univ f.val), ← eqsum] at full
    change Bmat _ r e f.val * Bmat _ (r+1) f.val t + _ = 0 at full
    rw [co, mul_one] at full
    change Bmat _ r e f.val = ∑ a : A, Bmat _ r e a.val * apexCoefficients F a f
    simp only [apexCoefficients, dif_pos off, mul_neg, Finset.sum_neg_distrib]
    change _ = -(∑ a : A, term a.val)
    rw [Finset.sum_coe_sort]
    linarith
  · have mem : f.val ∈ A := Finset.mem_filter.mpr ⟨f.property, not_not.mp off⟩
    let a₀ : A := ⟨f.val,mem⟩
    change Bmat _ r e f.val = ∑ a : A, Bmat _ r e a.val * apexCoefficients F a f
    simp only [apexCoefficients, dif_neg off]
    change Bmat _ r e f.val = ∑ a : A, Bmat _ r e a.val * (if a.val = a₀.val then 1 else 0)
    simp only [Subtype.coe_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl

open Matrix Polynomial in
/-- Exact spectral compression of a shifted family's actual facet Gram to
the apex-degree matrix. The power of X gives the padding multiplicity. -/
theorem shifted_apex_charpoly {n r : ℕ} (F : Finset (KSub (n+1) (r+1))) (shift : Shifted F) :
    let Q := apexCoefficients F
    (gram F).charpoly = X^(F.card - (through F 0).card) *
      (Q * Qᵀ * gram (through F 0)).charpoly := by
  dsimp only
  let Q := apexCoefficients F
  let P := boundary (through F 0)
  have card : Fintype.card (through F 0) ≤ Fintype.card F := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact Finset.card_filter_le F _
  unfold LewScissorsAndBookCovers.gram
  rw [shifted_boundary_factor F shift]
  change ((P*Q)ᵀ * (P*Q)).charpoly = _ * (Q * Qᵀ * (Pᵀ * P)).charpoly
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Qᵀ Pᵀ P,
    charpoly_mul_comm_of_le _ Q card, ← Matrix.mul_assoc Q Qᵀ]
  simp

open Matrix Polynomial in
/-- Denominator-free deletion/link recursion, including all zero modes.
The two factors are precisely the facet Grams of the smaller boundaries. -/
theorem shifted_block_recursion {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq η] (D : Matrix ι κ ℝ) (B : Matrix κ η ℝ)
    (chain : D * B = 0) :
    let J := fromBlocks D (0 : Matrix ι η ℝ) (1 : Matrix κ κ ℝ) B
    (X-1)^Fintype.card η * (Jᵀ * J).charpoly =
      X^Fintype.card η * ((Dᵀ * D).charpoly.comp (X-1) * (Bᵀ * B).charpoly.comp (X-1)) := by
  let W := fromRows D Bᵀ
  let T := Dᵀ * D + B * Bᵀ
  have wt : Wᵀ * W = T := by
    simp [W, T, transpose_fromRows, fromCols_mul_fromRows]
  have wwt : W * Wᵀ = fromBlocks (D * Dᵀ) 0 0 (Bᵀ * B) := by
    have orth : Bᵀ * Dᵀ = 0 := by rw [← transpose_mul, chain, transpose_zero]
    simp [W, transpose_fromRows, chain, orth]
  have h := charpoly_mul_comm' W Wᵀ
  rw [wt, wwt, charpoly_fromBlocks_zero₁₂, Fintype.card_sum, pow_add,
    ← mul_assoc, charpoly_mul_comm' D Dᵀ, mul_assoc, mul_assoc] at h
  have ht : (X : ℝ[X])^Fintype.card η * T.charpoly = (Dᵀ * D).charpoly * (Bᵀ * B).charpoly :=
    (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h).symm
  have shifted := congrArg (fun p : ℝ[X] => p.comp (X-1)) ht
  simp only [mul_comp, pow_comp, X_comp] at shifted
  have transl := charpoly_sub_scalar T (-1)
  have plus : T - scalar κ (-1) = 1 + Dᵀ * D + B * Bᵀ := by
    rw [map_neg, map_one, sub_neg_eq_add]
    dsimp only [T]
    abel
  rw [plus] at transl
  simp only [map_neg, map_one, ← sub_eq_add_neg] at transl
  dsimp only
  rw [nearCone_charpoly D B chain, transl, ← shifted]
  ring

/-- Spectral transfer at one index. The spectrum identification of
Duval–Reiner is an explicit input in the signed Laplacian model. -/
theorem shifted_spectral_reduction {n s : ℕ} (F : Finset (KSub n (s+2)))
    (shift : Shifted F) (k : ℕ)
    (columns : sumTopEigs F k = (∑ j ∈ Finset.range k,
      (Finset.univ.filter fun v => j < (through F v).card).card : ℕ)) :
    sumTopEigs F k ≤ F.card + ((s+1 : ℕ) : ℝ)*k + (k.choose 2 : ℕ) := by
  rw [columns]
  exact_mod_cast shifted_degree_bound F shift k

/-- Conjugate vertex-degree entry, using a zero-based column label. -/
def degreeColumn {n r : ℕ} (F : Finset (KSub n (r+1))) (j : ℕ) : ℝ :=
  (Finset.univ.filter fun v => j < (through F v).card).card

/-- A polynomial certificate for a shifted input suffices for *all* ranks.
The root comparison accounts for repeated roots and zero padding. -/
theorem shifted_charpoly_reduction {n s : ℕ} (F : Finset (KSub n (s+2)))
    (shift : Shifted F) (factorization : (gram F).charpoly =
      ∏ j : Fin (Fintype.card F), (Polynomial.X - Polynomial.C (degreeColumn F j.val))) (k : ℕ) :
    sumTopEigs F k ≤ F.card + ((s+1 : ℕ) : ℝ)*k + (k.choose 2 : ℕ) := by
  let f (i : Fin (Fintype.card F)) := degreeColumn F i.val
  have desc : Antitone f := by
    intro i j hij
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hij (Finset.mem_filter.mp hv).2⟩
  have roots : (List.ofFn (gram_psd F).1.eigenvalues₀ : Multiset ℝ) =
      (List.ofFn f : Multiset ℝ) := by
    calc _ = (gram F).charpoly.roots := by
           rw [(gram_psd F).1.roots_charpoly_eq_eigenvalues₀, Fin.univ_val_map]; rfl
         _ = _ := by
           rw [factorization, Polynomial.roots_prod]
           · simp [f, Fin.univ_val_map]
           · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have eq := List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp roots).eq_of_pairwise'
    (r := (· ≥ ·)) (gram_psd F).1.eigenvalues₀_antitone.sortedGE_ofFn.pairwise
    desc.sortedGE_ofFn.pairwise)
  have prefixBound : sumTopEigs F k ≤ ∑ j ∈ Finset.range k, degreeColumn F j := by
    rw [sum_gram, eq, Finset.sum_filter]
    calc _ = ∑ i ∈ Finset.range (Fintype.card F), if i < k then degreeColumn F i else 0 :=
           Fin.sum_univ_eq_sum_range _ _
         _ = ∑ i ∈ (Finset.range (Fintype.card F)).filter (· < k), degreeColumn F i := by
           rw [Finset.sum_filter]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
           (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
           (fun _ _ _ => Nat.cast_nonneg _)
  apply prefixBound.trans
  unfold degreeColumn
  exact_mod_cast shifted_degree_bound F shift k

end LewLab
