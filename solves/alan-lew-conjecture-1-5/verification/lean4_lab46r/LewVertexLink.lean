import LewUniversalCutoff
import LewDeletion
import LewFacetDeletion
import LewRelabel

open LewScissorsAndBookCovers LewLab LewLab9 LewLab11
open Matrix hiding gram
namespace LewLab46

private theorem apex_notMem {n d : ℕ} (v : Fin (n+1)) (t : KSub n d) :
    v ∉ (mapSimplex v.succAboveOrderEmb d t).val := by
  intro hv
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hv
  exact Fin.succAbove_ne v x hx

/-- Insert an apex at any position in the ordered ground set. -/
def coneFace {n : ℕ} (v : Fin (n+1)) (d : ℕ) : KSub n d ↪ KSub (n+1) (d+1) where
  toFun t := ⟨insert v (mapSimplex v.succAboveOrderEmb d t).val, by
    rw [Finset.card_insert_of_notMem (apex_notMem v t), (mapSimplex v.succAboveOrderEmb d t).property]⟩
  inj' := by
    intro a b h
    have eq := congrArg (fun t : KSub (n+1) (d+1) => t.val.erase v) h
    change (insert v (mapSimplex v.succAboveOrderEmb d a).val).erase v =
      (insert v (mapSimplex v.succAboveOrderEmb d b).val).erase v at eq
    simp only [Finset.erase_insert (apex_notMem v _)] at eq
    exact (mapSimplex v.succAboveOrderEmb d).injective (Subtype.ext eq)

def coneFamily {n d : ℕ} (v : Fin (n+1)) (F : Finset (KSub n d)) :=
  F.map (coneFace v d)

theorem cone_card {n d : ℕ} (v : Fin (n+1)) (F : Finset (KSub n d)) :
    (coneFamily v F).card = F.card := Finset.card_map ..

/-- Complementing a coned face simply embeds its original complement away from the apex. -/
private theorem dual_cone {n r s : ℕ} (h : r+1+(s+1)=n) (v : Fin (n+1))
    (F : Finset (KSub n (r+1))) :
    dualFamily (r := r+1) (s := s) (by omega) (coneFamily v F) =
      (dualFamily h F).map (mapSimplex v.succAboveOrderEmb _) := by
  unfold dualFamily coneFamily
  simp only [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro t
  apply Subtype.ext
  change (insert v (t.val.map v.succAboveOrderEmb.toEmbedding))ᶜ =
    t.valᶜ.map v.succAboveOrderEmb.toEmbedding
  ext x
  by_cases hx : x = v
  · subst x
    simp only [Finset.mem_compl, Finset.mem_insert_self, not_true_eq_false, false_iff]
    intro mem
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp mem
    exact Fin.succAbove_ne v y hy
  · obtain ⟨y, rfl⟩ : x ∈ Set.range v.succAboveOrderEmb := by
      rwa [Fin.range_succAboveOrderEmb]
    simp only [Finset.mem_compl, Finset.mem_insert, hx, false_or]
    let e := v.succAboveOrderEmb.toEmbedding
    change (e y ∉ t.val.map e) ↔ e y ∈ t.valᶜ.map e
    simp only [Finset.mem_map', Finset.mem_compl]

/-- Coning adds one to each facet-space eigenvalue. Padding the ridge
spectrum with zeros therefore adds exactly min(k, number of facets) to its top sum. -/
theorem cone_top_sum {n r : ℕ} (v : Fin (n+1)) (F : Finset (KSub n (r+1))) (k : ℕ) :
    sumTopEigs (coneFamily v F) k = sumTopEigs F k + (min k F.card : ℕ) := by
  by_cases sat : F.card ≤ k
  · rw [saturated _ ((cone_card v F).trans_le sat), saturated F sat,
      min_eq_right sat, cone_card, Nat.cast_add, Nat.cast_one]
    ring
  rw [min_eq_left (by omega : k ≤ F.card)]
  by_cases room : r+1 < n
  · let s := n-(r+2)
    have h : r+1+(s+1)=n := by dsimp [s]; omega
    have hc : (r+1)+1+(s+1)=n+1 := by omega
    rw [dual_top_sum hc _ (by rw [cone_card]; omega), dual_cone h, mapped_sum,
      dual_top_sum h F (by omega), cone_card, Nat.cast_add, Nat.cast_one]
    ring
  · have small : F.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a _ b _
      have full (t : KSub n (r+1)) : t.val = Finset.univ :=
        t.val.eq_univ_of_card (by rw [t.property, Fintype.card_fin]
                                  have le := Finset.card_le_univ t.val
                                  simp only [t.property, Fintype.card_fin] at le
                                  omega)
      exact Subtype.ext ((full a).trans (full b).symm)
    obtain rfl : k = 0 := by omega
    simp [sumTopEigs]

/-- The Lew inequality is invariant under adjoining a common vertex at every padded rank. -/
theorem cone_budget_iff {n r : ℕ} (v : Fin (n+1)) (F : Finset (KSub n (r+1))) (k : ℕ) :
    WithinBudget (coneFamily v F) k ↔ WithinBudget F k := by
  by_cases hk : F.card ≤ k
  · exact iff_of_true (saturated_bound _ ((cone_card v F).trans_le hk)).2 (saturated_bound F hk).2
  unfold WithinBudget
  rw [cone_top_sum, cone_card, min_eq_left (by omega : k ≤ F.card), Nat.cast_add_one]
  constructor <;> intro h <;> linarith

/-- The link on the ordered ground set with the chosen label removed. -/
noncomputable def reducedLink {n d : ℕ} (F : Finset (KSub (n+1) (d+1))) (v : Fin (n+1)) :
    Finset (KSub n d) := F.preimage (coneFace v d) (coneFace v d).injective.injOn

theorem cone_reducedLink {n d : ℕ} (F : Finset (KSub (n+1) (d+1))) (v : Fin (n+1)) :
    coneFamily v (reducedLink F v) = through F v := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp ha, Finset.mem_insert_self ..⟩
  · intro ht
    obtain ⟨hf, hv⟩ := Finset.mem_filter.mp ht
    let u := removeVertex t hv
    obtain ⟨a, ha⟩ := exists_preimage_simplex v.succAboveOrderEmb u (by
      intro x hx
      rw [Fin.range_succAboveOrderEmb]
      exact (Finset.mem_erase.mp hx).1)
    have eq : coneFace v d a = t := Subtype.ext (calc
      insert v (mapSimplex v.succAboveOrderEmb d a).val = insert v u.val := by rw [ha]
      _ = t.val := Finset.insert_erase hv)
    exact Finset.mem_map.mpr ⟨a, Finset.mem_preimage.mpr (eq ▸ hf), eq⟩

theorem mapped_reducedLink {n r : ℕ} (F : Finset (KSub (n+1) (r+2))) (v : Fin (n+1)) :
    (reducedLink F v).map (mapSimplex v.succAboveOrderEmb _) = vertexLink F v := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    let f := coneFace v (r+1) a
    have hf : f ∈ F := Finset.mem_preimage.mp ha
    have hv : v ∈ f.val := Finset.mem_insert_self ..
    refine Finset.mem_map.mpr ⟨⟨⟨f,hf⟩,hv⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    exact Finset.erase_insert (apex_notMem v a)
  · intro ht
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp ht
    have hs : f.val.val ∈ through F v := Finset.mem_filter.mpr ⟨f.val.property, f.property⟩
    rw [← cone_reducedLink] at hs
    obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp hs
    refine Finset.mem_map.mpr ⟨a, ha, Subtype.ext ?_⟩
    change _ = f.val.val.val.erase v
    rw [← eq]
    exact (Finset.erase_insert (apex_notMem v a)).symm

/-- Exact spectral contribution of the incident facets, in terms of the native vertex link. -/
theorem star_top_sum {n r : ℕ} (F : Finset (KSub (n+1) (r+2))) (v : Fin (n+1)) (k : ℕ) :
    sumTopEigs (through F v) k = sumTopEigs (vertexLink F v) k +
      (min k (through F v).card : ℕ) := by
  rw [← cone_reducedLink, cone_top_sum, cone_card, ← mapped_reducedLink, mapped_sum]

/-- The link and the exterior both enter the vertex recursion at the same requested rank. -/
theorem vertex_link_step {n r : ℕ} (F : Finset (KSub (n+1) (r+2))) (v : Fin (n+1)) (k : ℕ) :
    sumTopEigs F k ≤ sumTopEigs (vertexLink F v) k + (min k (through F v).card : ℕ) +
      sumTopEigs (F.filter fun t => v ∉ t.val) k := by
  have h := subfamily_sum_bound F (through F v) (Finset.filter_subset ..) k
  have eq : F \ through F v = F.filter fun t => v ∉ t.val := by
    ext t
    simp only [through, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rwa [eq, star_top_sum] at h

/-- Stripping a common apex preserves the budget and lowers both dimension and ambient order. -/
theorem common_vertex_iff {n r : ℕ} (F : Finset (KSub (n+1) (r+2))) (v : Fin (n+1))
    (common : ∀ f ∈ F, v ∈ f.val) (k : ℕ) : WithinBudget F k ↔ WithinBudget (reducedLink F v) k := by
  have eq : coneFamily v (reducedLink F v) = F :=
    (cone_reducedLink F v).trans (Finset.filter_true_of_mem common)
  simpa only [eq] using cone_budget_iff v (reducedLink F v) k

/-- If only one facet avoids the apex, its degree into the star determines
when the two adjacent link ranks pay for reinserting it. -/
theorem one_exterior_link_step {n r j : ℕ} (F : Finset (KSub (n+1) (r+2)))
    (v : Fin (n+1)) (t : F) (exterior : F.filter (fun f => v ∉ f.val) = {t.val})
    (degree : (neighbors (through F v) t.val).card ≤ j)
    (below : WithinBudget (reducedLink F v) j) (same : WithinBudget (reducedLink F v) (j+1)) :
    WithinBudget F (j+1) := by
  have outside : t.val ∈ F.filter (fun f => v ∉ f.val) := exterior ▸ Finset.mem_singleton_self _
  have eq : F.erase t.val = through F v := by
    ext f
    simp only [through, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ne,hf⟩
      refine ⟨hf,?_⟩
      by_contra hv
      have out : f ∈ F.filter (fun g => v ∉ g.val) := Finset.mem_filter.mpr ⟨hf,hv⟩
      rw [exterior,Finset.mem_singleton] at out
      exact ne out
    · rintro ⟨hf,hv⟩
      exact ⟨fun h => (Finset.mem_filter.mp outside).2 (h ▸ hv), hf⟩
  apply LewLab21.add_low_degree F t
  · simpa only [eq] using degree
  · rw [eq, ← cone_reducedLink, cone_budget_iff]
    exact below
  · rw [eq, ← cone_reducedLink, cone_budget_iff]
    exact same

/-- At fixed codimension and rank, it suffices to check a base dimension and the
higher-dimensional families in which each vertex is missed by some facet. -/
theorem vertex_link_induction {n r k : ℕ}
    (base : ∀ F : Finset (KSub n (r+1)), WithinBudget F k)
    (coreless : ∀ j (F : Finset (KSub (n+j+1) (r+j+2))),
      (∀ v, ∃ f ∈ F, v ∉ f.val) → WithinBudget F k) :
    ∀ j (F : Finset (KSub (n+j) (r+j+1))), WithinBudget F k := by
  intro j
  induction j with
  | zero => exact base
  | succ j ih =>
    intro F
    by_cases apex : ∃ v, ∀ f ∈ F, v ∈ f.val
    · obtain ⟨v,hv⟩ := apex
      exact (common_vertex_iff F v hv k).mpr (ih (reducedLink F v))
    · apply coreless j F
      intro v
      by_contra! all
      exact apex ⟨v,all⟩

/-- A failure in any fixed dimension can be lifted any number of dimensions,
keeping its codimension, facet count and requested rank. -/
theorem iterated_cone {n r : ℕ} (F : Finset (KSub n (r+1))) (j : ℕ) :
    ∃ H : Finset (KSub (n+j) (r+j+1)), H.card = F.card ∧
      ∀ k, sumTopEigs H k = sumTopEigs F k + (j : ℝ) * (min k F.card : ℕ) ∧
        (WithinBudget H k ↔ WithinBudget F k) := by
  induction j with
  | zero => exact ⟨F, rfl, fun k => by simp⟩
  | succ j ih =>
    obtain ⟨H,hcard,hs⟩ := ih
    let v := Fin.last (n+j)
    refine ⟨coneFamily v H, (cone_card v H).trans hcard, fun k => ⟨?_, ?_⟩⟩
    · rw [cone_top_sum, (hs k).1, hcard, Nat.cast_add_one]
      ring
    · exact (cone_budget_iff v H k).trans (hs k).2

/-- Columns of the link boundary, signed in the orientation of the original
facet and padded by zero for facets outside the star. -/
private noncomputable def linkColumns {n r : ℕ} (F : Finset (KSub n (r+2))) (v : Fin n) :
    Matrix (KSub n r) F ℝ := fun a f =>
  if hv : v ∈ f.val.val then Bmat n r a (removeVertex f.val hv) * apexSign v f.val else 0

private theorem linkColumns_laplacian {n r : ℕ} (F : Finset (KSub n (r+2))) (v : Fin n) :
    linkColumns F v * (linkColumns F v)ᵀ = lapSimp (vertexLink F v) := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  simp only [linkColumns, Matrix.transpose_apply, lapSimp, vertexLink, Finset.sum_map]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun f : F => v ∈ f.val.val)]
  simp only [dif_neg (Subtype.property (_ : Deletion F v)), zero_mul, Finset.sum_const_zero, add_zero,
    dif_pos (Subtype.property (_ : Star F v))]
  apply Finset.sum_congr rfl
  intro f _
  change _ = Bmat n r a (removeVertex f.val.val f.property) * Bmat n r b (removeVertex f.val.val f.property)
  linear_combination (Bmat n r a (removeVertex f.val.val f.property) *
    Bmat n r b (removeVertex f.val.val f.property)) * apexSign_square v f.val.val

private theorem linkColumns_at_spoke {n r : ℕ} (F : Finset (KSub n (r+2))) (v : Fin n)
    (e : KSub n (r+1)) (he : v ∈ e.val) (f : F) :
    linkColumns F v (removeVertex e he) f = -(apexSign v e * Bmat n (r+1) e f.val) := by
  by_cases hf : v ∈ f.val.val
  · simp only [linkColumns, dif_pos hf]
    linear_combination (apexSign v f.val) * spoke_incidence v ⟨e,he⟩ ⟨f.val,hf⟩ -
      (apexSign v e * Bmat n (r+1) e f.val) * apexSign_square v f.val
  · simp [linkColumns, hf, Bmat_eq_zero_of_not_sub e f.val (fun h => hf (h he))]

private theorem linkColumns_gram_entry {n r : ℕ} (F : Finset (KSub n (r+2))) (v : Fin n) (i j : F) :
    ((linkColumns F v)ᵀ * linkColumns F v) i j =
      ∑ e : KSub n (r+1) with v ∈ e.val, Bmat n (r+1) e i.val * Bmat n (r+1) e j.val := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  let rows := Finset.univ.filter (fun a : KSub n r => v ∉ a.val)
  have zero (a : KSub n r) (ha : v ∈ a.val) : linkColumns F v a i = 0 := by
    unfold linkColumns
    split
    next hv =>
      rw [Bmat_eq_zero_of_not_sub a _ (fun h => (Finset.notMem_erase _ _) (h ha)), zero_mul]
    next => rfl
  rw [← Finset.sum_subset (Finset.subset_univ rows) (by
    intro a _ outside
    have hv : v ∈ a.val := by simpa [rows] using outside
    rw [zero a hv, zero_mul])]
  symm
  apply Finset.sum_bij (fun e he => removeVertex e (Finset.mem_filter.mp he).2)
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase v e.val⟩
  · intro e he e' he' h
    apply Subtype.ext
    have eq := congrArg (fun a : KSub n r => insert v a.val) h
    simpa only [removeVertex, Finset.insert_erase (Finset.mem_filter.mp he).2,
      Finset.insert_erase (Finset.mem_filter.mp he').2] using eq
  · intro a ha
    have hv := (Finset.mem_filter.mp ha).2
    let e : KSub n (r+1) := ⟨insert v a.val, by rw [Finset.card_insert_of_notMem hv, a.property]⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self ..⟩,
      Subtype.ext (Finset.erase_insert hv)⟩
  · intro e he
    rw [linkColumns_at_spoke, linkColumns_at_spoke]
    linear_combination -(Bmat n (r+1) e i.val * Bmat n (r+1) e j.val) * apexSign_square v e

/-- Each ridge row occurs in the links of exactly its r+1 vertices. -/
private theorem sum_link_grams {n r : ℕ} (F : Finset (KSub n (r+2))) :
    ∑ v : Fin n, (linkColumns F v)ᵀ * linkColumns F v = ((r+1 : ℕ) : ℝ) • gram F := by
  classical
  ext i j
  simp only [Matrix.sum_apply, linkColumns_gram_entry, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Matrix.smul_apply, smul_eq_mul]
  change _ = ((r+1 : ℕ) : ℝ) * ∑ e : KSub n (r+1), Bmat n _ e i.val * Bmat n _ e j.val
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter]
  simp [e.property]

/-- Vertex-link induction for arbitrary families. Any rank-k upper bounds on the
individual links can be summed and divided by the number of vertices in a ridge. -/
theorem vertex_link_sum {n r : ℕ} (F : Finset (KSub n (r+2))) (k : ℕ) :
    ((r+1 : ℕ) : ℝ) * sumTopEigs F k ≤ ∑ v : Fin n, sumTopEigs (vertexLink F v) k := by
  obtain ⟨P,hp,hc,tr,_,att⟩ := topSum_attained (gram_psd F).1 k
  rw [gram_kyfan] at att
  have each (v : Fin n) := contraction_topSum
    (Matrix.posSemidef_conjTranspose_mul_self (linkColumns F v)) k hp hc tr
  have bound (v : Fin n) :
      (((linkColumns F v)ᵀ * linkColumns F v) * P).trace ≤ sumTopEigs (vertexLink F v) k := by
    apply (each v).trans_eq
    exact (gram_topSum_duality (linkColumns F v) k).symm.trans
      ((topSum_congr (linkColumns_laplacian F v) _ (lapSimp_posSemidef _).1 k).trans
        (native_topSum _ k))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)
  rwa [← Matrix.trace_sum, ← Matrix.sum_mul, sum_link_grams, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, att] at h

/-- At the subdiagonal k=c-1 the trimmed moment and simplex cap leave
only the open facet-count window between these quadratic endpoints. -/
theorem subdiagonal_size_ranges {n r c : ℕ} (F : Finset (KSub n (r+1)))
    (dim : n = r+1+c) (hc : 5 ≤ c)
    (sizes : 2*F.card + 3*c ≤ c^2 ∨ (c-1)*(c+4) ≤ 2*F.card) :
    WithinBudget F (c-1) := by
  have pred : c-1+1=c := by omega
  rcases sizes with small | large
  · apply LewLab21.rank_of_trimmed_size F dim hc
    · nlinarith only [small]
    · have step : c-1-1+2=c := by omega
      nlinarith only [small, pred, step, congrArg (c*·) pred, congrArg (c*·) step]
  · apply support_base F Finset.univ (fun _ => Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [dim]
    have pair := choose_two (c-1)
    have price : ((c-1 : ℕ) : ℝ)*(c+4) ≤ 2*F.card := by exact_mod_cast large
    have ge : 1 ≤ c := by omega
    rw [Nat.cast_sub ge, Nat.cast_one] at price pair
    exact_mod_cast (show ((c-1 : ℕ) : ℝ)*(r+1+c) ≤ F.card+r*((c-1 : ℕ) : ℝ)+((c-1).choose 2 : ℝ) by
      rw [Nat.cast_sub ge, Nat.cast_one]
      nlinarith only [pair,price])

/-- The two uncovered endpoint ranks are controlled simultaneously outside this window. -/
theorem subdiagonal_tail {n r c k : ℕ} (F : Finset (KSub n (r+1)))
    (dim : n = r+1+c) (hc : 5 ≤ c) (rank : c-1 ≤ k)
    (sizes : 2*F.card + 3*c ≤ c^2 ∨ c*(c+3) ≤ 2*F.card) : WithinBudget F k := by
  by_cases below : k = c-1
  · subst k
    apply subdiagonal_size_ranges F dim hc
    rcases sizes with h|h
    · exact Or.inl h
    · right
      have back : c-1+1=c := by omega
      nlinarith only [h,back,congrArg (c*·) back]
  by_cases diag : k = c
  · subst k
    apply LewLab21.diagonal_size_ranges F dim hc
    omega
  exact LewLab21.universal_cutoff F (by omega)

/-- Each adjacent triangle meets the root at two vertices. At a root vertex
there are at most s-1 other triangles if all vertex stars have size at most s. -/
private theorem triangle_neighbors_le {n s : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ v, (through F v).card ≤ s) (t : KSub n 3) (ht : t ∈ F) :
    2*(neighbors F t).card ≤ 3*(s-1) := by
  classical
  let N := neighbors F t
  have meet (u) (hu : u ∈ N) : (t.val ∩ u.val).card = 2 := by
    have adj := (Finset.mem_filter.mp hu).2
    have split := Finset.card_sdiff_add_card_inter t.val u.val
    rw [t.property] at split
    omega
  have count (v) (hv : v ∈ t.val) : (N.filter fun u => v ∈ u.val).card ≤ s-1 := by
    have sub : N.filter (fun u => v ∈ u.val) ⊆ (through F v).erase t := by
      intro u hu
      obtain ⟨hu,hv'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hm,adj⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨by rintro rfl; simp at adj, Finset.mem_filter.mpr ⟨hm,hv'⟩⟩
    have h := Finset.card_le_card sub
    have ht' : t ∈ through F v := Finset.mem_filter.mpr ⟨ht,hv⟩
    rw [Finset.card_erase_of_mem ht'] at h
    exact h.trans (Nat.sub_le_sub_right (cap v) 1)
  calc
    2*N.card = ∑ u ∈ N, (t.val ∩ u.val).card := by
      rw [Finset.sum_congr rfl meet]
      simp [Nat.mul_comm]
    _ = ∑ v ∈ t.val, (N.filter fun u => v ∈ u.val).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    _ ≤ ∑ _v ∈ t.val, (s-1) := Finset.sum_le_sum count
    _ = _ := by simp [t.property]

/-- Third triangle rank from a vertex degree cap and the actual facet count. -/
theorem triangle_rank_three_of_star_size {n s : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ v, (through F v).card ≤ s)
    (size : 9*(s-1)*(F.card-3) ≤ 2*F.card^2) : WithinBudget F 3 := by
  by_cases sat : F.card ≤ 3
  · exact (saturated_bound F sat).2
  have contacts := Finset.sum_le_sum (fun t ht => triangle_neighbors_le F cap t ht)
  rw [← Finset.mul_sum, adjacency_sum, Finset.sum_const, smul_eq_mul] at contacts
  have m : (3 : ℝ) ≤ F.card := by exact_mod_cast (show 3 ≤ F.card by omega)
  have h := (Nat.cast_le (α := ℝ)).mpr size
  have e := (Nat.cast_le (α := ℝ)).mpr contacts
  push_cast [Nat.cast_sub (by omega : 3 ≤ F.card)] at h e
  have bound := lew_ridge_moment_criterion F 3
  norm_num [Nat.choose] at bound
  unfold WithinBudget
  norm_num [Nat.choose]
  apply le_trans (bound ?_) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr m),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) F.card)]

/-- With at most four triangles at each vertex the third-rank bound holds
for every facet count and every number of supporting vertices. -/
theorem triangle_rank_three_four_at_vertex {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ v, (through F v).card ≤ 4) : sumTopEigs F 3 ≤ F.card + 9 := by
  have per (t) (ht : t ∈ F) : (neighbors F t).card ≤ 4 := by
    have h := triangle_neighbors_le F cap t ht
    omega
  have pairs := Finset.sum_le_sum per
  rw [adjacency_sum, Finset.sum_const, smul_eq_mul, mul_comm] at pairs
  have bound := LewLab13.rank_from_contacts F (k := 3) (by simpa using pairs)
  norm_num [WithinBudget, Nat.choose] at bound
  linarith

/-- The third-rank triangle bound for families with at most two triangles
per edge, with arbitrary vertex degrees. -/
theorem triangle_rank_three_two_at_edge {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 2) : sumTopEigs F 3 ≤ F.card + 9 := by
  have per (e : KSub n 2) : ridgeDegree F e * (ridgeDegree F e-1) ≤ ridgeDegree F e := by
    calc _ ≤ ridgeDegree F e * 1 := Nat.mul_le_mul_left _ (by have := cap e; omega)
         _ = _ := Nat.mul_one _
  have total : ∑ e : KSub n 2, ridgeDegree F e = F.card * 3 := by
    exact_mod_cast (by simpa using total_degree F :
      ∑ e : KSub n 2, (ridgeDegree F e : ℝ) = F.card * ((2 : ℝ)+1))
  have pairs : twiceRidgePairs F ≤ F.card * 3 := (Finset.sum_le_sum (fun e _ => per e)).trans_eq total
  have bound := LewLab13.rank_from_contacts F (k := 3) (by omega)
  norm_num [WithinBudget, Nat.choose] at bound
  linarith

end LewLab46
