import LewKyFan

open LewScissorsAndBookCovers LewLab
open Matrix hiding gram
namespace LewLab11

def mapSimplex {p n : ℕ} (e : Fin p ↪o Fin n) (d : ℕ) : KSub p d ↪ KSub n d where
  toFun t := ⟨t.val.map e.toEmbedding,by simp [t.property]⟩
  inj' _ _ h := Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

theorem mapped_incidence {p n d} (e : Fin p ↪o Fin n) (a : KSub p d) (t : KSub p (d+1)) :
    Bmat n d (mapSimplex e d a) (mapSimplex e _ t) = Bmat p d a t := by
  have pos (v) : posIn (t.val.map e.toEmbedding) (e v) = posIn t.val v := by
    unfold posIn
    rw [Finset.filter_map]
    simp
  change (∑ w ∈ t.val.map e.toEmbedding, if (t.val.map e.toEmbedding).erase w =
    a.val.map e.toEmbedding then (-1 : ℝ)^posIn (t.val.map e.toEmbedding) w else 0) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.map_erase e.toEmbedding t.val x]
  simp only [Finset.map_inj, RelEmbedding.coe_toEmbedding, pos]

theorem exists_preimage_simplex {p n d} (e : Fin p ↪o Fin n) (t : KSub n d)
    (sub : ∀ x ∈ t.val, x ∈ Set.range e) : ∃ u, mapSimplex e d u = t := by
  let A := t.val.preimage e e.injective.injOn
  have eq : A.map e.toEmbedding = t.val := by
    ext x
    simp only [Finset.mem_map, A, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨y,hy,h⟩ => h ▸ hy, fun hx => by
      obtain ⟨y,rfl⟩ := sub x hx
      exact ⟨y,hx,rfl⟩⟩
  exact ⟨⟨A, by simp [← t.property,← eq]⟩,Subtype.ext eq⟩

/-- Increasing injections preserve the padded spectrum even when the ambient
ridge space acquires extra zero rows. -/
theorem mapped_sum {p n r} (e : Fin p ↪o Fin n) (H : Finset (KSub p (r+1))) (k : ℕ) :
    sumTopEigs (H.map (mapSimplex e _)) k = sumTopEigs H k := by
  let F := H.map (mapSimplex e _)
  let q := H.equivMap (mapSimplex e _)
  have eq : (gram F).submatrix q q = gram H := by
    ext i j
    change (∑ a : KSub n r, Bmat n r a (mapSimplex e _ i.val) * Bmat n r a (mapSimplex e _ j.val)) = _
    rw [← Finset.sum_subset (s₁ := Finset.univ.map (mapSimplex e r)) (Finset.subset_univ _) (by
      intro a _ out
      have ns : ¬a.val ⊆ (mapSimplex e _ i.val).val := by
        intro h
        obtain ⟨b,rfl⟩ := exists_preimage_simplex e a (fun x hx => by
          obtain ⟨y,_,eq⟩ := Finset.mem_map.mp (h hx)
          exact ⟨y,eq⟩)
        exact out (Finset.mem_map.mpr ⟨b,by simp,rfl⟩)
      rw [Bmat_eq_zero_of_not_sub _ _ ns,zero_mul])]
    simp only [Finset.sum_map,mapped_incidence]
    rfl
  rw [sum_gram,sum_gram]
  apply topSum_of_charpoly_eq (gram_psd F).1 (gram_psd H)
  rw [← eq]
  exact (charpoly_reindex q.symm _).symm

theorem on_support {n r} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (sub : ∀ t : F, t.val.val ⊆ V) :
    ∃ H : Finset (KSub V.card (r+1)), H.card = F.card ∧ ∀ k, sumTopEigs F k = sumTopEigs H k := by
  let e := V.orderEmbOfFin rfl
  let g := mapSimplex e (r+1)
  let H := F.preimage g g.injective.injOn
  have eq : H.map g = F := by
    ext t
    simp only [Finset.mem_map,H,Finset.mem_preimage]
    refine ⟨fun ⟨u,hu,eq⟩ => eq ▸ hu, fun ht => ?_⟩
    obtain ⟨u,eq⟩ := exists_preimage_simplex e t (fun x hx => by
      rw [Finset.range_orderEmbOfFin]; exact sub ⟨t,ht⟩ hx)
    exact ⟨u,eq ▸ ht,eq⟩
  exact ⟨H, by rw [← eq,Finset.card_map], fun k => eq ▸ mapped_sum e H k⟩

end LewLab11
