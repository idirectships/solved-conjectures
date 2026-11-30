import LewTetraContacts

open LewScissorsAndBookCovers LewLab11 LewLab13
namespace LewLab21

def cofaceBlock {n r} (F : Finset (KSub n (r+1))) (Q : KSub n (r+2)) :=
  F.filter fun f => f.val ⊆ Q.val

def ridgeBlock {n r} (F : Finset (KSub n (r+1))) (R : KSub n r) :=
  F.filter fun f => R.val ⊆ f.val

theorem ridge_block_card {n r} (F : Finset (KSub n (r+1))) (R : KSub n r) :
    (ridgeBlock F R).card ≤ n-r := by
  classical
  let S := ridgeBlock F R
  choose v off rep using fun i : S => page_tip R i.val (Finset.mem_filter.mp i.property).2
  have bd : S.card ≤ R.valᶜ.card := by
    rw [← Fintype.card_coe S,← Finset.card_univ]
    apply Finset.card_le_card_of_injOn v (fun i _ => Finset.mem_compl.mpr (off i))
    intro i _ j _ eq
    exact Subtype.ext (Subtype.ext ((rep i).trans (eq ▸ (rep j).symm)))
  simpa [Finset.card_compl,R.property] using bd

private theorem fiber_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (a : ι → α) : (∑ i, (Finset.univ.filter fun u => a u = i).card) = Fintype.card ι := by
  classical
  rw [← Finset.card_eq_sum_card_fiberwise (f := a) (fun _ _ => Finset.mem_univ _)]
  simp

private theorem rook_products {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (a b : ι → α) (inj : Function.Injective (fun u => (a u,b u))) :
    (∑ u, (Finset.univ.filter fun z => a z = a u).card *
      (Finset.univ.filter fun z => b z = b u).card) ≤ (Fintype.card ι)^2 := by
  classical
  let row (i : α) := (Finset.univ.filter fun u => a u = i).card
  let col (i : α) := (Finset.univ.filter fun u => b u = i).card
  calc _ ≤ ∑ p : α × α, row p.1 * col p.2 := by
         let f (p : α × α) := row p.1 * col p.2
         change (∑ u, f (a u,b u)) ≤ ∑ p, f p
         rw [← Finset.sum_image (g := (fun u => (a u,b u))) (f := f) inj.injOn]
         exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
       _ = _ := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, ← Finset.sum_mul,
                       row,col,fiber_sum,sq]

private theorem local_walk {n r c} (F : Finset (KSub n (r+1))) (R : KSub n (r+1))
    (hr : R ∈ F) (ridges : ∀ W, (ridgeBlock F W).card ≤ c+1) (bounded : ∀ Q, (cofaceBlock F Q).card ≤ c+1) :
    let N := neighbors F R
    c * (∑ u ∈ N, (neighbors F u).card) + 5*c*N.card + 4*c ≤
      4*c*F.card + c^2*N.card + N.card^2 := by
  classical
  let N := neighbors F R
  let T := F.erase R \ N
  let d := N.card
  obtain ⟨a,b,ha,hb⟩ := neighbor_coordinates N R (fun _ h => (Finset.mem_filter.mp h).2)
  let row (i : Fin n) := (Finset.univ.filter fun u => a u = i).card
  let col (i : Fin n) := (Finset.univ.filter fun u => b u = i).card
  have ra (u : N) := Finset.mem_sdiff.mp ((ha u) ▸ Finset.mem_singleton_self _)
  have cb (u : N) := Finset.mem_sdiff.mp ((hb u) ▸ Finset.mem_singleton_self _)
  have rnot : R ∉ N := by simp [N,neighbors]
  have rowCap (u : N) : row (a u) ≤ c := by
    let W : KSub n r := ⟨R.val.erase (a u),by rw [Finset.card_erase_of_mem (ra u).1,R.property]; omega⟩
    have root : R ∈ ridgeBlock F W := Finset.mem_filter.mpr ⟨hr,Finset.erase_subset ..⟩
    have h : row (a u) ≤ ((ridgeBlock F W).erase R).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro z hz
        refine Finset.mem_erase.mpr ⟨fun eq => rnot (eq ▸ z.property),Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp z.property).1,?_⟩⟩
        intro x hx
        by_contra miss
        have eq := Finset.mem_singleton.mp ((ha z) ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2,miss⟩)
        exact (Finset.mem_erase.mp hx).1 (eq.trans (Finset.mem_filter.mp hz).2)
      · exact Subtype.val_injective.injOn
    rw [Finset.card_erase_of_mem root] at h
    have := ridges W
    omega
  have colCap (u : N) : col (b u) ≤ c := by
    let Q : KSub n (r+2) := ⟨insert (b u) R.val, by simp [(cb u).2,R.property]⟩
    have root : R ∈ cofaceBlock F Q := Finset.mem_filter.mpr ⟨hr,Finset.subset_insert ..⟩
    have h : col (b u) ≤ ((cofaceBlock F Q).erase R).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro z hz
        refine Finset.mem_erase.mpr ⟨fun eq => rnot (eq ▸ z.property),Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp z.property).1,?_⟩⟩
        intro x hx
        by_cases h : x ∈ R.val
        · exact Finset.mem_insert_of_mem h
        · have eq := Finset.mem_singleton.mp ((hb z) ▸ Finset.mem_sdiff.mpr ⟨hx,h⟩)
          exact Finset.mem_insert.mpr (Or.inl (eq.trans (Finset.mem_filter.mp hz).2))
      · exact Subtype.val_injective.injOn
    rw [Finset.card_erase_of_mem root] at h
    have := bounded Q
    omega
  have point (u : N) : c*((neighbors N u.val).card+2) ≤ c^2+row (a u)*col (b u) := by
    have h := fan_neighbor_bound N R a b ha hb u
    change _ ≤ row _ - 1 + (col _ - 1) at h
    have rp : 0 < row (a u) := Finset.card_pos.mpr ⟨u,by simp⟩
    have cp : 0 < col (b u) := Finset.card_pos.mpr ⟨u,by simp⟩
    have q := Nat.mul_le_mul_left c (show (neighbors N u.val).card+2 ≤ row (a u)+col (b u) by omega)
    have rc := Nat.sub_add_cancel (rowCap u)
    have cc := Nat.sub_add_cancel (colCap u)
    nlinarith only [q, Nat.zero_le ((c-row (a u))*(c-col (b u))),
      congrArg (fun z => z*(c-col (b u))) rc,congrArg (fun z => row (a u)*z) cc,
      congrArg (fun z => c*z) cc]
  have inside := Finset.sum_le_sum (s := Finset.univ) fun u _ => point u
  have prod := rook_products a b (fun _ _ eq => fan_coordinate_inj R N a b ha hb
    (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  change (∑ u : N, row (a u)*col (b u)) ≤ _ at prod
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul] at inside
  rw [Fintype.card_coe] at prod
  have nsub : N ⊆ F.erase R := fun u hu => Finset.mem_erase.mpr
    ⟨fun eq => rnot (eq ▸ hu),(Finset.mem_filter.mp hu).1⟩
  have size : 1+d+T.card=F.card := by
    have := Finset.card_pos.mpr ⟨R,hr⟩
    have := Finset.card_le_card nsub
    simp only [T,Finset.card_sdiff_of_subset nsub,Finset.card_erase_of_mem hr,d] at *
    omega
  have cross (t) (ht : t ∈ T) : (neighbors N t).card ≤ 4 := by
    obtain ⟨er,no⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp er
    apply four_common_neighbors R t N a b ha hb
    have nc : (R.val \ t.val).card ≠ 1 := fun e => no (Finset.mem_filter.mpr ⟨mem,e⟩)
    have nz : (R.val \ t.val).card ≠ 0 := by
      intro zero
      have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp zero)
      exact neq (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [R.property,t.property])).symm)
    omega
  have part : N ∪ T = F.erase R := Finset.union_sdiff_of_subset nsub
  have dis : Disjoint N T := Finset.disjoint_sdiff
  have h := contacts_sym N F
  have split : contacts F N = (neighbors N R).card + contacts N N + contacts T N := by
    unfold contacts
    rw [← Finset.sum_erase_add _ _ hr,← part,Finset.sum_union dis]
    omega
  have extBound : contacts T N ≤ T.card*4 := by
    simpa [contacts] using Finset.sum_le_sum (fun t ht => cross t ht)
  have rootBound : (neighbors N R).card ≤ N.card := Finset.card_le_card (Finset.filter_subset _ N : neighbors N R ⊆ N)
  have count : contacts N F ≤ d+contacts N N+4*T.card := by dsimp only [d]; omega
  have tot := Nat.mul_le_mul_left c count
  change c * contacts N F + 5*c*N.card + 4*c ≤ _
  have self : (∑ u : N, (neighbors N u.val).card) = contacts N N := Finset.sum_coe_sort N (fun t => (neighbors N t).card)
  rw [self] at inside
  dsimp only [d] at size tot
  nlinarith only [inside,prod,tot,congrArg (fun z => 4*c*z) size]

/-- If every selected coface clique has at most c+1 facets, the ordered
contact count satisfies the quantitative two-step walk estimate. -/
theorem bounded_clique_walk {n r c} (F : Finset (KSub n (r+1)))
    (ridges : ∀ W, (ridgeBlock F W).card ≤ c+1) (pos : 1 ≤ c)
    (bounded : ∀ Q, (cofaceBlock F Q).card ≤ c+1) :
    (3*c+1)*twiceRidgePairs F + 4*F.card ≤
      4*F.card*(c*(c-1)+F.card) := by
  let d (u : KSub n (r+1)) := (neighbors F u).card
  have walks : (∑ u ∈ F, ∑ t ∈ neighbors F u, d t) = ∑ u ∈ F, (d u)^2 := by
    simp only [neighbors,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp_rw [diff_sym _ t]
    rw [← Finset.sum_filter]
    simp [d,neighbors,sq]
  have localSum := Finset.sum_le_sum (fun u hu => local_walk F u hu ridges bounded)
  change (∑ u ∈ F, (c*(∑ t ∈ neighbors F u, d t)+5*c*d u+4*c)) ≤
    ∑ u ∈ F, (4*c*F.card+c^2*d u+(d u)^2) at localSum
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,walks] at localSum
  have tangent (u : KSub n (r+1)) : 4*c*d u ≤ (d u)^2+4*c^2 := by
    zify
    nlinarith only [sq_nonneg ((d u : ℤ)-2*c)]
  have squares := Finset.sum_le_sum (s := F) fun u _ => tangent u
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at squares
  have eq : (∑ u ∈ F, d u) = twiceRidgePairs F := adjacency_sum F
  rw [eq] at localSum squares
  have step := Nat.mul_le_mul_left (c-1) squares
  have back := Nat.sub_add_cancel pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c by omega)
  nlinarith only [localSum,step,congrArg (fun z => z*(∑ u ∈ F, (d u)^2)) back,
    congrArg (fun z => 4*c*twiceRidgePairs F*z) back]

theorem bounded_coface_walk {n r c} (F : Finset (KSub n (r+1)))
    (codim : n = r+1+c) (pos : 1 ≤ c) (bounded : ∀ Q, (cofaceBlock F Q).card ≤ c+1) :
    (3*c+1)*twiceRidgePairs F + 4*F.card ≤ 4*F.card*(c*(c-1)+F.card) :=
  bounded_clique_walk F (fun W => (ridge_block_card F W).trans (by omega)) pos bounded

end LewLab21
