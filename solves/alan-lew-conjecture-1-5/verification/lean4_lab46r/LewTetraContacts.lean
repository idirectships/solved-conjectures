import LewFan

open LewScissorsAndBookCovers LewLab11
namespace LewLab13

/-- Two nonadjacent faces have at most four common exchange-neighbors.
At distance two, both the removed and the inserted vertex have just two choices. -/
theorem four_common_neighbors {n r : ℕ} (R t : KSub n (r+1))
    (N : Finset (KSub n (r+1))) (a b : N → Fin n)
    (ha : ∀ u, R.val \ u.val.val = {a u}) (hb : ∀ u, u.val.val \ R.val = {b u})
    (dist : 2 ≤ (R.val \ t.val).card) : (neighbors N t).card ≤ 4 := by
  classical
  let D := neighbors N t
  let idx (i : D) : N := ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
  by_cases empty : D.card = 0
  · change D.card ≤ 4
    omega
  have leftDist (i : D) : (R.val \ i.val.val).card = 1 := by rw [ha (idx i), Finset.card_singleton]
  have rightDist (i : D) : (i.val.val \ t.val).card = 1 :=
    (diff_sym _ _).trans (Finset.mem_filter.mp i.property).2
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  have tri := diff_triangle R.val w.val t.val
  rw [leftDist ⟨w,hw⟩, rightDist ⟨w,hw⟩] at tri
  have encode (i : D) : a (idx i) ∈ R.val \ t.val ∧ b (idx i) ∈ t.val \ R.val := by
    have ax := Finset.mem_sdiff.mp ((ha (idx i)) ▸ Finset.mem_singleton_self _)
    have bx := Finset.mem_sdiff.mp ((hb (idx i)) ▸ Finset.mem_singleton_self _)
    constructor
    · refine Finset.mem_sdiff.mpr ⟨ax.1,?_⟩
      intro inside
      have sub : R.val \ t.val ⊆ i.val.val \ t.val := by
        intro x hx
        obtain ⟨xr,xt⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_,xt⟩
        by_contra miss
        exact xt ((Finset.mem_singleton.mp ((ha (idx i)) ▸ Finset.mem_sdiff.mpr ⟨xr,miss⟩)) ▸ inside)
      have le := Finset.card_le_card sub
      rw [rightDist] at le
      omega
    · refine Finset.mem_sdiff.mpr ⟨?_,bx.2⟩
      by_contra miss
      have sub : t.val \ R.val ⊆ t.val \ i.val.val := by
        intro x hx
        obtain ⟨xt,xr⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨xt,?_⟩
        intro xi
        exact miss ((Finset.mem_singleton.mp ((hb (idx i)) ▸ Finset.mem_sdiff.mpr ⟨xi,xr⟩)) ▸ xt)
      have le := Finset.card_le_card sub
      rw [diff_sym t R,(Finset.mem_filter.mp i.property).2] at le
      omega
  have bound : D.card ≤ ((R.val \ t.val) ×ˢ (t.val \ R.val)).card := by
    rw [← Fintype.card_coe D, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun i : D => (a (idx i), b (idx i)))
    · exact fun i _ => Finset.mem_product.mpr (encode i)
    · intro i _ j _ eq
      exact Subtype.ext (congrArg (fun u : N => u.val) (fan_coordinate_inj R N a b ha hb
        (congrArg Prod.fst eq) (congrArg Prod.snd eq)))
  rw [Finset.card_product,diff_sym t R, show (R.val \ t.val).card = 2 by omega] at bound
  exact bound

/-- The sparse tetrahedron families at the codimension-four endpoint
have at most eight ordered contacts per facet on average. -/
theorem tetra_contacts {n} (F : Finset (KSub n 4)) (lo : 11 ≤ F.card) (hi : F.card ≤ 14)
    (stars : ∀ v, (through F v).card ≤ 9) : twiceRidgePairs F ≤ 8*F.card := by
  classical
  have ne := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨R,hR,top⟩ := Finset.exists_max_image F (fun u => (neighbors F u).card) ne
  let N := neighbors F R
  let T := F.erase R \ N
  let d := N.card
  have ds := Finset.sum_le_sum top
  rw [adjacency_sum,Finset.sum_const,nsmul_eq_mul] at ds
  change twiceRidgePairs F ≤ F.card*d at ds
  by_cases cheap : F.card*d ≤ 8*F.card
  · exact ds.trans cheap
  have rnot : R ∉ N := by simp [N,neighbors]
  have nsub : N ⊆ F.erase R := fun u hu => Finset.mem_erase.mpr
    ⟨fun eq => rnot (eq ▸ hu),(Finset.mem_filter.mp hu).1⟩
  have size : 1+d+T.card=F.card := by
    have pos := Finset.card_pos.mpr ne
    have le := Finset.card_le_card nsub
    simp only [T,Finset.card_sdiff_of_subset nsub,Finset.card_erase_of_mem hR,d] at *
    omega
  let C := {R} ∪ N
  have split : C ∪ T = F := by
    ext u
    simp only [C,T,Finset.mem_union,Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_erase]
    have impl : u ∈ N → u ∈ F := fun h => (Finset.mem_filter.mp h).1
    by_cases eq : u = R <;> grind
  have dis : Disjoint C T := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    obtain ⟨er,no⟩ := Finset.mem_sdiff.mp ht
    rcases Finset.mem_union.mp hu with h|h
    · exact (Finset.mem_erase.mp er).1 (Finset.mem_singleton.mp h)
    · exact no h
  have sn : Disjoint ({R} : Finset _) N := Finset.disjoint_singleton_left.mpr rnot
  have cross (t) (ht : t ∈ T) : 2 ≤ (R.val \ t.val).card := by
    obtain ⟨er,no⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp er
    have nc : (R.val \ t.val).card ≠ 1 := fun e => no (Finset.mem_filter.mpr ⟨mem,e⟩)
    have nz : (R.val \ t.val).card ≠ 0 := by
      intro zero
      have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp zero)
      exact neq (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [R.property,t.property])).symm)
    have e := Finset.card_sdiff_add_card_inter R.val t.val
    rw [R.property] at e
    omega
  have cn : contacts {R} N = d := by
    simp only [contacts,Finset.sum_singleton]
    congr 1
    exact Finset.filter_true_of_mem (fun t ht => (Finset.mem_filter.mp ht).2)
  have rt : contacts {R} T = 0 := by
    simp only [contacts,Finset.sum_singleton,neighbors,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro t ht eq
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ht).1).2,eq⟩)
  have ct : twiceRidgePairs F = 2*d + contacts N N + 2*contacts T N + contacts T T := by
    rw [← adjacency_sum]
    change contacts F F = _
    rw [← split,contacts_self_split dis,show C = {R} ∪ N from rfl,contacts_self_split sn,
      contacts_sym N {R},cn,contacts_sym T _,contacts_union sn,rt,contacts_sym N T]
    simp [contacts,neighbors]
  obtain ⟨a,b,ha,hb⟩ := neighbor_coordinates N R (fun u hu => (Finset.mem_filter.mp hu).2)
  let U := Finset.univ.image b
  let row (v : Fin n) := (Finset.univ.filter fun i => a i = v).card
  let col (v : Fin n) := (Finset.univ.filter fun i => b i = v).card
  have fan := fan_contacts N R a b ha hb
  change contacts N N ≤ (∑ i ∈ R.val, row i*(row i-1)) + ∑ j ∈ U, col j*(col j-1) at fan
  have sumR : ∑ i ∈ R.val, row i = d := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := a)
      (fun i _ => (Finset.mem_sdiff.mp ((ha i) ▸ Finset.mem_singleton_self _)).1 :
        ∀ i ∈ Finset.univ, a i ∈ R.val)]
    simp [d]
  have sumC : ∑ j ∈ U, col j = d := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := b)
      (fun i _ => Finset.mem_image_of_mem b (Finset.mem_univ i) : ∀ i ∈ Finset.univ, b i ∈ U)]
    simp [d]
  have thr (v) (hv : v ∈ R.val) : (through N v).card + row v = d := by
    have iffA (u : N) : a u = v ↔ v ∉ u.val.val := by
      have h := Finset.ext_iff.mp (ha u) v
      simpa [hv,eq_comm,iff_comm] using h
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset N))
      (fun u => v ∈ u.val.val)
    simp only [row,iffA]
    convert h using 1
    · congr 1
      change (N.filter _).card = (N.attach.filter (fun u => v ∈ u.val.val)).card
      rw [Finset.filter_attach (fun t : KSub n 4 => v ∈ t.val) N,Finset.card_map,Finset.card_attach]
    · simp [d]
  have load (v) (hv : v ∈ R.val) : 1+(through N v).card ≤ (through F v).card := by
    have sub : insert R (through N v) ⊆ through F v := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|h
      · exact Finset.mem_filter.mpr ⟨hR,hv⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
          (Finset.mem_filter.mp h).2⟩
    have bd := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (show R ∉ through N v from fun h => rnot (Finset.mem_filter.mp h).1)] at bd
    omega
  have minRow (i) (hiR : i ∈ R.val) : d ≤ row i + 8 := by
    have := load i hiR
    have := thr i hiR
    have := stars i
    omega
  have hd : 9 ≤ d := by
    by_contra! small
    exact cheap (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left F.card (show d ≤ 8 by omega))
  have dl := Finset.sum_le_sum (s := R.val) (f := fun _ => d-8)
    (fun i hiR => (show d-8 ≤ row i by have := minRow i hiR; omega))
  rw [sumR, Finset.sum_const,R.property,smul_eq_mul] at dl
  have upper : d ≤ 10 := by omega
  obtain ⟨i,hiR,big⟩ := Finset.exists_max_image R.val row (Finset.card_pos.mp (by rw [R.property]; decide))
  let M := row i
  have width : M ≤ U.card := by
    let A := Finset.univ.filter (fun u : N => a u = i)
    change A.card ≤ U.card
    apply Finset.card_le_card_of_injOn b
    · exact fun u _ => Finset.mem_image_of_mem b (Finset.mem_univ u)
    · intro u hu v hv eq
      exact fan_coordinate_inj R N a b ha hb
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) eq
  have Md : M ≤ d := by
    change (Finset.univ.filter _).card ≤ N.card
    simpa using Finset.card_le_card (Finset.filter_subset (fun u : N => a u = i) Finset.univ)
  have rowCost : (∑ x ∈ R.val, row x*(row x-1)) + 4*M ≤ M*d := by
    have h := Finset.sum_le_sum (s := R.val) (fun x hx =>
      show row x*(row x-1)+M ≤ M*row x by
        have := minRow x hx
        have eq : row x-1+1=row x := by omega
        have bnd := Nat.mul_le_mul_right (row x-1) (big x hx)
        dsimp only [M]
        nlinarith only [bnd,congrArg (row i * ·) eq])
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,sumR,R.property] using h
  have colCost : (∑ j ∈ U, col j*(col j-1)) + 4*U.card ≤ 4*d := by
    have h := Finset.sum_le_sum (s := U) (fun j hj =>
      show col j*(col j-1)+4 ≤ 4*col j by
        obtain ⟨u,_,eq⟩ := Finset.mem_image.mp hj
        have pos : 0 < col j := Finset.card_pos.mpr ⟨u,by simpa using eq⟩
        have cap := fan_column_bound R N a b ha hb j
        change col j ≤ 4 at cap
        have := Nat.mul_le_mul_right (col j-1) cap
        omega)
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,sumC,Nat.mul_comm U.card 4] using h
  have inside : contacts N N ≤ d*(d-4) := by
    have fact := Nat.mul_le_mul_right (d-8) Md
    have eq : d-8+8=d := by omega
    have eq' : d-4+4=d := by omega
    nlinarith only [fan,rowCost,colCost,show 4*M ≤ 4*U.card by omega,fact,
      congrArg (M * ·) eq,congrArg (d * ·) eq,congrArg (d * ·) eq']
  have exterior : contacts T N ≤ T.card*4 := by
    unfold contacts
    simpa using Finset.sum_le_sum (fun t ht => four_common_neighbors R t N a b ha hb (cross t ht))
  have rest := contacts_self_le T
  have budget : 2*d+d*(d-4)+2*(T.card*4)+T.card*(T.card-1) ≤ 8*F.card := by
    have limit : T.card ≤ 4 := by omega
    interval_cases d <;> interval_cases T.card <;> omega
  omega

end LewLab13
