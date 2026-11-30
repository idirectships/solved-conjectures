import Base10

open scoped Matrix
open Matrix hiding gram
open LewScissorsAndBookCovers
namespace LewLab

/-- Multiply exterior coordinates by b and keep the spoke coordinates. -/
private def ridgeScale {n r : ℕ} (v : Fin n) (b : ℝ) : Matrix (KSub n r) (KSub n r) ℝ :=
  diagonal fun e => if v ∈ e.val then 1 else b

def exteriorRows {n r : ℕ} (v : Fin n) : Matrix (KSub n r) (KSub n r) ℝ :=
  diagonal fun e => if v ∈ e.val then 0 else 1

private theorem exterior_unique {n r : ℕ} (v : Fin n) (f : KSub n (r+1)) (hv : v ∈ f.val)
    (e : KSub n r) (he : v ∉ e.val) (hs : e.val ⊆ f.val) : e.val = f.val.erase v := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    exact Finset.mem_erase.mpr ⟨fun h => he (h ▸ hw),hs hw⟩
  · simp [Finset.card_erase_of_mem hv,f.property,e.property]

/-- Each cone facet has its own exterior ridge with coefficient ±1.
This identity uses the actual signs and row indices of Base10.boundary. -/
theorem cone_exterior_gram {n r : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n)
    (cone : ∀ f : F, v ∈ f.val.val) :
    (boundary F)ᵀ * exteriorRows (r := r) v * boundary F = 1 := by
  classical
  ext i j
  let e : KSub n r := ⟨i.val.val.erase v, by simp [Finset.card_erase_of_mem (cone i),i.val.property]⟩
  have ev : v ∉ e.val := Finset.notMem_erase _ _
  have es : e.val ⊆ i.val.val := Finset.erase_subset _ _
  rw [Matrix.mul_apply, Finset.sum_eq_single e]
  · simp only [exteriorRows,Matrix.mul_diagonal,Matrix.transpose_apply,ev,if_false,mul_one,boundary]
    by_cases eq : i = j
    · subst j
      simp [Bmat_sq_eq_Cmat,Cmat,es]
    · have ne : ¬e.val ⊆ j.val.val := by
        intro hs
        have same := exterior_unique v j.val (cone j) e ev hs
        have h : i.val.val = j.val.val := by
          rw [← Finset.insert_erase (cone i), ← Finset.insert_erase (cone j)]
          exact congrArg (insert v) same
        exact eq (Subtype.ext (Subtype.ext h))
      simp [eq, Bmat_eq_zero_of_not_sub e j.val ne]
  · intro f _ h
    by_cases hv : v ∈ f.val
    · simp [exteriorRows,Matrix.mul_diagonal,hv]
    · have ns : ¬f.val ⊆ i.val.val := fun hs => h (Subtype.ext (exterior_unique v i.val (cone i) f hv hs))
      simp [Matrix.mul_diagonal,exteriorRows,Matrix.transpose_apply,boundary,Bmat_eq_zero_of_not_sub _ _ ns]
  · simp

private theorem scale_sq {n r : ℕ} (v : Fin n) (b : ℝ) :
    ridgeScale (r := r) v b * ridgeScale (r := r) v b = 1 + (b^2-1) • exteriorRows (r := r) v := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases h' : v ∈ i.val <;> simp [ridgeScale,exteriorRows,h',sq]
  · simp [ridgeScale,exteriorRows,h]

private theorem scale_cancel {n r : ℕ} (v : Fin n) {b : ℝ} (hb : b ≠ 0) :
    ridgeScale (r := r) v b⁻¹ * ridgeScale (r := r) v b = 1 := by
  rw [ridgeScale,ridgeScale,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext e
  by_cases h : v ∈ e.val <;> simp [h,hb]

/-- A matrix with orthonormal columns gives a contraction on row space. -/
private theorem projection_complement {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (U : Matrix ι κ ℝ) (iso : Uᵀ*U=1) :
    (1-U*Uᵀ).PosSemidef := by
  let A := 1-U*Uᵀ
  have h : A*Aᵀ=A := by
    simp only [A,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one]
    rw [Matrix.mul_assoc U Uᵀ,← Matrix.mul_assoc Uᵀ U,iso,Matrix.one_mul]
    abel
  rw [show 1-U*Uᵀ = A*Aᵀ from h.symm]
  simpa using Matrix.posSemidef_self_mul_conjTranspose A

private theorem gram_factor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (pd : (Aᵀ*A).PosDef) :
    ∃ (U : Matrix ι κ ℝ) (R : Matrix κ κ ℝ), Uᵀ*U=1 ∧ Rᵀ=R ∧
      R*R=Aᵀ*A ∧ U*R=A := by
  open scoped MatrixOrder in
  let R := CFC.sqrt (Aᵀ*A)
  open scoped MatrixOrder in
  have rr : R*R=Aᵀ*A := by simpa [R, sq] using CFC.sq_sqrt (Aᵀ*A) pd.posSemidef.nonneg
  open scoped MatrixOrder in
  have rt : Rᵀ=R := (CFC.sqrt_nonneg (Aᵀ*A)).posSemidef.isHermitian.eq
  have runit : IsUnit R := isUnit_of_mul_isUnit_left (rr ▸ pd.isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det R).mp runit
  have ri := Matrix.nonsing_inv_mul R hd
  have ir := Matrix.mul_nonsing_inv R hd
  refine ⟨A*R⁻¹,R,?_,rt,rr,?_⟩
  · rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,rt,Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ A,← rr, Matrix.mul_assoc R R,ir,mul_one,ri]
  · rw [Matrix.mul_assoc,ri,Matrix.mul_one]


private def compress {ι κ : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) :=
  Aᵀ * M * A

private theorem compress_psd {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι ℝ}
    (h : M.PosSemidef) (A : Matrix ι κ ℝ) : (compress M A).PosSemidef :=
  h.conjTranspose_mul_mul_same A

private theorem compress_comp {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (X : Matrix κ γ ℝ) :
    compress M (A*X) = compress (compress M A) X := by
  simp only [compress,Matrix.transpose_mul,Matrix.mul_assoc]

private theorem compress_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι κ ℝ) :
    compress 1 A = Aᵀ*A := by simp [compress]

private theorem compress_add_smul {ι κ : Type*} [Fintype ι] (M N : Matrix ι ι ℝ)
    (c : ℝ) (A : Matrix ι κ ℝ) :
    compress (M+c • N) A = compress M A + c • compress N A := by
  simp only [compress,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

private theorem scaled_gram {n r : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n)
    (cone : ∀ f : F, v ∈ f.val.val) (b : ℝ) :
    let B := ridgeScale (r := r) v b * boundary F
    Bᵀ*B = gram F + (b^2-1) • (1 : Matrix F F ℝ) := by
  dsimp only
  have dt : (ridgeScale (r := r) v b)ᵀ = ridgeScale v b := diagonal_transpose _
  rw [transpose_mul,dt, Matrix.mul_assoc, ← Matrix.mul_assoc (ridgeScale v b),scale_sq,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc]
  exact congrArg (fun Q => gram F + (b^2-1) • Q) (cone_exterior_gram F v cone)

/-- The spectrum of a signed cone in facet space has a unit shift.
The remaining Gram matrix uses just the rows of the apex star. -/
theorem cone_gram_split {n r : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n)
    (cone : ∀ f : F, v ∈ f.val.val) :
    let S := ridgeScale (r := r) v 0 * boundary F
    gram F = 1 + Sᵀ*S := by
  have h := scaled_gram F v cone 0
  dsimp only at h ⊢
  rw [h]
  norm_num

private theorem contraction_comp {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (B : Matrix κ γ ℝ)
    (ha : (1-A*Aᵀ).PosSemidef) (hb : (1-B*Bᵀ).PosSemidef) :
    (1-(A*B)*(A*B)ᵀ).PosSemidef := by
  have h := ha.add (hb.mul_mul_conjTranspose_same A)
  have eq : 1-A*Aᵀ + A*(1-B*Bᵀ)*Aᵀ = 1-(A*B)*(A*B)ᵀ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.transpose_mul,Matrix.mul_assoc]
    abel
  exact eq ▸ h

/-- Tilting the exterior rows of a signed cone transfers every frame to a
facet-space contraction and measures exactly how much frame mass is lost. -/
theorem cone_frame_transfer {n r k : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n)
    (cone : ∀ f : F, v ∈ f.val.val) (X : Matrix (KSub n r) (Fin k) ℝ) (iso : Xᵀ*X=1)
    {b : ℝ} (hb : 0 < b) (cap : b ≤ 1) :
    ∃ Z : Matrix F (Fin k) ℝ, (1-Z*Zᵀ).PosSemidef ∧
      (Zᵀ*Z).trace ≤ k - (1-b^2)*(Xᵀ*exteriorRows (r := r) v*X).trace ∧
      Xᵀ*lapSimp F*X = Zᵀ*gram F*Z + (b⁻¹^2-1) • (Zᵀ*Z) := by
  let D := ridgeScale (r := r) v b
  let A := ridgeScale (r := r) v b⁻¹ * boundary F
  let Y := D*X
  have dt : Dᵀ=D := diagonal_transpose _
  have hh := scaled_gram F v cone b⁻¹
  change Aᵀ*A = _ at hh
  let S := ridgeScale (r := r) v 0 * boundary F
  have pd : (Aᵀ*A).PosDef := by
    have pos := (Matrix.PosDef.one (R := ℝ) (n := F)).smul (sq_pos_of_pos (inv_pos.mpr hb))
    have h := pos.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self S)
    rw [hh,cone_gram_split F v cone]
    change (1+Sᵀ*S+(b⁻¹^2-1) • (1 : Matrix F F ℝ)).PosDef
    rw [sub_smul,one_smul]
    change (b⁻¹^2 • (1 : Matrix F F ℝ) + Sᵀ*S).PosDef at h
    convert h using 1
    abel
  obtain ⟨U,R,ui,rt,rr,ur⟩ := gram_factor A pd
  let Z := Uᵀ*Y
  have d2 : 1-D*Dᵀ = (1-b^2) • exteriorRows (r := r) v := by
    rw [dt,scale_sq,sub_smul,sub_smul,one_smul]
    abel
  have bn : 0 ≤ 1-b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ 1+b by linarith)]
  have epos : (exteriorRows (r := r) v).PosSemidef := Matrix.PosSemidef.diagonal
    (fun e => by dsimp; split <;> norm_num)
  have dc : (1-D*Dᵀ).PosSemidef := d2 ▸ epos.smul bn
  have yc := contraction_comp D X dc (projection_complement X iso)
  have uc : (1-Uᵀ*Uᵀᵀ).PosSemidef := by simp [ui,Matrix.PosSemidef.zero]
  refine ⟨Z,contraction_comp Uᵀ Y uc yc,?_,?_⟩
  · have le := (compress_psd (projection_complement U ui) Y).trace_nonneg
    have eq : compress (1-U*Uᵀ) Y = Yᵀ*Y-Zᵀ*Z := by
      simp only [compress,Z,Matrix.transpose_mul,Matrix.transpose_transpose,
        Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
    rw [eq,Matrix.trace_sub] at le
    have yn : Yᵀ*Y = 1 + (b^2-1) • (Xᵀ*exteriorRows (r := r) v*X) := by
      change (D*X)ᵀ*(D*X) = _
      rw [transpose_mul,dt,Matrix.mul_assoc,← Matrix.mul_assoc D,scale_sq,
        Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,iso,Matrix.mul_assoc]
    rw [yn,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul] at le
    linarith
  · have ay : Aᵀ*Y = (boundary F)ᵀ*X := by
      simp only [A,Y,D,Matrix.transpose_mul]
      rw [show (ridgeScale (r := r) v b⁻¹)ᵀ=ridgeScale (r := r) v b⁻¹ from diagonal_transpose _,Matrix.mul_assoc,
          ← Matrix.mul_assoc (ridgeScale (r := r) v b⁻¹),scale_cancel v hb.ne',Matrix.one_mul]
    have rz : R*Z = (boundary F)ᵀ*X := by
      rw [← ay,← ur, Matrix.transpose_mul,rt,Matrix.mul_assoc]
    have eq : Xᵀ*lapSimp F*X = compress (Aᵀ*A) Z := by
      rw [lap_eq,← rr]
      calc _ = ((boundary F)ᵀ*X)ᵀ*((boundary F)ᵀ*X) := by
                  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
           _ = _ := by rw [← rz]; simp only [compress,Matrix.transpose_mul,rt,Matrix.mul_assoc]
    rw [eq,hh,compress_add_smul,compress_one]
    rfl

end LewLab
