module

public import VacuumTransport.GeneralLorentzian.Covariance
public import VacuumTransport.SubprincipalIdeal

/-!
# Arbitrary constant Lorentzian metrics

`LorentzMetric m` is a constant metric `b = Lᵀ η L` of signature `(−, +, …, +)` on `ℝ^m`, carried
together with its inverse `b⁻¹ = L⁻¹ η L⁻ᵀ` and an invertible frame `L` (`η = bmat`). The density
is `j_b = |det L| = √|det b|` (`jb_eq_sqrt`).

* `minkowskiMetric` is `η` itself, with `j_b = 1`;
* `LorentzMetric.pullback b M` is `Mᵀ b M` for invertible `M`;
* `exists_nondiagonal_lorentzMetric`: for `m ≥ 2` the frame `2·1 + E₀₁` gives a non-diagonal metric
  with `b₀₁ = −2` and `j_b = 2^m ≠ 1`.

The contractions `bdot_g`, `contr_g`, … of the general layer are `VacuumTransport.bdotI`, … at
`G = b.inv` (and `j = b.jb` for the forms); on `minkowskiMetric` they reduce to the existing
Minkowski definitions (`bdot_g_minkowski`, `Pform_g_minkowski`, …).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

/-! ### The Minkowski array `η` -/

lemma bmat_eq_diagonal : (bmat : Mat m) = Matrix.diagonal η := by
  ext a c; simp [bmat, Matrix.diagonal_apply]

lemma bmat_mul_bmat : (bmat : Mat m) * bmat = 1 := by
  rw [bmat_eq_diagonal, diagonal_mul_diagonal]
  ext a c; by_cases h : a = c <;> simp [Matrix.one_apply, h]

lemma bmat_transpose : (bmat : Mat m)ᵀ = bmat := by rw [bmat_eq_diagonal, diagonal_transpose]

lemma det_bmat : (bmat : Mat m).det = -1 := by
  rw [bmat_eq_diagonal, det_diagonal, Finset.prod_eq_single (0 : Fin m)]
  · exact η_zero
  · intro i _ hi; exact η_ne_zero hi
  · intro h; exact absurd (mem_univ _) h

lemma bmat_symM : SymM (bmat : Mat m) := fun a c => by
  simp only [bmat, of_apply]; split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all

/-! ### The structure -/

/-- An arbitrary constant Lorentzian metric `b = Lᵀ η L` on `ℝ^m`, with inverse and frame. -/
structure LorentzMetric (m : ℕ) [NeZero m] where
  /-- The covariant metric `b`. -/
  mat : Mat m
  /-- The inverse metric `b⁻¹`. -/
  inv : Mat m
  /-- An invertible frame `L` with `b = Lᵀ η L`. -/
  frame : Mat m
  mat_eq : mat = frame.transpose * bmat * frame
  inv_eq : inv = frame⁻¹ * bmat * (frame.transpose)⁻¹
  mul_inv : mat * inv = 1
  inv_mul : inv * mat = 1
  symm : IsSymmM mat
  inv_symm : IsSymmM inv
  det_frame_ne_zero : frame.det ≠ 0

namespace LorentzMetric

/-- The metric `Lᵀ η L` of an invertible frame `L`. -/
def ofFrame (L : Mat m) (hL : L.det ≠ 0) : LorentzMetric m where
  mat := Lᵀ * bmat * L
  inv := L⁻¹ * bmat * Lᵀ⁻¹
  frame := L
  mat_eq := rfl
  inv_eq := rfl
  mul_inv := by
    have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
    have hut : IsUnit Lᵀ.det := by rwa [det_transpose]
    simp only [Matrix.mul_assoc, cancel_left₁ hu]
    rw [← Matrix.mul_assoc bmat, bmat_mul_bmat, Matrix.one_mul, mul_nonsing_inv _ hut]
  inv_mul := by
    have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
    simp only [Matrix.mul_assoc, cancel_left₄ hu]
    rw [← Matrix.mul_assoc bmat, bmat_mul_bmat, Matrix.one_mul, nonsing_inv_mul _ hu]
  symm := by
    intro a c
    have h : (Lᵀ * bmat * L)ᵀ = Lᵀ * bmat * L := by
      rw [transpose_mul, transpose_mul, transpose_transpose, bmat_transpose, Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using (congrFun (congrFun h c) a)
  inv_symm := by
    intro a c
    have h : (L⁻¹ * bmat * Lᵀ⁻¹)ᵀ = L⁻¹ * bmat * Lᵀ⁻¹ := by
      rw [transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_transpose,
        transpose_nonsing_inv, bmat_transpose, Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using (congrFun (congrFun h c) a)
  det_frame_ne_zero := hL

variable (b : LorentzMetric m)

lemma inv_symM : SymM b.inv := b.inv_symm
lemma mat_symM : SymM b.mat := b.symm

lemma isUnit_frame : IsUnit b.frame.det := isUnit_iff_ne_zero.mpr b.det_frame_ne_zero

/-- Two metrics with the same frame are equal. -/
theorem ext_frame {b b' : LorentzMetric m} (h : b.frame = b'.frame) : b = b' := by
  obtain ⟨mat, inv, frame, hmat, hinv, _, _, _, _, _⟩ := b
  obtain ⟨mat', inv', frame', hmat', hinv', _, _, _, _, _⟩ := b'
  simp only at h
  subst h hmat hinv hmat' hinv'
  rfl

/-- The pullback `Mᵀ b M` by an invertible linear map `M`. -/
def pullback (M : Mat m) (hM : M.det ≠ 0) : LorentzMetric m :=
  ofFrame (b.frame * M) (by rw [det_mul]; exact mul_ne_zero b.det_frame_ne_zero hM)

lemma pullback_frame (M : Mat m) (hM : M.det ≠ 0) : (b.pullback M hM).frame = b.frame * M := rfl

lemma pullback_mat (M : Mat m) (hM : M.det ≠ 0) : (b.pullback M hM).mat = Mᵀ * b.mat * M := by
  simp only [pullback, ofFrame, b.mat_eq, transpose_mul, Matrix.mul_assoc]

lemma pullback_inv (M : Mat m) (hM : M.det ≠ 0) :
    (b.pullback M hM).inv = M⁻¹ * b.inv * Mᵀ⁻¹ := by
  simp only [pullback, ofFrame, b.inv_eq, transpose_mul, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- The density `j_b = |det L|`. -/
def jb : ℝ := |b.frame.det|

lemma jb_pos : 0 < b.jb := abs_pos.mpr b.det_frame_ne_zero

lemma jb_ne_zero : b.jb ≠ 0 := b.jb_pos.ne'

lemma det_mat : b.mat.det = -(b.frame.det ^ 2) := by
  rw [b.mat_eq, det_mul, det_mul, det_transpose, det_bmat]; ring

lemma det_mat_neg : b.mat.det < 0 := by
  rw [det_mat]; exact neg_neg_of_pos (pow_pos (abs_pos.mpr b.det_frame_ne_zero) 2 |>.trans_eq
    (sq_abs _))

/-- **`j_b = √|det b|`**. -/
theorem jb_eq_sqrt : b.jb = Real.sqrt |b.mat.det| := by
  rw [det_mat, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, jb]

lemma pullback_jb (M : Mat m) (hM : M.det ≠ 0) : (b.pullback M hM).jb = b.jb * |M.det| := by
  simp only [jb, pullback_frame, det_mul, abs_mul]

lemma trbI_inv_mat : trbI b.inv b.mat = m := by
  rw [trbI_eq, frobI_eq_trace, b.mat_symM.transpose_eq, b.inv_mul, trace_one, Fintype.card_fin]

end LorentzMetric

open LorentzMetric

/-- The Minkowski metric `η = diag(−1, 1, …, 1)` with identity frame. -/
def minkowskiMetric : LorentzMetric m where
  mat := bmat
  inv := bmat
  frame := 1
  mat_eq := by simp
  inv_eq := by simp
  mul_inv := bmat_mul_bmat
  inv_mul := bmat_mul_bmat
  symm := bmat_symM
  inv_symm := bmat_symM
  det_frame_ne_zero := by simp

@[simp] lemma minkowskiMetric_mat : (minkowskiMetric : LorentzMetric m).mat = bmat := rfl
@[simp] lemma minkowskiMetric_inv : (minkowskiMetric : LorentzMetric m).inv = bmat := rfl
@[simp] lemma minkowskiMetric_frame : (minkowskiMetric : LorentzMetric m).frame = 1 := rfl

lemma jb_minkowski : (minkowskiMetric : LorentzMetric m).jb = 1 := by simp [jb]

/-- Every constant Lorentzian metric is the pullback of `η` by its frame. -/
theorem eq_minkowski_pullback (b : LorentzMetric m) :
    b = minkowskiMetric.pullback b.frame b.det_frame_ne_zero :=
  ext_frame (by simp [pullback_frame])

lemma LorentzMetric.det_frame_inv_ne_zero (b : LorentzMetric m) : b.frame⁻¹.det ≠ 0 :=
  (isUnit_nonsing_inv_det _ b.isUnit_frame).ne_zero

/-- Pulling back by the inverse frame gives the Minkowski metric. -/
theorem pullback_frame_inv (b : LorentzMetric m) :
    b.pullback b.frame⁻¹ b.det_frame_inv_ne_zero = minkowskiMetric :=
  ext_frame (by simp [pullback_frame, mul_nonsing_inv _ b.isUnit_frame])


/-! ### A non-diagonal metric with `j_b ≠ 1` -/

/-- The frame `2·1 + E₀₁` (upper triangular, determinant `2^m`). -/
def shearFrame (hm : 1 < m) : Mat m := (2 : ℝ) • (1 : Mat m) + Matrix.single 0 ⟨1, hm⟩ 1

lemma shearFrame_upper (hm : 1 < m) : (shearFrame hm).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
  have h0 : ¬ (0 = i ∧ (⟨1, hm⟩ : Fin m) = j) := by
    rintro ⟨rfl, rfl⟩; exact absurd hij (by simp)
  simp [shearFrame, hne, Matrix.single_apply_of_ne _ _ _ _ _ h0]

lemma det_shearFrame (hm : 1 < m) : (shearFrame hm).det = 2 ^ m := by
  rw [det_of_isUpperTriangular (shearFrame_upper hm)]
  have hd : ∀ i : Fin m, shearFrame hm i i = 2 := by
    intro i
    have h0 : ¬ (0 = i ∧ (⟨1, hm⟩ : Fin m) = i) := by
      rintro ⟨rfl, h⟩; exact absurd (congrArg Fin.val h) (by simp)
    simp [shearFrame, Matrix.single_apply_of_ne _ _ _ _ _ h0]
  simp [hd]

lemma shearFrame_col0 (hm : 1 < m) {x : Fin m} (hx : x ≠ 0) : shearFrame hm x 0 = 0 := by
  simp [shearFrame, hx]

lemma shearFrame_00 (hm : 1 < m) : shearFrame hm 0 0 = 2 := by
  simp [shearFrame]

lemma shearFrame_01 (hm : 1 < m) : shearFrame hm 0 ⟨1, hm⟩ = 1 := by
  have h10 : (0 : Fin m) ≠ ⟨1, hm⟩ := fun h => by simpa using congrArg Fin.val h
  simp [shearFrame, h10]

lemma shearMetric_01 (hm : 1 < m) :
    ((shearFrame hm)ᵀ * (bmat : Mat m) * shearFrame hm) 0 ⟨1, hm⟩ = -2 := by
  rw [Matrix.mul_apply, bmat_eq_diagonal, Finset.sum_eq_single (0 : Fin m)]
  · rw [Matrix.mul_diagonal, Matrix.transpose_apply, shearFrame_00, shearFrame_01, η_zero]; ring
  · intro x _ hx
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, shearFrame_col0 hm hx]; ring
  · intro h; exact absurd (mem_univ _) h

/-- **A non-diagonal constant Lorentzian metric** (`m ≥ 2`): the frame `L = 2·1 + E₀₁` gives
`b = Lᵀ η L` with off-diagonal entry `b₀₁ = −2` and density `j_b = 2^m ≠ 1`. -/
theorem exists_nondiagonal_lorentzMetric (hm : 1 < m) :
    ∃ b : LorentzMetric m, b.mat 0 ⟨1, hm⟩ = -2 ∧ b.mat ≠ bmat ∧ b.jb = 2 ^ m ∧ b.jb ≠ 1 := by
  have hdet : (shearFrame hm).det ≠ 0 := by rw [det_shearFrame]; positivity
  have h01 : (LorentzMetric.ofFrame (shearFrame hm) hdet).mat 0 ⟨1, hm⟩ = -2 := shearMetric_01 hm
  refine ⟨LorentzMetric.ofFrame (shearFrame hm) hdet, h01, ?_, ?_, ?_⟩
  · intro h
    have h10 : (0 : Fin m) ≠ ⟨1, hm⟩ := fun h => by simpa using congrArg Fin.val h
    have := congrFun (congrFun h 0) ⟨1, hm⟩
    rw [h01] at this
    simp [bmat, h10] at this
  · simp [LorentzMetric.jb, LorentzMetric.ofFrame, det_shearFrame]
  · simp only [LorentzMetric.jb, LorentzMetric.ofFrame, det_shearFrame, abs_pow, abs_two]
    exact (one_lt_pow₀ one_lt_two (NeZero.ne m)).ne'

end VacuumTransport

end
