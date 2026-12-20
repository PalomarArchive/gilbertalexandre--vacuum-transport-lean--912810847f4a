module

public import VacuumTransport.GeneralLorentzian.Polarization

/-!
# Linear (`GL(m)`) congruence covariance of the contractions and of the Hessian symbol

For an invertible `M`, pulling back a metric `b ↦ Mᵀ b M` sends the inverse metric to
`M⁻¹ b⁻¹ M⁻ᵀ`, covectors to `Mᵀ ξ` and covariant two-tensors to `Mᵀ U M`. Every primitive
contraction is invariant (`bdotI_cov`, `trbI_cov`, `ipbI_cov`), `U_ξ` transforms as a covector
(`contrI_cov`), and therefore `j⁻¹ P_b`, `j⁻¹ B_b` and `j⁻¹ ∂_ξ P_b` are invariant while the Hessian
operator transforms contravariantly (`PopI_cov`). The density factor supplies `|det M|` in the
`LorentzMetric` layer.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

section Covariance

variable {R : Type*} [Field R] [CharZero R] {m : ℕ}
variable {M G : Matrix (Fin m) (Fin m) R} (hM : IsUnit M.det)
include hM

lemma isUnit_det_transpose : IsUnit Mᵀ.det := by rwa [det_transpose]

lemma cancel_left₁ (X : Matrix (Fin m) (Fin m) R) : M * (M⁻¹ * X) = X :=
  mul_nonsing_inv_cancel_left M X hM
lemma cancel_left₂ (X : Matrix (Fin m) (Fin m) R) : M⁻¹ * (M * X) = X :=
  nonsing_inv_mul_cancel_left M X hM
lemma cancel_left₃ (X : Matrix (Fin m) (Fin m) R) : Mᵀ * (Mᵀ⁻¹ * X) = X :=
  mul_nonsing_inv_cancel_left Mᵀ X (isUnit_det_transpose hM)
lemma cancel_left₄ (X : Matrix (Fin m) (Fin m) R) : Mᵀ⁻¹ * (Mᵀ * X) = X :=
  nonsing_inv_mul_cancel_left Mᵀ X (isUnit_det_transpose hM)

/-- The pulled-back inverse metric applied to a pulled-back covector. -/
lemma pull_mulVec (x : Fin m → R) :
    (M⁻¹ * G * Mᵀ⁻¹) *ᵥ (Mᵀ *ᵥ x) = M⁻¹ *ᵥ (G *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  simp only [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_transpose hM), Matrix.mul_one]

lemma bdotI_cov (x y : Fin m → R) :
    bdotI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ *ᵥ x) (Mᵀ *ᵥ y) = bdotI G x y := by
  rw [bdotI_eq, bdotI_eq, pull_mulVec hM, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hM, one_mulVec]

lemma contrI_cov (U : Matrix (Fin m) (Fin m) R) (x : Fin m → R) :
    contrI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ * U * M) (Mᵀ *ᵥ x) = Mᵀ *ᵥ contrI G U x := by
  rw [contrI_eq, contrI_eq, mulVec_transpose, mulVec_transpose, vecMul_vecMul, vecMul_vecMul,
    vecMul_vecMul, vecMul_vecMul]
  congr 1
  simp only [Matrix.mul_assoc, cancel_left₁ hM, cancel_left₄ hM]

lemma trbI_cov (U : Matrix (Fin m) (Fin m) R) :
    trbI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ * U * M) = trbI G U := by
  rw [trbI_eq, trbI_eq, frobI_eq_trace, frobI_eq_trace, transpose_mul, transpose_mul,
    transpose_transpose]
  simp only [Matrix.mul_assoc, cancel_left₄ hM]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]

lemma ipbI_cov (U W : Matrix (Fin m) (Fin m) R) :
    ipbI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ * U * M) (Mᵀ * W * M) = ipbI G U W := by
  have htt : (M⁻¹ * G * Mᵀ⁻¹)ᵀ = M⁻¹ * Gᵀ * Mᵀ⁻¹ := by
    rw [transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_transpose,
      transpose_nonsing_inv, Matrix.mul_assoc]
  rw [ipbI_eq, ipbI_eq, frobI_eq_trace, frobI_eq_trace, htt]
  simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv]
  simp only [Matrix.mul_assoc, cancel_left₁ hM, cancel_left₄ hM]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_transpose hM), Matrix.mul_one]


lemma qbI_cov (x : Fin m → R) : qbI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ *ᵥ x) = qbI G x := bdotI_cov hM x x

lemma BcoreI_cov (ξ ζ : Fin m → R) (U W : Matrix (Fin m) (Fin m) R) :
    BcoreI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) (Mᵀ *ᵥ ζ) (Mᵀ * W * M) = BcoreI G ξ U ζ W := by
  simp only [BcoreI, contrI_cov hM, bdotI_cov hM, trbI_cov hM, ipbI_cov hM]

lemma PcoreI_cov (ξ : Fin m → R) (U W : Matrix (Fin m) (Fin m) R) :
    PcoreI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) (Mᵀ * W * M) = PcoreI G ξ U W := by
  simp only [PcoreI, qbI, contrI_cov hM, bdotI_cov hM, trbI_cov hM, ipbI_cov hM]

lemma dPcoreI_cov (ξ ζ : Fin m → R) (U W : Matrix (Fin m) (Fin m) R) :
    dPcoreI (M⁻¹ * G * Mᵀ⁻¹) (Mᵀ *ᵥ ξ) (Mᵀ *ᵥ ζ) (Mᵀ * U * M) (Mᵀ * W * M) = dPcoreI G ξ ζ U W := by
  simp only [dPcoreI, contrI_cov hM, bdotI_cov hM, trbI_cov hM, ipbI_cov hM]

omit hM in
/-- Gauge tensors are carried to gauge tensors: `Mᵀ (x ⊙ y) M = (Mᵀ x) ⊙ (Mᵀ y)`. -/
lemma symI_cov (x y : Fin m → R) : Mᵀ * symI x y * M = symI (Mᵀ *ᵥ x) (Mᵀ *ᵥ y) := by
  rw [symI_eq_vecMulVec, symI_eq_vecMulVec, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec,
    vecMulVec_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose M y, ← mulVec_transpose M x]

omit hM in
lemma vecMulVec_inv_cov (p q : Fin m → R) :
    vecMulVec (M⁻¹ *ᵥ p) (M⁻¹ *ᵥ q) = M⁻¹ * vecMulVec p q * Mᵀ⁻¹ := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, transpose_nonsing_inv, transpose_transpose]

/-- **Contravariance of the Hessian operator** `P_b(ξ)` under pullback. -/
lemma PopI_cov (j : R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R) :
    PopI (M⁻¹ * G * Mᵀ⁻¹) j (Mᵀ *ᵥ ξ) (Mᵀ * U * M) = M⁻¹ * PopI G j ξ U * Mᵀ⁻¹ := by
  have e3 : (M⁻¹ * G * Mᵀ⁻¹) * (Mᵀ * U * M) * (M⁻¹ * G * Mᵀ⁻¹) = M⁻¹ * (G * U * G) * Mᵀ⁻¹ := by
    simp only [Matrix.mul_assoc, cancel_left₁ hM, cancel_left₄ hM]
  rw [PopI, PopI, contrI_cov hM, pull_mulVec hM, pull_mulVec hM, qbI_cov hM, trbI_cov hM,
    bdotI_cov hM, vecMulVec_inv_cov, vecMulVec_inv_cov, vecMulVec_inv_cov, e3]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul]

end Covariance

end VacuumTransport

end
