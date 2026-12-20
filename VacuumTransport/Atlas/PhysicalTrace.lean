module

public import VacuumTransport.Atlas.JointDefect

/-!
# Covariance of the physical trace on the principal kernel

The Euclidean radial derivative in the physical coefficient itself
depends on the chart. The kernel identity makes its trace depend only
on the inverse-metric pairing with the covector. This cancels the
normalizing factor and leaves exactly the Jacobian of the density.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

open scoped ComplexOrder

variable [NeZero m]

lemma pair_sum_comm {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ P, ∑ Q, ∑ B, ∑ C, f P Q B C =
      ∑ B, ∑ C, ∑ P, ∑ Q, f P Q B C := by
  let g (u v : ι × ι) := f u.1 u.2 v.1 v.2
  have h : ∑ u, ∑ v, g u v = ∑ v, ∑ u, g u v := Finset.sum_comm
  simpa only [Fintype.sum_prod_type, g] using h

omit [NeZero m] in
lemma unit_pull (M : Mat m) (P B : FI m) :
    (Mᵀ * Eu B * M) P.1 P.2 = entry M P B := by
  simp [entry, Eu, Matrix.mul_apply, Matrix.single_apply, ite_and]

omit [NeZero m] in
lemma mix_contract (M : Mat m) (D : FI m → FI m → ℝ)
    {β : Mat m → Mat m → ℝ} (hb : IsBilinArr β) :
    ∑ P, ∑ Q, β (Eu P) (Eu Q) *
      (∑ B, ∑ C, entry M Q B * entry M P C * D B C) =
      ∑ C, ∑ B, β (Mᵀ * Eu C * M) (Mᵀ * Eu B * M) * D B C := by
  simp only [Finset.mul_sum]
  rw [pair_sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun B _ => ?_
  rw [hb.expand (Mᵀ * Eu C * M) (Mᵀ * Eu B * M)]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [unit_pull, unit_pull]
  ring

lemma inv_of_mat {b c : LorentzMetric m} (h : c.mat = b.mat) : c.inv = b.inv := by
  calc
    c.inv = c.inv * (b.mat * b.inv) := by rw [b.mul_inv, Matrix.mul_one]
    _ = b.inv := by rw [← h, ← Matrix.mul_assoc, c.inv_mul, Matrix.one_mul]

lemma dP_mat_eq {b c : LorentzMetric m} (h : c.mat = b.mat) (ξ ζ : Cov m) :
    dP_g c ξ ζ = dP_g b ξ ζ := by
  have hj : c.jb = b.jb := by rw [c.jb_eq_sqrt, h, b.jb_eq_sqrt]
  funext U W
  rw [dP_g, dP_g, inv_of_mat h, hj]

lemma dP_swap (b : LorentzMetric m) (ξ ζ : Cov m) (U W : Mat m) :
    dP_g b ξ ζ U W = dP_g b ζ ξ U W := by
  rw [dP_g, dP_g, dPformI, dPformI, dPcoreI_comm ξ ζ b.inv_symM]

lemma dP_scale (b : LorentzMetric m) (ξ ζ : Cov m) (U W : Mat m) (t : ℝ) :
    dP_g b (t • ξ) (t • ζ) U W = t ^ 2 * dP_g b ξ ζ U W := by
  rw [dP_g_smul_dir, dP_swap b _ ζ, dP_g_smul_dir, dP_swap b ζ ξ]
  ring

lemma dP_change (b c : LorentzMetric m) {M : Mat m} (hM : M.det ≠ 0)
    (hc : c.mat = Mᵀ * b.mat * M) (ξ : Cov m) (U W : Mat m) (t : ℝ) :
    dP_g c (t • (Mᵀ *ᵥ ξ)) (c.mat *ᵥ (t • (Mᵀ *ᵥ ξ))) (Mᵀ * U * M) (Mᵀ * W * M) =
      t ^ 2 * (|M.det| * dP_g b ξ (b.mat *ᵥ (M *ᵥ (Mᵀ *ᵥ ξ))) U W) := by
  have he : c.mat = (b.pullback M hM).mat := hc.trans (b.pullback_mat M hM).symm
  rw [Matrix.mulVec_smul, dP_scale, dP_mat_eq he, hc, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← dP_g_pullback b hM ξ _ U W]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma bdot_change (b : LorentzMetric m) (M : Mat m) (ξ : Cov m) :
    bdot_g b ξ (b.mat *ᵥ (M *ᵥ (Mᵀ *ᵥ ξ))) = (Mᵀ *ᵥ ξ) ⬝ᵥ (Mᵀ *ᵥ ξ) := by
  have hm : b.matᵀ = b.mat := SymM.transpose_eq b.symm
  rw [bdot_g, bdotI_eq_raised b.inv_symM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hm, Matrix.mulVec_mulVec, b.mul_inv, Matrix.one_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

lemma dP_kernel (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (hn : ∑ i, ξ i ^ 2 = 1) (ζ : Cov m) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hs : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    (coefMat (dP_g b ξ ζ) * D).trace =
      (bdot_g b ξ ζ : ℂ) * (coefMat (dP_g b ξ (b.mat *ᵥ ξ)) * D).trace := by
  rw [trace_coefMat_eq_trace_symCoefMat hD hs (isBilinArr_dP _ _ _),
    trace_coefMat_eq_trace_symCoefMat hD hs (isBilinArr_dP _ _ _),
    trace_dP_sym b hm hξ ζ (isTimelike_frameTime b) hD hs hP,
    trace_dP_sym b hm hξ (b.mat *ᵥ ξ) (isTimelike_frameTime b) hD hs hP,
    bdot_g_mat_mulVec, hn]
  split_ifs <;> push_cast <;> ring

lemma dP_kernel_re (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (hn : ∑ i, ξ i ^ 2 = 1) (ζ : Cov m) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hs : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    ∑ P, ∑ Q, dP_g b ξ ζ (Eu P) (Eu Q) * (D Q P).re =
      bdot_g b ξ ζ * ∑ P, ∑ Q, dP_g b ξ (b.mat *ᵥ ξ) (Eu P) (Eu Q) * (D Q P).re := by
  have h := congrArg Complex.re (dP_kernel b hm hξ hn ζ hD hs hP)
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coefMat, Matrix.of_apply,
    Complex.re_sum, Complex.re_ofReal_mul] using h

theorem radial_trace (b c : LorentzMetric m) (hm : (m : ℝ) ≠ 2)
    {M : Mat m} (hM : M.det ≠ 0) (hc : c.mat = Mᵀ * b.mat * M)
    {ξ : Cov m} (hξ : ξ ≠ 0) (hn : ∑ i, ξ i ^ 2 = 1)
    {t : ℝ} (ht : t ^ 2 * ((Mᵀ *ᵥ ξ) ⬝ᵥ (Mᵀ *ᵥ ξ)) = 1)
    {D : Matrix (FI m) (FI m) ℂ} (hD : D.IsHermitian) (hs : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    ∑ P, ∑ Q, dP_g c (t • (Mᵀ *ᵥ ξ)) (c.mat *ᵥ (t • (Mᵀ *ᵥ ξ))) (Eu P) (Eu Q) *
      (∑ B, ∑ C, entry M Q B * entry M P C * (D B C).re) =
      |M.det| * ∑ P, ∑ Q, dP_g b ξ (b.mat *ᵥ ξ) (Eu P) (Eu Q) * (D Q P).re := by
  rw [mix_contract M (fun B C => (D B C).re) (isBilinArr_dP _ _ _)]
  let ζ := b.mat *ᵥ (M *ᵥ (Mᵀ *ᵥ ξ))
  let L := ∑ P, ∑ Q, dP_g b ξ ζ (Eu P) (Eu Q) * (D Q P).re
  calc
    _ = t ^ 2 * (|M.det| * L) := by
      simp only [L, ζ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      rw [dP_change b c hM hc]
      ring
    _ = _ := by
      unfold L ζ
      rw [dP_kernel_re b hm hξ hn _ hD hs hP, bdot_change]
      rw [mul_left_comm (t^2), ← mul_assoc (t^2), ht, one_mul]

variable {T : Transition m} {X Y : Source m}

theorem Related.trace_mix (h : T.Related X Y) :
    ∀ᵐ z ∂X.τ, z.1 ∈ T.e.target →
      ∑ P, ∑ Q, Y.H.physCoef P Q (T.move z).1 (T.move z).2 * T.mix X Q P z =
      |(T.J (T.e.symm z.1)).det| *
        ∑ P, ∑ Q, X.H.physCoef P Q z.1 z.2 * X.D Q P z := by
  filter_upwards [X.H.ae_good] with z hz
  intro hx
  have hm := h.metric (T.e.symm z.1) (T.e.map_target hx)
  rw [T.e.right_inv hx] at hm
  have ht : ‖T.A z‖⁻¹ ^ 2 * (cv (T.A z) ⬝ᵥ cv (T.A z)) = 1 := by
    have hr : cv (T.A z) ⬝ᵥ cv (T.A z) = ‖T.A z‖ ^ 2 := (T.r_eq z).symm
    rw [hr, inv_pow]
    exact inv_mul_cancel₀ (T.r_pos hx).ne'
  rw [T.move_eq hx]
  exact radial_trace _ _ X.H.dim (T.det_ne (T.e.map_target hx)) hm
    (cv_ne_zero z) (sum_sq_cv z) ht hz.1.isHermitian hz.2.1 hz.2.2

end Transition

end VacuumTransport.Atlas
