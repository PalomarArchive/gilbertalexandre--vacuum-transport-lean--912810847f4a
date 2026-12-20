module

public import VacuumTransport.Controls.EndpointFractional

/-!
# The Riesz transform of a radial derivative at the origin

By orthogonal invariance, every diagonal derivative contributes the same
fraction of the scalar order-one multiplier. The even quadratic part
of a Minkowski pullback is annihilated at the origin.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma norm_riesz (a : Fin m) (ξ : E) : ‖rieszSym a ξ‖ ≤ 1 := by
  rw [rieszSym,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_norm]
  by_cases h : ξ = 0
  · simp [h]
  rw [div_le_one (norm_pos_iff.mpr h)]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ a

lemma riesz_integrable (a : Fin m) (U : 𝓢(E, ℂ)) :
    Integrable (fun ξ => rieszSym a ξ * 𝓕 (⇑U) ξ) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 U).integrable.bdd_mul (c := 1)
    (measurable_of_continuousOn_compl_singleton 0
      (contDiffOn_rieszSym a).continuousOn).aestronglyMeasurable
    (Eventually.of_forall (norm_riesz a))

lemma at_zero (a : Fin m) (U : 𝓢(E, ℂ)) :
    symbolOp (rieszSym a) U 0 = ∫ ξ, rieszSym a ξ * 𝓕 (⇑U) ξ := by
  simp [symbolOp,Real.fourierInv_eq]

lemma fourier_rotate (L : E ≃ₗᵢ[ℝ] E) {U : E → ℂ} (hU : ∀ x, U (L x) = U x) (ξ : E) :
    𝓕 U (L ξ) = 𝓕 U ξ := by
  rw [Real.fourier_eq,Real.fourier_eq,← rotate_integral L]
  simp only [L.inner_map_map,hU]

lemma riesz_partial_eq (a b : Fin m) (u : 𝓢(E, ℂ)) (hu : Function.IsRadial (⇑u)) :
    symbolOp (rieszSym a) (dj a u) 0 = symbolOp (rieszSym b) (dj b u) 0 := by
  obtain ⟨L,hL⟩ : ∃ L : E ≃ₗᵢ[ℝ] E, L (coordDir b) = coordDir a :=
    ⟨_,Submodule.reflection_sub (by simp [coordDir])⟩
  have hv : ∀ x : E, u (L x) = u x := fun x => hu (L.norm_map x)
  have hc (ξ : E) : (L ξ) a = ξ b := by
    rw [← inner_coordDir,← inner_coordDir,← hL,L.inner_map_map]
  rw [at_zero,at_zero,← rotate_integral L]
  simp only [rieszSym,L.norm_map,hc,fourier_lineDeriv_apply,fourier_rotate L hv]

lemma riesz_trace (ξ : E) : ∑ a, rieszSym a ξ * (ξ a : ℂ) = ‖ξ‖ := by
  have h : ∑ a, ξ a / ‖ξ‖ * ξ a = ‖ξ‖ := by
    simp_rw [div_mul_eq_mul_div,← sq]
    rw [← Finset.sum_div,← EuclideanSpace.real_norm_sq_eq]
    by_cases h : ξ = 0
    · simp [h]
    field_simp
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,rieszSym] using congrArg Complex.ofReal h

lemma riesz_sum (u : 𝓢(E, ℂ)) :
    ∑ a, symbolOp (rieszSym a) (dj a u) 0 =
      (2 * π * Complex.I) * ∫ ξ, (‖ξ‖ : ℂ) * 𝓕 (⇑u) ξ := by
  simp_rw [at_zero]
  rw [← integral_finsetSum _ (fun i _ => riesz_integrable i (dj i u)),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp_rw [fourier_lineDeriv_apply]
  rw [← riesz_trace ξ,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem riesz_radial [NeZero m] (a : Fin m) (u : 𝓢(E, ℂ)) (hu : Function.IsRadial (⇑u)) :
    (mass a : ℂ) * m * symbolOp (rieszSym a) (dj a u) 0 =
      (2 * π * Complex.I) * ∫ x, (u 0 - u x) / (‖x‖ : ℂ)^(m+1) := by
  have h := riesz_sum u
  simp_rw [fun i => riesz_partial_eq i a u hu,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  rw [mul_assoc,h,← fractional_identity a u (fun x => hu (norm_neg x))]
  ring

lemma riesz_even (a : Fin m) (w : 𝓢(E, ℂ)) (hw : ∀ x, w (-x) = w x) :
    symbolOp (rieszSym a) w 0 = 0 := by
  have h (ξ : E) : 𝓕 (⇑w) (-ξ) = 𝓕 (⇑w) ξ :=
    fourier_rotate (LinearIsometryEquiv.neg ℝ) hw ξ
  rw [at_zero]
  have e := integral_neg_eq_self (fun ξ => rieszSym a ξ * 𝓕 (⇑w) ξ)
  simp only [h,rieszSym,PiLp.neg_apply,norm_neg,neg_div,Complex.ofReal_neg,neg_mul,integral_neg] at e
  exact neg_eq_self.mp (e volume)

end VacuumTransport.Endpoint
