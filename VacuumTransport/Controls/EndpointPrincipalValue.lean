module

public import VacuumTransport.Controls.EndpointDini

/-!
# The Riesz principal value on Schwartz functions

A regularization of the Euclidean length and integration by parts give
the singular kernel directly in the Fourier convention used for (M18).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

lemma δ_tendsto : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun ε : ℝ => ε^3) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 3,
      eventually_mem_nhdsWithin.mono fun _ h => pow_pos h _⟩
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_inv_nhdsGT_zero.comp hp))

lemma core_tendsto (ξ : E) :
    Tendsto (fun ε : ℝ => core ε ξ) (𝓝[>] 0) (𝓝 ‖ξ‖) := by
  have h := ((tendsto_const_nhds (x := ‖ξ‖^2)).add (δ_tendsto.pow 2)).sqrt
  rw [show (0:ℝ)^2 = 0 by norm_num,add_zero,Real.sqrt_sq (norm_nonneg _)] at h
  exact h

lemma D_core_tendsto (a : Fin m) (ξ : E) :
    Tendsto (fun ε : ℝ => D a (core ε) ξ) (𝓝[>] 0) (𝓝 (ξ a / ‖ξ‖)) := by
  have he (ε : ℝ) : D a (core ε) ξ = ξ a / core ε ξ :=
    (eq_div_iff (core_pos ε ξ).ne').mpr ((mul_comm _ _).trans (core_partial _ _ _))
  simp_rw [he]
  by_cases hx : ξ = 0
  · simp [hx]
  exact tendsto_const_nhds.div (core_tendsto _) (norm_ne_zero_iff.mpr hx)

lemma core_dom (U : 𝓢(E,ℂ)) {ε : ℝ} (hε : 0 < ε) (ξ : E) :
    ‖core ε ξ • U ξ‖ ≤ ‖ξ‖ * ‖U ξ‖ + ‖U ξ‖ := by
  rw [norm_smul,Real.norm_of_nonneg (core_pos _ _).le]
  have h : core ε ξ ≤ ‖ξ‖ + 1 :=
    (radius_le ε (norm_nonneg _)).trans (add_le_add le_rfl (δ_le hε))
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

lemma core_dom_integrable (U : 𝓢(E,ℂ)) :
    Integrable fun ξ => ‖ξ‖ * ‖U ξ‖ + ‖U ξ‖ := by
  simpa only [pow_one] using! (U.integrable_pow_mul volume 1).add U.integrable.norm

lemma D_core_dom (a : Fin m) (U : 𝓢(E,ℂ)) (ε : ℝ) (ξ : E) :
    ‖D a (core ε) ξ • U ξ‖ ≤ ‖U ξ‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (core_partial_le _ _ _)

lemma core_integrable (U : 𝓢(E,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => core ε ξ • U ξ) :=
  (core_dom_integrable U).mono'
    ((core_smooth ε).continuous.smul U.continuous).aestronglyMeasurable
    (Eventually.of_forall (core_dom U hε))

lemma D_core_integrable (a : Fin m) (U : 𝓢(E,ℂ)) (ε : ℝ) :
    Integrable (fun ξ => D a (core ε) ξ • U ξ) := by
  have hc : Continuous (D a (core ε) (m := m)) := by
    unfold D
    exact ((core_smooth ε).continuous_fderiv (by simp)).clm_apply continuous_const
  exact U.integrable.norm.mono' (hc.smul U.continuous).aestronglyMeasurable
    (Eventually.of_forall (D_core_dom a U ε))

lemma ibp_core (a : Fin m) (U : 𝓢(E,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    (∫ ξ, core ε ξ • dj a U ξ) = -(∫ ξ, D a (core ε) ξ • U ξ) :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := core ε) (g := ⇑U) (v := ev a) (D_core_integrable a U ε)
    (by simpa only [dj_apply] using core_integrable (dj a U) hε)
    (core_integrable U hε) (fun ξ _ => (core_smooth ε).differentiable (by simp) ξ)
    (fun ξ _ => U.differentiable ξ)

lemma integral_core_limit (U : 𝓢(E,ℂ)) :
    Tendsto (fun ε : ℝ => ∫ ξ, core ε ξ • U ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, ‖ξ‖ • U ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ => ‖ξ‖ * ‖U ξ‖ + ‖U ξ‖) ?_ ?_ (core_dom_integrable U) ?_
  · exact eventually_mem_nhdsWithin.mono fun _ h => (core_integrable U h).aestronglyMeasurable
  · exact eventually_mem_nhdsWithin.mono fun _ h => Eventually.of_forall (core_dom U h)
  · exact Eventually.of_forall fun ξ => (core_tendsto ξ).smul tendsto_const_nhds

lemma integral_D_core_limit (a : Fin m) (U : 𝓢(E,ℂ)) :
    Tendsto (fun ε : ℝ => ∫ ξ, D a (core ε) ξ • U ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, (ξ a / ‖ξ‖) • U ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖U ξ‖)
    (Eventually.of_forall fun ε => (D_core_integrable a U ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall (D_core_dom a U ε))
    U.integrable.norm ?_
  exact Eventually.of_forall fun ξ => (D_core_tendsto a ξ).smul tendsto_const_nhds

theorem ibp_length (a : Fin m) (U : 𝓢(E,ℂ)) :
    (∫ ξ, (‖ξ‖ : ℂ) * dj a U ξ) = -(∫ ξ, rieszSym a ξ * U ξ) := by
  have h := tendsto_nhds_unique (integral_core_limit (dj a U))
    ((integral_D_core_limit a U).neg.congr'
      (eventually_mem_nhdsWithin.mono fun _ h => (ibp_core a U h).symm))
  simpa only [rieszSym,Complex.real_smul] using h

end VacuumTransport.Endpoint
