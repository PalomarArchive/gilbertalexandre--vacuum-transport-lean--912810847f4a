module

public import VacuumTransport.Controls.EndpointPrincipalValue
public import VacuumTransport.Microlocal.Modulation

/-!
# The Riesz kernel in principal-value form

This identifies the exact odd kernel at each point of a Schwartz input.
The cancelled integral is absolutely convergent, while the original kernel
is integrated only with a positive inner cutoff before passage to the limit.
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

variable [NeZero m]

lemma inverse_derivative (a : Fin m) (U : 𝓢(E,ℂ)) (x : E) :
    𝓕⁻ (⇑(dj a (𝓕 U))) x = -2 * π * Complex.I * (x a : ℂ) * U x := by
  change 𝓕⁻ (⇑(dS (𝓕 U) a)) x = _
  rw [Real.fourierInv_eq_fourier_neg,← SchwartzMap.fourier_coe,fourier_dS,
    SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,← Real.fourierInv_eq_fourier_neg,
    fourierInv_fourier_schwartz,PiLp.neg_apply,Complex.ofReal_neg]
  ring

def paired (a : Fin m) (U : 𝓢(E,ℂ)) (x : E) :=
  (x a : ℂ) * (U x - U (-x)) / (‖x‖ : ℂ)^(m+1)

lemma paired_formula (a : Fin m) (U : 𝓢(E,ℂ)) (x : E) :
    (∫ ξ, (kernel ξ x : ℂ) * dj a (𝓕 U) ξ) =
      π * Complex.I * paired a U x := by
  rw [kernel_inverse,inverse_derivative a U 0,inverse_derivative a U x,
    inverse_derivative a U (-x),PiLp.neg_apply,Complex.ofReal_neg,paired]
  simp only [PiLp.zero_apply,Complex.ofReal_zero]
  ring

lemma paired_integrable (a : Fin m) (U : 𝓢(E,ℂ)) :
    Integrable (paired a U) := by
  have hi := (kernel_product_integrable (dj a (𝓕 U))).integral_prod_right
  simp only [Function.uncurry,paired_formula] at hi
  have h : (π:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  simpa only [← mul_assoc,inv_mul_cancel₀ h,one_mul] using hi.const_mul ((π:ℂ) * Complex.I)⁻¹

lemma paired_identity (a : Fin m) (U : 𝓢(E,ℂ)) :
    (π:ℂ) * Complex.I * (∫ x, paired a U x) =
      -(mass a : ℂ) * symbolOp (rieszSym a) U 0 := by
  have h := integral_integral_swap (kernel_product_integrable (dj a (𝓕 U)))
  simp only [integral_mul_const,integral_complex_ofReal,kernel_mass a,
    Complex.ofReal_mul,mul_assoc,integral_const_mul,paired_formula] at h
  rw [mul_assoc,← h,ibp_length,at_zero,SchwartzMap.fourier_coe]
  ring

def truncated (a : Fin m) (U : 𝓢(E,ℂ)) (r : ℝ) (x : E) :=
  if r < ‖x‖ then (x a : ℂ) * U x / (‖x‖ : ℂ)^(m+1) else 0

omit [NeZero m] in
lemma truncated_integrable (a : Fin m) (U : 𝓢(E,ℂ)) {r : ℝ} (hr : 0 < r) :
    Integrable (truncated a U r) := by
  refine ((U.integrable_pow_mul volume 1).div_const (r^(m+1))).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold truncated
    apply Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    · fun_prop
    · exact measurable_const
  · rw [truncated,pow_one]
    split_ifs with hx
    · rw [norm_div,norm_pow,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (PiLp.norm_apply_le _ _) (norm_nonneg _)) (by positivity)
        (pow_le_pow_left₀ hr.le hx.le _)
    · rw [norm_zero]
      positivity

omit [NeZero m] in
lemma pair_truncated (a : Fin m) (U : 𝓢(E,ℂ)) (r : ℝ) (x : E) :
    truncated a U r x + truncated a U r (-x) =
      if r < ‖x‖ then paired a U x else 0 := by
  simp only [truncated,norm_neg,PiLp.neg_apply,Complex.ofReal_neg,paired]
  split_ifs <;> ring

lemma tendsto_truncated (a : Fin m) (U : 𝓢(E,ℂ)) :
    Tendsto (fun r => 2 * ∫ x, truncated a U r x) (𝓝[>] 0)
      (𝓝 (∫ x, paired a U x)) := by
  let V := fun r x => truncated a U r x + truncated a U r (-x)
  have hi {r} (hr : 0 < r) := truncated_integrable a U hr
  have hj {r} (hr : 0 < r) : Integrable fun x => truncated a U r (-x) :=
    (hi hr).comp_neg
  have h : Tendsto (fun r => ∫ x, V r x) (𝓝[>] 0) (𝓝 (∫ x, paired a U x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖paired a U x‖)
      (eventually_mem_nhdsWithin.mono fun _ h =>
        ((hi h).add (hj h)).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_)
      (paired_integrable a U).norm ?_
    · dsimp only [V]
      rw [pair_truncated]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · filter_upwards [Measure.ae_ne volume (0:E)] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hx))] with r hr
      dsimp only [V]
      rw [pair_truncated,ite_eq_left hr]
  refine h.congr' (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  dsimp only [V]
  rw [integral_add (hi hr) (hj hr),integral_neg_eq_self,two_mul]

def centered (U : 𝓢(E,ℂ)) (z : E) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ewave z) (𝓕 U))

omit [NeZero m] in
lemma fourier_centered (U : 𝓢(E,ℂ)) (z ξ : E) :
    𝓕 (⇑(centered U z)) ξ = ewave z ξ * 𝓕 (⇑U) ξ := by
  rw [← SchwartzMap.fourier_coe,centered,FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ewave z),smul_eq_mul,
    SchwartzMap.fourier_coe]

omit [NeZero m] in
lemma centered_apply (U : 𝓢(E,ℂ)) (z x : E) : centered U z x = U (x + z) := by
  rw [← fourierInv_fourier_schwartz (centered U z),← fourierInv_fourier_schwartz U,
    Real.fourierInv_eq,Real.fourierInv_eq]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    simp only [fourier_centered,ewave,inner_add_right,AddChar.map_add_eq_mul,Circle.smul_def,
      Circle.coe_mul,smul_eq_mul,mul_assoc])

omit [NeZero m] in
lemma center_symbol (a : Fin m) (U : 𝓢(E,ℂ)) (z : E) :
    symbolOp (rieszSym a) (centered U z) 0 = symbolOp (rieszSym a) U z := by
  rw [at_zero,symbolOp,Real.fourierInv_eq]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    simp only [fourier_centered,ewave,Circle.smul_def,smul_eq_mul]
    ring)

def rieszConstant (a : Fin m) : ℂ := 2 * π * Complex.I / (mass a : ℂ)

lemma rieszConstant_ne_zero (a : Fin m) : rieszConstant a ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    (by exact_mod_cast (mass_pos a).ne')

omit [NeZero m] in
lemma truncated_centered (a : Fin m) (U : 𝓢(E,ℂ)) (r : ℝ) (z : E) :
    (∫ y in {y : E | r < ‖y‖}, (y a : ℂ) * U (z-y) / (‖y‖ : ℂ)^(m+1)) =
      -(∫ y, truncated a (centered U z) r y) := by
  rw [← integral_neg_eq_self (truncated a (centered U z) r),← integral_neg,
    ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Set.indicator,mem_ofPred_eq,truncated,PiLp.neg_apply,Complex.ofReal_neg,
      centered_apply,norm_neg,sub_eq_add_neg,add_comm (-x) z]
    split_ifs <;> ring)

theorem riesz_principal_value (a : Fin m) (U : 𝓢(E,ℂ)) (z : E) :
    Tendsto (fun r => rieszConstant a *
      ∫ y in {y : E | r < ‖y‖}, (y a : ℂ) * U (z-y) / (‖y‖ : ℂ)^(m+1))
      (𝓝[>] 0) (𝓝 (symbolOp (rieszSym a) U z)) := by
  have h := paired_identity a (centered U z)
  rw [center_symbol] at h
  have hm : (mass a : ℂ) ≠ 0 := by exact_mod_cast (mass_pos a).ne'
  have he : -(π:ℂ) * Complex.I / (mass a : ℂ) *
      (∫ x, paired a (centered U z) x) = symbolOp (rieszSym a) U z := by
    field_simp
    linear_combination -h
  rw [← he]
  refine ((tendsto_truncated a (centered U z)).const_mul
    (-(π:ℂ) * Complex.I / (mass a : ℂ))).congr' ?_
  exact Eventually.of_forall fun r => by
    dsimp only
    rw [truncated_centered,rieszConstant]
    ring

end VacuumTransport.Endpoint
