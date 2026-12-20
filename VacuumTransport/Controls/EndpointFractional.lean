module

public import VacuumTransport.Controls.EndpointKernel
public import VacuumTransport.HarmonicAnalysis.MixedAngular

/-!
# Fractional difference identity on Schwartz functions

Switch the nonnegative angular kernel and a Schwartz Fourier density.
Absolute integrability follows from a first Fourier moment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma kernel_mass (a : Fin m) (ξ : E) :
    ∫ x, kernel ξ x = mass a * ‖ξ‖ := symbol_eq a ξ

lemma kernel_product_integrable [NeZero m] (U : 𝓢(E, ℂ)) :
    Integrable (Function.uncurry fun ξ x => (kernel ξ x : ℂ) * U ξ)
      (volume.prod volume) := by
  apply (integrable_prod_iff ?_).mpr
  · refine ⟨Eventually.of_forall (fun ξ => (kernel_integrable ξ).ofReal.mul_const (U ξ)),?_⟩
    let a : Fin m := 0
    simp only [Function.uncurry, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (kernel_nonneg _ _), integral_mul_const,kernel_mass a,mul_assoc]
    simpa only [pow_one] using (U.integrable_pow_mul volume 1).const_mul (mass a)
  · unfold Function.uncurry kernel
    apply Measurable.aestronglyMeasurable
    fun_prop

lemma norm_fourier_integrable (U : 𝓢(E, ℂ)) :
    Integrable fun ξ => (‖ξ‖ : ℂ) * U ξ := by
  refine (U.integrable_pow_mul volume 1).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun ξ => by simp

lemma cos_multiplier (t : ℝ) (w : ℂ) :
    (Real.cos (2 * π * t) : ℂ) * w =
      (Real.fourierChar t • w + Real.fourierChar (-t) • w) / 2 := by
  rw [Complex.ofReal_cos,Complex.cos,Circle.smul_def,Circle.smul_def,smul_eq_mul,
    smul_eq_mul,Real.fourierChar_apply,Real.fourierChar_apply,mul_neg,Complex.ofReal_neg]
  ring

lemma cos_inverse (U : 𝓢(E, ℂ)) (x : E) :
    (∫ ξ, (Real.cos (2 * π * ⟪ξ,x⟫) : ℂ) * U ξ) =
      (𝓕⁻ (⇑U) x + 𝓕⁻ (⇑U) (-x)) / 2 := by
  rw [Real.fourierInv_eq,Real.fourierInv_eq,← integral_add
    (Mixed.inv_integral U.integrable x) (Mixed.inv_integral U.integrable (-x)),
    ← integral_div]
  simp only [inner_neg_right,cos_multiplier]

lemma kernel_inverse (U : 𝓢(E, ℂ)) (x : E) :
    (∫ ξ, (kernel ξ x : ℂ) * U ξ) =
      (𝓕⁻ (⇑U) 0 - (𝓕⁻ (⇑U) x + 𝓕⁻ (⇑U) (-x)) / 2) / (‖x‖ : ℂ)^(m+1) := by
  have hc : Integrable fun ξ => (Real.cos (2 * π * ⟪ξ,x⟫) : ℂ) * U ξ := by
    refine U.integrable.norm.mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have h0 : 𝓕⁻ (⇑U) 0 = ∫ ξ, U ξ := by simp [Real.fourierInv_eq]
  rw [h0,← cos_inverse U,← integral_sub U.integrable hc,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [kernel,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  ring

theorem fractional_identity [NeZero m] (a : Fin m) (u : 𝓢(E, ℂ))
    (hu : ∀ x, u (-x) = u x) :
    (mass a : ℂ) * (∫ ξ, (‖ξ‖ : ℂ) * 𝓕 (⇑u) ξ) =
      ∫ x, (u 0 - u x) / (‖x‖ : ℂ)^(m+1) := by
  have h := integral_integral_swap (kernel_product_integrable (𝓕 u))
  simp only [integral_mul_const,integral_complex_ofReal,kernel_mass a,
    Complex.ofReal_mul,mul_assoc,integral_const_mul, kernel_inverse] at h
  simp only [SchwartzMap.fourier_coe, fourierInv_fourier_schwartz,hu] at h
  simpa only [add_self_div_two] using h

end VacuumTransport.Endpoint
