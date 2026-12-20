module

public import Mathlib

/-!
# A first-order fractional difference kernel

The nonnegative second-difference kernel gives the order-one Fourier
multiplier. Its mass is finite, rotation invariant and homogeneous.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

def kernel (ξ x : E) : ℝ :=
  (1 - Real.cos (2 * π * ⟪ξ,x⟫)) / ‖x‖ ^ (m + 1)

def symbol (ξ : E) : ℝ := ∫ x, kernel ξ x

def mass (a : Fin m) := symbol (EuclideanSpace.single a 1)

lemma kernel_nonneg (ξ x : E) : 0 ≤ kernel ξ x :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

lemma kernel_measurable (ξ : E) : Measurable (kernel ξ) := by
  unfold kernel
  fun_prop

lemma one_sub_cos (z : ℝ) : 1 - Real.cos (2*z) ≤ 2 * z ^ 2 := by
  rw [Real.cos_two_mul]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := z)) 2
  rw [sq_abs, sq_abs] at h
  linarith [Real.sin_sq_add_cos_sq z]

lemma kernel_bound (ξ x : E) :
    kernel ξ x ≤ min (2 * (π * ‖ξ‖)^2 * ‖x‖^2) 2 / ‖x‖^(m+1) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_min
  · rw [mul_assoc 2]
    refine (one_sub_cos _).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ x) 2
    rw [sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg π)]
  · linarith [Real.neg_one_le_cos (2 * π * ⟪ξ,x⟫)]

lemma inv_sq_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Ioi r) := by
  simpa using integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) hr

section
variable [NeZero m]

lemma radial_cancel (r a : ℝ) (hr : 0 < r) :
    r^(m-1) * (a / r^(m+1)) = a / r^2 := by
  have hm : 0 < m := NeZero.pos _
  rw [show m+1 = (m-1)+2 by omega, pow_add]
  field_simp

private lemma major_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : E => min (a * ‖x‖^2) 2 / ‖x‖^(m+1)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => min (a*r^2) 2 / r^(m+1))]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun _ : ℝ => a) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by simp)
    apply h.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp : 0 < r := hr.1
    rw [radial_cancel _ _ hp,Real.norm_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (min_le_left _ _)
  · apply ((inv_sq_integrable zero_lt_one).const_mul 2).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := zero_lt_one.trans hr
    rw [radial_cancel _ _ hp,Real.norm_of_nonneg (by positivity),← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)

lemma kernel_integrable (ξ : E) : Integrable (kernel ξ) := by
  refine (major_integrable (m := m) (show 0 ≤ 2 * (π * ‖ξ‖)^2 by positivity)).mono'
    (kernel_measurable ξ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact (Real.norm_of_nonneg (kernel_nonneg ξ x)).trans_le (kernel_bound ξ x)


end

lemma rotate_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] E) (f : E → F) :
    (∫ x, f (L x)) = ∫ x, f x :=
  L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding f

lemma symbol_radial : Function.IsRadial (symbol (m := m)) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro L
  funext ξ
  rw [Function.comp_apply,symbol, ← rotate_integral L]
  simp only [symbol,kernel,L.inner_map_map,L.norm_map]

lemma symbol_smul (ξ : E) {t : ℝ} (ht : 0 < t) :
    symbol (t • ξ) = t * symbol ξ := by
  have h (x : E) : kernel (t • ξ) x = t^(m+1) * kernel ξ (t • x) := by
    simp only [kernel,real_inner_smul_left,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg ht.le,mul_pow]
    rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ (pow_ne_zero _ ht.ne')]
  simp only [symbol,h]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := ht.le),
    finrank_euclideanSpace_fin,smul_eq_mul,pow_succ]
  field_simp

lemma symbol_eq (a : Fin m) (ξ : E) : symbol ξ = mass a * ‖ξ‖ := by
  by_cases h : ξ = 0
  · simp [h,symbol,kernel]
  rw [symbol_radial (a := ξ) (b := ‖ξ‖ • EuclideanSpace.single a 1)
    (by simp [norm_smul]),symbol_smul _ (norm_pos_iff.mpr h),mul_comm]
  rfl

variable [NeZero m]

theorem mass_pos (a : Fin m) : 0 < mass a := by
  let u : E := EuclideanSpace.single a 1
  let x : E := (1/2 : ℝ) • u
  have hn : ‖u‖ = 1 := by simp [u]
  have hx : ‖x‖ = 1/2 := by norm_num [x,norm_smul,hn]
  have hc : ContinuousAt (kernel u) x := by
    unfold kernel
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [hx]; positivity)
  have hp : 0 < kernel u x := by
    have h : ⟪u,x⟫ = 1/2 := by simp [x,real_inner_smul_right,hn]
    rw [kernel,h,hx,show 2 * π * (1 / 2) = π by ring,Real.cos_pi]
    positivity
  apply (integral_pos_iff_support_of_nonneg (kernel_nonneg u) (kernel_integrable u)).mpr
  exact volume.measure_pos_of_mem_nhds (x := x)
    (hc.eventually (isOpen_ne.mem_nhds hp.ne'))

end VacuumTransport.Endpoint
