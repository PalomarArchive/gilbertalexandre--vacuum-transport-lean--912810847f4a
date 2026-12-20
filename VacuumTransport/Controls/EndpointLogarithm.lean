module

public import VacuumTransport.Controls.EndpointCenter

/-!
# Logarithmic growth of the regularized radial transform

Two elementary resolvents bound the radial integral on the unit ball.
The exterior contribution stays bounded independently of the smoothing scale.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma radius_sq (ε r : ℝ) : (radius ε r)^2 = r^2 + δ ε ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma le_radius (ε r : ℝ) : r ≤ radius ε r := by
  nlinarith [radius_pos ε r,radius_sq ε r,sq_nonneg (δ ε)]

lemma radius_le (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) : radius ε r ≤ r + δ ε := by
  nlinarith [radius_sq ε r,δ_pos ε,mul_nonneg hr (δ_pos ε).le]

lemma scalar_inside (ε : ℝ) {r : ℝ} (hr : 0 < r) (h : r ≤ 1) :
    scalarDensity ε r = (radius ε r + δ ε)⁻¹ := by
  have hδ := δ_pos ε
  have hp := radius_pos ε r
  rw [scalarDensity,cutoffR_one hr.le h,one_mul]
  field_simp
  nlinarith [radius_sq ε r]

lemma scalar_inside_bound (ε : ℝ) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    scalarDensity ε r ∈ Icc ((r + 2*δ ε)⁻¹) ((r + δ ε)⁻¹) := by
  rw [scalar_inside ε hr.1 hr.2]
  have := δ_pos ε
  have := radius_pos ε r
  have hr' := hr.1
  exact ⟨inv_anti₀ (by positivity) (by linarith [radius_le ε hr'.le]),
    inv_anti₀ (by positivity) (by linarith [le_radius ε r])⟩

lemma resolvent_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => (r+a)⁻¹) (Ioc (0:ℝ) 1) := by
  apply IntegrableOn.mono_set (t := Icc (0:ℝ) 1) _ Ioc_subset_Icc_self
  exact ContinuousOn.integrableOn_compact isCompact_Icc (fun r hr =>
    ((continuousAt_id.add continuousAt_const).inv₀ (show r+a ≠ 0 from
      (add_pos_of_nonneg_of_pos hr.1 ha).ne')).continuousWithinAt)

lemma scalar_inside_int (ε : ℝ) : IntegrableOn (scalarDensity ε) (Ioc 0 1) := by
  apply (resolvent_integrable (δ_pos ε)).mono'
  · unfold scalarDensity cutoffR radius
    have hc := cutoffSqu.continuous
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h := scalar_inside_bound ε hr
  have hp := δ_pos ε
  have hr' := hr.1
  exact (Real.norm_of_nonneg ((show 0 ≤ (r+2*δ ε)⁻¹ by positivity).trans h.1)).trans_le h.2

lemma resolvent_integral {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioc (0:ℝ) 1, (r+a)⁻¹) = Real.log (1+a) - Real.log a := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun r : ℝ => r⁻¹),zero_add,
    integral_inv (by rw [uIcc_of_le (by linarith)]; exact fun h => ha.not_ge h.1),
    Real.log_div (by positivity) ha.ne']

lemma inside_error {ε : ℝ} (hε : 0 < ε) :
    |(∫ r in Ioc (0:ℝ) 1, scalarDensity ε r) - (ε^3)⁻¹| ≤ 1 := by
  have h := δ_pos ε
  have h₂ : 0 < 2 * δ ε := by positivity
  have he : Real.log (δ ε) = -(ε^3)⁻¹ := Real.log_exp _
  have hl := setIntegral_mono_on (resolvent_integrable h₂) (scalar_inside_int ε)
    measurableSet_Ioc (fun _ hr => (scalar_inside_bound ε hr).1)
  have hu := setIntegral_mono_on (scalar_inside_int ε) (resolvent_integrable h)
    measurableSet_Ioc (fun _ hr => (scalar_inside_bound ε hr).2)
  rw [resolvent_integral h₂,Real.log_mul two_ne_zero h.ne',he] at hl
  rw [resolvent_integral h,he] at hu
  exact abs_le.mpr ⟨by linarith [Real.log_nonneg (show 1 ≤ 1 + 2*δ ε by linarith),
    Real.log_le_sub_one_of_pos (two_pos (α := ℝ))],
    by linarith [δ_le hε, Real.log_le_sub_one_of_pos (show 0 < 1+δ ε by positivity)]⟩

lemma scalar_outside_bound {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 1 < r) :
    |scalarDensity ε r| ≤ 4 * (r^2)⁻¹ := by
  rw [scalarDensity, abs_div, abs_of_nonneg (sq_nonneg r), ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := δ_le hε
  have h' := δ_pos ε
  rcases le_or_gt 2 r with ht | ht
  · rw [cutoffR_zero ht,zero_mul,zero_sub,abs_neg,abs_of_pos h']
    linarith
  have hb := mul_le_of_le_one_left (radius_pos ε r).le (cutoffR_bound r).2
  exact abs_le.mpr ⟨by linarith [mul_nonneg (cutoffR_bound r).1 (radius_pos ε r).le],
    by linarith [radius_le ε (show 0 ≤ r by linarith)]⟩

lemma scalar_outside_int {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (scalarDensity ε) (Ioi 1) := by
  apply ((inv_sq_integrable zero_lt_one).const_mul 4).mono'
  · unfold scalarDensity cutoffR radius
    have hc := cutoffSqu.continuous
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (Real.norm_eq_abs _).trans_le (scalar_outside_bound hε hr)

lemma outside_error {ε : ℝ} (hε : 0 < ε) :
    |(∫ r in Ioi (1:ℝ), scalarDensity ε r)| ≤ 4 := by
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_on (scalar_outside_int hε).abs
    ((inv_sq_integrable zero_lt_one).const_mul 4) measurableSet_Ioi
    (fun _ hr => scalar_outside_bound hε hr)).trans ?_
  rw [integral_const_mul]
  have h := integral_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
  norm_num at h
  rw [h, mul_one]

theorem radial_error {ε : ℝ} (hε : 0 < ε) :
    |radialIntegral ε - (ε^3)⁻¹| ≤ 5 := by
  rw [radialIntegral,← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (scalar_inside_int ε)
      (scalar_outside_int hε),add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith [outside_error hε,inside_error hε])

theorem asymptotic [NeZero m] (a : Fin m) {ε : ℝ} (hε : 0 < ε) :
    ‖symbolOp (rieszSym a) (diagonal (displacement m ε) a) 0 +
      Complex.I * (coefficient a * (ε^2)⁻¹ : ℝ)‖ ≤ 5 * coefficient a * ε := by
  rw [riesz_center,neg_mul,neg_add_eq_sub,← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [show coefficient a * (ε^2)⁻¹ - coefficient a * ε * radialIntegral ε =
    -(coefficient a * ε * (radialIntegral ε - (ε^3)⁻¹)) by field_simp; ring,
    abs_neg,abs_mul,abs_of_pos (mul_pos (coefficient_pos a) hε)]
  exact (mul_le_mul_of_nonneg_left (radial_error hε)
    (mul_pos (coefficient_pos a) hε).le).trans_eq (by ring)

end VacuumTransport.Endpoint
