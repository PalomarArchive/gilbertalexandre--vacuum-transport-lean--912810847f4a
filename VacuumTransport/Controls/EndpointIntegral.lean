module

public import VacuumTransport.Controls.EndpointEstimates

/-!
# Lebesgue bounds through the critical exponent

A single integrable radial majorant controls the second and third powers
of the coordinate gradient after division by the small amplitude.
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

def major (x : E) : ℝ := if ‖x‖ ≤ 2 then ‖x‖⁻¹ else 0

lemma major_nonneg (x : E) : 0 ≤ major x := by
  unfold major
  split <;> positivity

lemma major_measurable : Measurable (major (m := m)) := by
  unfold major
  exact Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
    measurable_id.norm.inv measurable_const

lemma major_integrable_pow (q : ℕ) (hq : 0 < q) (hm : q < m) :
    Integrable (fun x : E => (major x)^q) := by
  apply (integrableOn_iff_integrable_of_support_subset
      (s := ball (0:E) 3) ?_).mp
  · refine integrableOn_ball_of_norm_le_rpow (by simp; omega) (α := q) (C := 1)
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hm) ?_
      (major_measurable.pow_const q).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [one_mul,Real.norm_of_nonneg (pow_nonneg (major_nonneg x) _),
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
    unfold major
    split
    · rw [inv_pow]
    rw [zero_pow hq.ne']
    positivity
  · intro x hx
    rw [mem_ball,dist_zero_right]
    by_contra! h
    apply hx
    change major x ^ q = 0
    rw [major,ite_eq_right (by linarith : ¬ ‖x‖ ≤ 2),zero_pow hq.ne']

variable [NeZero m] {B ε : ℝ} {a : Fin m}

def size (a : Fin m) {u : Cut m} (hs : Small u) (x : E) :=
  arrAbs (dgF (chart (metric a u hs)) (coord m x))

lemma size_nonneg (a : Fin m) {u : Cut m} (hs : Small u) (x : E) :
    0 ≤ size a hs x := arrAbs_nonneg _

lemma size_continuous (ha : a ≠ 0) {u : Cut m} (hs : Small u) :
    Continuous (size a hs) := by
  unfold size arrAbs
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      (((metric_reg ha hs).dg k i j).continuous.comp (coord m).continuous).abs

lemma Bounds.majorant (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) :
    ∀ᵐ x ∂volume, size a hs x ≤ budget m B * ε * major x := by
  filter_upwards [Measure.ae_ne volume (0:E)] with x hx
  unfold major
  split
  · rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hx),mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (δ_pos ε).le)
      (size_nonneg a hs x)).trans (h.derivative hε hs ha x)
  · rename_i ht
    simp [size,outside_derivative hs ha (not_le.mp ht),arrAbs]

lemma Bounds.power_majorant (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) (q : ℕ) :
    ∀ᵐ x ∂volume, size a hs x ^ q ≤ (budget m B * ε)^q * major x ^ q := by
  filter_upwards [h.majorant hε hs ha] with x hx
  rw [← mul_pow]
  exact pow_le_pow_left₀ (size_nonneg _ _ _) hx q

lemma Bounds.integrable_power (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) (hm : q < m) :
    Integrable (fun x => size a hs x ^ q) := by
  refine ((major_integrable_pow q hq hm).const_mul ((budget m B * ε)^q)).mono'
    ((size_continuous ha hs).pow q).aestronglyMeasurable ?_
  filter_upwards [h.power_majorant hε hs ha q] with x hx
  exact (Real.norm_of_nonneg (pow_nonneg (size_nonneg _ _ _) _)).trans_le hx

lemma Bounds.power_estimate (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) (hm : q < m) :
    (∫ x, size a hs x ^ q) ≤ (budget m B * ε)^q * ∫ x : E, major x ^ q := by
  rw [← integral_const_mul]
  exact integral_mono_ae (h.integrable_power hε hs ha hq hm)
    ((major_integrable_pow q hq hm).const_mul _) (h.power_majorant hε hs ha q)

lemma Bounds.cubic (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) (hm : 4 ≤ m) :
    (∫⁻ x, ENNReal.ofReal (size a hs x) ^ (3:ℝ)) ≤
      ENNReal.ofReal ((budget m B * ε)^3 * ∫ x : E, major x ^ 3) := by
  simp_rw [ENNReal.rpow_ofNat,← ENNReal.ofReal_pow (size_nonneg a hs _)]
  have hi := h.integrable_power hε hs ha (by decide : (0:ℕ) < 3) hm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => pow_nonneg (size_nonneg _ _ _) _)]
  exact ENNReal.ofReal_le_ofReal (h.power_estimate hε hs ha (by decide : (0:ℕ) < 3) hm)

end VacuumTransport.Endpoint
