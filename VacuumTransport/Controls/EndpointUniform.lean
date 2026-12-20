module

public import VacuumTransport.Controls.EndpointDivergence

/-!
# Strong cubic convergence and uniform integrability

Even the stronger, uniformly L¹-bounded version of uniform integrability
holds for the cubic derivative densities of the flat counterexample.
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

variable [NeZero m] {B : ℝ} {a : Fin m}

namespace Bounds

lemma cubic_norm (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) (k : ℕ) :
    eLpNorm (fun x => arrAbs (dgF (chart (h.sequence a k)) (coord m x)) ^ 3) 1 volume =
      ∫⁻ x, ENNReal.ofReal (arrAbs (dgF (chart (h.sequence a k)) (coord m x))) ^ (3 : ℝ) := by
  have hi := h.integrable_power (h.scale_pos k) (h.scaled_small k) ha
    (by norm_num : (0:ℕ) < 3) hm
  change eLpNorm (fun x => size a (h.scaled_small k) x ^ 3) 1 volume =
    ∫⁻ x, ENNReal.ofReal (size a (h.scaled_small k) x) ^ (3 : ℝ)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (size_nonneg _ _ _) _),
    ENNReal.ofReal_pow (size_nonneg _ _ _),ENNReal.rpow_ofNat]

lemma cubic_limit (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    Tendsto (fun k => eLpNorm
      (fun x => arrAbs (dgF (chart (h.sequence a k)) (coord m x)) ^ 3) 1 volume)
      atTop (𝓝 0) := by
  simp_rw [h.cubic_norm ha hm]
  exact h.derivative_L3 ha hm

theorem uniform_integrability (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    UniformIntegrable
      (fun k x => arrAbs (dgF (chart (h.sequence a k)) (coord m x)) ^ 3) 1 volume := by
  obtain ⟨M,hM,hb⟩ := h.gradient ha hm univ
  constructor
  · refine unifIntegrable_of_tendsto_Lp_zero le_rfl ENNReal.one_ne_top ?_ (h.cubic_limit ha hm)
    intro k
    exact memLp_one_iff_integrable.mpr
      (h.integrable_power (h.scale_pos k) (h.scaled_small k) ha (by norm_num) hm)
  · refine lt_of_le_of_lt (iSup_le fun k => ?_) (lt_top_iff_ne_top.mpr hM)
    rw [h.cubic_norm ha hm]
    simpa only [Measure.restrict_univ] using hb k

end Bounds

end VacuumTransport.Endpoint
