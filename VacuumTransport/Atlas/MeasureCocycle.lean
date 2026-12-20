module

public import VacuumTransport.Atlas.WeightedPushforward
public import VacuumTransport.Atlas.CosphereCocycle

/-!
# Composition of weighted pushforwards of positive measures

The identities hold without compactness or finiteness assumptions.
All integrals here take values in the nonnegative extended reals.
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

open Gluing

variable (T U : Transition m) (μ : Measure (Xs m))


lemma measurable_move : Measurable T.move := by
  classical
  have he : T.move = (above T.e.target).piecewise T.move id := by
    funext z
    by_cases h : z.1 ∈ T.e.target
    · exact (piecewise_eq_of_mem _ _ _ (show z ∈ above T.e.target from h)).symm
    rw [piecewise_eq_of_notMem _ _ _ (show z ∉ above T.e.target from h)]
    simp [move,h]
  rw [he]
  exact T.move_continuous.measurable_piecewise continuousOn_id
    (measurable_above T.e.open_target.measurableSet)

def pullWeight (F : Xs m → ℝ≥0∞) : Xs m → ℝ≥0∞ :=
  (above T.e.target).indicator fun z => ENNReal.ofReal (T.r z) * F (T.move z)

lemma measurable_pullWeight {F : Xs m → ℝ≥0∞} (hF : Measurable F) :
    Measurable (T.pullWeight F) := by
  classical
  let s := above T.e.target
  have hr : Measurable (s.piecewise T.r (fun _ => 0)) :=
    T.r_continuous.measurable_piecewise continuousOn_const
      (measurable_above T.e.open_target.measurableSet)
  have he : T.pullWeight F = fun z => ENNReal.ofReal (s.piecewise T.r (fun _ => 0) z) *
      F (T.move z) := by
    funext z
    by_cases h : z ∈ s
    · simp [pullWeight, s, show z ∈ above T.e.target from h]
    simp [pullWeight, s, show z ∉ above T.e.target from h]
  rw [he]
  exact (ENNReal.measurable_ofReal.comp hr).mul (hF.comp T.measurable_move)

theorem lintegral_transported {F : Xs m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂T.transported μ) = ∫⁻ z, T.pullWeight F z ∂μ := by
  rw [transported, lintegral_map hF T.measurable_move, weighted,
    lintegral_withDensity_eq_lintegral_mul₀ (T.r_measurable μ)
      (g := fun z => F (T.move z)) (hF.comp T.measurable_move).aemeasurable, pullWeight,
    lintegral_indicator (measurable_above T.e.open_target.measurableSet)]
  rfl


theorem comp_pullWeight (F : Xs m → ℝ≥0∞) :
    (T.comp U).pullWeight F = T.pullWeight (U.pullWeight F) := by
  funext z
  unfold pullWeight
  by_cases h : z.1 ∈ T.e.target
  · rw [indicator_of_mem (show z ∈ above T.e.target from h)]
    by_cases hu : z.1 ∈ (T.comp U).e.target
    · rw [indicator_of_mem (show z ∈ above (T.comp U).e.target from hu),
        indicator_of_mem (show T.move z ∈ above U.e.target from (T.comp_target_move U h).mp hu),
        T.comp_r U hu, T.comp_move U hu, ENNReal.ofReal_mul (T.r_nonneg _), mul_assoc]
    rw [indicator_of_notMem (show z ∉ above (T.comp U).e.target from hu),
      indicator_of_notMem (show T.move z ∉ above U.e.target from mt (T.comp_target_move U h).mpr hu),
      mul_zero]
  rw [indicator_of_notMem (show z ∉ above T.e.target from h),
    indicator_of_notMem (show z ∉ above (T.comp U).e.target from fun hz => h hz.1)]

theorem pullWeight_symm (F : Xs m → ℝ≥0∞) :
    T.pullWeight (T.symm.pullWeight F) = (above T.e.target).indicator F := by
  funext z
  unfold pullWeight
  by_cases h : z.1 ∈ T.e.target
  · rw [indicator_of_mem (show z ∈ above T.e.target from h),
      indicator_of_mem (show T.move z ∈ above T.symm.e.target from T.move_target h),
      ← mul_assoc, ← ENNReal.ofReal_mul (T.r_nonneg _), T.r_mul_symm h,
      ENNReal.ofReal_one, one_mul, T.symm_move h,
      indicator_of_mem (show z ∈ above T.e.target from h)]
  rw [indicator_of_notMem (show z ∉ above T.e.target from h),
    indicator_of_notMem (show z ∉ above T.e.target from h)]


theorem comp_transported :
    (T.comp U).transported μ = U.transported (T.transported μ) := by
  ext s hs
  have hf : Measurable (s.indicator (1 : Xs m → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    (T.comp U).lintegral_transported μ hf, U.lintegral_transported (T.transported μ) hf,
    T.lintegral_transported μ (U.measurable_pullWeight hf), T.comp_pullWeight U]

theorem symm_transported :
    T.symm.transported (T.transported μ) = μ.restrict (above T.e.target) := by
  ext s hs
  have hf : Measurable (s.indicator (1 : Xs m → ℝ≥0∞)) :=
    measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    T.symm.lintegral_transported (T.transported μ) hf,
    T.lintegral_transported μ (T.symm.measurable_pullWeight hf), T.pullWeight_symm,
    lintegral_indicator (measurable_above T.e.open_target.measurableSet)]

end Transition

end VacuumTransport.Atlas
