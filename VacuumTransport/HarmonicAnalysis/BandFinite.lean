module

public import VacuumTransport.HarmonicAnalysis.BandSupport
public import VacuumTransport.HarmonicAnalysis.MixedM20Complete

/-!
# Synthesis of finite families of band-supported Lᵖ functions

The dual estimate uses the enlarged cutoff on the test function.
There is no smoothness hypothesis on the input fields.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


namespace BandSynthesis

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(E,ℂ)

lemma dual {p : ℝ} (hp : 1 < p) {f : E → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    {K : ℝ≥0∞}
    (ht : ∀ g : S, ‖∫ x, f x * g x‖ₑ ≤ K * eLpNorm (⇑g) (ENNReal.ofReal p.conjExponent) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ K := by
  rcases eq_or_ne K ⊤ with rfl | hK
  · exact le_top
  let q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    holderConjugate_ennreal_ofReal hpq
  refine eLpNorm_le_of_forall_simpleFunc (q' := ENNReal.ofReal q) hf.aestronglyMeasurable fun g hg _ => ?_
  have hgq : MemLp (⇑g) (ENNReal.ofReal q) volume := eLpNorm_simpleFunc_lt_top hg _
  obtain ⟨u,L,-,hu,hL,hl⟩ := Mixed.smooth_compact_approx hpq.symm.lt hgq
  have hf' : MemLp f (ENNReal.ofReal (q / (q - 1))) volume := by
    rwa [← show p = q / (q - 1) from hpq.symm.conjExponent_eq.symm]
  have hi := Mixed.dual_integral_continuous hpq.symm.lt hf' hgq
    (fun n => (u n).memLp _ _) hl
  exact le_of_tendsto_of_tendsto' (continuous_eNorm.continuousAt.tendsto.comp hi)
    (ENNReal.Tendsto.const_mul hL (Or.inr hK)) fun n =>
      (ht (u n)).trans (mul_le_mul_right (hu n) K)

theorem finite (hm : 1 ≤ m) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : Finset ℤ) (g : ℤ → E → ℂ),
      (∀ k, MemLp (g k) (ENNReal.ofReal s) volume) → (∀ k, Supported k (g k)) →
      eLpNorm (∑ k ∈ F, g k) (ENNReal.ofReal s) volume ≤
        C * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) := by
  obtain ⟨B, -, hB⟩ := (window_smooth (m := m)).cpt.exists_bound_iteratedFDeriv
    window_smooth.smooth (m + 1)
  set s' := s.conjExponent with hs'
  have hss' : s.HolderConjugate s' := Real.HolderConjugate.conjExponent hs
  have hs'1 : 1 < s' := hss'.symm.lt
  have hs0 := hss'.pos
  have hs'0 := hss'.symm.pos
  set K := sqConst m s' 5
    (maj2Const m (m + 1) * ((2 : ℝ) ^ ((5 : ℕ) : ℤ)) ^ m * B * (1 + ‖(0 : E)‖) ^ (m + 1))
    with hK
  refine ⟨K ^ (1 / s'), ENNReal.rpow_ne_top_of_nonneg (by positivity) (sqConst_ne_top hs'1 _ _),
    fun F g hg hband => ?_⟩
  set D : ℤ → 𝓢(E, ℂ) → 𝓢(E, ℂ) := fun k h => smult (window_smooth.dil k).toS h with hD
  have hsq : ∀ h : 𝓢(E, ℂ),
      ∫⁻ x, (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (s' / 2) ≤ K * ∫⁻ x, ‖h x‖ₑ ^ s' := fun h => by
    have := sq_finset hm window_smooth (L := 5) (fun η hη => window_annulus hη) hB 0 hs'1 F h
    simpa only [smul_zero, add_zero] using this

  have : (ENNReal.ofReal s).HolderConjugate (ENNReal.ofReal s') :=
    holderConjugate_ennreal_ofReal hss'
  refine dual hs (memLp_finsetSum' F fun k _ => hg k) fun h => ?_
  have hint (k : ℤ) (u : S) : Integrable (fun x => g k x * u x) volume :=
    (hg k).integrable_mul (u.memLp (ENNReal.ofReal s') volume)
  have hsum : ∫ x, (∑ k ∈ F, g k) x * h x = ∫ x, ∑ k ∈ F, g k x * D k h x := by
    simp_rw [Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => hint k h),integral_finsetSum _ (fun k _ => hint k (D k h))]
    exact Finset.sum_congr rfl fun k _ => (hband k).reproduce hs (hg k) h
  have hAm : AEMeasurable (fun x => (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    (Finset.aemeasurable_fun_sum F fun k _ => (hg k).aestronglyMeasurable.eNorm.pow_const 2).pow_const _
  have hBm : AEMeasurable (fun x => (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    ((Finset.measurable_sum _ fun k _ => (D k h).continuous.measurable.eNorm.pow_const 2).pow_const
      _).aemeasurable
  calc ‖∫ x, (∑ k ∈ F, g k) x * h x‖ₑ = ‖∫ x, ∑ k ∈ F, g k x * D k h x‖ₑ := by rw [hsum]
    _ ≤ ∫⁻ x, ‖∑ k ∈ F, g k x * D k h x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        lintegral_mono fun x => enorm_sum_mul_le F _ _
    _ ≤ (∫⁻ x, ((∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ s) ^ (1 / s) *
          (∫⁻ x, ((∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ s') ^ (1 / s') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hss' hAm hBm
    _ = (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) *
          (∫⁻ x, (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (s' / 2)) ^ (1 / s') := by
        congr 1
        · congr 1; refine lintegral_congr fun x => ?_; rw [← ENNReal.rpow_mul]; congr 1; ring
        · congr 1; refine lintegral_congr fun x => ?_; rw [← ENNReal.rpow_mul]; congr 1; ring
    _ ≤ (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) *
          (K * ∫⁻ x, ‖h x‖ₑ ^ s') ^ (1 / s') := by gcongr; exact hsq h
    _ = K ^ (1 / s') * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) *
          eLpNorm (⇑h) (ENNReal.ofReal s.conjExponent) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hs'0) ENNReal.ofReal_ne_top
          h.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hs'0.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring

end BandSynthesis

end VacuumTransport
