module

public import VacuumTransport.HarmonicAnalysis.AngularLimits
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Approximation in a finite collection of derivative seminorms

Differentiating a compactly supported smooth convolution transfers every
derivative to the second factor. Near the identity this gives uniform
approximation of all prescribed derivatives. Reversing the factors will
allow approximation by a finite sum of translates.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section
namespace VacuumTransport

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

local notation "mulR" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Differentiating the smooth compact factor at any finite order. -/
theorem smooth_convolution_derivative {f g : V → ℝ} (hf : LocallyIntegrable f μ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) :
    iteratedFDeriv ℝ n (f ⋆[mulR, μ] g) = f ⋆[mulR, μ] iteratedFDeriv ℝ n g := by
  induction n with
  | zero =>
    funext x
    apply ContinuousMultilinearMap.ext
    intro v
    have h0 := (hc.iteratedFDeriv (𝕜 := ℝ) 0).convolutionExists_right mulR hf
      (hg.continuous_iteratedFDeriv (by simp)) x
    rw [iteratedFDeriv_zero_apply, convolution_def, convolution_def,
      ContinuousMultilinearMap.integral_apply h0]
    simp only [ContinuousLinearMap.lsmul_apply, smul_apply,
      iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hn : ContDiff ℝ 1 (iteratedFDeriv ℝ n g) := hg.iteratedFDeriv_right
      (by simp)
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext x
    rw [Function.comp_apply,
      ((hc.iteratedFDeriv n).hasFDerivAt_convolution_right mulR hf hn x).fderiv]
    apply ContinuousMultilinearMap.ext
    intro v
    let D := fderiv ℝ (iteratedFDeriv ℝ n g)
    have hD : Continuous D := hn.continuous_fderiv one_ne_zero
    have hcD : HasCompactSupport D := (hc.iteratedFDeriv n).fderiv ℝ
    rw [continuousMultilinearCurryLeftEquiv_symm_apply]
    rw [convolution_precompR_apply _ hf hcD hD, convolution_def, convolution_def]
    have hc0 : HasCompactSupport (fun a => D a (v 0)) :=
      hcD.comp_left (g := fun a : V →L[ℝ] (V [×n]→L[ℝ] ℝ) => a (v 0)) rfl
    have h0 := hc0.convolutionExists_right mulR hf
      (hD.clm_apply continuous_const) x
    have h1 := (hc.iteratedFDeriv (𝕜 := ℝ) (n+1)).convolutionExists_right mulR hf
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)) x
    rw [ContinuousMultilinearMap.integral_apply h0, ContinuousMultilinearMap.integral_apply h1]
    simp only [ContinuousLinearMap.lsmul_apply, smul_apply, iteratedFDeriv_succ_apply_left, D]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma uniform_derivative_radius {g : V → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ N, ∀ x y : V, dist x y < r →
      dist (iteratedFDeriv ℝ i g x) (iteratedFDeriv ℝ i g y) ≤ ε := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i : Fin (N+1), ∀ x y : V, dist x y < r →
      dist (iteratedFDeriv ℝ i.val g x) (iteratedFDeriv ℝ i.val g y) ≤ ε := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a, ha, hb⟩ := Metric.uniformContinuous_iff.mp
      ((hc.iteratedFDeriv i.val).uniformContinuous_of_continuous
        (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))) ε hε
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds ha)] with r hr
    exact fun x y hxy => (hb (hxy.trans hr)).le
  obtain ⟨r, hr, hr'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, hr', fun i hi => hr ⟨i, by omega⟩⟩

/-- A single support radius suffices through the prescribed derivative order. -/
theorem smooth_convolution_approx (μ : Measure V) [μ.IsAddHaarMeasure]
    {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : V → ℝ, Function.support f ⊆ ball 0 r →
      (∀ x, 0 ≤ f x) → (∫ y, f y ∂μ) = 1 →
      ∀ i ≤ N, ∀ x, dist (iteratedFDeriv ℝ i (f ⋆[mulR, μ] g) x)
        (iteratedFDeriv ℝ i g x) ≤ ε := by
  obtain ⟨r, hr, hu⟩ := uniform_derivative_radius hg hc N hε
  refine ⟨r, hr, fun f hf hf' hint i hi x => ?_⟩
  rw [smooth_convolution_derivative (integrable_of_integral_eq_one hint).locallyIntegrable hg hc]
  exact dist_convolution_le hε.le hf hf' hint
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
    fun y hy => hu i hi y x hy

end VacuumTransport
