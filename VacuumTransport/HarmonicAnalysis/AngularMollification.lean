module

public import VacuumTransport.HarmonicAnalysis.SmoothConvolution

/-!
# Simultaneous mollification up to a finite order

The approximated function has only the prescribed derivatives. Differentiation in the
opposite convolution factor produces smooth approximants.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open scoped Convolution
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
local notation "mulR" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Differentiating the finite-regularity compact factor at any finite order. -/
theorem finite_convolution_derivative {f g : V → ℝ} (hf : LocallyIntegrable f μ)
    {N : ℕ} (hg : ContDiff ℝ N g) (hc : HasCompactSupport g) {n : ℕ} (hle : n ≤ N) :
    iteratedFDeriv ℝ n (f ⋆[mulR, μ] g) = f ⋆[mulR, μ] iteratedFDeriv ℝ n g := by
  induction n with
  | zero =>
    funext x
    apply ContinuousMultilinearMap.ext
    intro v
    have h0 := (hc.iteratedFDeriv (𝕜 := ℝ) 0).convolutionExists_right mulR hf
      (hg.continuous_iteratedFDeriv (by exact_mod_cast hle)) x
    rw [iteratedFDeriv_zero_apply, convolution_def, convolution_def,
      ContinuousMultilinearMap.integral_apply h0]
    simp only [ContinuousLinearMap.lsmul_apply, smul_apply,
      iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hn : ContDiff ℝ 1 (iteratedFDeriv ℝ n g) := hg.iteratedFDeriv_right
      (by rw [add_comm]; exact_mod_cast hle)
    rw [iteratedFDeriv_succ_eq_comp_left, ih (Nat.le_of_succ_le hle)]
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
      (hg.continuous_iteratedFDeriv (by exact_mod_cast hle)) x
    rw [ContinuousMultilinearMap.integral_apply h0, ContinuousMultilinearMap.integral_apply h1]
    simp only [ContinuousLinearMap.lsmul_apply, smul_apply, iteratedFDeriv_succ_apply_left, D]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma finite_derivative_radius {g : V → ℝ} {N : ℕ} (hg : ContDiff ℝ N g)
    (hc : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ N, ∀ x y : V, dist x y < r →
      dist (iteratedFDeriv ℝ i g x) (iteratedFDeriv ℝ i g y) ≤ ε := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i : Fin (N+1), ∀ x y : V, dist x y < r →
      dist (iteratedFDeriv ℝ i.val g x) (iteratedFDeriv ℝ i.val g y) ≤ ε := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a, ha, hb⟩ := Metric.uniformContinuous_iff.mp
      ((hc.iteratedFDeriv i.val).uniformContinuous_of_continuous
        (hg.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ i.isLt))) ε hε
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds ha)] with r hr
    exact fun x y hxy => (hb (hxy.trans hr)).le
  obtain ⟨r, hr, hr'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, hr', fun i hi => hr ⟨i, by omega⟩⟩

/-- Uniform approximation by a smooth function, including all derivatives
of the highest available order. -/
theorem finite_mollification (μ : Measure V) [μ.IsAddHaarMeasure]
    {g : V → ℝ} {N : ℕ} (hg : ContDiff ℝ N g) (hc : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ ∀ i ≤ N, ∀ x,
      dist (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i g x) ≤ ε := by
  obtain ⟨r,hr,hu⟩ := finite_derivative_radius hg hc hε
  let b : ContDiffBump (0 : V) := ⟨r / 2,r,by positivity,half_lt_self hr⟩
  have hi := b.integral_normed (μ := μ)
  have hs : Function.support (b.normed μ) ⊆ ball 0 r := b.support_normed_eq.subset
  refine ⟨b.normed μ ⋆[mulR, μ] g,
    b.hasCompactSupport_normed.contDiff_convolution_left mulR
      b.contDiff_normed hg.continuous.locallyIntegrable,fun i hle x => ?_⟩
  rw [finite_convolution_derivative (integrable_of_integral_eq_one hi).locallyIntegrable hg hc hle]
  exact dist_convolution_le hε.le hs b.nonneg_normed hi
    (hg.continuous_iteratedFDeriv (by exact_mod_cast hle)).aestronglyMeasurable
    fun y hy => hu i hle y x hy

end VacuumTransport
