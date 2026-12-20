module

public import VacuumTransport.HarmonicAnalysis.SmoothConvolution

/-!
# Finite sums of translates

We cover the support of the first convolution factor by finitely many
small balls, then divide its mass among the balls containing each point.
The mass of a ball multiplies a translate of the second factor. A single
sum works uniformly through any prescribed derivative order.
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

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] [μ.IsAddHaarMeasure] in
private lemma finite_ball_split {F : V → ℝ} (hf : Integrable F μ)
    (hc : HasCompactSupport F) {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset V) (A : V → V → ℝ), (∀ t ∈ s, Integrable (A t) μ) ∧
      (∀ t y, A t y ≠ 0 → dist y t < r) ∧ (∀ y, ∑ t ∈ s, A t y = F y) ∧
      (∀ y, ∑ t ∈ s, ‖A t y‖ = ‖F y‖) := by
  classical
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun t => ball t r)
    (fun _ => isOpen_ball) (fun y _ => mem_iUnion.mpr ⟨y, mem_ball_self hr⟩)
  let a := fun t : V => (ball t r).indicator (fun _ => (1:ℝ))
  have ha : ∀ t, Measurable (a t) := fun t =>
    measurable_const.indicator measurableSet_ball
  have ha0 : ∀ t y, 0 ≤ a t y := fun t y =>
    indicator_nonneg (fun _ _ => zero_le_one) y
  let W := fun y => ∑ t ∈ s, a t y
  have hW : Measurable W := Finset.measurable_fun_sum s (fun t _ => ha t)
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    Finset.sum_nonneg (fun t _ => ha0 t y)
  let w := fun t y => if W y = 0 then (0:ℝ) else a t y / W y
  have hw : ∀ t, Measurable (w t) := fun t =>
    Measurable.ite (measurableSet_eq_fun hW measurable_const) measurable_const
      ((ha t).div hW)
  have hw0 : ∀ t y, 0 ≤ w t y := by
    intro t y
    dsimp [w]
    split
    · exact le_rfl
    exact div_nonneg (ha0 t y) (hW0 y)
  have hw1 : ∀ t ∈ s, ∀ y, ‖w t y‖ ≤ 1 := by
    intro t ht y
    rw [Real.norm_of_nonneg (hw0 t y)]
    dsimp [w]
    split
    · exact zero_le_one
    next h =>
      exact (div_le_one (lt_of_le_of_ne (hW0 y) (Ne.symm h))).mpr
        (Finset.single_le_sum (f := fun t => a t y) (fun i _ => ha0 i y) ht)
  have hs1 : ∀ y, F y ≠ 0 → ∑ t ∈ s, w t y = 1 := by
    intro y hy
    obtain ⟨t, ht, hy'⟩ := mem_iUnion₂.mp (hs (subset_tsupport F hy))
    have hp : 0 < W y := lt_of_lt_of_le (b := a t y)
      (by simp [a, hy']) (Finset.single_le_sum (f := fun t => a t y)
        (fun i _ => ha0 i y) ht)
    simp only [w, ite_eq_right hp.ne', ← Finset.sum_div]
    exact div_self hp.ne'
  refine ⟨s, fun t y => F y * w t y,
    fun t ht => hf.mul_bdd (hw t).aestronglyMeasurable
      (Eventually.of_forall (hw1 t ht)), ?_, ?_, ?_⟩
  · intro t y hy
    by_contra hn
    have hny : y ∉ ball t r := hn
    simp [w, a, hny] at hy
  · intro y
    by_cases hy : F y = 0
    · simp [hy]
    rw [← Finset.mul_sum, hs1 y hy, mul_one]
  · intro y
    by_cases hy : F y = 0
    · simp [hy]
    simp only [norm_mul, Real.norm_of_nonneg (hw0 _ y), ← Finset.mul_sum,
      hs1 y hy, mul_one]

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] [μ.IsAddHaarMeasure] [BorelSpace V] in
private lemma ball_split_estimate {F : V → ℝ} (hf : Integrable F μ)
    {r η : ℝ} {s : Finset V} {A : V → V → ℝ}
    (hA : ∀ t ∈ s, Integrable (A t) μ)
    (hr : ∀ t y, A t y ≠ 0 → dist y t < r)
    (hs : ∀ y, ∑ t ∈ s, A t y = F y) (hs' : ∀ y, ∑ t ∈ s, ‖A t y‖ = ‖F y‖)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (D : V → W) (hD : ∀ y t, dist y t < r → dist (D y) (D t) ≤ η)
    (hFD : Integrable (fun y => F y • D y) μ) :
    dist (∫ y, F y • D y ∂μ) (∑ t ∈ s, (∫ y, A t y ∂μ) • D t) ≤
      (∫ y, ‖F y‖ ∂μ) * η := by
  have hmain : ∀ y, ‖F y • D y - ∑ t ∈ s, A t y • D t‖ ≤ ‖F y‖ * η := by
    intro y
    rw [← hs' y, ← hs y, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [← smul_sub, norm_smul]
    by_cases hy : A t y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hD y t (hr t y hy))
      (norm_nonneg _)
  have hint : ∀ t ∈ s, Integrable (fun y => A t y • D t) μ :=
    fun t ht => (hA t ht).smul_const _
  rw [dist_eq_norm, ← integral_mul_const]
  simp_rw [← integral_smul_const (A _) (D _)]
  rw [← integral_finsetSum s hint, ← integral_sub hFD (integrable_finsetSum s hint)]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const η) (Eventually.of_forall hmain)

/-- Discretize all derivatives of the convolution at once using signed masses. -/
theorem smooth_convolution_quadrature (μ : Measure V) [μ.IsAddHaarMeasure]
    {F K : V → ℝ} (hf : Continuous F) (hc : HasCompactSupport F)
    (hk : ContDiff ℝ ∞ K) (hck : HasCompactSupport K) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset V) (c : V → ℝ), ∀ i ≤ N, ∀ z : V,
      dist (iteratedFDeriv ℝ i (F ⋆[mulR, μ] K) z)
        (iteratedFDeriv ℝ i (∑ t ∈ s, c t • fun x => K (x-t)) z) ≤ ε := by
  have hf' := hf.integrable_of_hasCompactSupport (μ := μ) hc
  let M := ∫ y, ‖F y‖ ∂μ
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let η := ε / (M+1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨r, hr, hu⟩ := uniform_derivative_radius hk hck N hη
  obtain ⟨s, A, hA, hA', hs, hs'⟩ := finite_ball_split hf' hc hr
  let c := fun t => ∫ y, A t y ∂μ
  refine ⟨s, c, fun i hi z => ?_⟩
  have hkt : ∀ t : V, ContDiffAt ℝ i (fun x => K (x-t)) z :=
    fun t => ((hk.comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast le_top)).contDiffAt
  rw [smooth_convolution_derivative hf'.locallyIntegrable hk hck,
    convolution_def, iteratedFDeriv_sum_apply
      (f := fun t => c t • fun x => K (x-t)) (fun t _ => (hkt t).const_smul (c t))]
  have htrans : ∀ t : V, iteratedFDeriv ℝ i (c t • fun x => K (x-t)) z =
      c t • iteratedFDeriv ℝ i K (z-t) := by
    intro t
    rw [iteratedFDeriv_const_smul_apply (hkt t)]
    simp only [sub_eq_add_neg, iteratedFDeriv_comp_add_right]
  simp_rw [htrans]
  have hint := (hck.iteratedFDeriv (𝕜 := ℝ) i).convolutionExists_right mulR
    hf'.locallyIntegrable (hk.continuous_iteratedFDeriv (by exact_mod_cast le_top)) z
  apply (ball_split_estimate hf' hA hA' hs hs' (fun y => iteratedFDeriv ℝ i K (z-y))
    (fun y t hyt => hu i hi _ _ (by simpa only [dist_sub_left] using hyt)) hint).trans
  change M * η ≤ ε
  rw [show M * η = ε * M / (M+1) by dsimp [η]; ring]
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

end VacuumTransport
