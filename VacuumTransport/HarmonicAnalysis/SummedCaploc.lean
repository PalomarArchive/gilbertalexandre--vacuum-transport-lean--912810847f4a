module

public import VacuumTransport.HarmonicAnalysis.JointAngular
public import VacuumTransport.HarmonicAnalysis.AngularPhases

/-!
# Summed separated cap localization

The angular test is represented in the two rescaled charts, with a fixed
smooth cutoff outside the normalized support. The high-frequency geometry
allows inserting all three enlarged cutoffs exactly in the Fourier pairing.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Cutoff equal to one on the whole possible chart image of a normalized
profile. Radius 32 agrees with the cap multiplier library. -/
def chartBump (x : E) : ℂ := bumpC ((16 : ℝ)⁻¹ • x)

lemma chartBump_one {x : E} (hx : ‖(8 : ℝ)⁻¹ • x‖ ≤ 2) : chartBump x = 1 := by
  apply bumpC_eq_one
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (8 : ℝ)⁻¹)] at hx
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (16 : ℝ)⁻¹)]
  linarith

lemma chartBump_profile : ∃ B : ℝ, CapProfile (chartBump (m := m)) B := by
  have hc : ContDiff ℝ ∞ (chartBump (m := m)) :=
    isCS_bumpC.smooth.comp (contDiff_const_smul _)
  have hs : Function.support (chartBump (m := m)) ⊆ closedBall 0 capR := by
    intro x hx
    have h := bumpC_ne_zero_bound (η := (16 : ℝ)⁻¹ • x) hx
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (16 : ℝ)⁻¹)] at h
    rw [mem_closedBall_zero_iff, capR]
    linarith
  obtain ⟨B, -, hB⟩ := (hasCompactSupport_of_support_subset_closedBall hs).exists_bound_iteratedFDeriv
    hc (m + 2)
  exact ⟨B, hc, hs, hB⟩

def scaledChart (δ : ℝ) (ν ξ : E) : E := (8 : ℝ)⁻¹ • (δ⁻¹ • capChart ν ξ)

lemma chartMode_cap (δ : ℝ) (ν : E) (ρ : E → ℂ) (u : E) :
    chartMode (scaledChart δ ν) (capSym δ ν ρ) u = capPhase δ ν ρ ((8 : ℝ)⁻¹ • u) := by
  funext ξ
  simp only [chartMode, scaledChart, capPhase, capSym, real_inner_smul_right,
    real_inner_smul_left]
  split <;> simp [mul_left_comm]

lemma capProfile_slot {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) {δ : ℝ}
    (hδ : 0 < δ) (ν : E) : SlotSymbol (capSym δ ν ρ) :=
  ⟨contDiffOn_capSym hδ ν hρ.smooth hρ.support, B, norm_capSym_le hρ⟩

lemma capPhase_slot {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) {δ : ℝ}
    (hδ : 0 < δ) (ν u : E) : SlotSymbol (capPhase δ ν ρ u) := by
  refine ⟨contDiffOn_capSym hδ ν (hρ.smooth.mul (smooth_linearPhase u)) ?_, B, fun ξ => ?_⟩
  · intro x hx
    exact hρ.support (show ρ x ≠ 0 from fun h => hx (by dsimp; rw [h, zero_mul]))
  · unfold capPhase capSym
    split
    · rw [norm_mul, Circle.norm_coe, mul_one]
      exact hρ.norm_le _
    · rw [norm_zero]
      exact hρ.nonneg

theorem phaseChart_cap (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → ∀ ν : E, ‖ν‖ = 1 →
      PhaseChart (scaledChart δ ν) (capSym δ ν chartBump) C := by
  obtain ⟨D, hD, hd⟩ := capPhase_L3 hm
  obtain ⟨B, hB⟩ := chartBump_profile (m := m)
  have hC := mul_nonneg hD hB.nonneg
  refine ⟨D * B, hC, fun δ hδ ν hν => ⟨?_, capProfile_slot hB hδ _, hC, fun u => ?_,
    fun u g hg => ?_⟩⟩
  · unfold scaledChart capChart
    fun_prop
  · rw [chartMode_cap]
    exact capPhase_slot hB hδ _ _
  · rw [chartMode_cap]
    refine (hd δ hδ ν hν _ B hB _ _ hg).trans ?_
    have hu : ‖(8 : ℝ)⁻¹ • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (8 : ℝ)⁻¹)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    gcongr

lemma SepCapTest.as_chart {δ : ℝ} {ν ω₁ : E} {Φ : E → E → ℂ} {B : ℝ}
    (h : SepCapTest δ ν ω₁ Φ B) :
    ∃ Ψ : E2 → ℂ, JointProfile Ψ (triOrder m) B ∧
      Φ = chartTest (scaledChart δ ν) (scaledChart δ ω₁)
        (capSym δ ν chartBump) (capSym δ ω₁ chartBump) Ψ := by
  obtain ⟨Ψ, ht, hs, hb, he⟩ := h.chart
  refine ⟨Ψ, ⟨ht, hs, hb, by unfold triOrder; omega⟩, ?_⟩
  funext ξ η
  rw [he, chartTest, capSym, capSym, pairChart]
  by_cases hξ : 0 < ⟪ξ, ν⟫
  · by_cases hη : 0 < ⟪η, ω₁⟫
    · rw [ite_eq_left ⟨hξ, hη⟩, ite_eq_left hξ, ite_eq_left hη]
      let x := scaledChart δ ν ξ
      let y := scaledChart δ ω₁ η
      change Ψ (jn x y) = _ * _ * Ψ (jn x y)
      rcases eq_or_ne (Ψ (jn x y)) 0 with hz | hz
      · rw [hz, mul_zero]
      have hn : ‖jn x y‖ ≤ 2 := mem_closedBall_zero_iff.mp (hs hz)
      have hx := (norm_le_norm_jn_left x y).trans hn
      have hy := (norm_le_norm_jn_right x y).trans hn
      rw [chartBump_one hx, chartBump_one hy, one_mul, one_mul]
    · simp [hη]
  · simp [hξ]

lemma norm_dirN_sub_dirN_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖y‖ * ‖dirN x - dirN y‖ ≤ 2 * ‖x - y‖ := by
  have h₁ : ‖x‖ • dirN x = x := by rw [dirN, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have h₂ : ‖y‖ • dirN y = y := by rw [dirN, smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
  have he : ‖y‖ • (dirN x - dirN y) = (‖y‖ - ‖x‖) • dirN x + (x - y) := by
    rw [smul_sub, sub_smul, h₁, h₂]
    abel
  calc
    ‖y‖ * ‖dirN x - dirN y‖ = ‖‖y‖ • (dirN x - dirN y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    _ = _ := by rw [he]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, norm_dirN hx, mul_one, abs_sub_comm, two_mul]
      exact add_le_add_left (abs_norm_sub_norm_le x y) _

/-- On the support of any low-high-high term the third direction deviates
from the antipode of the second by at most `2^(3-K)`. -/
lemma sepSym_geometry {χ d : E → ℂ} (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {K : ℤ} {Φ : E → E → ℂ} {ξ η : E} (h : sepSym χ d K Φ ξ η ≠ 0) :
    Φ ξ η ≠ 0 ∧ η ≠ 0 ∧ -(ξ + η) ≠ 0 ∧
    2 * ‖ξ‖ ≤ (2 : ℝ) ^ (3-K) * ‖η‖ ∧ ‖dirN (ξ + η) - dirN η‖ ≤ (2 : ℝ) ^ (3-K) := by
  have hf : Φ ξ η ≠ 0 := fun hh => h (by rw [sepSym_eq_mul, hh, mul_zero])
  obtain ⟨k,hk⟩ : ∃ k : ℤ, χ ((2 : ℝ) ^ (K-k) • ξ) * Φ ξ η *
      d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ+η))) ≠ 0 := by
    by_contra! hn
    exact h (by rw [sepSym]; simp only [hn, tsum_zero])
  have hξ := hc ((2 : ℝ) ^ (K-k) • ξ)
    (fun hz => hk (by rw [hz, zero_mul, zero_mul, zero_mul]))
  have hη := (ha ((2 : ℝ) ^ (-k) • η) (fun hz => hk (by rw [hz, mul_zero, zero_mul]))).1
  have hz := (ha ((2 : ℝ) ^ (-k) • (-(ξ+η))) (fun hz => hk (by rw [hz, mul_zero]))).1
  have hn : η ≠ 0 := fun he => by rw [he, smul_zero, norm_zero] at hη; norm_num at hη
  have hp : -(ξ + η) ≠ 0 := fun he => by rw [he, smul_zero, norm_zero] at hz; norm_num at hz
  rw [norm_zpow_smul] at hξ hη
  have hs : 2 * ‖ξ‖ ≤ (2 : ℝ) ^ (3-K) * ‖η‖ := by
    apply le_of_mul_le_mul_left _ (zpow_pos (by norm_num : (0 : ℝ) < 2) (K-k))
    rw [← mul_assoc _ (2 ^ (3-K)), ← zpow_add₀ two_ne_zero,
      show K-k + (3-K) = 3 + (-k) by ring, zpow_add₀ two_ne_zero]
    norm_num at hη ⊢
    linarith
  refine ⟨hf, hn, hp, hs, ?_⟩
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  have h' := norm_dirN_sub_dirN_mul (neg_ne_zero.mp hp) hn
  rw [add_sub_cancel_right] at h'
  exact h'.trans (hs.trans_eq (mul_comm _ _))

lemma sep_caploc_insert {χ d : E → ℂ} (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {K : ℤ} {δ : ℝ} (hK : (2 : ℝ) ^ (3-K) ≤ δ)
    {ν ω₁ : E} {Φ : E → E → ℂ} {B : ℝ} (hΦ : SepCapTest δ ν ω₁ Φ B)
    {χ₁ χ₂ χ₃ : E → ℂ} (h₁ : IsEnlargedCap δ ν χ₁) (h₂ : IsEnlargedCap δ ω₁ χ₂)
    (h₃ : IsEnlargedCap δ (-ω₁) χ₃) :
    sepSym χ d K Φ = fun ξ η => sepSym χ d K Φ ξ η * triFactors χ₁ χ₂ χ₃ ξ η := by
  funext ξ η
  rcases eq_or_ne (sepSym χ d K Φ ξ η) 0 with h | h
  · rw [h, zero_mul]
  obtain ⟨hf, hη, hz, -, hgap⟩ := sepSym_geometry hc ha h
  obtain ⟨hx, hy⟩ := hΦ.support ξ η hf
  have hξ : ξ ≠ 0 := by
    rintro rfl
    obtain ⟨Ψ, -, -, -, he⟩ := hΦ.chart
    exact hf (by simp [he])
  have hp := (zpow_pos two_pos _).trans_le hK
  have hg : ‖dirN (-(ξ + η)) - -ω₁‖ ≤ 7 * δ := by
    rw [show dirN (-(ξ + η)) = -dirN (ξ + η) by rw [dirN, norm_neg, smul_neg, dirN], neg_sub_neg, norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (dirN η) _).trans (by linarith)
  rw [triFactors, h₁.one ξ hξ (by linarith), h₂.one η hη (by linarith),
    h₃.one _ hz hg, mul_one, mul_one, mul_one]

/-- In particular, the Fourier pairing in the separated cap bound is an
integral of an integrable function for every Schwartz triple. -/
theorem sep_caploc_triSymbol (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) (K : ℤ)
    {δ : ℝ} (hδ : 0 < δ) {ν ω₁ : E} (hν : ‖ν‖ = 1) (hω : ‖ω₁‖ = 1)
    {Φ : E → E → ℂ} {B : ℝ} (hΦ : SepCapTest δ ν ω₁ Φ B) :
    ∃ A : ℝ, TriSymbol (sepSym χ d K Φ) A := by
  obtain ⟨C, -, hC⟩ := phaseChart_cap hm
  obtain ⟨Ψ, hΨ, he⟩ := hΦ.as_chart
  obtain ⟨A, hA⟩ := hΨ.chartTest_sym (hC δ hδ ν hν) (hC δ hδ ω₁ hω)
  obtain ⟨V, hV⟩ := sepBand_series hχ hd ha
  rw [show sepSym χ d K Φ = fun ξ η => sepSym χ d K (fun _ _ => 1) ξ η * Φ ξ η
    from funext fun ξ => funext fun η => sepSym_eq_mul _ _ _ _ ξ η, he]
  exact ⟨V * A, (hV K).1.mul hA⟩

/-- Lemma 20(2), the full sum of separated cap interactions. The constant is
uniform in the dyadic separation, the aperture, both cap centres and the test.
The three norms are those of the actual enlarged cap outputs. -/
theorem sep_caploc_trilinear (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℤ) (δ : ℝ), (2 : ℝ) ^ (3-K) ≤ δ → δ ≤ 1 / 100 →
      ∀ (ν ω₁ : E), ‖ν‖ = 1 → ‖ω₁‖ = 1 → ∀ (Φ : E → E → ℂ) (B : ℝ),
      SepCapTest δ ν ω₁ Φ B → ∀ (χ₁ χ₂ χ₃ : E → ℂ), IsEnlargedCap δ ν χ₁ →
      IsEnlargedCap δ ω₁ χ₂ → IsEnlargedCap δ (-ω₁) χ₃ →
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm (sepSym χ d K Φ) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal (C * B) * eLpNorm (symbolOp χ₁ f₁) 3 volume *
          eLpNorm (symbolOp χ₂ f₂) 3 volume * eLpNorm (symbolOp χ₃ f₃) 3 volume := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨A, V, hV, hv⟩ := sep_trilinear_base hm1 hχ hd hc ha
  obtain ⟨J, hJ, hj⟩ := joint_chart_trilinear (m := m) hm1
  obtain ⟨D, hD, hd'⟩ := phaseChart_cap hm
  refine ⟨J * V * D * D, by positivity, fun K δ hK _ ν ω₁ hν hω Φ B hΦ χ₁ χ₂ χ₃ h₁ h₂ h₃
    f₁ f₂ f₃ => ?_⟩
  have hδ := (zpow_pos two_pos _).trans_le hK
  obtain ⟨Ψ, hΨ, he⟩ := hΦ.as_chart
  have he' : sepSym χ d K Φ = fun ξ η =>
      sepSym χ d K (fun _ _ => 1) ξ η * Φ ξ η * triFactors χ₁ χ₂ χ₃ ξ η := by
    rw [sep_caploc_insert hc ha hK hΦ h₁ h₂ h₃]
    exact funext fun ξ => funext fun η => congrArg (· * triFactors χ₁ χ₂ χ₃ ξ η)
      (sepSym_eq_mul _ _ _ _ ξ η)
  rw [he', he]
  exact hj (hv K).1 hV (hv K).2 (hd' δ hδ ν hν) (hd' δ hδ ω₁ hω) hΨ
    h₁.slot h₂.slot h₃.slot f₁ f₂ f₃

end VacuumTransport
end
