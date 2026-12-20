module

public import VacuumTransport.Controls.BeatPullbackSelect

/-!
# Positivity of the fixed-gap weight

For an arbitrary separated partition the selected weight stays nonzero
for all sufficiently small positive beats. For the actual sine-cosine
square partition only index zero contributes at the carrier e₁, so
its value can be calculated on an explicit interval.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open Microlocal Microlocal.VacuumSequence FlatCubic

local notation "E" => Rm 4
local notation "S" => 𝓢(E, ℂ)

variable {t : ℝ} (K : ℤ)


/-- The standard square partition used in the trilinear proof. -/
def standard : SepBands 4 := bands (by decide)

lemma near_zero_weight {D : SepBands 4} (h : D.weight K 0 B = 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < (D.weight K (A t) B).re := by
  have hb : B ≠ 0 := norm_ne_zero_iff.mp (by rw [B,ev_unit]; norm_num)
  have ht : Tendsto (fun t => (A t,B)) (𝓝 (0:ℝ)) (𝓝 (0,B)) := by
    simpa [A] using
      (show ContinuousAt (fun t => (A t,B)) 0 by unfold A; fun_prop).tendsto
  have hw := (D.weight_continuousAt K (p := (0,B)) hb).tendsto.comp ht
  have hh := Complex.continuous_re.continuousAt.tendsto.comp hw
  exact hh.eventually (lt_mem_nhds (show 0 < (D.weight K 0 B).re by simp [h]))

private lemma norm_C_lower (t : ℝ) : 1 ≤ ‖C t‖ := by
  simpa [C,A,B,ev] using PiLp.norm_apply_le (C t) 1

lemma norm_C_upper (ht : 0 < t) (hl : t < 1) : ‖C t‖ < 2 := by
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_A ht,show ‖B‖ = 1 from ev_unit 1]
  linarith

private lemma band_B_single {k : ℤ} (hk : k ≠ 0) : band ((2:ℝ) ^ (-k) • B) = 0 := by
  by_contra hn
  obtain ⟨ha,hb⟩ := band_range hn
  rw [norm_zpow_smul,B,ev_unit,mul_one] at ha hb
  have hu : (2:ℝ) ^ (-k) < 2 ^ (1:ℤ) := by rwa [zpow_one]
  have hd : (2:ℝ) ^ (-1:ℤ) < 2 ^ (-k) := by
    rwa [show (2:ℝ) ^ (-1:ℤ) = 1/2 by norm_num]
  rw [zpow_lt_zpow_iff_right₀ one_lt_two] at hu hd
  omega

lemma weight_formula (ht : 0 < t) (hs : t ≤ (2:ℝ)^(-K)) :
    standard.weight K (A t) B = (Real.sin (bandAngle (C t)) : ℂ) := by
  have ha : bumpC ((2:ℝ) ^ K • A t) = 1 := by
    apply bumpC_eq_one
    rw [norm_zpow_smul,norm_A ht]
    rw [zpow_neg] at hs
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hb : band B = 1 := by
    have hu : ‖B‖ = 1 := ev_unit 1
    rw [band, bandAngle, bandAngle, lpBump_eq_one hu.le,
      lpBump_eq_zero (by rw [norm_two_smul,hu,mul_one]), mul_one,mul_zero,
      Real.cos_zero,Real.sin_pi_div_two,one_mul,Complex.ofReal_one]
  have hc : band (C t) = (Real.sin (bandAngle (C t)) : ℂ) := by
    have he : bandAngle ((2:ℝ) • C t) = 0 := by
      rw [bandAngle,lpBump_eq_zero (by rw [norm_two_smul]; linarith [norm_C_lower t]),mul_zero]
    rw [band,he,Real.cos_zero,mul_one]
  change separator K _ _ = _
  rw [separator, sepSym,tsum_eq_single 0]
  · simp only [neg_zero,zpow_zero,one_smul,sub_zero,ha,hb,band_even,one_mul]
    exact hc
  · exact fun k hk => by rw [band_B_single hk,mul_zero,zero_mul]

lemma weight_pos (ht : 0 < t) (hl : t < 1) (hs : t ≤ (2:ℝ)^(-K)) :
    0 < (standard.weight K (A t) B).re := by
  rw [weight_formula K ht hs,Complex.ofReal_re]
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by positivity) ((lpBump 4).pos_of_mem_ball
      (by simpa [lpBump] using norm_C_upper ht hl))
  · exact (mul_le_of_le_one_right (by positivity : 0 ≤ Real.pi/2)
      (lpBump 4).le_one).trans_lt (half_lt_self Real.pi_pos)

/-- A single, explicit real cutoff independent of the fixed gap. -/
def cutoff : Cut 4 :=
  ⟨lpBump 4, (lpBump 4).contDiff, (lpBump 4).hasCompactSupport⟩

lemma cutoff_zero : cutoff 0 = 1 := lpBump_eq_one (by simp)

lemma cutoff_nontrivial : (∫ x, cutoff.sch x ^ 3) ≠ 0 := by
  have hc : 0 < ∫ x, cutoff x ^ 3 := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    · exact cutoff.smooth.continuous.pow 3
    · exact HasCompactSupport.mul_left (f := fun x => cutoff x ^ 2) cutoff.compact
    · exact fun x => pow_nonneg ((lpBump 4).nonneg' x) _
    · rw [cutoff_zero,one_pow]
      exact one_ne_zero
  have he : (∫ x, cutoff.sch x ^ 3) = (↑(∫ x, cutoff x ^ 3) : ℂ) := by
    simp only [Cut.sch_apply,← Complex.ofReal_pow, integral_complex_ofReal]
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hc.ne'

lemma amplitude_nonzero {χ : Cut 4} {D : SepBands 4}
    (hχ : (∫ x, χ.sch x ^ 3) ≠ 0) (ht : 0 < t) (hw : D.weight K (A t) B ≠ 0) :
    amplitude χ D K t ≠ 0 := by
  have hc : 0 < ‖C t‖ := zero_lt_one.trans_le (norm_C_lower t)
  unfold amplitude
  exact mul_ne_zero (div_ne_zero
    (mul_ne_zero (mul_ne_zero hw (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')))
      (Complex.ofReal_ne_zero.mpr hc.ne')) (by norm_num)) hχ

/-- A choice working at every fixed integer gap. -/
def beatSize : ℝ := min (1/2) ((2:ℝ)^(-K-3))

lemma beatSize_pos : 0 < beatSize K := by unfold beatSize; positivity

lemma beatSize_lt_one : beatSize K < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

lemma beatSize_lt : beatSize K < (2:ℝ)^(-K-2) :=
  (min_le_right _ _).trans_lt (zpow_lt_zpow_right₀ one_lt_two (by omega))

theorem sample_nonzero : amplitude cutoff standard K (beatSize K) ≠ 0 := by
  have hw := weight_pos K (beatSize_pos K) (beatSize_lt_one K)
    ((beatSize_lt K).le.trans (zpow_le_zpow_right₀ one_le_two (by omega)))
  exact amplitude_nonzero K cutoff_nontrivial (beatSize_pos K) fun h => by simp [h] at hw

end VacuumTransport.Beats.Exchange
