module

public import VacuumTransport.Controls.WaveGrowth

/-!
# Testing the forcing against the beat frequency
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport.Beats.First

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
open Microlocal Microlocal.VacuumSequence Principal FlatCubic

local notation "V" => Rm 4
local notation "W" => 𝓢(V, ℂ)

variable (χ : Cut 4)

lemma osc_norm (r : ℕ) (x : V) : ‖osc χ.sch r x‖ ≤ ‖χ.sch x‖ := by
  rw [osc,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

lemma osc_continuous (r : ℕ) : Continuous (osc χ.sch r) := by
  simp only [funext (osc_eq χ.sch r)]
  exact (((continuous_ewave _).add (continuous_ewave _)).div_const _).mul χ.sch.continuous

lemma osc_compact (r : ℕ) : HasCompactSupport (osc χ.sch r) :=
  (hasCompactSupport_ofReal_comp χ.compact).mul_right

lemma off_frequency (φ : V → ℂ) {z : ℕ → V} (hz : Tendsto z atTop (cocompact V)) :
    Tendsto (fun r => ∫ x, ewave (z r) x * φ x) atTop (𝓝 0) := by
  have hn : Tendsto (fun r => -z r) atTop (cocompact V) := by
    rw [← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded] at hz ⊢
    simpa only [norm_neg] using hz
  refine ((tendsto_integral_exp_inner_smul_cocompact φ).comp hn).congr fun r => ?_
  simp only [Function.comp_apply,inner_neg_right,neg_neg,Circle.smul_def,smul_eq_mul,ewave]

lemma osc_square (r : ℕ) (x : V) :
    osc χ.sch r x ^ 2 =
      (ewave (beat r + beat r) x * (χ.sch x)^2 +
      ewave (-beat r + -beat r) x * (χ.sch x)^2 + 2 * (χ.sch x)^2) / 4 := by
  have hc : ewave (beat r) x * ewave (-beat r) x = 1 := by
    rw [← ewave_add_left,add_neg_cancel,ewave_eq_exp]
    simp
  rw [osc_eq,ewave_add_left,ewave_add_left]
  linear_combination (χ.sch x)^2 / 2 * hc

lemma square_integrable : Integrable (fun x => χ.sch x ^ 2) := by
  simp only [sq]
  exact (χ.sch.continuous.mul χ.sch.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_ofReal_comp χ.compact).mul_left

/-- The nonconstant terms of the cosine square have frequencies escaping
in opposite directions, even though the direction varies with the scale. -/
theorem square_average :
    Tendsto (fun r => ∫ x, osc χ.sch r x ^ 2) atTop (𝓝 ((∫ x, χ.sch x ^ 2) / 2)) := by
  have hb := beat_large
  have hp : Tendsto (fun r => beat r + beat r) atTop (cocompact V) := by
    rw [← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded] at hb ⊢
    simp only [← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact hb.const_mul_atTop (by norm_num)
  have hn : Tendsto (fun r => -beat r + -beat r) atTop (cocompact V) := by
    rw [← cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded] at hp ⊢
    simpa only [← neg_add,norm_neg] using hp
  have hi (z : V) : Integrable (fun x => ewave z x * χ.sch x ^ 2) :=
    (square_integrable χ).norm.mono' (((continuous_ewave z).mul
      (χ.sch.continuous.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul,norm_ewave,one_mul])
  let φ := fun x => χ.sch x ^ 2
  have hd := (((off_frequency φ hp).add (off_frequency φ hn)).add_const
    (2 * ∫ x, χ.sch x ^ 2)).div_const 4
  rw [show ((0:ℂ) + 0 + 2 * ∫ x, χ.sch x ^ 2) / 4 = (∫ x, χ.sch x ^ 2) / 2 by ring] at hd
  refine hd.congr fun r => ?_
  simp only [osc_square,integral_div,φ]
  rw [integral_add ((hi _).fun_add (hi _)) ((square_integrable χ).const_mul 2),
    integral_add (hi _) (hi _), integral_const_mul]

def beatPairing (r : ℕ) : ℂ := ∫ x, actual χ.sch r x * osc χ.sch r x

lemma pairing_error :
    ∃ C : ℝ, ∀ r, ‖beatPairing χ r - (-(L r:ℂ) / 4) * ∫ x, osc χ.sch r x ^ 2‖ ≤ C := by
  obtain ⟨M,hM,hm⟩ := forcing_expansion χ.sch
  refine ⟨∫ x, M * ‖χ.sch x‖,fun r => ?_⟩
  have hi : Integrable (fun x => actual χ.sch r x * osc χ.sch r x) :=
    ((actual χ.sch r).continuous.mul (osc_continuous χ r)).integrable_of_hasCompactSupport
    (osc_compact χ r).mul_left (μ := volume)
  have hj : Integrable (fun x => osc χ.sch r x ^ 2) :=
    ((osc_continuous χ r).pow 2).integrable_of_hasCompactSupport
    (by simp only [sq]; exact (osc_compact χ r).mul_left) (μ := volume)
  rw [beatPairing,← integral_const_mul,← integral_sub hi (hj.const_mul _)]
  refine norm_integral_le_of_norm_le (χ.sch.integrable.norm.const_mul M)
    (Eventually.of_forall fun x => ?_)
  rw [sq,← mul_assoc,← sub_mul,norm_mul]
  exact mul_le_mul (hm r x) (osc_norm χ r x) (norm_nonneg _) hM

/-- The leading term has nonzero pairing when the cutoff is nonzero. -/
theorem beatPairing_limit :
    Tendsto (fun r => (L r:ℂ)⁻¹ * beatPairing χ r) atTop
      (𝓝 (-(∫ x, χ.sch x ^ 2) / 8)) := by
  obtain ⟨M,hm⟩ := pairing_error χ
  have hd : Tendsto (fun r => (L r:ℂ)⁻¹ *
      (beatPairing χ r - (-(L r:ℂ) / 4) * ∫ x, osc χ.sch r x ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r => (L r)⁻¹ * M) (fun r => ?_) ?_
    · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (L_pos r)]
      exact mul_le_mul_of_nonneg_left (hm r) (inv_pos.mpr (L_pos r)).le
    simpa only [zero_mul,Pi.inv_apply] using L_large.inv_tendsto_atTop.mul_const M
  have ht := hd.add ((square_average χ).const_mul (-(1:ℂ) / 4))
  rw [show 0 + (-(1:ℂ) / 4) * ((∫ x, χ.sch x ^ 2) / 2) = -(∫ x, χ.sch x ^ 2) / 8 by ring] at ht
  refine ht.congr fun r => ?_
  have h : (L r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L_pos r).ne'
  field_simp
  ring

end VacuumTransport.Beats.First
end
