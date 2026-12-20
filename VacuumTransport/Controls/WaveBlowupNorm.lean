module

public import VacuumTransport.Controls.WaveBlowupPairing

/-!
# Uniform norm comparisons and linear growth of the forcing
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

/-- A single finite-volume factor suffices for all exponents, including infinity. -/
def supportFactor : ℝ := 1 + (volume (tsupport χ.fn)).toReal

lemma factor_pos : 0 < supportFactor χ := by unfold supportFactor; positivity

lemma factor_dominates {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    volume (tsupport χ.fn) ^ a ≤ ENNReal.ofReal (supportFactor χ) := by
  rw [supportFactor,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one,
    ENNReal.ofReal_toReal χ.compact.measure_lt_top.ne]
  rcases le_total (volume (tsupport χ.fn)) 1 with h|h
  · exact (ENNReal.rpow_le_one h ha).trans le_self_add
  have hl := ENNReal.rpow_le_rpow_of_exponent_le h hb
  rw [ENNReal.rpow_one] at hl
  exact hl.trans le_add_self

lemma inv_exponent {s : ℝ≥0∞} (hs : 1 ≤ s) : s.toReal⁻¹ ≤ 1 := by
  rcases eq_top_or_lt_top s with rfl|h
  · simp
  exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono h.ne hs)

lemma integral_bound {f : W} (hf : Function.support (⇑f) ⊆ tsupport χ.fn)
    {s : ℝ≥0∞} (hs : 1 ≤ s) :
    (∫ x, ‖f x‖) ≤ (eLpNorm (⇑f) s volume).toReal * supportFactor χ := by
  have hm := f.continuous.aestronglyMeasurable (μ := volume)
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hs
    (μ := volume.restrict (tsupport χ.fn)) hm.restrict
  rw [Measure.restrict_apply_univ,eLpNorm_restrict_eq_of_support_subset hm hf,
    eLpNorm_restrict_eq_of_support_subset hm hf,ENNReal.toReal_one,div_one,one_div] at hh
  have hk := factor_dominates χ (sub_nonneg.mpr (inv_exponent hs)) (sub_le_self _
    (inv_nonneg.mpr ENNReal.toReal_nonneg))
  have hl := hh.trans (mul_le_mul_right hk _)
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (f.memLp s volume).ne ENNReal.ofReal_ne_top) hl
  rw [eLpNorm_one_eq_lintegral_eNorm hm,← integral_norm_eq_lintegral_eNorm hm,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (factor_pos χ).le] at ht
  exact ht

lemma norm_bound {f : W} (hf : Function.support (⇑f) ⊆ tsupport χ.fn)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    eLpNorm (⇑f) s volume ≤ ENNReal.ofReal (supportFactor χ * M) := by
  have hm := f.continuous.aestronglyMeasurable (μ := volume)
  have h := eLpNorm_le_of_ae_bound (p := s)
    (μ := volume.restrict (tsupport χ.fn)) hm.restrict (Eventually.of_forall hb)
  rw [Measure.restrict_apply_univ,eLpNorm_restrict_eq_of_support_subset hm hf] at h
  rw [ENNReal.ofReal_mul (factor_pos χ).le]
  exact h.trans (mul_le_mul_left (factor_dominates χ
    (inv_nonneg.mpr ENNReal.toReal_nonneg) (inv_exponent hs)) _)

lemma wave_support (r : ℕ) (P : FI 4) :
    tsupport (⇑(waves χ.sch r P)) ⊆ tsupport χ.fn := by
  refine closure_mono fun x hx he => hx ?_
  simp only [waves,Mode.tensor,Mode.field_point,Cut.sch_apply,he,Complex.ofReal_zero,zero_mul]

lemma actual_support (r : ℕ) : Function.support (⇑(actual χ.sch r)) ⊆ tsupport χ.fn :=
  forcing_support (fun P => wave_support χ r P) (1,2)

lemma on_support (r : ℕ) (s : ℝ≥0∞) :
    eLpNorm (⇑(actual χ.sch r)) s (volume.restrict (tsupport χ.fn)) =
      eLpNorm (⇑(actual χ.sch r)) s volume :=
  eLpNorm_restrict_eq_of_support_subset (actual χ.sch r).continuous.aestronglyMeasurable
    (actual_support χ r)

variable (hχ : ∀ x, χ x ∈ Icc 0 1)
include hχ

lemma osc_le (r : ℕ) (x : V) : ‖osc χ.sch r x‖ ≤ 1 := by
  refine (osc_norm χ r x).trans ?_
  rw [Cut.sch_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hχ x).1]
  exact (hχ x).2

lemma response_bound (r : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ‖beatPairing χ r‖ ≤ (eLpNorm (⇑(actual χ.sch r)) s volume).toReal * supportFactor χ := by
  refine le_trans ?_ (integral_bound χ (actual_support χ r) hs)
  exact norm_integral_le_of_norm_le (actual χ.sch r).integrable.norm (Eventually.of_forall
    fun x => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (osc_le χ hχ r x))

lemma pointwise_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in atTop, ∀ x, ‖actual χ.sch r x‖ ≤ M * L r := by
  obtain ⟨M,hM,hm⟩ := forcing_expansion χ.sch
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [L_large.eventually (eventually_ge_atTop 1)] with r hr x
  refine (norm_le_norm_sub_add _ (-(L r:ℂ) / 4 * osc χ.sch r x)).trans ?_
  refine (add_le_add (hm r x) ?_).trans (show M + L r / 4 ≤ (M+1) * L r by nlinarith)
  rw [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (L_pos r)]
  norm_num
  exact mul_le_of_le_one_right (by linarith) (osc_le χ hχ r x)

variable (h₂ : (∫ x, χ.sch x ^ 2) ≠ 0)
include h₂

/-- A single threshold and two positive constants work for every
exponent between one and infinity. -/
theorem growth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop, ∀ s : ℝ≥0∞, 1 ≤ s →
      ENNReal.ofReal (c * L r) ≤ eLpNorm (⇑(actual χ.sch r)) s volume ∧
      eLpNorm (⇑(actual χ.sch r)) s volume ≤ ENNReal.ofReal (C * L r) := by
  obtain ⟨M,hM,hm⟩ := pointwise_bound χ hχ
  let d := ‖-(∫ x, χ.sch x ^ 2) / 8‖
  have hd : 0 < d := norm_pos_iff.mpr (div_ne_zero (neg_ne_zero.mpr h₂) (by norm_num))
  have hk := factor_pos χ
  refine ⟨(d/2) / supportFactor χ,supportFactor χ * M,by positivity,by positivity,?_⟩
  filter_upwards [hm,(beatPairing_limit χ).norm.eventually
    (lt_mem_nhds (half_lt_self hd))] with r hr hl s hs
  constructor
  · rw [ENNReal.ofReal_le_iff_le_toReal ((actual χ.sch r).memLp s volume).ne]
    change d / 2 < ‖(L r:ℂ)⁻¹ * beatPairing χ r‖ at hl
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (L_pos r),
      ← div_eq_inv_mul,lt_div_iff₀ (L_pos r)] at hl
    rw [div_mul_eq_mul_div,div_le_iff₀ hk]
    exact hl.le.trans (response_bound χ hχ r hs)
  rw [mul_assoc]
  exact norm_bound χ (actual_support χ r) hr hs

theorem forcing_diverges {s : ℝ≥0∞} (hs : 1 ≤ s) :
    Tendsto (fun r => eLpNorm (⇑(actual χ.sch r)) s volume) atTop (𝓝 ⊤) := by
  obtain ⟨c,_,hc,_,h⟩ := growth χ hχ h₂
  exact tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp (L_large.const_mul_atTop hc))
    (h.mono fun _ hr => (hr _ hs).1)

theorem forcing_p_half {p : ℝ} (hp : 3 < p) :
    Tendsto (fun r => eLpNorm (⇑(actual χ.sch r)) (ENNReal.ofReal (p/2)) volume)
      atTop (𝓝 ⊤) :=
  forcing_diverges χ hχ h₂ (ENNReal.one_le_ofReal.mpr (by linarith))

end VacuumTransport.Beats.First
end
