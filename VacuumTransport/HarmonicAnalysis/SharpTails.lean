module

public import VacuumTransport.HarmonicAnalysis.SharpPlancherel

/-!
# Hörmander tail bound at the finite differentiability threshold
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {N : ℕ} {R B : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

def decay (N : ℕ) (x : E) := ((1 + ‖x‖) ^ N)⁻¹

lemma decay_pos (N : ℕ) (x : E) : 0 < decay N x := by unfold decay; positivity

lemma continuous_decay (m N : ℕ) : Continuous (decay (m := m) N) :=
  ((continuous_const.add continuous_norm).pow N).inv₀ fun _ => by dsimp; positivity

lemma decay_l2 (hN : m < 2 * N) : MemLp (decay (m := m) N) 2 volume := by
  have h : Integrable (fun x : E => (1 + ‖x‖) ^ (-((2 * N : ℕ) : ℝ))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hN)
  rw [memLp_two_iff_integrable_sq_norm (continuous_decay m N).aestronglyMeasurable]
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (decay_pos _ _).le, decay, Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_pow, ← pow_mul, Nat.mul_comm]

def tailFactor (m N : ℕ) := (eLpNorm (decay (m := m) N) 2 volume).toReal

lemma tailFactor_nonneg (m N : ℕ) : 0 ≤ tailFactor m N := ENNReal.toReal_nonneg

lemma scaled_decay_l2 (hN : m < 2 * N) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x : E => decay N (r⁻¹ • x)) 2 volume =
      ENNReal.ofReal (Real.sqrt (r ^ m) * tailFactor m N) := by
  have hc := (continuous_decay m N).aestronglyMeasurable (μ := volume)
  have hs : Continuous fun x : E => decay N (r⁻¹ • x) :=
    (continuous_decay m N).comp (by fun_prop)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), tailFactor,
    ENNReal.ofReal_toReal (decay_l2 hN).eLpNorm_ne_top]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hs.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hc,
    ENNReal.toReal_ofNat, lintegral_comp_smul_euclidean (inv_ne_zero hr.ne')
      (fun x : E => ‖decay N x‖ₑ ^ (2 : ℝ)),
    abs_inv, abs_of_pos hr, inv_pow, inv_inv, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

lemma weighted_holder (hf : Profile f N R B) (hm : 1 ≤ m) (hN : m < 2 * N)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) {S : Set E} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, 1 ≤ C * (1 + ‖x‖) ^ N * decay N (r⁻¹ • x)) :
    (∫⁻ x in S, ‖𝓕⁻ f x‖ₑ) ≤
      ENNReal.ofReal (C * Real.sqrt (r ^ m) * (weightConst m N R * tailFactor m N) * B) := by
  let d := fun x : E => decay N (r⁻¹ • x)
  have hd : Continuous d := (continuous_decay m N).comp (by fun_prop)
  have hw := continuous_weighted hf.integrable N
  have he : eLpNorm (fun x => weighted N f x * d x) 1 volume ≤
      eLpNorm (weighted N f) 2 volume * eLpNorm d 2 volume := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
      (fun a b : ℝ => a * b) 1 continuous_mul
      (hw.aestronglyMeasurable (μ := volume)) hd.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [norm_mul])
  rw [← eLpNorm_one_eq_lintegral_eNorm (inverse_continuous hf.integrable).aestronglyMeasurable]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C)
    (g := fun x => weighted N f x * d x)
    (inverse_continuous hf.integrable).aestronglyMeasurable ?_ 1).trans ?_
  · filter_upwards [ae_restrict_mem hS] with x hx
    have hd₀ : 0 ≤ d x := (decay_pos _ _).le
    rw [Real.norm_of_nonneg (by unfold weighted; positivity)]
    refine (le_mul_of_one_le_left (norm_nonneg _) (h x hx)).trans_eq ?_
    unfold weighted d
    ring
  · refine (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans he) _).trans ?_
    have hD : eLpNorm d 2 volume = _ := scaled_decay_l2 hN hr
    rw [hD]
    refine (mul_le_mul_right (mul_le_mul_left (weighted_plancherel hf hm) _) _).trans ?_
    have hw₀ := weightConst_nonneg m N R
    have hb := hf.nonneg
    rw [← ENNReal.ofReal_mul (mul_nonneg hw₀ hb), ← ENNReal.ofReal_mul hC]
    apply le_of_eq
    congr 1
    ring

def kernelConst (m N : ℕ) (R : ℝ) := weightConst m N R * tailFactor m N

lemma kernelConst_nonneg (m N : ℕ) (R : ℝ) : 0 ≤ kernelConst m N R :=
  mul_nonneg (weightConst_nonneg _ _ _) (tailFactor_nonneg _ _)

lemma Profile.kernel_l1 (hf : Profile f N R B) (hm : 1 ≤ m) (hN : m < 2 * N) :
    (∫⁻ x, ‖𝓕⁻ f x‖ₑ) ≤ ENNReal.ofReal (kernelConst m N R * B) := by
  have h : ∀ x ∈ (univ : Set E), 1 ≤ (1 : ℝ) * (1 + ‖x‖) ^ N * decay N ((1 : ℝ)⁻¹ • x) := by
    intro x _
    rw [inv_one, one_smul, decay, one_mul, mul_inv_cancel₀ (by positivity)]
  simpa only [Measure.restrict_univ, one_pow, Real.sqrt_one, one_mul, kernelConst] using
    weighted_holder hf hm hN one_pos zero_le_one MeasurableSet.univ h

lemma Profile.kernel_integrable (hf : Profile f N R B) (hm : 1 ≤ m) (hN : m < 2 * N) :
    Integrable (𝓕⁻ f) :=
  ⟨(inverse_continuous hf.integrable).aestronglyMeasurable,
    (hf.kernel_l1 hm hN).trans_lt ENNReal.ofReal_lt_top⟩

private lemma scale_estimate (hN : m < 2 * N) {r : ℝ} (hr : 1 ≤ r) :
    (2 / r) ^ N * Real.sqrt (r ^ m) ≤ 2 ^ N / Real.sqrt r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hs : Real.sqrt (r ^ m) * Real.sqrt r ≤ r ^ N := by
    rw [← Real.sqrt_mul (by positivity), ← pow_succ]
    refine (Real.sqrt_le_sqrt (pow_le_pow_right₀ hr
      (show m + 1 ≤ N * 2 by omega))).trans ?_
    rw [pow_mul, Real.sqrt_sq (by positivity)]
  rw [div_pow, le_div_iff₀ (by positivity), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

/-- One-half power of integrable tail decay is available already at the first
integer strictly above `m/2`. -/
theorem Profile.kernel_tail (hf : Profile f N R B) (hm : 1 ≤ m) (hN : m < 2 * N)
    {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x in {x : E | r ≤ ‖x‖}, ‖𝓕⁻ f x‖ₑ) ≤
      ENNReal.ofReal ((2 ^ N / Real.sqrt r) * kernelConst m N R * B) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  refine (weighted_holder hf hm hN hr₀ (show 0 ≤ (2 / r) ^ N by positivity)
    (measurableSet_le measurable_const measurable_norm) ?_).trans ?_
  · intro x hx
    change r ≤ ‖x‖ at hx
    rw [decay, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    field_simp
    linarith
  · have hk := kernelConst_nonneg m N R
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (scale_estimate hN hr) hk) hf.nonneg)

end VacuumTransport.Sharp
