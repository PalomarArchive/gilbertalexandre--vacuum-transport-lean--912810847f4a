module

public import VacuumTransport.HarmonicAnalysis.MixedKernel

/-!
# The square-function commutator for arbitrary Lᵖ inputs

Compactly supported smooth functions are dense in Lᵖ. The kernel belongs
to the dual at every point, so the compact-input estimates pass to the full
integral formula by Fatou and then to all integer bands by monotone convergence.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma dual_integral_continuous {p : ℝ} (hp : 1 < p)
    {g v : E → ℂ} {vₙ : ℕ → E → ℂ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume)
    (hn : ∀ n, MemLp (vₙ n) (ENNReal.ofReal p) volume)
    (h : Tendsto (fun n => eLpNorm (vₙ n - v) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, g y * vₙ n y) atTop (𝓝 (∫ y, g y * v y)) := by
  have hl := ENNReal.Tendsto.const_mul h (Or.inr hg.eLpNorm_ne_top)
  rw [mul_zero] at hl
  refine tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun n => ?_)
  rw [← integral_sub (dual_mul hp hg (hn n)) (dual_mul hp hg hv)]
  simp_rw [← mul_sub]
  exact dual_integral hp hg ((hn n).sub hv)

lemma smooth_compact_approx {p : ℝ} (hp : 1 < p)
    {v : E → ℂ} (hv : MemLp v (ENNReal.ofReal p) volume) :
    ∃ (u : ℕ → 𝓢(E, ℂ)) (L : ℕ → ℝ≥0∞), (∀ n, HasCompactSupport (⇑(u n))) ∧
      (∀ n, eLpNorm (⇑(u n)) (ENNReal.ofReal p) volume ≤ L n) ∧
      Tendsto L atTop (𝓝 (eLpNorm v (ENNReal.ofReal p) volume)) ∧
      Tendsto (fun n => eLpNorm (⇑(u n) - v) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp' := ENNReal.one_le_ofReal.mpr hp.le
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  choose w hw₁ hw₂ hw₃ using fun n : ℕ =>
    hv.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp' (by unfold δ; positivity : 0 < δ n)
  have hδ : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨fun n => (hw₁ n).toSchwartzMap (hw₂ n),
    fun n => eLpNorm v (ENNReal.ofReal p) volume + ENNReal.ofReal (δ n), hw₁, fun n => ?_, ?_, ?_⟩
  · change eLpNorm (w n) (ENNReal.ofReal p) volume ≤ _
    rw [← sub_sub_cancel v (w n)]
    exact (eLpNorm_sub_le hp').trans (add_le_add le_rfl (hw₃ n))
  · simpa using hδ.const_add (eLpNorm v (ENNReal.ofReal p) volume)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_sub_comm]
    exact hw₃ n

lemma comm_measurable_compact {d : E → ℂ} (hd : IsCS d) (k : ℤ)
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) (v : 𝓢(E, ℂ)) (hv : HasCompactSupport (⇑v)) :
    Measurable (comm hd k b v) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n : ℕ => ⇑(scaledComm hd k (truncCoeff hb
      (by positivity : (0 : ℝ) < (n : ℝ) + 1) 0) v))
    (fun n => (scaledComm hd k _ v).continuous.measurable) (tendsto_pi_nhds.mpr fun x => ?_)
  exact tendsto_const_nhds.congr' (truncCoeff_eventually hd k hb v hv (fun _ => 0) x).symm

theorem M20_comm (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {b v : E → ℂ}, ContDiff ℝ ∞ b →
      MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal p) volume →
      (∀ k, Measurable (comm hd k b v)) ∧
      (∫⁻ x, (∑' k : ℤ, ‖comm hd k b v x‖ₑ ^ 2) ^ (p / 2 / 2)) ^ (1 / (p / 2)) ≤
        K * eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume * eLpNorm v (ENNReal.ofReal p) volume := by
  obtain ⟨K, hK, hc⟩ := comm_compact hm hd ha hp
  refine ⟨K, hK, fun {b v} hb hDb hv => ?_⟩
  have hp' : 1 < p := by linarith
  obtain ⟨u, L, hu, hL, hl, hlim⟩ := smooth_compact_approx hp' hv
  let W := fun n k => comm hd k b (u n)
  have hW (n k) : Measurable (W n k) := comm_measurable_compact hd k hb (u n) (hu n)
  have ht (k x) : Tendsto (fun n => W n k x) atTop (𝓝 (comm hd k b v x)) :=
    dual_integral_continuous hp' (commKernel_dual hp (hb.of_le (by simp)) hDb hd k x) hv
      (fun n => (u n).memLp _ volume) hlim
  have hm' (k) : Measurable (comm hd k b v) :=
    measurable_of_tendsto_metrizable (fun n => hW n k) (tendsto_pi_nhds.mpr (ht k))
  have hp₀ : 0 < p / 2 := by linarith
  refine ⟨hm', square_countable hp₀ (fun k => (hm' k).aemeasurable) fun S =>
    square_fatou hp₀ S hW ht (ENNReal.Tendsto.const_mul hl
      (Or.inr (ENNReal.mul_ne_top hK hDb.eLpNorm_ne_top))) fun n => ?_⟩
  exact (hc S hb (u n) (hu n)).trans (mul_le_mul_right (hL n) _)

/-- **(M20), all of Lᵖ.** The two defining convolutions are absolutely
integrable for each `k,x`. The bound controls all integer bands and depends
only on the dimension, exponent, profile and the displayed norms. -/
theorem M20 (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {b v : E → ℂ}, ContDiff ℝ ∞ b →
      MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal p) volume →
      let κ := fun k => 𝓕⁻ (hd.dil k).toS
      (∀ k x, (Integrable fun y => κ k (x-y) * (b y * v y)) ∧
        (Integrable fun y => κ k (x-y) * v y)) ∧
      (∫⁻ x, (∑' k : ℤ, ‖(((2 : ℝ) ^ k : ℝ) : ℂ) *
        (kconv (κ k) (b * v) x - b x * kconv (κ k) v x)‖ₑ ^ 2) ^ (p / 2 / 2)) ^ (1 / (p / 2)) ≤
        K * eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume * eLpNorm v (ENNReal.ofReal p) volume := by
  obtain ⟨K, hK, h⟩ := M20_comm hm hd ha hp
  refine ⟨K, hK, fun {b v} hb hDb hv => ?_⟩
  have hdif := comm_as_difference hp (hb.of_le (by simp)) hDb hv hd
  refine ⟨fun k x => ⟨(hdif k x).1, (hdif k x).2.1⟩, ?_⟩
  have H := (h hb hDb hv).2
  simp_rw [fun k x => (hdif k x).2.2] at H
  exact H

end VacuumTransport.Mixed
