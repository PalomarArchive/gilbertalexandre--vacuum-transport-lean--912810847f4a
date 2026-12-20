module

public import VacuumTransport.HarmonicAnalysis.MixedTruncation

/-!
# Pointwise definition of the commutator on Lᵖ

The coefficient may grow at infinity. At each point the kernel of the
commutator belongs to the dual space, by comparing with a fixed anchor
where the Hardy–Littlewood maximal function of the gradient is finite.
This also justifies the two integrals making up the commutator separately.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma weight_kernel (K : 𝓢(E, ℂ)) :
    ∃ G : 𝓢(E, ℂ), ∀ z, ‖K z‖ₑ ≤ ‖G z‖ₑ ∧ ‖K z‖ₑ * ‖z‖ₑ ≤ ‖G z‖ₑ := by
  let G := K + SchwartzMap.smulLeftCLM ℂ (fun z : E => ‖z‖ ^ 2) K
  have e (z : E) : G z = (1 + ‖z‖ ^ 2 : ℝ) • K z := by
    rw [add_smul, one_smul]
    simp only [G, add_apply, SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq E)]
  refine ⟨G, fun z => ?_⟩
  rw [e, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ⟨ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)),
    ENNReal.ofReal_le_ofReal (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖ - 1)]) (norm_nonneg _))⟩

lemma exists_finite_maximal {p : ℝ} (hp : 1 < p) {b : E → ℂ}
    (hb : MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume) :
    ∃ y, hlMaximal volume (fderiv ℝ b) y ≠ ⊤ := by
  have h := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (hlMaximalConst_ne_top hp) hb.eLpNorm_ne_top)
    (gradient_maximal hp b)
  have hp₀ : 0 < p := by linarith
  let H := hlMaximal volume (fderiv ℝ b)
  have h' : (∫⁻ x, H x ^ p) ≠ ⊤ := by
    intro hu
    apply h
    change (∫⁻ x, H x ^ p) ^ (1 / p) = ⊤
    rw [hu, ENNReal.top_rpow_of_pos (by positivity)]
  obtain ⟨x, hx⟩ := (ae_lt_top' ((measurable_hlMaximal volume _).pow_const _).aemeasurable h').exists
  refine ⟨x, fun h₀ => hx.ne ?_⟩
  change H x = ⊤ at h₀
  change H x ^ p = ⊤
  rw [h₀, ENNReal.top_rpow_of_pos hp₀]

lemma kernel_dominant {b : E → ℂ} (hb : ContDiff ℝ 1 b) {z : E}
    (hz : hlMaximal volume (fderiv ℝ b) z ≠ ⊤) (K : 𝓢(E, ℂ)) (x : E) :
    ∃ (G : 𝓢(E, ℂ)) (D F : ℝ≥0∞), D ≠ ⊤ ∧ F ≠ ⊤ ∧ ∀ y,
      ‖K (x - y) * (b y - b x)‖ₑ ≤
      D * (‖G (x - y)‖ₑ * hlMaximal volume (fderiv ℝ b) y) + F * ‖G (x - y)‖ₑ := by
  obtain ⟨G, hG⟩ := weight_kernel K
  let H := hlMaximal volume (fderiv ℝ b)
  let D := hajlaszConst m * (1 + ‖x - z‖ₑ)
  have hD : D ≠ ⊤ := by unfold D hajlaszConst; finiteness
  refine ⟨G, D, D * H z + ‖b z - b x‖ₑ, hD,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hD hz, eNorm_ne_top⟩, fun y => ?_⟩
  have hG₀ := (hG (x-y)).1
  have hG₁ := (hG (x-y)).2
  have h := hajlasz_pointwise volume hb y z
  rw [finrank_euclideanSpace_fin] at h
  have h₀ : ‖b y - b x‖ₑ ≤ ‖b y - b z‖ₑ + ‖b z - b x‖ₑ :=
    (sub_add_sub_cancel (b y) (b z) (b x)) ▸ eNorm_add_le (b y - b z) (b z - b x)
  have h₁ : ‖y - z‖ₑ ≤ ‖x - y‖ₑ + ‖x - z‖ₑ := by
    rw [eNorm_sub_rev x y]
    exact (sub_add_sub_cancel y x z) ▸ eNorm_add_le (y - x) (x - z)
  have h₂ : ‖K (x-y)‖ₑ * ‖y-z‖ₑ ≤ (1 + ‖x-z‖ₑ) * ‖G (x-y)‖ₑ := by
    refine (mul_le_mul_right h₁ _).trans ?_
    rw [mul_add, add_mul, one_mul, mul_comm ‖x-z‖ₑ]
    exact add_le_add hG₁ (mul_le_mul_left hG₀ _)
  rw [eNorm_mul]
  refine (mul_le_mul_right (h₀.trans (add_le_add h le_rfl)) _).trans ?_
  calc
    _ = hajlaszConst m * (‖K (x-y)‖ₑ * ‖y-z‖ₑ) * (H y + H z) +
          ‖K (x-y)‖ₑ * ‖b z - b x‖ₑ := by ring
    _ ≤ hajlaszConst m * ((1 + ‖x-z‖ₑ) * ‖G (x-y)‖ₑ) * (H y + H z) +
          ‖G (x-y)‖ₑ * ‖b z - b x‖ₑ :=
      add_le_add (mul_le_mul_left (mul_le_mul_right h₂ _) _) (mul_le_mul_left hG₀ _)
    _ = _ := by unfold D; ring

lemma schwartz_shift_memLp (K : 𝓢(E, ℂ)) (x : E) (p : ℝ≥0∞) :
    MemLp (fun y => K (x-y)) p volume :=
  (K.memLp _ volume).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

lemma kernel_dual {p : ℝ} (hp : 2 < p) {b : E → ℂ} (hb : ContDiff ℝ 1 b)
    (hDb : MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume) (K : 𝓢(E, ℂ)) (x : E) :
    MemLp (fun y => K (x-y) * (b y - b x)) (ENNReal.ofReal (p / (p - 1))) volume := by
  have hp₁ : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  let q := p / (p - 1)
  let s := p / (p - 2)
  have hq : 1 < q := by unfold q; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq₀ : 0 < q := by linarith
  have hs : 0 < s := div_pos hp₀ (by linarith)
  have he : 1 / q = 1 / s + 1 / p := by unfold q s; field_simp; ring
  obtain ⟨z, hz⟩ := exists_finite_maximal hp₁ hDb
  obtain ⟨G, D, F, hD, hF, hpt⟩ := kernel_dominant hb hz K x
  let g := fun y => ‖G (x-y)‖ₑ
  let H := hlMaximal volume (fderiv ℝ b)
  have hg : Measurable g := (G.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm
  have hH : Measurable H := measurable_hlMaximal _ _
  have hv (r : ℝ) (hr : 0 < r) : Lp' r g ≠ ⊤ := by
    have h := schwartz_shift_memLp G x (ENNReal.ofReal r)
    rw [← eLpNorm_eq_Lp' hr h.aestronglyMeasurable]
    exact h.eLpNorm_ne_top
  have hw : Lp' p H ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (hlMaximalConst_ne_top hp₁) hDb.eLpNorm_ne_top)
    (gradient_maximal hp₁ b)
  have hm : AEStronglyMeasurable (fun y => K (x-y) * (b y - b x)) volume :=
    ((K.continuous.comp (continuous_const.sub continuous_id)).mul
    (hb.continuous.sub continuous_const)).aestronglyMeasurable (μ := volume)
  refine memLp_iff.mpr ((eLpNorm_le_Lp' hq₀ hm hpt).trans_lt ?_)
  have hgm := hg.aemeasurable (μ := volume)
  have hgh := (hg.mul hH).aemeasurable (μ := volume)
  refine (Lp'_add hq.le (measurable_const.aemeasurable.mul hgh)
    (measurable_const.aemeasurable.mul hgm)).trans_lt ?_
  change Lp' q (fun y => D * (g * H) y) + Lp' q (fun y => F * g y) < ⊤
  rw [Lp'_const_mul hq₀ D hgh, Lp'_const_mul hq₀ F hgm]
  exact (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hD
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (hv _ hs) hw)
      (Lp'_holder hs hp₀ he hgm hH.aemeasurable)), ENNReal.mul_ne_top hF (hv _ hq₀)⟩).lt_top

theorem commKernel_dual {p : ℝ} (hp : 2 < p) {b : E → ℂ} (hb : ContDiff ℝ 1 b)
    (hDb : MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume)
    {d : E → ℂ} (hd : IsCS d) (k : ℤ) (x : E) :
    MemLp (commKernel hd k b x) (ENNReal.ofReal (p / (p - 1))) volume :=
  (kernel_dual hp hb hDb (𝓕⁻ (hd.dil k).toS) x).const_mul _

lemma dual_mul {p : ℝ} (hp : 1 < p) {g v : E → ℂ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume) :
    Integrable fun y => g y * v y := by
  have h := ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm.ennrealOfReal
  exact hg.integrable_mul hv

lemma dual_integral {p : ℝ} (hp : 1 < p) {g v : E → ℂ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume) :
    ‖∫ y, g y * v y‖ₑ ≤
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume * eLpNorm v (ENNReal.ofReal p) volume := by
  have hp₀ : 0 < p := by linarith
  have hq : 0 < p / (p - 1) := by exact div_pos hp₀ (by linarith)
  have he : 1 / (1 : ℝ) = 1 / (p / (p - 1)) + 1 / p := by field_simp; ring
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [eNorm_mul]
  rw [eLpNorm_eq_Lp' hq hg.aestronglyMeasurable, eLpNorm_eq_Lp' hp₀ hv.aestronglyMeasurable]
  simpa only [Lp', ENNReal.rpow_one, div_one] using
    Lp'_holder hq hp₀ he hg.aestronglyMeasurable.eNorm hv.aestronglyMeasurable.eNorm

theorem comm_integrable {p : ℝ} (hp : 2 < p) {b v : E → ℂ} (hb : ContDiff ℝ 1 b)
    (hDb : MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume)
    {d : E → ℂ} (hd : IsCS d) (k : ℤ) (x : E) :
    Integrable fun y => commKernel hd k b x y * v y :=
  dual_mul (by linarith : 1 < p) (commKernel_dual hp hb hDb hd k x) hv

/-- Both Fourier convolutions exist separately, even when `b` is unbounded. -/
theorem comm_as_difference {p : ℝ} (hp : 2 < p) {b v : E → ℂ} (hb : ContDiff ℝ 1 b)
    (hDb : MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume)
    (hv : MemLp v (ENNReal.ofReal p) volume)
    {d : E → ℂ} (hd : IsCS d) (k : ℤ) (x : E) :
    let K := 𝓕⁻ (hd.dil k).toS
    (Integrable fun y => K (x-y) * (b y * v y)) ∧
    (Integrable fun y => K (x-y) * v y) ∧
    comm hd k b v x = (((2 : ℝ) ^ k : ℝ) : ℂ) *
      (kconv K (b * v) x - b x * kconv K v x) := by
  let K := 𝓕⁻ (hd.dil k).toS
  have h : 1 < p := by linarith
  have hi := dual_mul h (schwartz_shift_memLp K x _) hv
  have ht := dual_mul h (kernel_dual hp hb hDb K x) hv
  have hu : Integrable fun y => K (x-y) * (b y * v y) := by
    refine (ht.add (hi.const_mul (b x))).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨hu, hi, ?_⟩
  simp only [comm, kconv_apply, Pi.mul_apply]
  rw [← integral_const_mul, ← integral_sub hu (hi.const_mul _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [commKernel, K]
  ring

end VacuumTransport.Mixed
