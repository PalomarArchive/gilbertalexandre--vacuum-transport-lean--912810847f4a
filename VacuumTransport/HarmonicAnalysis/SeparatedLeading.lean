module

public import VacuumTransport.HarmonicAnalysis.DyadicPackets
public import VacuumTransport.HarmonicAnalysis.SepCapTest

/-!
# A low pass against the product of two annular factors

The low pass is controlled pointwise by the Hardy–Littlewood maximal function.
Cauchy–Schwarz in the high index and Hölder in space give an absolute bound for
the series, uniformly in the relative shift of the low pass.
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

lemma sepSym_eq_mul (χ d : E → ℂ) (K : ℤ) (Φ : E → E → ℂ) (ξ η : E) :
    sepSym χ d K Φ ξ η = sepSym χ d K (fun _ _ => 1) ξ η * Φ ξ η := by
  simp only [sepSym, ← tsum_mul_right]
  exact tsum_congr fun _ => by ring

/-- Tensor product pulled back to the zero-sum plane. -/
def triFactors (a b c : E → ℂ) (ξ η : E) : ℂ := a ξ * b η * c (-(ξ + η))

lemma triFactors_sym {a b c : E → ℂ} {A B C : ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hA : ∀ ξ, ‖a ξ‖ ≤ A) (hB : ∀ ξ, ‖b ξ‖ ≤ B) (hC : ∀ ξ, ‖c ξ‖ ≤ C) :
    TriSymbol (triFactors a b c) (A * B * C) where
  meas := ((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
    (hc.comp (measurable_fst.add measurable_snd).neg)
  bound := fun ξ η => by
    rw [triFactors, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA ξ)))
      (hC _) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hA ξ)) ((norm_nonneg _).trans (hB η)))

lemma triFactors_form {a b c : E → ℂ} (ha : IsCS a) (hb : IsCS b) (hc : IsCS c)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    triForm (triFactors a b c) f₁ f₂ f₃ =
      ∫ x, smult ha.toS f₁ x * smult hb.toS f₂ x * smult hc.toS f₃ x := by
  obtain ⟨A, hA⟩ := ha.cpt.exists_bound_of_continuous ha.smooth.continuous
  obtain ⟨B, hB⟩ := hb.cpt.exists_bound_of_continuous hb.smooth.continuous
  have h := triForm_prod ha.smooth.continuous hb.smooth.continuous hA hB f₁ f₂ (smult hc.toS f₃)
  rw [smult_eq_symbolOp, smult_eq_symbolOp, show ⇑ha.toS = a from rfl, show ⇑hb.toS = b from rfl,
    ← h]
  unfold triForm
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [triFactors, fourier_smult, IsCS.toS_apply]
  ring

/-- The dyadic tensor with one low pass and two annular factors. -/
def sepBand (χ d : E → ℂ) (K k : ℤ) : E → E → ℂ :=
  triFactors (fun ξ => χ ((2 : ℝ) ^ (-(k-K)) • ξ))
    (fun η => d ((2 : ℝ) ^ (-k) • η)) (fun ζ => d ((2 : ℝ) ^ (-k) • ζ))

lemma sepBand_series {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ A : ℝ, ∀ K : ℤ, TriSymbol (sepSym χ d K (fun _ _ => 1)) A ∧
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), triForm (sepSym χ d K (fun _ _ => 1)) f₁ f₂ f₃ =
        ∑' k, triForm (sepBand χ d K k) f₁ f₂ f₃ := by
  obtain ⟨A, hA⟩ := hχ.cpt.exists_bound_of_continuous hχ.smooth.continuous
  obtain ⟨B, hB⟩ := hd.cpt.exists_bound_of_continuous hd.smooth.continuous
  refine ⟨((2 * 1 + 1 : ℕ) : ℝ) * (A * B * B), fun K => ?_⟩
  have hb : ∀ k, TriSymbol (sepBand χ d K k) (A * B * B) :=
    fun k => triFactors_sym (hχ.dil (k-K)).smooth.continuous.measurable
      (hd.dil k).smooth.continuous.measurable (hd.dil k).smooth.continuous.measurable
      (fun _ => hA _) (fun _ => hB _) (fun _ => hB _)
  have he : sepSym χ d K (fun _ _ => 1) = fun ξ η => ∑' k, sepBand χ d K k ξ η := by
    funext ξ η
    simp only [sepSym, sepBand, triFactors, neg_sub, mul_one]
  rw [he]
  refine annular_symbol_series hb 1 0 (fun k ξ η hne => ?_)
  have hne' : d ((2 : ℝ) ^ (-k) • η) ≠ 0 := fun hz => hne (by simp only [sepBand, triFactors, hz, mul_zero, zero_mul])
  simpa using ha _ hne'

lemma lowpass_dil_maximal (hm : 1 ≤ m) {χ : E → ℂ} (hχ : IsCS χ)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℤ) (f : 𝓢(E, ℂ)) (x : E),
      ‖smult (hχ.dil k).toS f x‖ₑ ≤ C * hlMaximal volume (⇑f) x := by
  obtain ⟨B, -, hB⟩ := hχ.cpt.exists_bound_iteratedFDeriv hχ.smooth (m+1)
  have hs : Function.support χ ⊆ closedBall 0 2 := fun ξ h =>
    mem_closedBall_zero_iff.mpr (hc ξ h)
  refine ⟨ENNReal.ofReal (maj2Const m (m+1) * 2 ^ m * B * phiL1 m),
    ENNReal.ofReal_ne_top, fun k f x => ?_⟩
  rw [smult_eq_kconv, show ⇑(hχ.dil k).toS = (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) from rfl]
  have h := maj3_lowpass hm (by norm_num : (0 : ℝ) ≤ 2) hχ.smooth hs hB
    (le_refl k) f.continuous.aestronglyMeasurable x x
  simpa only [sub_self, norm_zero, mul_zero, add_zero, one_pow, mul_one] using h

/-- The low frequency may lie arbitrarily far below the two annuli. This
estimate is uniform in the relative shift, even before inserting angular tests. -/
theorem sepBand_absolute (hm : 1 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℤ) (f₁ f₂ f₃ : 𝓢(E, ℂ)),
      ∑' k, ‖triForm (sepBand χ d K k) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  have h3' : ENNReal.ofReal 3 = 3 := by norm_num
  obtain ⟨U, hU, hu⟩ := lowpass_dil_maximal hm hχ hc
  obtain ⟨V, hV, hv⟩ := sq_Lp' hm hd (L := 1) (fun ξ hne => by simpa using ha ξ hne) h3
  let W := hlMaximalConst m (ENNReal.ofReal 3)
  have hW : W ≠ ⊤ := hlMaximalConst_ne_top h3
  have hw : ∀ f : E → ℂ, Lp' 3 (hlMaximal volume f) ≤ W * eLpNorm f 3 volume := by
    intro f
    unfold W
    simpa only [h3'] using Lp'_hlMaximal_le h3 f
  rw [h3'] at hv
  refine ⟨(V * V * (U * W)).toReal, ENNReal.toReal_nonneg, fun K f₁ f₂ f₃ => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top hV hV)
    (ENNReal.mul_ne_top hU hW))]
  refine CompleteLattice.summable.tsum_le_of_sum_le fun S => ?_
  let a := fun k x => ‖smult (hd.dil k).toS f₂ x‖ₑ
  let b := fun k x => ‖smult (hd.dil k).toS f₃ x‖ₑ
  let g := fun x => U * hlMaximal volume (⇑f₁) x
  have hg := measurable_hlMaximal volume (⇑f₁)
  have hsum := dyadic_holder_three S (a := a) (b := b) (g := g)
    (fun k => (smult (hd.dil k).toS f₂).continuous.measurable.eNorm)
    (fun k => (smult (hd.dil k).toS f₃).continuous.measurable.eNorm)
    (measurable_const.mul hg)
  calc
    _ ≤ ∑ k ∈ S, ∫⁻ x, a k x * b k x * g x := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [sepBand, triFactors_form (hχ.dil (k-K)) (hd.dil k) (hd.dil k)]
      refine eNorm_integral_le_lintegral_eNorm _ |>.trans (lintegral_mono fun x => ?_)
      rw [eNorm_mul, eNorm_mul, mul_assoc, mul_comm]
      exact mul_le_mul_right (hu _ _ _) _
    _ ≤ Lp' 3 (sqE S a) * Lp' 3 (sqE S b) * Lp' 3 g := hsum
    _ ≤ (V * eLpNorm (⇑f₂) 3 volume) * (V * eLpNorm (⇑f₃) 3 volume) *
        (U * (W * eLpNorm (⇑f₁) 3 volume)) := by
      rw [show Lp' 3 g = U * Lp' 3 (hlMaximal volume (⇑f₁)) from
        Lp'_const_mul (by norm_num) _ hg.aemeasurable]
      gcongr
      · exact hv S f₂
      · exact hv S f₃
      · exact hw _
    _ = _ := by ring

/-- Lemma 17(3) before insertion of the joint angular test. -/
theorem sep_trilinear_base (hm : 1 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ A C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, TriSymbol (sepSym χ d K (fun _ _ => 1)) A ∧
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm (sepSym χ d K (fun _ _ => 1)) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  obtain ⟨A, he⟩ := sepBand_series hχ hd ha
  obtain ⟨C, hC, hb⟩ := sepBand_absolute hm hχ hd hc ha
  refine ⟨A, C, hC, fun K => ⟨(he K).1, fun f₁ f₂ f₃ => ?_⟩⟩
  rw [(he K).2]
  exact eNorm_tsum_le_tsum_eNorm.trans (hb K f₁ f₂ f₃)

end VacuumTransport
end
