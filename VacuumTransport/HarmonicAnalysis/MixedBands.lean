module

public import VacuumTransport.HarmonicAnalysis.MixedM20

/-!
# Fourier operations for (M19)

The pairing is bilinear, so transposing an odd multiplier introduces a minus sign.
All test functions are Schwartz. The annular factors are kept in the Fourier
calculus up to the application of the square-function bounds.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Bilinear integral, without conjugation. -/
def pair (u v : 𝓢(E, ℂ)) : ℂ := ∫ x, u x * v x

lemma int_pair (u v : 𝓢(E, ℂ)) : Integrable fun x => u x * v x :=
  (smul2 u v).integrable

lemma pair_symm (u v : 𝓢(E, ℂ)) : pair u v = pair v u := by
  unfold pair
  simp_rw [mul_comm]

lemma pair_add (u v w : 𝓢(E, ℂ)) : pair (u + v) w = pair u w + pair v w := by
  simp only [pair, add_apply, add_mul, integral_add (int_pair u w) (int_pair v w)]

lemma pair_sub (u v w : 𝓢(E, ℂ)) : pair (u - v) w = pair u w - pair v w := by
  simp only [pair, sub_apply, sub_mul, integral_sub (int_pair u w) (int_pair v w)]

lemma pair_sum {ι : Type*} (s : Finset ι) (u : ι → 𝓢(E, ℂ)) (v : 𝓢(E, ℂ)) :
    pair (∑ i ∈ s, u i) v = ∑ i ∈ s, pair (u i) v := by
  simp only [pair, schwartz_sum_apply, Finset.sum_mul]
  exact integral_finsetSum s (fun i _ => int_pair (u i) v)

lemma pair_smul (a : ℂ) (u v : 𝓢(E, ℂ)) : pair (a • u) v = a * pair u v := by
  simp only [pair, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma pair_transfer (u v w : 𝓢(E, ℂ)) : pair (smul2 u v) w = pair v (smul2 u w) := by
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul2_apply]
  ring

lemma pair_fourier (u v : 𝓢(E, ℂ)) : pair u v = ∫ ξ, 𝓕 (⇑u) (-ξ) * 𝓕 (⇑v) ξ := by
  have h := SchwartzMap.integral_fourierInv_mul_eq u (𝓕 v)
  rw [FourierTransform.fourierInv_fourier_eq, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourier_coe] at h
  simp_rw [Real.fourierInv_eq_fourier_neg] at h
  exact h.symm

lemma pair_ibp (α : Fin m) (u v : 𝓢(E, ℂ)) :
    pair (dj α u) v = -pair u (dj α v) := by
  rw [pair_fourier, pair_fourier, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [fourier_lineDeriv_apply, PiLp.neg_apply, Complex.ofReal_neg]
  ring

lemma pair_skew {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (ho : ∀ ξ, a (-ξ) = -a ξ)
    (k : ℤ) (u v : 𝓢(E, ℂ)) : pair (AS ha k u) v = -pair u (AS ha k v) := by
  rw [pair_fourier, pair_fourier, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [fourier_AS, ho, Complex.ofReal_neg, smul_neg, dtilC, dtOut.neg, dtIn.neg]
  ring

/-- Absolute values are taken before the band sum. -/
lemma pair_square {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : 1 = 1 / p + 1 / q) (S : Finset ℤ) (u v : ℤ → 𝓢(E, ℂ)) :
    ∑ k ∈ S, ‖pair (u k) (v k)‖ₑ ≤ square p S u * square q S v := by
  have h22 : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent one_lt_two).2 (by norm_num [Real.conjExponent])
  have hcs : ∀ x, ∑ k ∈ S, ‖u k x * v k x‖ₑ ≤
      sqE S (fun k y => ‖u k y‖ₑ) x * sqE S (fun k y => ‖v k y‖ₑ) x := by
    intro x
    simpa only [sqE, eNorm_mul, ENNReal.rpow_two] using
      ENNReal.inner_le_Lp_mul_Lq (s := S) (fun k => ‖u k x‖ₑ) (fun k => ‖v k x‖ₑ) h22
  have hl := Lp'_holder hp hq (p₃ := 1) (by simpa using h) (sq_meas S u) (sq_meas S v)
  simp only [Lp', one_div_one, ENNReal.rpow_one] at hl
  refine le_trans ?_ ((lintegral_mono hcs).trans hl)
  rw [lintegral_finsetSum S (fun k _ => (show Measurable fun x => ‖u k x * v k x‖ₑ from
    ((u k).continuous.mul (v k).continuous).measurable.eNorm))]
  exact Finset.sum_le_sum fun k _ => eNorm_integral_le_lintegral_eNorm _

lemma dj_band {d : E → ℂ} (hd : IsCS d) (α : Fin m) (k : ℤ) (v : 𝓢(E, ℂ)) :
    dj α (band hd k v) = band hd k (dj α v) :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_lineDeriv_apply, fourier_band, fourier_band, fourier_lineDeriv_apply]; ring

lemma dj_AS {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (α : Fin m) (k : ℤ) (v : 𝓢(E, ℂ)) :
    dj α (AS ha k v) = AS ha k (dj α v) :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_lineDeriv_apply, fourier_AS, fourier_AS, fourier_lineDeriv_apply]; ring

lemma dj_smul2 (α : Fin m) (u v : 𝓢(E, ℂ)) :
    dj α (smul2 u v) = smul2 (dj α u) v + smul2 u (dj α v) := by
  ext x
  exact dj_mul (smul2_apply u v) α x

lemma dj_on_band (α : Fin m) :
    ∃ d : E → ℂ, ∃ hd : IsCS d, ∀ (k : ℤ) (v : 𝓢(E, ℂ)),
      FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) v →
      (((2 : ℝ) ^ (-k) : ℝ) : ℂ) • dj α v = band hd k v := by
  let d := fun η : E => 2 * Real.pi * I * (η α : ℂ) * dtilC η
  have hd : IsCS d := isCS_dtilC.mul_left (contDiff_const.mul
    (ofRealCLM.contDiff.comp (EuclideanSpace.proj α : E →L[ℝ] ℝ).contDiff))
  refine ⟨d, hd, fun k v hv => schwartz_eq_of_fourier fun ξ => ?_⟩
  rw [fourier_coe_smul, fourier_lineDeriv_apply, fourier_band]
  by_cases h : 𝓕 (⇑v) ξ = 0
  · simp [h]
  · unfold d
    rw [dtilC_dil_eq_one (hv ξ h).1 (hv ξ h).2, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring

/-- Vector Bernstein at the enlarged annulus. -/
lemma vector_bernstein (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) (α : Fin m) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (v : ℤ → 𝓢(E, ℂ)),
      (∀ k, FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (v k)) →
      square p S (fun k => (((2 : ℝ) ^ (-k) : ℝ) : ℂ) • dj α (v k)) ≤ K * square p S v := by
  obtain ⟨d, hd, h⟩ := dj_on_band α
  obtain ⟨K, hK, hb⟩ := band_vec hm hd hp
  refine ⟨K, hK, fun S v hv => ?_⟩
  have e := funext fun k => h k (v k) (hv k)
  rw [e]; exact hb S v

lemma one_band_eq {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, a (t • ξ) = t * a ξ) :
    ∃ d : E → ℂ, ∃ hd : IsCS d, ∀ (k : ℤ) (v : 𝓢(E, ℂ)),
      AS ha k v = (((2 : ℝ) ^ k : ℝ) : ℂ) • band hd k v := by
  have hd := isCS_dtilC.mulA ha (by norm_num : (0 : ℝ) < 1 / 16)
    (fun _ h => dtilC_vanish h)
  refine ⟨_, hd, fun k v => schwartz_eq_of_fourier fun ξ => ?_⟩
  rw [fourier_AS, fourier_coe_smul, fourier_band, hhom _ (zpow_pos two_pos _)]
  have h : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  rw [Complex.ofReal_mul]
  have h' := congrArg (fun z : ℝ => (z : ℂ)) h
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at h'
  linear_combination (-I * (a ξ : ℂ) * dtilC ((2 : ℝ) ^ (-k) • ξ) * 𝓕 (⇑v) ξ) * h'

/-- The skew cancellation with two high slots. Swapping them exchanges *both*
derivative and tensor indices. -/
lemma pair_exchange {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, a (t • ξ) = t * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) :
    ∃ d : E → ℂ, ∃ hd : IsCS d, ∀ (k : ℤ) (b u v : 𝓢(E, ℂ)),
      pair (smul2 b u) (AS ha k v) + pair (smul2 b v) (AS ha k u) =
        -pair (scaledComm hd k b v) u := by
  obtain ⟨d, hd, h⟩ := one_band_eq ha hhom
  refine ⟨d, hd, fun k b u v => ?_⟩
  have e : scaledComm hd k b v = AS ha k (smul2 b v) - smul2 b (AS ha k v) := by
    rw [h k, h k]
    ext x
    simp only [scaledComm, smul_apply, smul_eq_mul, sub_apply, smul2_apply]
    ring
  rw [e, pair_sub, pair_skew ha ho, pair_transfer b u, pair_symm u]
  ring

lemma square_finsum {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (T : Finset ι) (S : Finset ℤ)
    (u : ι → ℤ → 𝓢(E, ℂ)) :
    square p S (fun k => ∑ i ∈ T, u i k) ≤ ∑ i ∈ T, square p S (u i) := by
  refine le_trans ?_ (Lp'_sum hp T fun i => sq_meas S (u i))
  refine Lp'_mono (by linarith) fun x => ?_
  refine le_trans ?_ (sqE_sum_le T S (fun i k y => ‖u i k y‖ₑ) x)
  refine sqE_mono (fun k _ y => ?_) x
  rw [schwartz_sum_apply]
  exact eNorm_sum_le _ _

lemma annular_zero {d : E → ℂ} (hd : Annular d) (ξ : E) (h : ‖ξ‖ < 1 / 2) :
    d ξ = 0 := Classical.byContradiction fun hξ => h.not_ge (hd _ hξ).1

lemma FAnn_band_enlarged {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    (k : ℤ) (v : 𝓢(E, ℂ)) :
    FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (band hd k v) :=
  (FAnn_band hd ha k v).mono (zpow_le_zpow_right₀ one_le_two (by omega))
    (zpow_le_zpow_right₀ one_le_two (by omega))

/-- On the smaller annulus, the enlarged cutoff does not affect the symbol. -/
lemma AS_band_eq {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {a : E → ℝ} (hs : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, a (t • ξ) = t * a ξ) (k : ℤ) (v : 𝓢(E, ℂ)) :
    AS hs k (band hd k v) =
      ∑ α : Fin m, band (hd.mul_of_vanish (contDiffOn_muSym hs α) (by norm_num : (0 : ℝ) < 1 / 2)
        (annular_zero ha)) k (dj α v) := by
  refine schwartz_eq_of_fourier fun ξ => ?_
  rw [fourier_AS, fourier_band, fourier_coe_sum]
  simp only [fourier_band, fourier_lineDeriv_apply]
  by_cases hn : d ((2 : ℝ) ^ (-k) • ξ) = 0
  · simp only [hn, mul_zero, zero_mul, Finset.sum_const_zero]
  have hξ : ξ ≠ 0 := fun h => hn (annular_zero ha _ (by simp [h]))
  have hdtil : dtilC ((2 : ℝ) ^ (-k) • ξ) = 1 :=
    dtilC_eq_one (by linarith [(ha _ hn).1]) (by linarith [(ha _ hn).2])
  rw [hdtil, mul_one, ← sum_muSym_mul (a₁ := a) hξ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [muSym_homogeneous hhom α _ (zpow_pos two_pos _) ξ hξ]
  ring

/-- Square-function estimate for the differentiated high factor. -/
theorem AS_band_square (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {a : E → ℝ} (hs : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, a (t • ξ) = t * a ξ) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (v : 𝓢(E, ℂ)),
      square p S (fun k => AS hs k (band hd k v)) ≤ K * grad p v := by
  let D := fun α => hd.mul_of_vanish (contDiffOn_muSym hs α) (by norm_num : (0 : ℝ) < 1 / 2)
    (annular_zero ha)
  choose K hK h using fun α => annular_square hm (D α)
    (fun ξ hn => ha ξ (right_ne_zero_of_mul hn)) hp
  refine ⟨∑ α, K α, ENNReal.sum_ne_top.2 fun α _ => hK α, fun S v => ?_⟩
  simp_rw [AS_band_eq hd ha hs hhom]
  refine (square_finsum hp.le Finset.univ S (fun α k => band (D α) k (dj α v))).trans ?_
  rw [grad, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => (h α S _).trans
    (mul_le_mul_left (Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ α)) _)

end VacuumTransport.Mixed
