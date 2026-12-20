module

public import VacuumTransport.HarmonicAnalysis.MixedDyadic

/-!
# Lemma 27, the square-function commutator (M20)

The smooth profile can be any multiplier supported on the half-to-two annulus.
The bound is independent of the number of bands. A telescoping decomposition
of the coefficient and geometric summation treat the high part. For the low
part, a support calculation inserts the enlarged cutoff on the input before
applying the variable-coefficient commutator estimate.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Support condition on the unscaled profile. -/
def Annular (d : E → ℂ) : Prop :=
  ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2

lemma annular_lpPsiC : Annular (lpPsiC (m := m)) :=
  fun _ h => ⟨(lpPsiC_ne_zero_bounds h).1.le, (lpPsiC_ne_zero_bounds h).2.le⟩

lemma Annular.bounds {d : E → ℂ} (h : Annular d) {ξ : E} {k : ℤ}
    (hn : d ((2 : ℝ) ^ (-k) • ξ) ≠ 0) :
    (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) := by
  have hg := h _ hn
  rw [norm_dil] at hg
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [zpow_neg, ← div_eq_inv_mul, le_div_iff₀ h2, div_le_iff₀ h2] at hg
  rw [show k - 1 = k + (-1) by omega, two_zpow_add', two_zpow_add']
  norm_num
  constructor <;> linarith [hg.1, hg.2]

lemma FAnn_band {d : E → ℂ} (hd : IsCS d) (ha : Annular d) (k : ℤ) (v : 𝓢(E, ℂ)) :
    FAnn ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1)) (band hd k v) := by
  intro ξ hξ
  rw [fourier_band] at hξ
  exact ha.bounds (left_ne_zero_of_mul hξ)

lemma annular_square (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (v : 𝓢(E, ℂ)),
      square p S (fun k => band hd k v) ≤ K * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  refine sq_Lp' hm hd (L := 1) (fun ξ hξ => ?_) hp
  norm_num
  exact ha ξ hξ

/-- The low factor cannot move a frequency from outside the enlarged annulus into
the profile's support. -/
lemma low_insert {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    (k : ℤ) (b v : 𝓢(E, ℂ)) (hb : FBall ((2 : ℝ) ^ (k - 2)) b) :
    scaledComm hd k b v = scaledComm hd k b (band isCS_dtilC k v) := by
  let w := band isCS_dtilC k v
  have hw : ∀ ξ, (2 : ℝ) ^ (k - 3) ≤ ‖ξ‖ → ‖ξ‖ ≤ (2 : ℝ) ^ (k + 3) →
      𝓕 (⇑(v - w)) ξ = 0 := by
    intro ξ h1 h2
    rw [fourier_coe_sub, show w = band isCS_dtilC k v from rfl, fourier_band, dtilC_dil_eq_one h1 h2, one_mul, sub_self]
  have hmem : ∀ ξ η : E, d ((2 : ℝ) ^ (-k) • ξ) ≠ 0 → ‖ξ - η‖ ≤ (2 : ℝ) ^ (k - 2) →
      𝓕 (⇑(v - w)) η = 0 := by
    intro ξ η hξ hη
    obtain ⟨h1,h2⟩ := ha.bounds hξ
    have h3 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa using norm_add_le (ξ - η) η
    have h4 : ‖η‖ ≤ ‖ξ‖ + ‖ξ - η‖ := by simpa using norm_sub_le ξ (ξ - η)
    have h0 := zpow_pos (two_pos : (0 : ℝ) < 2) k
    rw [show k - 2 = k + (-2) by omega, two_zpow_add'] at hη
    simp only [sub_eq_add_neg, two_zpow_add'] at h1 h2
    apply hw <;> simp only [sub_eq_add_neg, two_zpow_add'] <;>
      norm_num at h1 h2 hη ⊢ <;> linarith
  have hv : band hd k (v - w) = 0 := by
    refine smult_eq_zero fun ξ hξ => ?_
    change d ((2 : ℝ) ^ (-k) • ξ) = 0
    exact Classical.byContradiction fun h => hξ (hmem ξ ξ h (by rw [sub_self, norm_zero]; positivity))
  have hbv : band hd k (smul2 b (v - w)) = 0 := by
    refine smult_eq_zero fun ξ hξ => ?_
    have e : ⇑(smul2 b (v - w)) = fun x => b x * (v - w) x := rfl
    rw [e] at hξ
    obtain ⟨η, h1, h2⟩ := exists_of_fourier_mul_ne_zero b (v - w) hξ
    change d ((2 : ℝ) ^ (-k) • ξ) = 0
    exact Classical.byContradiction fun h => h2 (hmem ξ η h (hb _ h1))
  rw [smul2_sub_right] at hbv
  unfold band at hv hbv
  rw [smult_sub, sub_eq_zero] at hv hbv
  unfold scaledComm
  rw [show band hd k v = band hd k w from hv,
    show band hd k (smul2 b v) = band hd k (smul2 b w) from hbv]

/-- The same majorant works at every low cutoff, also when the separation varies. -/
lemma lowpass_control (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ b : 𝓢(E, ℂ), ∃ G : E → ℝ≥0∞,
      Measurable G ∧ (∀ x, G x ≠ ⊤) ∧ (∀ j x, ‖Sj j b x‖ₑ ≤ G x) ∧
        Lp' p G ≤ K * eLpNorm (⇑b) (ENNReal.ofReal p) volume := by
  obtain ⟨C, -, hC⟩ := enorm_Sj_le hm
  refine ⟨ENNReal.ofReal C * hlMaximalConst m (ENNReal.ofReal p),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlMaximalConst_ne_top hp),
    fun b => ⟨fun x => ENNReal.ofReal C * hlMaximal volume (⇑b) x,
    measurable_const.mul (measurable_hlMaximal volume _), fun x =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hl_finite b x), fun j => hC j b, ?_⟩⟩
  rw [Lp'_const_mul (by linarith) _ (measurable_hlMaximal volume _).aemeasurable, mul_assoc]
  exact mul_le_mul_right (Lp'_hlMaximal_le hp _) _

lemma lowpass_grad_control (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ b : 𝓢(E, ℂ), ∃ G : E → ℝ≥0∞,
      Measurable G ∧ (∀ x, G x ≠ ⊤) ∧
      (∀ j x, ‖fderiv ℝ (Sj j b) x‖ₑ ≤ G x) ∧ Lp' p G ≤ K * grad p b := by
  obtain ⟨K, hK, h⟩ := lowpass_control hm hp
  refine ⟨K, hK, fun b => ?_⟩
  choose G hG hgfin hpt hLp using fun α => h (dj α b)
  refine ⟨fun x => ∑ α, G α x, Finset.measurable_sum _ fun α _ => hG α,
    fun x => ENNReal.sum_ne_top.2 fun α _ => hgfin α x, fun j x => ?_, ?_⟩
  · refine (enorm_fderiv_le (Sj j b) x).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dj_Sj]
    exact hpt α j x
  · rw [grad, Finset.mul_sum]
    exact (Lp'_sum hp.le _ fun α => (hG α).aemeasurable).trans (Finset.sum_le_sum fun α _ => hLp α)

lemma low_commutator (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (b v : 𝓢(E, ℂ)),
      square (p / 2) S (fun k => scaledComm hd k (Sj (k - 3) b) v) ≤
        K * grad p b * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  have hp1 : 1 < p := by linarith
  obtain ⟨D, hD, hcomm⟩ := varying_commutator hm hd hp1 hp1
    (by linarith : 1 < p / 2) (by ring)
  obtain ⟨M, hM, hmax⟩ := lowpass_grad_control hm hp1
  obtain ⟨A, hA, hs⟩ := sq_Lp' hm isCS_dtilC (L := 4) (fun _ => dtilC_support) hp1
  refine ⟨D * M * A, ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hM) hA, fun S b v => ?_⟩
  obtain ⟨G, hG, hfin, hpt, hlp⟩ := hmax b
  have e : (fun k => scaledComm hd k (Sj (k - 3) b) v) =
      fun k => scaledComm hd k (Sj (k - 3) b) (band isCS_dtilC k v) :=
    funext fun k => low_insert hd ha k _ v (FBall_Sj_sub3 k b)
  rw [e]
  refine (hcomm S (fun k => Sj (k - 3) b) (fun k => band isCS_dtilC k v) G hG hfin
    (fun k _ => hpt (k - 3))).trans ?_
  exact (mul_le_mul' (mul_le_mul_right hlp D) (hs S v)).trans_eq (by ring)

/-- The discrete Young inequality here has geometric mass `∑_{l≤2} 2^l = 8`.
Use a common upper offset `N` before taking the pointwise limit. -/
lemma high_tail_finite (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (b : 𝓢(E, ℂ)) (N : ℕ),
      square p S (fun k => (((2 : ℝ) ^ k : ℝ) : ℂ) • (Sj (k + N) b - Sj (k - 3) b)) ≤
        K * grad p b := by
  obtain ⟨K, hK, h⟩ := sqE_zpow_Pj_Lp hm hp
  refine ⟨8 * K, ENNReal.mul_ne_top (by norm_num) hK, fun S b N => ?_⟩
  let T := Finset.Icc (-(N : ℤ)) 2
  let a := fun j x => ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j b x‖ₑ
  let W := fun l : ℤ => ENNReal.ofReal ((2 : ℝ) ^ l)
  let c := fun (l k : ℤ) x => W l * a (k + -l) x
  have ha : ∀ j, Measurable (a j) := fun j => measurable_const.mul (Pj j b).continuous.measurable.eNorm
  have hc : ∀ l, AEMeasurable (sqE S (c l)) :=
    fun l => aemeasurable_sqE fun k => (measurable_const.mul (ha (k + -l))).aemeasurable
  have htel : ∀ k : ℤ, Sj (k + N) b - Sj (k - 3) b = ∑ l ∈ T, Pj (k + -l) b := by
    intro k
    rw [show k - 3 = k - 2 - 1 by omega, ← sum_Pj_eq (a := k - 2) (b := k + N) (by omega)]
    symm
    refine Finset.sum_bij (fun l _ => k + -l) ?_ ?_ ?_ (by intros; rfl)
    · intro l hl
      have := Finset.mem_Icc.1 hl
      exact Finset.mem_Icc.2 (by omega)
    · intros; omega
    · intro j hj
      have := Finset.mem_Icc.1 hj
      exact ⟨k - j, Finset.mem_Icc.2 (by omega), by omega⟩
  have hpt : ∀ k x, ‖((((2 : ℝ) ^ k : ℝ) : ℂ) • (Sj (k + N) b - Sj (k - 3) b)) x‖ₑ ≤
      ∑ l ∈ T, c l k x := by
    intro k x
    rw [htel, smul_apply, schwartz_sum_apply, smul_eq_mul, enorm_ofReal_mul (by positivity)]
    refine (mul_le_mul_right (eNorm_sum_le _ _) _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => le_of_eq ?_
    unfold c W a
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ two_ne_zero,
      show l + (k + -l) = k by omega]
  have hs : ∀ l, Lp' p (sqE S (c l)) ≤ W l * (K * grad p b) := by
    intro l
    have ht : sqE S (c l) = fun x => W l * sqE (S.image (· + -l)) a x := by
      ext x
      rw [← sqE_shift]
      exact sqE_const_mul S (W l) (fun k => a (k + -l)) x
    rw [ht, Lp'_const_mul (by linarith) _ (aemeasurable_sqE fun j => (ha j).aemeasurable)]
    exact mul_le_mul_right (h _ b) _
  have hw : ∑ l ∈ T, W l ≤ 8 := by
    unfold W T
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    exact (ENNReal.ofReal_le_ofReal (sum_zpow_Icc_le _ _)).trans (by norm_num)
  refine le_trans ?_ ((Lp'_sum hp.le T hc).trans ((Finset.sum_le_sum fun l _ => hs l).trans ?_))
  · refine Lp'_mono (by linarith) fun x => ?_
    exact (sqE_mono (fun k _ => hpt k) x).trans (sqE_sum_le T S c x)
  · rw [← Finset.sum_mul, mul_assoc]
    exact mul_le_mul_left hw _

lemma high_tail (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (b : 𝓢(E, ℂ)),
      square p S (fun k => (((2 : ℝ) ^ k : ℝ) : ℂ) • (b - Sj (k - 3) b)) ≤
        K * grad p b := by
  obtain ⟨K, hK, h⟩ := high_tail_finite hm hp
  refine ⟨K, hK, fun S b => ?_⟩
  let v := fun (n : ℕ) (k : ℤ) => (((2 : ℝ) ^ k : ℝ) : ℂ) • (Sj (k + n) b - Sj (k - 3) b)
  refine square_fatou (by linarith) S (v := fun n k => ⇑(v n k))
    (fun n k => (v n k).continuous.measurable) (fun k x => ?_) tendsto_const_nhds (h S b)
  have ht : Tendsto (fun n : ℕ => (k + n).toNat) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun l => ?_
    filter_upwards [eventually_ge_atTop (l + (-k).toNat)] with n hn using by omega
  have hlim : Tendsto (fun n : ℕ => Sj (k + n) b x) atTop (𝓝 (b x)) := by
    refine ((tendsto_Sj_apply b x).comp ht).congr' ?_
    filter_upwards [eventually_ge_atTop (-k).toNat] with n hn
    simp [Int.toNat_of_nonneg (by omega : 0 ≤ k + (n : ℤ))]
  exact (hlim.sub_const (Sj (k - 3) b x)).const_smul (((2 : ℝ) ^ k : ℝ) : ℂ)

lemma band_smul {d : E → ℂ} (hd : IsCS d) (k : ℤ) (c : ℂ) (f : 𝓢(E, ℂ)) :
    band hd k (c • f) = c • band hd k f :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_band, fourier_coe_smul, fourier_coe_smul, fourier_band]
    ring

lemma band_add {d : E → ℂ} (hd : IsCS d) (k : ℤ) (u v : 𝓢(E, ℂ)) :
    band hd k (u + v) = band hd k u + band hd k v :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_band, fourier_coe_add, fourier_coe_add, fourier_band, fourier_band, mul_add]

lemma scaledComm_add {d : E → ℂ} (hd : IsCS d) (k : ℤ) (u w v : 𝓢(E, ℂ)) :
    scaledComm hd k (u + w) v = scaledComm hd k u v + scaledComm hd k w v := by
  unfold scaledComm
  rw [smul2_add_left, smul2_add_left, band_add, ← smul_add]
  congr 1; abel

lemma scaledComm_high {d : E → ℂ} (hd : IsCS d) (k : ℤ) (b v : 𝓢(E, ℂ)) :
    scaledComm hd k b v =
      band hd k (smul2 v ((((2 : ℝ) ^ k : ℝ) : ℂ) • b)) -
        smul2 (band hd k v) ((((2 : ℝ) ^ k : ℝ) : ℂ) • b) := by
  let c : ℂ := (((2 : ℝ) ^ k : ℝ) : ℂ)
  have hs : ∀ f, smul2 f (c • b) = c • smul2 b f := fun f => by
    ext x
    simp only [smul2_apply, smul_apply, smul_eq_mul]
    ring
  rw [hs, hs, band_smul, ← smul_sub]
  rfl

lemma square_sub_le {p : ℝ} (hp : 1 ≤ p) (S : Finset ℤ) (v w : ℤ → 𝓢(E, ℂ)) :
    square p S (fun k => v k - w k) ≤ square p S v + square p S w := by
  refine le_trans ?_ (Lp'_add hp (sq_meas S v) (sq_meas S w))
  refine Lp'_mono (by linarith) fun x => ?_
  exact (sqE_mono (fun k _ y => eNorm_sub_le (a := v k y) (b := w k y)) x).trans
    (sqE_add_le S _ _ x)

lemma band_maximal (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ v : 𝓢(E, ℂ), ∃ G : E → ℝ≥0∞, Measurable G ∧
      (∀ k x, ‖band hd k v x‖ₑ ≤ G x) ∧ Lp' p G ≤ K * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := band_majorant hd
  let A := ENNReal.ofReal (C * phiL1 m)
  refine ⟨A * hlMaximalConst m (ENNReal.ofReal p), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hlMaximalConst_ne_top hp), fun v => ⟨fun x => A * hlMaximal volume (⇑v) x,
    measurable_const.mul (measurable_hlMaximal volume _), fun k x =>
      (h k v x).trans (convMaj_phiRad_le_maximal hm hC k v.continuous.aestronglyMeasurable x), ?_⟩⟩
  rw [Lp'_const_mul (by linarith) _ (measurable_hlMaximal volume _).aemeasurable, mul_assoc]
  exact mul_le_mul_right (Lp'_hlMaximal_le hp _) _

lemma high_commutator (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (b v : 𝓢(E, ℂ)),
      square (p / 2) S (fun k => scaledComm hd k (b - Sj (k - 3) b) v) ≤
        K * grad p b * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hq : 1 < p / 2 := by linarith
  have h : 1 / (p / 2) = 1 / p + 1 / p := by ring
  obtain ⟨A, hA, ha⟩ := high_tail hm hp1
  obtain ⟨D, hD, hdv⟩ := band_vec hm hd hq
  obtain ⟨M, hM, hmj⟩ := band_maximal hm hd hp1
  refine ⟨(D + M) * A, ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hD, hM⟩) hA, fun S b v => ?_⟩
  let z := fun k : ℤ => (((2 : ℝ) ^ k : ℝ) : ℂ) • (b - Sj (k - 3) b)
  have hz : square p S z ≤ A * grad p b := ha S b
  obtain ⟨G, hG, hpt, hlp⟩ := hmj v
  have h1 := square_mul_le hp0 hp0 (by linarith) h S v.continuous.measurable.eNorm
    (fun _ => v) z (fun _ _ _ => le_rfl)
  rw [← eLpNorm_eq_Lp' hp0 v.continuous.aestronglyMeasurable] at h1
  have h2 := square_mul_le hp0 hp0 (by linarith) h S hG
    (fun k => band hd k v) z (fun k _ => hpt k)
  simp_rw [scaledComm_high]
  refine (square_sub_le hq.le S _ _).trans ?_
  exact (add_le_add ((hdv S _).trans (mul_le_mul_right (h1.trans (mul_le_mul_right hz _)) D))
    (h2.trans (mul_le_mul' hlp hz))).trans_eq (by ring)

/-- **(M20), all finite families, uniform in their size.** -/
theorem M20_finset (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (b v : 𝓢(E, ℂ)),
      square (p / 2) S (fun k => scaledComm hd k b v) ≤
        K * grad p b * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hu⟩ := low_commutator hm hd ha hp
  obtain ⟨B, hB, hw⟩ := high_commutator hm hd hp
  refine ⟨A + B, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun S b v => ?_⟩
  have e : (fun k => scaledComm hd k b v) = fun k =>
      scaledComm hd k (Sj (k - 3) b) v + scaledComm hd k (b - Sj (k - 3) b) v :=
    funext fun k => by rw [← scaledComm_add, add_sub_cancel]
  rw [e]
  refine (square_add_le (by linarith) S _ _).trans ?_
  exact (add_le_add (hu S b v) (hw S b v)).trans_eq (by ring)

/-- **(M20), the complete two-sided dyadic sum.** The $L^p$ control on the derivative
of the coefficient can be much smaller than any pointwise Lipschitz bound. -/
theorem M20_schwartz (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ b v : 𝓢(E, ℂ),
      (∫⁻ x, (∑' k, ‖scaledComm hd k b v x‖ₑ ^ 2) ^ (p / 2 / 2)) ^ (1 / (p / 2)) ≤
        K * grad p b * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  obtain ⟨K, hK, h⟩ := M20_finset hm hd ha hp
  exact ⟨K, hK, fun b v => square_countable (by linarith : 0 < p / 2)
    (u := fun k => ⇑(scaledComm hd k b v))
    (fun k => (scaledComm hd k b v).continuous.aemeasurable) (fun S => h S b v)⟩

end VacuumTransport.Mixed
