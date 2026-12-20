module

public import VacuumTransport.HarmonicAnalysis.BonyCommutatorComplete

/-!
# Band-dependent commutators

For a smooth compactly supported multiplier `d`, control the square function of
`2^k [d(2^{-k} D), c_k] v_k` by a common bound for the coefficient gradients in
`L^t` times the input square function in `L^p`. This estimate is used twice,
first for the low coefficient in (M20), then for freezing in (M19). The
Hajłasz estimate keeps the gradient at *both* ends of the convolution.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The dyadic Fourier multiplier with smooth compactly supported profile `d`. -/
def band {d : E → ℂ} (hd : IsCS d) (k : ℤ) (v : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  smult (hd.dil k).toS v

lemma fourier_band {d : E → ℂ} (hd : IsCS d) (k : ℤ) (v : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(band hd k v)) ξ = d ((2 : ℝ) ^ (-k) • ξ) * 𝓕 (⇑v) ξ :=
  fourier_smult _ _ _

/-- `2^k [d_k, b] v`, with the sign of (M19). -/
def scaledComm {d : E → ℂ} (hd : IsCS d) (k : ℤ) (b v : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ k : ℝ) : ℂ) • (band hd k (smul2 b v) - smul2 b (band hd k v))

/-- A finite-family square norm. All estimates are uniform over finite subsets of `ℤ`. -/
def square (p : ℝ) (S : Finset ℤ) (v : ℤ → 𝓢(E, ℂ)) :=
  Lp' p (sqE S fun k x => ‖v k x‖ₑ)

/-- Sum of the coordinate derivative norms. -/
def grad (p : ℝ) (b : 𝓢(E, ℂ)) :=
  ∑ α, eLpNorm (⇑(dj α b)) (ENNReal.ofReal p) volume

lemma grad_ne_top (p : ℝ) (b : 𝓢(E, ℂ)) : grad p b ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun α _ => ((dj α b).memLp _ volume).eLpNorm_ne_top

lemma sq_meas (S : Finset ℤ) (v : ℤ → 𝓢(E, ℂ)) :
    AEMeasurable (sqE S fun k x => ‖v k x‖ₑ) :=
  aemeasurable_sqE fun k => (v k).continuous.measurable.eNorm.aemeasurable

lemma square_add_le {p : ℝ} (hp : 1 ≤ p) (S : Finset ℤ) (v w : ℤ → 𝓢(E, ℂ)) :
    square p S (fun k => v k + w k) ≤ square p S v + square p S w := by
  refine le_trans ?_ (Lp'_add hp (sq_meas S v) (sq_meas S w))
  refine Lp'_mono (by linarith) fun x => ?_
  exact (sqE_mono (fun k _ y => eNorm_add_le (v k y) (w k y)) x).trans (sqE_add_le S _ _ x)

lemma square_mul_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / r = 1 / p + 1 / q) (S : Finset ℤ) {G : E → ℝ≥0∞}
    (hm : Measurable G) (b v : ℤ → 𝓢(E, ℂ)) (hb : ∀ k ∈ S, ∀ x, ‖b k x‖ₑ ≤ G x) :
    square r S (fun k => smul2 (b k) (v k)) ≤ Lp' p G * square q S v := by
  refine le_trans ?_ (Lp'_holder hp hq h hm.aemeasurable (sq_meas S v))
  refine Lp'_mono hr fun x => ?_
  rw [← sqE_mul_left]
  refine sqE_mono (fun k hk y => ?_) x
  rw [smul2_apply, eNorm_mul]
  exact mul_le_mul_left (hb k hk y) _

lemma enorm_fderiv_le (b : 𝓢(E, ℂ)) (x : E) :
    ‖fderiv ℝ b x‖ₑ ≤ ∑ α, ‖dj α b x‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (norm_clm_le_sum_coord (fderiv ℝ b x))
  rw [ofReal_norm, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at h
  simpa only [dj_apply, ofReal_norm] using h

lemma hl_finite (b : 𝓢(E, ℂ)) (x : E) : hlMaximal volume (⇑b) x ≠ ⊤ :=
  ((hlMaximal_le_eLpNormEssSup volume (⇑b) x).trans_lt
    (eLpNormEssSup_le_eLpNorm_top.trans_lt (b.memLp ⊤ volume).eLpNorm_lt_top)).ne

/-- Use this only with pointwise finite majorants. -/
def maximal (G : E → ℝ≥0∞) : E → ℝ≥0∞ :=
  hlMaximal volume (fun x => ((G x).toReal : ℂ))

lemma measurable_maximal (G : E → ℝ≥0∞) : Measurable (maximal G) :=
  measurable_hlMaximal volume _

lemma maximal_mono {F : Type*} [NormedAddCommGroup F] {G : E → ℝ≥0∞}
    (hfin : ∀ x, G x ≠ ⊤) {f : E → F} (hf : ∀ x, ‖f x‖ₑ ≤ G x) (x : E) :
    hlMaximal volume f x ≤ maximal G x := by
  unfold maximal hlMaximal ballAvg
  refine iSup_mono fun r => iSup_mono fun _ => ?_
  refine mul_le_mul_right (lintegral_mono fun y => ?_) _
  rw [← ofReal_norm ((G y).toReal : ℂ), Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin y)]
  exact hf y

lemma maximal_lp {p : ℝ} (hp : 1 < p) {G : E → ℝ≥0∞} (hm : Measurable G)
    (hfin : ∀ x, G x ≠ ⊤) :
    Lp' p (maximal G) ≤ hlMaximalConst m (ENNReal.ofReal p) * Lp' p G := by
  refine (Lp'_hlMaximal_le hp (fun x => ((G x).toReal : ℂ))).trans ?_
  have hmeas : Measurable fun x => ((G x).toReal : ℂ) :=
    Complex.continuous_ofReal.measurable.comp hm.ennreal_toReal
  rw [eLpNorm_eq_Lp' (by linarith) hmeas.aestronglyMeasurable]
  simp_rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hfin _)]
  exact le_rfl

/-- Radial convolution majorant `C Φ_{k,m+1} * u`. -/
def rad (C : ℝ) (k : ℤ) (u : E → ℝ≥0∞) :=
  convMaj volume (fun z => ENNReal.ofReal (phiRad m C k ‖z‖)) u

lemma measurable_rad (C : ℝ) (k : ℤ) {u : E → ℝ≥0∞} (hu : Measurable u) :
    Measurable (rad C k u) :=
  measurable_convMaj volume
    (ENNReal.measurable_ofReal.comp ((measurable_phiRad _ k).comp measurable_norm)) hu

def vConst (m : ℕ) (p C : ℝ) :=
  vecConst m p (ENNReal.ofReal (C * phiL1 m)) ^ (1 / p)

lemma vConst_ne_top {p : ℝ} (hp : 1 < p) (C : ℝ) : vConst m p C ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one (by linarith))
    (vecConst_ne_top hp ENNReal.ofReal_ne_top)

lemma band_majorant {d : E → ℂ} (hd : IsCS d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k (v : 𝓢(E, ℂ)) x,
      ‖band hd k v x‖ₑ ≤ rad C k (fun y => ‖v y‖ₑ) x := by
  obtain ⟨R, hR, hs⟩ := hd.exists_support_subset
  obtain ⟨B, hB, hb⟩ := hd.cpt.exists_bound_iteratedFDeriv hd.smooth (m + 1)
  refine ⟨maj2Const m (m + 1) * R ^ m * B, ?_, enorm_smult_dil_le hd hR hs hb⟩
  have := maj2Const_nonneg (m := m) (m + 1)
  positivity

/-- The vector Bernstein argument, valid without a support condition on the inputs. -/
lemma band_vec (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (v : ℤ → 𝓢(E, ℂ)),
      square p S (fun k => band hd k (v k)) ≤ K * square p S v := by
  obtain ⟨C, hC, h⟩ := band_majorant hd
  refine ⟨vConst m p C, vConst_ne_top hp C, fun S v => ?_⟩
  refine le_trans ?_ (vec_Lp' hm S hC (a := fun k y => ‖v k y‖ₑ)
    (fun k => (v k).continuous.measurable.eNorm) hp)
  exact Lp'_mono (by linarith) fun x => sqE_mono (fun k _ y => h k (v k) y) x

/-- First absolute moment of the rescaled kernel. -/
lemma kernel_first {d : E → ℂ} (hd : IsCS d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ∀ z : E,
      ENNReal.ofReal ((2 : ℝ) ^ k) * ‖(𝓕⁻ (hd.dil k).toS) z‖ₑ * ‖z‖ₑ ≤
        ENNReal.ofReal (phiRad m C k ‖z‖) := by
  obtain ⟨R, hR, hs⟩ := hd.exists_support_subset
  obtain ⟨B, hB, hb⟩ := hd.cpt.exists_bound_iteratedFDeriv hd.smooth (m + 2)
  let C := maj2Const m (m + 2) * R ^ m * B
  have hC : 0 ≤ C := by
    have := maj2Const_nonneg (m := m) (m + 2)
    unfold C
    positivity
  refine ⟨C, hC, fun k z => ?_⟩
  have h := maj2_kernel_bound hR hd.smooth hs hb k z
  rw [← ofReal_norm, ← ofReal_norm z, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), SchwartzMap.fourierInv_coe, IsCS.coe_toS, phiRad_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  calc 2 ^ k * ‖𝓕⁻ (fun ξ => d ((2 : ℝ) ^ (-k) • ξ)) z‖ * ‖z‖
      ≤ 2 ^ k * (C * phiMaj m k (m + 2) z) * ‖z‖ := by gcongr
    _ = C * phiMaj m k (m + 1) z * ((2 ^ k * ‖z‖) / (1 + 2 ^ k * ‖z‖)) := by
        unfold phiMaj; rw [pow_succ _ (m + 1), div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC (phiMaj_nonneg _ _ _))
      ((div_le_one (by positivity)).2 (by linarith))

lemma scaledComm_kernel {d : E → ℂ} (hd : IsCS d) (k : ℤ) (b v : 𝓢(E, ℂ)) (x : E) :
    scaledComm hd k b v x =
      ∫ y, (((2 : ℝ) ^ k : ℝ) : ℂ) * ((𝓕⁻ (hd.dil k).toS) (x - y) * ((b y - b x) * v y)) := by
  let L : 𝓢(E, ℂ) := 𝓕⁻ (hd.dil k).toS
  have h : ∀ f : 𝓢(E, ℂ), band hd k f x = ∫ y, L (x - y) * f y := fun f => by
    rw [band, smult_eq_kconv, kconv_apply, ← SchwartzMap.fourierInv_coe]
  simp only [scaledComm, smul_apply, smul_eq_mul, sub_apply, smul2_apply]
  rw [h, h, ← integral_const_mul, ← integral_sub
    (integrable_schwartz_kernel_mul L (smul2 b v) x)
    ((integrable_schwartz_kernel_mul L v x).const_mul _), integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul2_apply, L]; ring

lemma scaledComm_pointwise {d : E → ℂ} (hd : IsCS d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (b v : 𝓢(E, ℂ)) (G : E → ℝ≥0∞),
      (∀ y, G y ≠ ⊤) → (∀ y, ‖fderiv ℝ b y‖ₑ ≤ G y) → ∀ x,
      ‖scaledComm hd k b v x‖ₑ ≤ hajlaszConst m *
        (rad C k (fun y => maximal G y * ‖v y‖ₑ) x +
          maximal G x * rad C k (fun y => ‖v y‖ₑ) x) := by
  obtain ⟨C, hC, hk⟩ := kernel_first hd
  refine ⟨C, hC, fun k b v G hfin hb x => ?_⟩
  set H := maximal G
  set κ : E → ℝ≥0∞ := fun z => ENNReal.ofReal (phiRad m C k ‖z‖)
  have hκ : Measurable κ := ENNReal.measurable_ofReal.comp ((measurable_phiRad _ k).comp measurable_norm)
  have hH : Measurable H := measurable_maximal _
  have hm : Measurable fun y => κ (x - y) := hκ.comp (measurable_const.sub measurable_id)
  have hv := v.continuous.measurable.eNorm
  have hb' : ∀ y, ‖b y - b x‖ₑ ≤ hajlaszConst m * ‖x - y‖ₑ * (H y + H x) := by
    intro y
    have h := hajlasz_pointwise volume (c := ⇑b) (by simpa using b.smooth 1) y x
    rw [finrank_euclideanSpace_fin, ← ofReal_norm (y - x), norm_sub_rev, ofReal_norm] at h
    exact h.trans (mul_le_mul_right (add_le_add (maximal_mono hfin hb y) (maximal_mono hfin hb x)) _)
  rw [scaledComm_kernel]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hsplit : hajlaszConst m * (rad C k (fun y => H y * ‖v y‖ₑ) x +
      H x * rad C k (fun y => ‖v y‖ₑ) x) =
      ∫⁻ y, hajlaszConst m * (κ (x - y) * (H y * ‖v y‖ₑ) + H x * (κ (x - y) * ‖v y‖ₑ)) := by
    have h1 : Measurable fun y => κ (x - y) * (H y * ‖v y‖ₑ) := hm.mul (hH.mul hv)
    have h2 : Measurable fun y => κ (x - y) * ‖v y‖ₑ := hm.mul hv
    rw [lintegral_const_mul _ (show Measurable fun y => κ (x - y) * (H y * ‖v y‖ₑ) +
      H x * (κ (x - y) * ‖v y‖ₑ) from h1.add (measurable_const.mul h2)),
      lintegral_add_left h1, lintegral_const_mul _ h2]
    rfl
  rw [hsplit]
  refine lintegral_mono fun y => ?_
  let z := x - y
  let L := (𝓕⁻ (hd.dil k).toS) z
  rw [enorm_ofReal_mul (by positivity), eNorm_mul, eNorm_mul]
  calc ENNReal.ofReal ((2 : ℝ) ^ k) * (‖L‖ₑ * (‖b y - b x‖ₑ * ‖v y‖ₑ))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ k) * (‖L‖ₑ *
        (hajlaszConst m * ‖z‖ₑ * (H y + H x) * ‖v y‖ₑ)) := by gcongr; exact hb' y
    _ = hajlaszConst m * ((ENNReal.ofReal ((2 : ℝ) ^ k) * ‖L‖ₑ * ‖z‖ₑ) *
        ((H y + H x) * ‖v y‖ₑ)) := by ring
    _ ≤ hajlaszConst m * (κ z * ((H y + H x) * ‖v y‖ₑ)) := by gcongr; exact hk k z
    _ = _ := by change _ = hajlaszConst m * (κ z * _ + H x * (κ z * _)); ring

/-- A band-dependent commutator estimate. The derivative majorant controls every
coefficient in the given family. Neither the majorant nor the multiplier constant
depends on the number of bands. -/
theorem varying_commutator (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d)
    {t p r : ℝ} (ht : 1 < t) (hp : 1 < p) (hr : 1 < r)
    (h : 1 / r = 1 / t + 1 / p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (b v : ℤ → 𝓢(E, ℂ)) (G : E → ℝ≥0∞),
      Measurable G → (∀ y, G y ≠ ⊤) → (∀ k ∈ S, ∀ y, ‖fderiv ℝ (b k) y‖ₑ ≤ G y) →
      square r S (fun k => scaledComm hd k (b k) (v k)) ≤ K * Lp' t G * square p S v := by
  obtain ⟨C, hC, hpt⟩ := scaledComm_pointwise hd
  let M := hlMaximalConst m (ENNReal.ofReal t)
  have hM : M ≠ ⊤ := hlMaximalConst_ne_top ht
  have hH : hajlaszConst m ≠ ⊤ := by
    unfold hajlaszConst
    exact ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩
  refine ⟨hajlaszConst m * (vConst m r C + vConst m p C) * M,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hH (ENNReal.add_ne_top.2
      ⟨vConst_ne_top hr C, vConst_ne_top hp C⟩)) hM, fun S b v G hG hfin hb => ?_⟩
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  let H := maximal G
  let u : ℤ → E → ℝ≥0∞ := fun k x => ‖v k x‖ₑ
  let A := fun k => rad C k (fun y => H y * u k y)
  let B := fun k => rad C k (u k)
  have hHm : Measurable H := measurable_maximal _
  have hu : ∀ k, Measurable (u k) := fun k => (v k).continuous.measurable.eNorm
  have hAm : AEMeasurable (sqE S A) :=
    aemeasurable_sqE fun k => (measurable_rad _ _ (hHm.mul (hu k))).aemeasurable
  have hBm : AEMeasurable (sqE S B) :=
    aemeasurable_sqE fun k => (measurable_rad _ _ (hu k)).aemeasurable
  have hHlp : Lp' t H ≤ M * Lp' t G := maximal_lp ht hG hfin
  have hA : Lp' r (sqE S A) ≤ vConst m r C * (M * Lp' t G * square p S v) := by
    refine (vec_Lp' hm S hC (a := fun k y => H y * u k y) (fun k => hHm.mul (hu k)) hr).trans ?_
    rw [funext (sqE_mul_left S H u)]
    exact mul_le_mul_right ((Lp'_holder ht0 hp0 h hHm.aemeasurable (sq_meas S v)).trans
      (mul_le_mul_left hHlp _)) _
  have hB : Lp' r (fun x => H x * sqE S B x) ≤
      M * Lp' t G * (vConst m p C * square p S v) :=
    (Lp'_holder ht0 hp0 h hHm.aemeasurable hBm).trans
      (mul_le_mul' hHlp (vec_Lp' hm S hC hu hp))
  have hHB : AEMeasurable fun x => H x * sqE S B x := hHm.aemeasurable.mul hBm
  calc square r S (fun k => scaledComm hd k (b k) (v k))
      ≤ Lp' r (fun x => hajlaszConst m * (sqE S A x + H x * sqE S B x)) := by
        refine Lp'_mono hr0 fun x => ?_
        rw [← sqE_mul_left]
        refine le_trans ?_ (mul_le_mul_right (sqE_add_le S A (fun k y => H y * B k y) x) _)
        rw [← sqE_const_mul]
        exact sqE_mono (fun k hk y => hpt k (b k) (v k) G hfin (hb k hk) y) x
    _ = hajlaszConst m * Lp' r (fun x => sqE S A x + H x * sqE S B x) :=
        Lp'_const_mul hr0 _ (hAm.add hHB)
    _ ≤ hajlaszConst m * (vConst m r C * (M * Lp' t G * square p S v) +
        M * Lp' t G * (vConst m p C * square p S v)) :=
        mul_le_mul_right ((Lp'_add hr.le hAm hHB).trans (add_le_add hA hB)) _
    _ = _ := by ring

/-- Fatou for a finite square function. The constant can vary along the approximating sequence. -/
lemma square_fatou {p : ℝ} (hp : 0 < p) (S : Finset ℤ)
    {v : ℕ → ℤ → E → ℂ} {u : ℤ → E → ℂ} {C : ℕ → ℝ≥0∞} {K : ℝ≥0∞}
    (hm : ∀ n k, Measurable (v n k))
    (hlim : ∀ k x, Tendsto (fun n => v n k x) atTop (𝓝 (u k x)))
    (hC : Tendsto C atTop (𝓝 K))
    (h : ∀ n, Lp' p (sqE S fun k x => ‖v n k x‖ₑ) ≤ C n) :
    Lp' p (sqE S fun k x => ‖u k x‖ₑ) ≤ K := by
  let f := fun n x => (∑ k ∈ S, ‖v n k x‖ₑ ^ 2) ^ (p / 2)
  have hf : ∀ n, Measurable (f n) := fun n =>
    (Finset.measurable_sum S fun k _ => (hm n k).eNorm.pow_const 2).pow_const _
  have hl : ∀ x, (∑ k ∈ S, ‖u k x‖ₑ ^ 2) ^ (p / 2) =
      liminf (fun n => f n x) atTop := fun x => by
    have hg : Tendsto (fun n => ∑ k ∈ S, ‖v n k x‖ₑ ^ 2) atTop
        (𝓝 (∑ k ∈ S, ‖u k x‖ₑ ^ 2)) :=
      tendsto_finsetSum S (fun k _ => (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
        (hlim k x).eNorm)
    exact ((ENNReal.continuous_rpow_const (y := p / 2)).continuousAt.tendsto.comp hg).liminf_eq.symm
  have h' : ∀ n, ∫⁻ x, f n x ≤ C n ^ p := by
    intro n
    have hh := h n
    rw [Lp'_sqE hp] at hh
    have hh' := ENNReal.rpow_le_rpow hh hp.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hh'
  have hl' := liminf_le_liminf (v := fun n => ∫⁻ x, f n x) (u := fun n => C n ^ p)
    (f := atTop) (Eventually.of_forall h')
  rw [show liminf (fun n => C n ^ p) atTop = K ^ p from
    ((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hC).liminf_eq] at hl'
  rw [Lp'_sqE hp]
  simp_rw [hl]
  exact (ENNReal.rpow_le_rpow_iff hp).1 (by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    exact (lintegral_liminf_le hf).trans hl')

/-- Monotone convergence, keeping every integer band and the same constant. -/
lemma square_countable {p : ℝ} (hp : 0 < p) {u : ℤ → E → ℂ} {C : ℝ≥0∞}
    (hm : ∀ k, AEMeasurable (u k)) (h : ∀ S, Lp' p (sqE S fun k x => ‖u k x‖ₑ) ≤ C) :
    (∫⁻ x, (∑' k, ‖u k x‖ₑ ^ 2) ^ (p / 2)) ^ (1 / p) ≤ C := by
  let f := fun (S : Finset ℤ) (x : E) => (∑ k ∈ S, ‖u k x‖ₑ ^ 2) ^ (p / 2)
  have hf : ∀ S, AEMeasurable (f S) := fun S =>
    (Finset.aemeasurable_fun_sum S fun k _ => (hm k).eNorm.pow_const 2).pow_const _
  have hfmono : Monotone f := fun S T hST x =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg hST
      (by intros; exact zero_le)) (by positivity)
  have hlim : ∀ x, (∑' k, ‖u k x‖ₑ ^ 2) ^ (p / 2) = ⨆ S, f S x := fun x => by
    rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos (by positivity : 0 < p / 2)]
  simp_rw [hlim]
  rw [lintegral_iSup_directed hf hfmono.directed_le, ENNReal.iSup_rpow_of_pos (by positivity)]
  refine iSup_le fun S => ?_
  simpa only [Lp'_sqE hp, f] using h S

end VacuumTransport.Mixed
