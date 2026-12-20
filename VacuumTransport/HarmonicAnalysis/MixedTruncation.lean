module

public import VacuumTransport.HarmonicAnalysis.MixedM20

/-!
# Removing the decay requirement on the coefficient of (M20)

Subtract a value of the coefficient chosen from a ball and cut off on twice
the inner radius. Hajłasz's inequality controls the derivative of this cutoff
uniformly. The subtracted constant drops out of the commutator exactly.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma average_anchor {p : ℝ} (hp : 0 < p) {H : E → ℝ≥0∞} (hH : Measurable H)
    {D : Set E} (hD : MeasurableSet D) (hD₀ : volume D ≠ 0) (hD₁ : volume D ≠ ⊤) :
    ∃ y ∈ D, Lp' p (D.indicator (fun _ => H y)) ≤ Lp' p H := by
  obtain ⟨y, hy, h⟩ := exists_le_setLAverage hD₀ hD₁ (hH.pow_const p).aemeasurable
  rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl hD₀) (Or.inl hD₁)] at h
  have he (x : E) : (D.indicator (fun _ => H y) x) ^ p =
      D.indicator (fun _ => H y ^ p) x := by
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp]
  refine ⟨y, hy, ENNReal.rpow_le_rpow ?_ (by positivity : 0 ≤ 1 / p)⟩
  simp_rw [he]
  rw [lintegral_indicator hD, setLIntegral_const]
  exact h.trans (setLIntegral_le_lintegral D _)

lemma gradient_maximal {p : ℝ} (hp : 1 < p) (b : E → ℂ) :
    Lp' p (hlMaximal volume (fderiv ℝ b)) ≤
      hlMaximalConst m (ENNReal.ofReal p) * eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume := by
  have h := hlMaximal_Lp_bound_euclidean (ENNReal.one_lt_ofReal.2 hp) (fderiv ℝ b)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
    (measurable_hlMaximal volume _).aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
    at h
  simp only [eNorm_eq_self] at h
  exact h

/-- Physical-space cutoff on the scale `R`. -/
def cut (R : ℝ) (x : E) := bumpC (R⁻¹ • x)

lemma cut_smooth (R : ℝ) : ContDiff ℝ ∞ (cut (m := m) R) :=
  isCS_bumpC.smooth.comp (contDiff_const_smul _)

lemma cut_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) : cut R x = 1 := by
  apply bumpC_eq_one
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cut_support {R : ℝ} (hR : 0 < R) :
    tsupport (cut (m := m) R) ⊆ closedBall 0 (2 * R) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  apply hx
  apply bumpC_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹), le_inv_mul_iff₀ hR]
  exact (mul_comm _ _).trans_le h.le

lemma cut_deriv :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (R : ℝ), 0 < R → ∀ x : E,
      ‖fderiv ℝ (cut R) x‖ₑ ≤ C * (ENNReal.ofReal R)⁻¹ := by
  obtain ⟨B, hB⟩ := (isCS_bumpC (m := m)).cpt.fderiv ℝ |>.exists_bound_of_continuous
    (isCS_bumpC.smooth.continuous_fderiv (by simp))
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun R hR x => ?_⟩
  let L := R⁻¹ • ContinuousLinearMap.id ℝ E
  have hL (x) : L x = R⁻¹ • x := rfl
  have h : fderiv ℝ (cut R) x = (fderiv ℝ bumpC (L x)).comp L :=
    ((isCS_bumpC.smooth.differentiable (by simp) (L x)).hasFDerivAt.comp x
      L.hasFDerivAt).fderiv
  rw [h, ← ENNReal.ofReal_inv_of_pos hR, ← ofReal_norm]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [← ENNReal.ofReal_mul hB₀]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  have hLnorm : ‖L‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [hL, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
  exact mul_le_mul (hB _) hLnorm (norm_nonneg _) hB₀

/-- A compactly supported representative of the coefficient modulo constants. -/
def truncCoeff {b : E → ℂ} (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 < R) (y : E) :
    𝓢(E, ℂ) :=
  (show HasCompactSupport (fun x : E => cut R x * (b x - b y)) from
    ((isCS_bumpC (m := m)).cpt.comp_smul (inv_ne_zero hR.ne')).mul_right).toSchwartzMap
    ((cut_smooth R).mul (hb.sub contDiff_const))

lemma truncCoeff_apply {b : E → ℂ} (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 < R) (y x : E) :
    truncCoeff hb hR y x = cut R x * (b x - b y) := rfl

lemma truncCoeff_deriv {C : ℝ≥0∞}
    (hc : ∀ (R : ℝ), 0 < R → ∀ x : E, ‖fderiv ℝ (cut R) x‖ₑ ≤ C * (ENNReal.ofReal R)⁻¹)
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 < R)
    {y : E} (hy : y ∈ closedBall 0 (2 * R)) (x : E) :
    ‖fderiv ℝ (truncCoeff hb hR y) x‖ₑ ≤ ‖fderiv ℝ b x‖ₑ +
      (hajlaszConst m * 4 * C) * (hlMaximal volume (fderiv ℝ b) x +
        (closedBall 0 (2 * R)).indicator (fun _ => hlMaximal volume (fderiv ℝ b) y) x) := by
  change ‖fderiv ℝ (cut R * fun u => b u - b y) x‖ₑ ≤ _
  rw [fderiv_mul ((cut_smooth R).differentiable (by simp) x)
    ((hb.differentiable (by simp) x).sub_const _), fderiv_sub_const]
  refine (eNorm_add_le (cut R x • fderiv ℝ b x) ((b x - b y) • fderiv ℝ (cut R) x)).trans ?_
  rw [eNorm_smul, eNorm_smul]
  refine add_le_add (mul_le_of_le_one_left' ?_) ?_
  · rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_bumpC_le _)).trans_eq ENNReal.ofReal_one
  by_cases hx : x ∈ closedBall (0 : E) (2 * R)
  · rw [Set.indicator_of_mem hx]
    have hxy : ‖x - y‖ₑ ≤ 4 * ENNReal.ofReal R := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
      rw [mem_closedBall, dist_zero_right] at hx hy
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
    have h := hajlasz_pointwise volume (hb.of_le (by simp)) x y
    rw [finrank_euclideanSpace_fin] at h
    let H := hlMaximal volume (fderiv ℝ b)
    calc
      _ ≤ hajlaszConst m * (4 * ENNReal.ofReal R) * (H x + H y) *
          (C * (ENNReal.ofReal R)⁻¹) :=
        mul_le_mul' (h.trans (mul_le_mul_left (mul_le_mul_right hxy _) _)) (hc R hR x)
      _ = (hajlaszConst m * 4 * C) * (H x + H y) * (ENNReal.ofReal R * (ENNReal.ofReal R)⁻¹) := by
        ring
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hR) ENNReal.ofReal_ne_top,
          mul_one]
  · have hz : fderiv ℝ (cut R) x = 0 := by
      by_contra h
      exact hx (cut_support hR (support_fderiv_subset ℝ h))
    rw [hz, ← ofReal_norm (0 : E →L[ℝ] ℂ), norm_zero, ENNReal.ofReal_zero, mul_zero]
    exact zero_le

lemma grad_le_derivative {p : ℝ} (hp : 0 < p) (u : 𝓢(E, ℂ)) :
    grad p u ≤ m * Lp' p (fun x => ‖fderiv ℝ u x‖ₑ) := by
  rw [grad]
  have h (α : Fin m) : eLpNorm (⇑(dj α u)) (ENNReal.ofReal p) volume ≤
      Lp' p (fun x => ‖fderiv ℝ u x‖ₑ) := by
    refine eLpNorm_le_Lp' hp (dj α u).continuous.aestronglyMeasurable fun x => ?_
    rw [dj_apply, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)
    simp [coordDir]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun α _ => h α)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- The correction to the coefficient gradient is uniformly bounded as the
cutoff expands. The anchoring value depends on the radius only. -/
theorem truncCoeff_bound {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {b : E → ℂ} (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 < R),
      ∃ y, grad p (truncCoeff hb hR y) ≤ K * eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hc⟩ := cut_deriv (m := m)
  let A := hajlaszConst m * 4 * C
  let L := hlMaximalConst m (ENNReal.ofReal p)
  have hA : A ≠ ⊤ := by unfold A hajlaszConst; finiteness
  have hL : L ≠ ⊤ := hlMaximalConst_ne_top hp
  refine ⟨m * (1 + A * (L + L)), by finiteness, fun {b} hb {R} hR => ?_⟩
  let D := closedBall (0 : E) (2 * R)
  let H := hlMaximal volume (fderiv ℝ b)
  have hm : Measurable H := measurable_hlMaximal _ _
  have hp₀ : 0 < p := by linarith
  have hD : MeasurableSet D := measurableSet_closedBall
  obtain ⟨y, hy, h⟩ := average_anchor hp₀ hm hD
    (measure_closedBall_pos volume 0 (by positivity)).ne' (measure_closedBall_lt_top).ne
  let G := D.indicator fun _ => H y
  have hG : Measurable G := measurable_const.indicator hD
  have hB := (hb.continuous_fderiv (by simp)).measurable
  have hr : Lp' p (fun x => ‖fderiv ℝ b x‖ₑ) =
      eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp₀)
      ENNReal.ofReal_ne_top hB.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le]
    rfl
  refine ⟨y, (grad_le_derivative hp₀ _).trans ?_⟩
  rw [mul_assoc, add_mul, one_mul, mul_assoc A, add_mul L]
  refine mul_le_mul_right ((Lp'_mono hp₀ (truncCoeff_deriv hc hb hR hy)).trans ?_) _
  refine (Lp'_add hp.le hB.eNorm.aemeasurable
    (measurable_const.mul (hm.add hG)).aemeasurable).trans ?_
  change _ + Lp' p (fun x => A * (H + G) x) ≤ _
  rw [hr, Lp'_const_mul hp₀ A (hm.add hG).aemeasurable]
  have hH := gradient_maximal hp b
  exact add_le_add le_rfl (mul_le_mul_right ((Lp'_add hp.le hm.aemeasurable
    hG.aemeasurable).trans (add_le_add hH (h.trans hH))) A)

/-- The integral kernel of `2ᵏ [dₖ,b]` for an arbitrary coefficient. -/
def commKernel {d : E → ℂ} (hd : IsCS d) (k : ℤ) (b : E → ℂ) (x y : E) : ℂ :=
  (((2 : ℝ) ^ k : ℝ) : ℂ) * ((𝓕⁻ (hd.dil k).toS) (x - y) * (b y - b x))

def comm {d : E → ℂ} (hd : IsCS d) (k : ℤ) (b v : E → ℂ) (x : E) :=
  ∫ y, commKernel hd k b x y * v y

lemma comm_eq_scaledComm {d : E → ℂ} (hd : IsCS d) (k : ℤ) (b v : 𝓢(E, ℂ)) :
    comm hd k b v = ⇑(scaledComm hd k b v) := by
  ext x
  rw [comm, scaledComm_kernel]
  simp only [commKernel, mul_assoc]

lemma truncCoeff_eventually {d : E → ℂ} (hd : IsCS d) (k : ℤ)
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) (v : 𝓢(E, ℂ)) (hv : HasCompactSupport (⇑v))
    (y : ℕ → E) (x : E) :
    (fun n : ℕ => scaledComm hd k (truncCoeff hb
      (by positivity : (0 : ℝ) < (n : ℝ) + 1) (y n)) v x) =ᶠ[atTop] fun _ => comm hd k b v x := by
  obtain ⟨R, hR⟩ := hv.isCompact.isBounded.subset_closedBall 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R ‖x‖))]
    with n hn
  rw [← comm_eq_scaledComm]
  unfold comm
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : v z = 0
  · rw [hz, mul_zero, mul_zero]
  have hz' := hR (subset_tsupport (⇑v) hz)
  rw [mem_closedBall, dist_zero_right] at hz'
  have hR' : 0 < (n : ℝ) + 1 := by positivity
  have hn' : max R ‖x‖ ≤ (n : ℝ) := hn
  rw [commKernel, commKernel, truncCoeff_apply, truncCoeff_apply,
    cut_one hR' (x := z) (by linarith [le_max_left R ‖x‖]),
    cut_one hR' (x := x) (by linarith [le_max_right R ‖x‖]),
    one_mul, one_mul, sub_sub_sub_cancel_right]

/-- (M20) for arbitrary smooth coefficients and compactly supported smooth inputs.
The argument uses no decay of the coefficient and subtracts different constants
at different radii. -/
theorem comm_compact (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) {b : E → ℂ}, ContDiff ℝ ∞ b →
      ∀ v : 𝓢(E, ℂ), HasCompactSupport (⇑v) →
        Lp' (p / 2) (sqE S fun k x => ‖comm hd k b v x‖ₑ) ≤
          K * eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume * eLpNorm (⇑v) (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha'⟩ := M20_finset hm hd ha hp
  obtain ⟨B, hB, hb'⟩ := truncCoeff_bound (m := m) (by linarith : 1 < p)
  refine ⟨A * B, ENNReal.mul_ne_top hA hB, fun S {b} hb v hv => ?_⟩
  choose y hy using fun n : ℕ => hb' hb (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  let u := fun n : ℕ => truncCoeff hb (by positivity : (0 : ℝ) < (n : ℝ) + 1) (y n)
  refine square_fatou (by linarith : 0 < p / 2) S
    (v := fun n k => ⇑(scaledComm hd k (u n) v))
    (fun n k => (scaledComm hd k (u n) v).continuous.measurable)
    (fun k x => tendsto_const_nhds.congr' (truncCoeff_eventually hd k hb v hv y x).symm)
    tendsto_const_nhds fun n => ?_
  rw [mul_assoc A B]
  exact (ha' S (u n) v).trans (mul_le_mul_left (mul_le_mul_right (hy n) A) _)

end VacuumTransport.Mixed
