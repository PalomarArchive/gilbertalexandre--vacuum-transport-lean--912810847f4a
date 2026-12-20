module

public import VacuumTransport.HarmonicAnalysis.SharpOperators

/-!
# Mikhlin at the first integer above half the dimension
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {N : ℕ} {A : ℝ} {σ : EuclideanSpace ℝ (Fin m) → ℂ}

/-- The multiplier condition requires no differentiability beyond `N` and
places no constraint on the value at the origin. -/
structure Symbol (σ : E → ℂ) (N : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiffOn ℝ N σ {0}ᶜ
  bound : ∀ k ≤ N, ∀ ξ, ξ ≠ 0 → ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A

lemma Symbol.norm_le (hσ : Symbol σ N A) {ξ : E} (hξ : ξ ≠ 0) : ‖σ ξ‖ ≤ A := by
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
    hσ.bound 0 (Nat.zero_le _) ξ hξ

lemma Symbol.rescale (hσ : Symbol σ N A) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ N (fun x => σ (r • x)) {0}ᶜ :=
  hσ.smooth.comp (contDiff_const_smul r).contDiffOn
    fun _ hx => smul_ne_zero hr.ne' hx

lemma Symbol.rescale_bound (hσ : Symbol σ N A) {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : k ≤ N) {x : E} (hx : 1 / 2 ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ k (fun y => σ (r • y)) x‖ ≤ A * 2 ^ N := by
  have h₀ : x ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx)
  let L := r • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ r := by
    rw [show L = r • ContinuousLinearMap.id ℝ E from rfl, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hLx : L x ∈ ({0}ᶜ : Set E) := smul_ne_zero hr.ne' h₀
  have ho : IsOpen (L ⁻¹' ({0}ᶜ : Set E)) := isOpen_compl_singleton.preimage L.continuous
  change ‖iteratedFDeriv ℝ k (σ ∘ L) x‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen k ho (show x ∈ L ⁻¹' ({0}ᶜ : Set E) from hLx),
    L.iteratedFDerivWithin_comp_right hσ.smooth isOpen_compl_singleton.uniqueDiffOn
      ho.uniqueDiffOn hLx (by exact_mod_cast hk),
    iteratedFDerivWithin_of_isOpen _ isOpen_compl_singleton hLx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he := hσ.bound k hk (L x) hLx
  have h2 : r ≤ ‖L x‖ * 2 := by
    change r ≤ ‖r • x‖ * 2
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]
    exact le_mul_of_one_le_right hr.le (by linarith)
  calc
    _ ≤ ‖iteratedFDeriv ℝ k σ (L x)‖ * (‖L x‖ * 2) ^ k := by
      gcongr
      exact hL.trans h2
    _ = (‖L x‖ ^ k * ‖iteratedFDeriv ℝ k σ (L x)‖) * 2 ^ k := by rw [mul_pow]; ring
    _ ≤ A * 2 ^ N := mul_le_mul he (pow_le_pow_right₀ one_le_two hk) (by positivity) hσ.nonneg

def profileConst (m N : ℕ) := max 1 (2 ^ N * psiBound m N * 2 ^ N)

lemma profileConst_ge (m N : ℕ) : 1 ≤ profileConst m N := le_max_left _ _

lemma Symbol.profile (hσ : Symbol σ N A) (j : ℤ) :
    Profile (dyPiece σ j) N 2 (profileConst m N * A) := by
  have hA := hσ.nonneg
  have hB := psiBound_nonneg (m := m) N
  have hC : 0 ≤ profileConst m N := zero_le_one.trans (profileConst_ge m N)
  have hψ : ContDiff ℝ N (lpPsiC (m := m)) :=
    contDiff_lpPsiC.of_le (by exact_mod_cast le_top)
  have hr := hσ.rescale (r := (2 : ℝ)^j) (by positivity)
  refine ⟨contDiff_iff_contDiffAt.mpr fun ξ => ?_, support_dyPiece σ j, fun k hk ξ => ?_⟩
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · exact contDiffAt_const.congr_of_eventuallyEq
        (dyPiece_eventuallyEq_zero σ j (by norm_num))
    · exact hψ.contDiffAt.mul (hr.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))
  rcases lt_or_ge ‖ξ‖ (1 / 2) with hξ | hξ
  · rw [((dyPiece_eventuallyEq_zero σ j hξ).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  have hξ₀ : ξ ∈ ({0}ᶜ : Set E) :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hξ)
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hξ₀]
  refine (norm_iteratedFDerivWithin_mul_le hψ.contDiffOn hr
    isOpen_compl_singleton.uniqueDiffOn hξ₀ (n := k) (by exact_mod_cast hk)).trans ?_
  refine (Finset.sum_le_sum (g := fun i =>
    (k.choose i : ℝ) * psiBound m N * (A * 2^N)) (fun i hi => ?_)).trans ?_
  · have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_compl_singleton hξ₀,
      iteratedFDerivWithin_of_isOpen _ isOpen_compl_singleton hξ₀]
    gcongr
    · exact norm_iteratedFDeriv_lpPsiC_le (hi'.trans hk) ξ
    · exact hσ.rescale_bound (by positivity) ((Nat.sub_le k i).trans hk) hξ
  · rw [← Finset.sum_mul, ← Finset.sum_mul,
      show ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) = 2 ^ k by
        exact_mod_cast Nat.sum_range_choose k]
    calc
      _ = 2 ^ k * psiBound m N * 2 ^ N * A := by ring
      _ ≤ 2 ^ N * psiBound m N * 2 ^ N * A := by gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hA

lemma multiplier_eq (σ : E → ℂ) (F : Finset ℤ) (ξ : E) :
    multiplier (dyPiece σ) F 1 ξ =
      (∑ j ∈ F, lpPsiC ((2 : ℝ) ^ (-j) • ξ)) * σ ξ := by
  simp only [multiplier, Pi.one_apply, one_mul, ← dySymbol_eq_dyPiece, dySymbol, Finset.sum_mul]

lemma Symbol.partial_le (hσ : Symbol σ N A) (F : Finset ℤ) (ξ : E) :
    ‖multiplier (dyPiece σ) F 1 ξ‖ ≤ profileConst m N * A * 2 := by
  have hb := hσ.nonneg
  have hc := profileConst_ge m N
  rw [multiplier_eq]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hz : lpPsiC (0 : E) = 0 := lpPsiC_eq_zero_of_le (by simp)
    simp only [smul_zero, hz, Finset.sum_const_zero, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hc) hb) two_pos.le
  have h := norm_dySum_le (mikhlinSymbol_one (m := m) 0) F 1 (fun _ => by simp) ξ
  simp only [Pi.one_apply, one_mul, dySymbol, mul_one] at h
  rw [norm_mul, mul_comm _ (2 : ℝ)]
  exact mul_le_mul h ((hσ.norm_le hξ).trans (le_mul_of_one_le_left hb hc))
    (norm_nonneg _) two_pos.le

lemma Symbol.integrable_mul (hσ : Symbol σ N A) (hm : 1 ≤ m)
    {g : E → ℂ} (hg : Integrable g) :
    Integrable (fun ξ => σ ξ * g ξ) := by
  let : Nontrivial E := nontrivial_euclidean hm
  exact hg.bdd_mul
    (measurable_of_continuousOn_compl_singleton 0 hσ.smooth.continuousOn).aestronglyMeasurable
    ((Measure.ae_ne volume (0 : E)).mono fun _ h => hσ.norm_le h)

lemma Symbol.tendsto_inverse (hσ : Symbol σ N A) (hm : 1 ≤ m)
    {g : E → ℂ} (hg : Integrable g) (x : E) :
    Tendsto (fun n : ℕ => 𝓕⁻ (fun ξ =>
      multiplier (dyPiece σ) (Finset.Icc (-(n : ℤ)) n) 1 ξ * g ξ) x) atTop
      (𝓝 (𝓕⁻ (fun ξ => σ ξ * g ξ) x)) := by
  let : Nontrivial E := nontrivial_euclidean hm
  simp only [Real.fourierInv_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun ξ => profileConst m N * A * 2 * ‖g ξ‖) (fun n => ?_)
    (hg.norm.const_mul _) (fun n => Eventually.of_forall fun ξ => ?_) ?_
  · have hi := hg.bdd_mul
      (multiplier_continuous hσ.profile (Finset.Icc (-(n : ℤ)) n) 1).aestronglyMeasurable
      (Eventually.of_forall (hσ.partial_le (Finset.Icc (-(n : ℤ)) n)))
    exact (integrable_exp_smul hi x).aestronglyMeasurable
  · rw [Circle.norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hσ.partial_le _ _) (norm_nonneg _)
  · filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
    simp only [multiplier_eq]
    have h := (tendsto_lpPsiC_partial hξ).mul_const (σ ξ)
    rw [one_mul] at h
    exact (h.mul_const (g ξ)).const_smul _

def mikhlinConst (m N : ℕ) (q : ℝ) := operatorConst m N 2 2 q * profileConst m N

lemma mikhlinConst_pos (m N : ℕ) (q : ℝ) : 0 < mikhlinConst m N q :=
  mul_pos (operatorConst_pos _ _ _ _ _) (zero_lt_one.trans_le (profileConst_ge m N))

/-- Mikhlin for integrable Fourier data. The same bound applies to compositions
of multipliers when the initial Fourier density is integrable. -/
theorem mikhlin_inverse_Lp (hm : 1 ≤ m) (hN : m < 2 * N) (hσ : Symbol σ N A)
    {q : ℝ} (hq : 1 < q) {g : E → ℂ} (hg : Integrable g) :
    eLpNorm (𝓕⁻ (fun ξ => σ ξ * g ξ)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (mikhlinConst m N q * A) * eLpNorm (𝓕⁻ g) (ENNReal.ofReal q) volume := by
  rcases hσ.nonneg.eq_or_lt with hA | hA
  · let : Nontrivial E := nontrivial_euclidean hm
    have he : 𝓕⁻ (fun ξ => σ ξ * g ξ) = 0 := by
      funext x
      rw [Real.fourierInv_eq, Pi.zero_apply, ← integral_zero E ℂ]
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
      simp only [norm_le_zero_iff.mp ((hσ.norm_le hξ).trans_eq hA.symm), zero_mul, smul_zero]
    rw [he,eLpNorm_zero]
    exact zero_le
  by_cases hL : MemLp (𝓕⁻ g) (ENNReal.ofReal q) volume
  swap
  · rw [not_lt_top_iff.mp hL, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (mul_pos (mikhlinConst_pos m N q) hA)).ne']
    exact le_top
  let band := fun n : ℕ => Finset.Icc (-(n : ℤ)) n
  let S := fun n : ℕ => 𝓕⁻ (fun ξ => multiplier (dyPiece σ) (band n) 1 ξ * g ξ)
  have hs (n) : AEStronglyMeasurable (S n) volume :=
    (inverse_continuous (hg.bdd_mul
      (multiplier_continuous hσ.profile (band n) 1).aestronglyMeasurable
      (Eventually.of_forall (hσ.partial_le (band n))))).aestronglyMeasurable
  have ht := (inverse_continuous (hσ.integrable_mul hm hg)).aestronglyMeasurable (μ := volume)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hs _ ht
    (Eventually.of_forall (hσ.tendsto_inverse hm hg))).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
  rw [mikhlinConst, mul_assoc]
  exact multiplier_inverse_Lp hm hN hσ.profile (band n) 1 (fun _ => by simp)
    two_pos (hσ.partial_le (band n)) hq hg hL

/-- Finite-regularity Mikhlin on Schwartz inputs. In particular `N = m/2 + 1`
(integer division) suffices for every `1 < q < ∞`. -/
theorem mikhlin_Lp (hm : 1 ≤ m) (hN : m < 2 * N) (hσ : Symbol σ N A)
    {q : ℝ} (hq : 1 < q) (g : 𝓢(E,ℂ)) :
    eLpNorm (symbolOp σ g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (mikhlinConst m N q * A) * eLpNorm g (ENNReal.ofReal q) volume := by
  have h := mikhlin_inverse_Lp hm hN hσ hq (𝓕 g : 𝓢(E,ℂ)).integrable
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    SchwartzMap.fourier_coe] at h
  exact h

end VacuumTransport.Sharp
