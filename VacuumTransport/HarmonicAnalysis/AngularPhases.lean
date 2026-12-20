module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13

/-!
# Modulated angular multipliers in the trilinear estimate

The symbol has unit modulus (or the modulus of its cap cutoff). Interpolating this
Plancherel bound with the order-`m+2` Mikhlin bound at exponent 12 gives the required
modulation loss `⌊m/2⌋+1` at exponent 3, uniformly in the cap parameters.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Interpolate the Plancherel and `L¹²` estimates on Schwartz symbols and remove
the truncation on arbitrary integrable Fourier data. Only the uniform supremum bound enters
at the lower endpoint. -/
theorem fourierInv_L3_of_schwartz_approx {σ : E → ℂ} (χ : ℕ → 𝓢(E, ℂ))
    {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (hb : ∀ n ξ, ‖χ n ξ‖ ≤ B)
    (hL : ∀ n (f : 𝓢(E, ℂ)), eLpNorm (symbolOp (χ n) f) (ENNReal.ofReal 12) volume
      ≤ ENNReal.ofReal C * eLpNorm (⇑f) (ENNReal.ofReal 12) volume)
    (ht : ∀ᵐ ξ ∂volume, Tendsto (fun n => χ n ξ) atTop (𝓝 (σ ξ))) {g : E → ℂ}
    (hg : Integrable g) :
    eLpNorm (𝓕⁻ (fun ξ => σ ξ * g ξ)) 3 volume ≤
      ENNReal.ofReal (B ^ (1 - capTheta 12) * C ^ capTheta 12) * eLpNorm (𝓕⁻ g) 3 volume := by
  set K := B ^ (1 - capTheta 12) * C ^ capTheta 12 with hK
  have hKpos : 0 < K := by unfold K; positivity
  by_cases hf : MemLp (𝓕⁻ g) 3 volume
  swap
  · rw [not_lt_top_iff.1 hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hKpos).ne']
    exact le_top
  have h3 (n : ℕ) (f : 𝓢(E, ℂ)) :
      eLpNorm (symbolOp (χ n) f) (ENNReal.ofReal 3) volume ≤
        ENNReal.ofReal K * eLpNorm (⇑f) (ENNReal.ofReal 3) volume := by
    have : IsProbabilityMeasure (Measure.count : Measure Unit) :=
      ⟨by simp [Measure.count_univ]⟩
    have hm : AEStronglyMeasurable (symbolOp (χ n) f) volume := by
      rw [symbolOp_schwartz_eq_kconv, ← SchwartzMap.fourierInv_coe]
      exact aestronglyMeasurable_kconv (𝓕⁻ (χ n) : 𝓢(E, ℂ)).integrable.1 f.integrable.1
    have hov : ∀ ξ, ∑ _ : Unit, ‖χ n ξ‖ ^ 2 ≤ B ^ 2 := by
      intro ξ
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hb n ξ) 2
    have h := M13_eLpNorm_of_Lq_bound (fun _ : Unit => χ n) (q := 12) (by norm_num)
      (by positivity) hov hC (fun _ => hL n) f
    rw [ENNReal.ofReal_ofNat, ← eLpNorm_comp_measurePreserving hm
      (measurePreserving_snd (μ := (Measure.count : Measure Unit)))]
    simpa only [Function.comp_def, hK, Real.sqrt_sq hB.le, Fintype.card_unit, Nat.cast_one,
      Real.one_rpow, mul_one] using h
  let S : ℕ → E → ℂ := fun n => kconv (⇑(𝓕⁻ (χ n) : 𝓢(E, ℂ))) (𝓕⁻ g)
  have hmeas : ∀ n, AEStronglyMeasurable (S n) volume := fun n =>
    aestronglyMeasurable_kconv (𝓕⁻ (χ n) : 𝓢(E, ℂ)).integrable.1 hf.aestronglyMeasurable
  have hlim : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 (𝓕⁻ (fun ξ => σ ξ * g ξ) x)) := by
    intro x
    simp only [S]
    simp_rw [kconv_fourierInv_eq _ hg, Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ => B * ‖g ξ‖) (fun n => ?_)
      (hg.norm.const_mul _) (fun n => Eventually.of_forall fun ξ => ?_) ?_
    · have h2 : AEStronglyMeasurable (fun ξ : E => (𝐞 ⟪ξ, x⟫ : ℂ)) volume :=
        (by fun_prop : Continuous fun ξ : E => (𝐞 ⟪ξ, x⟫ : ℂ)).aestronglyMeasurable
      exact (h2.mul ((χ n).continuous.aestronglyMeasurable.mul hg.1)).congr
        (Eventually.of_forall fun ξ => by simp [Circle.smul_def])
    · rw [Circle.norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb n ξ) (norm_nonneg _)
    · filter_upwards [ht] with ξ hξ
      exact (hξ.mul_const _).const_smul _
  have hlimm : AEStronglyMeasurable (𝓕⁻ (fun ξ => σ ξ * g ξ)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall hlim)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hlimm (Eventually.of_forall hlim)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
  have hf' : MemLp (𝓕⁻ g) (ENNReal.ofReal 3) volume := by rwa [ENNReal.ofReal_ofNat]
  have h := eLpNorm_kconv_fourierInv_le (χ n) (by norm_num) hKpos.le (h3 n) hf'
  rwa [ENNReal.ofReal_ofNat] at h

/-- The interpolation exponent is (2/5). In all dimensions at least three it pays
for at most `⌊m/2⌋+1` powers of a modulation parameter. -/
lemma interpolated_phase_loss (hm : 3 ≤ m) {B C X : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hX : 1 ≤ X) :
    B ^ (1 - capTheta 12) * (C * B * X ^ (m + 2)) ^ capTheta 12 ≤
      C ^ capTheta 12 * B * X ^ (m / 2 + 1) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hθ : ((m + 2 : ℕ) : ℝ) * capTheta 12 ≤ ((m / 2 + 1 : ℕ) : ℝ) := by
    have h : (↑(m + 2 : ℕ) : ℝ) * 2 ≤ (↑(m / 2 + 1 : ℕ) : ℝ) * 5 := by
      exact_mod_cast (show (m + 2) * 2 ≤ (m / 2 + 1) * 5 by omega)
    norm_num [capTheta] at *
    linarith
  rw [Real.mul_rpow (mul_pos hC hB).le (by positivity), Real.mul_rpow hC.le hB.le,
    ← Real.rpow_natCast_mul hX0]
  calc
    _ = C ^ capTheta 12 * (B ^ (1 - capTheta 12) * B ^ capTheta 12) *
        X ^ ((↑(m + 2 : ℕ) : ℝ) * capTheta 12) := by ring
    _ ≤ C ^ capTheta 12 * B * X ^ (m / 2 + 1) := by
      rw [← Real.rpow_add hB, sub_add_cancel, Real.rpow_one, ← Real.rpow_natCast X (m / 2 + 1)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hθ) (by positivity)

lemma fourierInv_phase_L3 (hm : 3 ≤ m) {σ : E → ℂ} (χ : ℕ → 𝓢(E, ℂ))
    {B C X : ℝ} (hB : 0 < B) (hC : 0 < C) (hX : 1 ≤ X) (hb : ∀ n ξ, ‖χ n ξ‖ ≤ B)
    (hL : ∀ n (f : 𝓢(E, ℂ)), eLpNorm (symbolOp (χ n) f) (ENNReal.ofReal 12) volume
      ≤ ENNReal.ofReal (C * B * X ^ (m + 2)) * eLpNorm (⇑f) (ENNReal.ofReal 12) volume)
    (ht : ∀ᵐ ξ ∂volume, Tendsto (fun n => χ n ξ) atTop (𝓝 (σ ξ))) {g : E → ℂ}
    (hg : Integrable g) :
    eLpNorm (𝓕⁻ (fun ξ => σ ξ * g ξ)) 3 volume ≤
      ENNReal.ofReal (C ^ capTheta 12 * B * X ^ (m / 2 + 1)) * eLpNorm (𝓕⁻ g) 3 volume := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  exact (fourierInv_L3_of_schwartz_approx χ hB (by positivity) hb hL ht hg).trans
    (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (interpolated_phase_loss hm hB hC hX)) zero_le)

/-- The angular modulation is constant along each positive ray. -/
def angularPhase (u ξ : E) : ℂ := (𝐞 (-⟪u, ‖ξ‖⁻¹ • ξ⟫) : ℂ)

/-- Modulate in the rescaled cap coordinates. -/
def capPhase (δ : ℝ) (ν : E) (ρ : E → ℂ) (u : E) :=
  capSym δ ν (fun y => ρ y * (𝐞 (-⟪u, y⟫) : ℂ))

lemma smooth_fourierChar : ContDiff ℝ ∞ fun t : ℝ => (𝐞 t : ℂ) := by
  simp_rw [Real.fourierChar_apply]
  exact ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ =>
    2 * Real.pi * t) by fun_prop)).mul contDiff_const).cexp

lemma norm_iteratedFDeriv_fourierChar (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (fun x : ℝ => (𝐞 x : ℂ)) t‖ =
      ‖iteratedFDeriv ℝ k (fun x : ℝ => (𝐞 x : ℂ)) 0‖ := by
  let f := fun x : ℝ => (𝐞 x : ℂ)
  have h : (fun x => f (t + x)) = (𝐞 t : ℂ) • f := by
    ext x
    simp [f, AddChar.map_add_eq_mul]
  have hf : ContDiffAt ℝ k f 0 :=
    (smooth_fourierChar.of_le (by exact_mod_cast le_top)).contDiffAt
  have h' := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) k t 0
  rw [add_zero, h, iteratedFDeriv_const_smul_apply hf] at h'
  change ‖iteratedFDeriv ℝ k f t‖ = _
  rw [← h', norm_smul, Circle.norm_coe, one_mul]

lemma smooth_linearPhase (u : E) : ContDiff ℝ ∞ fun y : E => (𝐞 (-⟪u, y⟫) : ℂ) :=
  smooth_fourierChar.comp (-(innerSL ℝ u)).contDiff

lemma exists_phase_deriv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (u y : E) (k : ℕ), k ≤ m + 2 →
      ‖iteratedFDeriv ℝ k (fun z : E => (𝐞 (-⟪u, z⟫) : ℂ)) y‖ ≤
        C * (1 + ‖u‖) ^ (m + 2) := by
  let a := fun i => ‖iteratedFDeriv ℝ i (fun x : ℝ => (𝐞 x : ℂ)) 0‖
  have ha (i : ℕ) : 0 ≤ a i := norm_nonneg _
  set C := 1 + ∑ i ∈ Finset.range (m + 3), a i
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => ha _)
  refine ⟨C, hC, fun u y k hk => ?_⟩
  have hak : a k ≤ C := by
    have h := Finset.single_le_sum (f := a) (fun i _ => ha i)
      (Finset.mem_range.2 (show k < m + 3 by omega))
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hn := norm_iteratedFDeriv_comp_clm_le smooth_fourierChar (-(innerSL ℝ u)) y k
  rw [norm_iteratedFDeriv_fourierChar, norm_neg, innerSL_apply_norm] at hn
  refine hn.trans (mul_le_mul hak ?_ (pow_nonneg (norm_nonneg _) _) hC.le)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hk)

/-- Leibniz' formula for modulation of a rescaled cap profile. -/
lemma exists_capPhase_deriv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {ρ : E → ℂ} {B : ℝ}, CapProfile ρ B → ∀ u : E,
      CapProfile (fun y => ρ y * (𝐞 (-⟪u, y⟫) : ℂ)) (C * B * (1 + ‖u‖) ^ (m + 2)) := by
  obtain ⟨K, hK, hk⟩ := exists_phase_deriv_bound (m := m)
  refine ⟨2 ^ (m + 2) * K, by positivity, fun {ρ B} hρ u => ?_⟩
  have hB := hρ.nonneg
  refine ⟨hρ.smooth.mul (smooth_linearPhase u), ?_, ?_⟩
  · intro y hy
    apply hρ.support
    exact left_ne_zero_of_mul hy
  intro k hkm y
  refine (norm_iteratedFDeriv_mul_le hρ.smooth (smooth_linearPhase u) y
    (n := k) (by exact_mod_cast le_top)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * (K * (1 + ‖u‖) ^ (m + 2)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      gcongr
      · exact hρ.bound i (hik.trans hkm) y
      · exact hk u y (k - i) ((Nat.sub_le k i).trans hkm)
    _ = 2 ^ k * K * B * (1 + ‖u‖) ^ (m + 2) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        show ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k by
          exact_mod_cast Nat.sum_range_choose k]
      ring
    _ ≤ _ := by gcongr; norm_num

/-- Rescaled angular phases on caps, with a constant independent of their centres,
radii and modulations. The aperture affects the linear change of variables only. -/
theorem capPhase_L3 (hm : 3 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ →
    ∀ (ν : E), ‖ν‖ = 1 → ∀ (ρ : E → ℂ) (B : ℝ), CapProfile ρ B →
    ∀ (u : E) (g : E → ℂ), Integrable g →
    eLpNorm (𝓕⁻ (fun ξ => capPhase δ ν ρ u ξ * g ξ)) 3 volume ≤
      ENNReal.ofReal (C * B * (1 + ‖u‖) ^ (m / 2 + 1)) * eLpNorm (𝓕⁻ g) 3 volume := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨K, hK, hk⟩ := exists_capPhase_deriv_bound (m := m)
  have hC : 0 < capLqConst hm1 12 * K := by
    have h1 := capMikhlin_pos hm1
    have h2 := truncA_pos (m := m)
    have h3 := mikhlinConst_pos (m := m) (p := 12) (by norm_num)
    unfold capLqConst
    positivity
  refine ⟨(capLqConst hm1 12 * K) ^ capTheta 12, by positivity,
    fun δ hδ ν hν ρ B hρ u g hg => ?_⟩
  rcases hρ.nonneg.eq_or_lt with hB | hB
  · have hzero (y : E) : ρ y = 0 := norm_le_zero_iff.1 ((hρ.norm_le y).trans hB.ge)
    have hzero' : (fun ξ => capPhase δ ν ρ u ξ * g ξ) = 0 := by
      funext ξ
      simp [capPhase, capSym, hzero]
    have h0 : 𝓕⁻ (0 : E → ℂ) = 0 := by
      funext x
      simp [Real.fourierInv_eq]
    rw [hzero', h0, eLpNorm_zero]
    exact bot_le
  obtain ⟨R, hR⟩ := exists_isometry_e0 hm1 ν hν
  have hρu := hk hρ u
  have : Nontrivial E := ⟨⟨0, ν, fun h => by
    have := congrArg norm h; rw [norm_zero, hν] at this; exact zero_ne_one this⟩⟩
  refine fourierInv_phase_L3 hm (capTruncS hδ ν hρu R) hB hC
    (X := 1 + ‖u‖) (by simp) (fun n ξ => ?_) (fun n f => ?_) ?_ hg
  · refine (norm_capTrunc_le hδ ν _ R n ξ).trans ?_
    simp only [capSym]
    split
    · rw [norm_mul, Circle.norm_coe, mul_one]
      exact hρ.norm_le _
    · rw [norm_zero]
      exact hB.le
  · have h := eLpNorm_symbolOp_capTrunc_le hm1 hδ (by positivity) hρu R hR n
      (p := 12) (by norm_num) f
    rw [show capLqConst hm1 12 * (K * B * (1 + ‖u‖) ^ (m + 2)) =
      capLqConst hm1 12 * K * B * (1 + ‖u‖) ^ (m + 2) by ring] at h
    exact h
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have hT : capRescale hδ R ξ ≠ 0 := fun h => hξ ((capRescale hδ R).map_eq_zero_iff.1 h)
    have h := (tendsto_truncSym (m := m) hT).const_mul (capPhase δ ν ρ u ξ)
    rw [mul_one] at h
    exact h

/-- Lemma 18 on the inverse Fourier transform of integrable data at the exponent three. -/
theorem capSym_fourierInv_L3 (hm : 3 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ →
    ∀ (ν : E), ‖ν‖ = 1 → ∀ (ρ : E → ℂ) (B : ℝ), CapProfile ρ B →
    ∀ g : E → ℂ, Integrable g →
    eLpNorm (𝓕⁻ (fun ξ => capSym δ ν ρ ξ * g ξ)) 3 volume ≤
      ENNReal.ofReal (C * B) * eLpNorm (𝓕⁻ g) 3 volume := by
  obtain ⟨C, hC, h⟩ := capPhase_L3 hm
  refine ⟨C, hC, fun δ hδ ν hν ρ B hρ g hg => ?_⟩
  simpa [capPhase] using h δ hδ ν hν ρ B hρ 0 g hg

lemma contDiffOn_phaseDirection :
    ContDiffOn ℝ ∞ (fun ξ : E => ‖ξ‖⁻¹ • ξ) {0}ᶜ := by
  intro ξ hξ
  have hn : ContDiffAt ℝ ∞ (fun ξ : E => ‖ξ‖) ξ :=
    contDiffAt_id.norm ℝ hξ
  exact ((hn.inv (norm_ne_zero_iff.2 hξ)).smul contDiffAt_id).contDiffWithinAt

/-- Derivative bounds for the direction map on the unit sphere. -/
lemma exists_phaseDirection_bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ m + 2 →
    ∀ η : E, ‖η‖ = 1 →
      ‖iteratedFDerivWithin ℝ i (fun ξ : E => ‖ξ‖⁻¹ • ξ) {0}ᶜ η‖ ≤ D ^ i := by
  have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hS : sphere (0 : E) 1 ⊆ {0}ᶜ := by
    intro η hη
    simp only [mem_sphere_iff_norm, sub_zero] at hη
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl; simp at hη
  have hb : ∀ i : ℕ, ∃ C, ∀ η ∈ sphere (0 : E) 1,
      ‖iteratedFDerivWithin ℝ i (fun ξ : E => ‖ξ‖⁻¹ • ξ) {0}ᶜ η‖ ≤ C := fun i =>
    (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
      ((contDiffOn_phaseDirection.continuousOn_iteratedFDerivWithin (m := i)
        (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hS)
  choose C hC using hb
  set D := 1 + ∑ i ∈ Finset.range (m + 3), |C i|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨D, hD, fun i hi1 hi2 η hη => ?_⟩
  have hsi := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (show i < m + 3 by omega))
  exact (hC i η (by simp [mem_sphere_iff_norm, hη])).trans ((le_abs_self _).trans
    ((hsi.trans (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ hD (by omega))))

/-- Faà di Bruno at unit frequency, followed by homogeneity, yields a Mikhlin bound
polynomial in the modulation. -/
lemma exists_angularPhase_Mikhlin : ∃ K : ℝ, 0 < K ∧ ∀ u : E,
    MikhlinSymbol (angularPhase u) (m + 2) (K * (1 + ‖u‖) ^ (m + 2)) := by
  obtain ⟨C, hC, hc⟩ := exists_phase_deriv_bound (m := m)
  obtain ⟨D, hD, hd⟩ := exists_phaseDirection_bound (m := m)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(m + 2).factorial * C * D ^ (m + 2), by positivity, fun u => ?_⟩
  have hsm : ContDiffOn ℝ ∞ (angularPhase u) {0}ᶜ :=
    (smooth_linearPhase u).comp_contDiffOn contDiffOn_phaseDirection
  refine ⟨by positivity, hsm, fun k hk ξ hξ => ?_⟩
  have hhom (c : ℝ) (hc : 0 < c) (η : E) (_ : η ≠ 0) :
      angularPhase u (c • η) = ((c ^ (0 : ℝ) : ℝ) : ℂ) * angularPhase u η := by
    rw [Real.rpow_zero, Complex.ofReal_one, one_mul, angularPhase, angularPhase, norm_smul,
      Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  rw [norm_iteratedFDeriv_homogeneous hsm hhom k hξ, Real.rpow_zero, one_mul]
  set η := ‖ξ‖⁻¹ • ξ
  have hη : ‖η‖ = 1 := by
    unfold η
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hηU : η ∈ ({0}ᶜ : Set E) := norm_ne_zero_iff.1 (by rw [hη]; exact one_ne_zero)
  rw [← iteratedFDerivWithin_of_isOpen k hU hηU]
  have hfdb := norm_iteratedFDerivWithin_comp_le
    (g := fun y : E => (𝐞 (-⟪u, y⟫) : ℂ)) (f := fun ξ : E => ‖ξ‖⁻¹ • ξ) (n := k)
    (s := {0}ᶜ) (t := univ) (x := η) (N := ∞) (smooth_linearPhase u).contDiffOn
    contDiffOn_phaseDirection (by exact_mod_cast le_top) uniqueDiffOn_univ hU.uniqueDiffOn
    (mapsTo_univ _ _) hηU (C := C * (1 + ‖u‖) ^ (m + 2)) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hc u _ i (hi.trans hk))
    (fun i hi1 hi2 => hd i hi1 (hi2.trans hk) η hη)
  refine hfdb.trans ?_
  have hf : (k.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  calc
    _ ≤ ((m + 2).factorial : ℝ) * (C * (1 + ‖u‖) ^ (m + 2)) * D ^ (m + 2) := by gcongr
    _ = _ := by ring

/-- The global angular multiplier with the manuscript's modulation loss. The Fourier
input only needs to be integrable, so the estimate can follow preceding multipliers. -/
theorem angularPhase_L3 (hm : 3 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, ∀ g : E → ℂ,
    Integrable g → eLpNorm (𝓕⁻ (fun ξ => angularPhase u ξ * g ξ)) 3 volume ≤
      ENNReal.ofReal (C * (1 + ‖u‖) ^ (m / 2 + 1)) * eLpNorm (𝓕⁻ g) 3 volume := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨K, hK, hk⟩ := exists_angularPhase_Mikhlin (m := m)
  have h1 := truncA_pos (m := m)
  have h2 := mikhlinConst_pos (m := m) (p := 12) (by norm_num)
  let C := mikhlinConst m 12 * (2 ^ (m + 2) * (K * truncA m))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C ^ capTheta 12, by positivity, fun u g hg => ?_⟩
  let σ := fun (n : ℕ) (ξ : E) => angularPhase u ξ * truncSym n ξ
  have hσ (n : ℕ) := (hk u).mul (mikhlinSymbol_truncSym (m := m) n)
  have hcomp (n : ℕ) : HasCompactSupport (σ n) :=
    (hasCompactSupport_truncSym (m := m) n).mul_left (f := angularPhase u)
  have hsm (n : ℕ) : ContDiff ℝ ∞ (σ n) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hU : {y : E | ‖y‖ < ((2 : ℝ) ^ n)⁻¹} ∈ 𝓝 (0 : E) := by
        apply (isOpen_lt continuous_norm continuous_const).mem_nhds
        simp only [mem_ofPred_eq, norm_zero]
        positivity
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hU] with y hy
      exact (congrArg (angularPhase u y * ·) (truncSym_eq_zero_of_lt n hy)).trans (mul_zero _)
    · exact (hσ n).smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)
  let χ : ℕ → 𝓢(E, ℂ) := fun n => (hcomp n).toSchwartzMap (hsm n)
  have : Nontrivial E := ⟨⟨0, e0 hm1, fun h => by
    have := congrArg norm h; rw [norm_zero, norm_e0] at this; exact zero_ne_one this⟩⟩
  rw [← mul_one (C ^ capTheta 12)]
  refine fourierInv_phase_L3 hm χ one_pos hC (X := 1 + ‖u‖) (by simp)
    (fun n ξ => ?_) (fun n f => ?_) ?_ hg
  · change ‖angularPhase u ξ * truncSym n ξ‖ ≤ 1
    rw [angularPhase, norm_mul, Circle.norm_coe, one_mul]
    exact norm_truncSym_le n ξ
  · have h := mikhlin_multiplier_Lp hm1 (by positivity) (hσ n) (p := 12) (by norm_num) f
    change eLpNorm (symbolOp (σ n) f) _ _ ≤ _
    refine h.trans (le_of_eq ?_)
    congr 2
    unfold C
    ring
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have h := (tendsto_truncSym (m := m) hξ).const_mul (angularPhase u ξ)
    rw [mul_one] at h
    exact h

end VacuumTransport
