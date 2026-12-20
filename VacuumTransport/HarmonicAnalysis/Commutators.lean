module

public import VacuumTransport.HarmonicAnalysis.LittlewoodPaley
public import VacuumTransport.LpAndDiagonalCollar.LpEstimates

/-!
# Commutator estimates and the high-frequency inverse derivative (Props. 16 and 28)

* **Lipschitz commutators** (`kcomm`, `momentKer`, `eLpNorm_kcomm_le`): for an integrable kernel
  `K` with integrable first moment `K♯(z) = |z||K(z)|`, a bounded `L`-Lipschitz multiplier `a` and
  `f ∈ L^p`, `1 ≤ p`, the commutator `[a, K∗]f = a (K ∗ f) − K ∗ (af)` satisfies
  `‖[a, K∗]f‖_p ≤ L ‖K♯‖₁ ‖f‖_p` (kernel mean value `|a(x) − a(y)| ≤ L|x − y|` and Young).
* **Dyadic commutators** (`eLpNorm_momentKer_dyKernel_le`, `eLpNorm_kcomm_dyKernel_le`,
  `eLpNorm_commutator_lpDelta_le`): for a Mikhlin symbol `σ` (bounds up to order `m + 2`), the
  `j`-th dyadic kernel has `‖K_j♯‖₁ ≤ C(m) A 2^{−j}`, hence
  `‖[a, σ_j(D)]f‖_p ≤ C(m) A ‖∇a‖_∞ 2^{−j} ‖f‖_p`; in particular `‖[a, Δ_j]f‖_p ≤ C 2^{−j}L‖f‖_p`.
* **The high-frequency inverse derivative of Prop. 16** (`invKer`, `dyKernel_invSym_eq`,
  `eLpNorm_kconv_highInvKer_le`, `M12_X1_highFreq`): the pieces `ψ(2^{−k}D)Λ⁻¹` have kernels
  `2^{−k} 2^{km} κ(2^k x)` with `κ = 𝓕⁻¹(ψ/|·|)` Schwartz, so every partial sum of
  `X₁ = Σ_{k ≥ j₀} ψ(2^{−k}D)Λ⁻¹F` obeys `‖X₁‖_s ≤ 2‖κ‖₁ 2^{−j₀}‖F‖_s`; this discharges the
  hypothesis `‖X₁‖_{p/2} ≤ C₁ 2^{−j₀}` of `M12_X1_interp`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap

noncomputable section

namespace VacuumTransport

section Commutators

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The commutator `[a, K∗]f = a (K ∗ f) − K ∗ (af)`. -/
def kcomm (K a f : E → ℂ) : E → ℂ := fun x => a x * kconv K f x - kconv K (fun y => a y * f y) x

/-- The first-moment kernel `K♯(z) = |z| |K(z)|`. -/
def momentKer (K : E → ℂ) : E → ℂ := fun z => ((‖z‖ * ‖K z‖ : ℝ) : ℂ)

lemma aestronglyMeasurable_momentKer {K : E → ℂ} (hK : AEStronglyMeasurable K volume) :
    AEStronglyMeasurable (momentKer K) volume :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable
    (continuous_norm.aestronglyMeasurable.mul hK.norm)

lemma convExists_iff (h K : E → ℂ) (x : E) :
    ConvolutionExistsAt h K x (ContinuousLinearMap.mul ℂ ℂ) volume
      ↔ Integrable (fun y => h y * K (x - y)) volume := by
  simp [ConvolutionExistsAt]

lemma kcomm_eq_integral {K a f : E → ℂ} {x : E} (h1 : Integrable (fun y => f y * K (x - y)) volume)
    (h2 : Integrable (fun y => (a y * f y) * K (x - y)) volume) :
    kcomm K a f x = ∫ y, (a x - a y) * (K (x - y) * f y) := by
  have h1' : Integrable (fun y => a x * (K (x - y) * f y)) volume :=
    (h1.congr (Eventually.of_forall fun y => mul_comm _ _)).const_mul (a x)
  have h2' : Integrable (fun y => K (x - y) * (a y * f y)) volume :=
    h2.congr (Eventually.of_forall fun y => mul_comm _ _)
  rw [kcomm, kconv_apply, kconv_apply, ← integral_const_mul, ← integral_sub h1' h2']
  congr 1; funext y; ring

/-- **Kernel mean value**: `|[a, K∗]f(x)| ≤ L (K♯ ∗ |f|)(x)` wherever the integrals converge. -/
lemma norm_kcomm_le {K a f : E → ℂ} {L : ℝ≥0} (ha : LipschitzWith L a) {x : E}
    (h1 : Integrable (fun y => f y * K (x - y)) volume)
    (h2 : Integrable (fun y => (a y * f y) * K (x - y)) volume)
    (h3 : Integrable (fun y => (‖f y‖ : ℂ) * momentKer K (x - y)) volume) :
    ‖kcomm K a f x‖ ≤ L * ‖kconv (momentKer K) (fun y => (‖f y‖ : ℂ)) x‖ := by
  rw [kcomm_eq_integral h1 h2]
  have hfun : (fun y => momentKer K (x - y) * (‖f y‖ : ℂ))
      = fun y => (((‖x - y‖ * ‖K (x - y)‖ * ‖f y‖ : ℝ)) : ℂ) := by
    funext y; simp only [momentKer]; push_cast; ring
  have hval : kconv (momentKer K) (fun y => (‖f y‖ : ℂ)) x
      = ((∫ y, ‖x - y‖ * ‖K (x - y)‖ * ‖f y‖ : ℝ) : ℂ) := by
    rw [kconv_apply, hfun, integral_complex_ofReal]
  have hint : Integrable (fun y => ‖x - y‖ * ‖K (x - y)‖ * ‖f y‖) volume := by
    refine h3.norm.congr (Eventually.of_forall fun y => ?_)
    simp only [momentKer, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    ring
  have hnn : 0 ≤ ∫ y, ‖x - y‖ * ‖K (x - y)‖ * ‖f y‖ :=
    integral_nonneg fun y => by positivity
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun y => norm_nonneg _) (hint.const_mul _)
    (Eventually.of_forall fun y => ?_))
  have hl : ‖a x - a y‖ ≤ L * ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact ha.dist_le_mul x y
  simp only [norm_mul]
  calc ‖a x - a y‖ * (‖K (x - y)‖ * ‖f y‖) ≤ L * ‖x - y‖ * (‖K (x - y)‖ * ‖f y‖) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
    _ = L * (‖x - y‖ * ‖K (x - y)‖ * ‖f y‖) := by ring

/-- **The Lipschitz commutator estimate**: `‖[a, K∗]f‖_p ≤ L ‖K♯‖₁ ‖f‖_p`. -/
theorem eLpNorm_kcomm_le {K a f : E → ℂ} (hK : Integrable K volume)
    (hKm : Integrable (momentKer K) volume) {L : ℝ≥0} (ha : LipschitzWith L a) {M : ℝ}
    (haB : ∀ x, ‖a x‖ ≤ M) {P : ℝ} (hP : 1 ≤ P) (hf : MemLp f (ENNReal.ofReal P) volume) :
    eLpNorm (kcomm K a f) (ENNReal.ofReal P) volume
      ≤ L * eLpNorm (momentKer K) 1 volume * eLpNorm f (ENNReal.ofReal P) volume := by
  have hfm := hf.aestronglyMeasurable
  have ham : AEStronglyMeasurable (fun y => a y * f y) volume :=
    ha.continuous.aestronglyMeasurable.mul hfm
  have haf : MemLp (fun y => a y * f y) (ENNReal.ofReal P) volume :=
    hf.of_le_mul ham (Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (haB y) (norm_nonneg _))
  have hnm : AEStronglyMeasurable (fun y => (‖f y‖ : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hfm.norm
  have hfn : MemLp (fun y => (‖f y‖ : ℂ)) (ENNReal.ofReal P) volume :=
    hf.of_le_mul (c := 1) hnm (Eventually.of_forall fun y => by simp)
  have g1 := convGood_of_memLp hK hP hf
  have g2 := convGood_of_memLp hK hP haf
  have g3 := convGood_of_memLp hKm hP hfn
  have hae : ∀ᵐ x, ‖kcomm K a f x‖ ≤ (L : ℝ) * ‖kconv (momentKer K) (fun y => (‖f y‖ : ℂ)) x‖ := by
    filter_upwards [g1, g2, g3] with x h1 h2 h3
    exact norm_kcomm_le ha ((convExists_iff _ _ x).1 h1) ((convExists_iff _ _ x).1 h2)
      ((convExists_iff _ _ x).1 h3)
  have hcm : AEStronglyMeasurable (kcomm K a f) volume :=
    (ha.continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_kconv hK.aestronglyMeasurable hfm)).sub
      (aestronglyMeasurable_kconv hK.aestronglyMeasurable ham)
  have hY := eLpNorm_kconv_le hKm hnm (p := ENNReal.ofReal P) (by simpa using hP)
  have hnorm : eLpNorm (fun y => (‖f y‖ : ℂ)) (ENNReal.ofReal P) volume
      = eLpNorm f (ENNReal.ofReal P) volume :=
    eLpNorm_congr_norm_ae hnm hfm (Eventually.of_forall fun y => by simp)
  calc eLpNorm (kcomm K a f) (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal L * eLpNorm (kconv (momentKer K) fun y => (‖f y‖ : ℂ))
          (ENNReal.ofReal P) volume := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hcm hae _
    _ ≤ ENNReal.ofReal L * (eLpNorm (momentKer K) 1 volume
          * eLpNorm (fun y => (‖f y‖ : ℂ)) (ENNReal.ofReal P) volume) := by gcongr
    _ = L * eLpNorm (momentKer K) 1 volume * eLpNorm f (ENNReal.ofReal P) volume := by
      rw [hnorm, ENNReal.ofReal_coe_nnreal, mul_assoc]

/-! ### Dyadic kernels -/

/-- The constant `C(m)` of the dyadic commutator bound. -/
def commConst (m : ℕ) : ℝ :=
  dyKernelConst m (m + 2) 0 * ∫ w : EuclideanSpace ℝ (Fin m), (1 + ‖w‖) ^ (-((m : ℝ) + 1))

lemma integrable_one_add_norm_m :
    Integrable (fun w : E => (1 + ‖w‖) ^ (-((m : ℝ) + 1))) volume :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)

lemma commConst_nonneg : 0 ≤ commConst m :=
  mul_nonneg (dyKernelConst_nonneg (m := m) _ _) (integral_nonneg fun w => by positivity)

lemma integrable_dyKernel {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ) :
    Integrable (dyKernel σ j) volume := by
  have hEq : dyKernel σ j = dyKernelSum σ {j} 1 := by funext x; simp [dyKernelSum]
  rw [hEq]; exact integrable_dyKernelSum hσ _ _

/-- The dyadic majorant `2^{−j} 2^{jm} (1 + 2^j|z|)^{−(m+1)}`. -/
def dyMajor (j : ℤ) (z : E) : ℝ :=
  (2 : ℝ) ^ (-j) * (((2 : ℝ) ^ j) ^ m * (1 + ‖(2 : ℝ) ^ j • z‖) ^ (-((m : ℝ) + 1)))

lemma integral_dyMajor (j : ℤ) :
    ∫ z, dyMajor (m := m) j z = (2 : ℝ) ^ (-j) * ∫ w : E, (1 + ‖w‖) ^ (-((m : ℝ) + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hc := Measure.integral_comp_smul (volume : Measure E)
    (fun w : E => (1 + ‖w‖) ^ (-((m : ℝ) + 1))) ((2 : ℝ) ^ j)
  simp only [dyMajor]
  rw [integral_const_mul, integral_const_mul, hc, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), ← mul_assoc (((2 : ℝ) ^ j) ^ m), mul_inv_cancel₀ (by positivity),
    one_mul]

lemma integrable_dyMajor (j : ℤ) : Integrable (dyMajor (m := m) j) volume :=
  ((integrable_one_add_norm_m.comp_smul (zpow_ne_zero j two_ne_zero)).const_mul _).const_mul _

lemma norm_momentKer_dyKernel_le {σ : E → ℂ} {A : ℝ} (hσ : MikhlinSymbol σ (m + 2) A) (j : ℤ)
    (z : E) : ‖momentKer (dyKernel σ j) z‖
      ≤ dyKernelConst m (m + 2) 0 * A * dyMajor j z := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hA := hσ.nonneg
  have hC := dyKernelConst_nonneg (m := m) (m + 2) 0
  have hK := norm_dyKernel_le hσ j z
  have hu : 0 < 1 + 2 ^ j * ‖z‖ := by positivity
  simp only [momentKer, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ ‖z‖ * ‖dyKernel σ j z‖)]
  rw [dyMajor, norm_smul, Real.norm_of_nonneg h2.le, Real.rpow_neg hu.le,
    show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h2' : (2 : ℝ) ^ j ≠ 0 := h2.ne'
  calc ‖z‖ * ‖dyKernel σ j z‖
      ≤ ‖z‖ * (dyKernelConst m (m + 2) 0 * A * ((2 : ℝ) ^ j) ^ m / (1 + 2 ^ j * ‖z‖) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg z)
    _ = dyKernelConst m (m + 2) 0 * A * ((2 : ℝ) ^ (-j) * (((2 : ℝ) ^ j) ^ m
          * ((2 ^ j * ‖z‖) / (1 + 2 ^ j * ‖z‖)) * ((1 + 2 ^ j * ‖z‖) ^ (m + 1))⁻¹)) := by
        rw [zpow_neg]; field_simp; ring
    _ ≤ dyKernelConst m (m + 2) 0 * A * ((2 : ℝ) ^ (-j) * (((2 : ℝ) ^ j) ^ m
          * 1 * ((1 + 2 ^ j * ‖z‖) ^ (m + 1))⁻¹)) := by
        gcongr
        rw [div_le_one hu]; linarith
    _ = _ := by ring

/-- **`‖K_j♯‖₁ ≤ C(m) A 2^{−j}`** for the `j`-th dyadic kernel of a Mikhlin symbol. -/
theorem eLpNorm_momentKer_dyKernel_le {σ : E → ℂ} {A : ℝ} (hσ : MikhlinSymbol σ (m + 2) A)
    (j : ℤ) : Integrable (momentKer (dyKernel σ j)) volume ∧
      eLpNorm (momentKer (dyKernel σ j)) 1 volume
        ≤ ENNReal.ofReal (commConst m * A * (2 : ℝ) ^ (-j)) := by
  have hA := hσ.nonneg
  have hC := dyKernelConst_nonneg (m := m) (m + 2) 0
  have hmaj := (integrable_dyMajor (m := m) j).const_mul (dyKernelConst m (m + 2) 0 * A)
  have hmeas := aestronglyMeasurable_momentKer (integrable_dyKernel hσ j).aestronglyMeasurable
  have hint : Integrable (momentKer (dyKernel σ j)) volume :=
    hmaj.mono' hmeas (Eventually.of_forall fun z => norm_momentKer_dyKernel_le hσ j z)
  refine ⟨hint, ?_⟩
  have hnn : ∀ z, 0 ≤ dyKernelConst m (m + 2) 0 * A * dyMajor (m := m) j z := fun z => by
    unfold dyMajor; positivity
  calc eLpNorm (momentKer (dyKernel σ j)) 1 volume
      ≤ eLpNorm (fun z => dyKernelConst m (m + 2) 0 * A * dyMajor (m := m) j z) 1 volume :=
        eLpNorm_mono hmeas fun z => (norm_momentKer_dyKernel_le hσ j z).trans
          (le_of_eq (Real.norm_of_nonneg (hnn z)).symm)
    _ = ENNReal.ofReal (∫ z, ‖dyKernelConst m (m + 2) 0 * A * dyMajor (m := m) j z‖) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hmaj.aestronglyMeasurable,
          ofReal_integral_norm_eq_lintegral_eNorm hmaj]
    _ = ENNReal.ofReal (commConst m * A * (2 : ℝ) ^ (-j)) := by
        congr 1
        simp_rw [Real.norm_of_nonneg (hnn _)]
        rw [integral_const_mul, integral_dyMajor, commConst]; ring

/-- **The dyadic commutator estimate**: `‖[a, σ_j(D)]f‖_p ≤ C(m) A L 2^{−j} ‖f‖_p` for a bounded
`L`-Lipschitz `a` (so `L = ‖∇a‖_∞`), `f ∈ L^p`, `1 ≤ p`. -/
theorem eLpNorm_kcomm_dyKernel_le {σ : E → ℂ} {A : ℝ} (hσ : MikhlinSymbol σ (m + 2) A) (j : ℤ)
    {a : E → ℂ} {L : ℝ≥0} (ha : LipschitzWith L a) {M : ℝ} (haB : ∀ x, ‖a x‖ ≤ M) {P : ℝ}
    (hP : 1 ≤ P) {f : E → ℂ} (hf : MemLp f (ENNReal.ofReal P) volume) :
    eLpNorm (kcomm (dyKernel σ j) a f) (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal (commConst m * A * L * (2 : ℝ) ^ (-j))
        * eLpNorm f (ENNReal.ofReal P) volume := by
  obtain ⟨hint, hbd⟩ := eLpNorm_momentKer_dyKernel_le hσ j
  refine (eLpNorm_kcomm_le (integrable_dyKernel hσ j) hint ha haB hP hf).trans ?_
  have hA := hσ.nonneg
  have hc := commConst_nonneg (m := m)
  calc (L : ℝ≥0∞) * eLpNorm (momentKer (dyKernel σ j)) 1 volume
        * eLpNorm f (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal L * ENNReal.ofReal (commConst m * A * (2 : ℝ) ^ (-j))
        * eLpNorm f (ENNReal.ofReal P) volume := by
        rw [ENNReal.ofReal_coe_nnreal]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- **`[a, Δ_j]`**: `‖a Δ_j f − Δ_j(af)‖_p ≤ C(m) L 2^{−j} ‖f‖_p`. -/
theorem eLpNorm_commutator_lpDelta_le (j : ℤ) {a : E → ℂ} {L : ℝ≥0} (ha : LipschitzWith L a)
    {M : ℝ} (haB : ∀ x, ‖a x‖ ≤ M) {P : ℝ} (hP : 1 ≤ P) {f : E → ℂ}
    (hf : MemLp f (ENNReal.ofReal P) volume) :
    eLpNorm (fun x => a x * lpDelta j f x - lpDelta j (fun y => a y * f y) x)
        (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal (commConst m * L * (2 : ℝ) ^ (-j)) * eLpNorm f (ENNReal.ofReal P) volume := by
  have h := eLpNorm_kcomm_dyKernel_le (mikhlinSymbol_one (m + 2)) j ha haB hP hf
  rw [mul_one] at h
  exact h

/-! ### The high-frequency inverse derivative of Prop. 16 -/

/-- The symbol `|ξ|⁻¹` of `Λ⁻¹`. -/
def invSym (ξ : E) : ℂ := ((‖ξ‖⁻¹ : ℝ) : ℂ)

lemma contDiffOn_invSym : ContDiffOn ℝ ∞ (invSym (m := m)) {0}ᶜ := fun ξ hξ => by
  have hξ0 : ξ ≠ 0 := hξ
  have h : ContDiffAt ℝ ∞ (fun ξ : E => ‖ξ‖⁻¹) ξ :=
    (contDiffAt_norm ℝ hξ0).inv (norm_ne_zero_iff.2 hξ0)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h).contDiffWithinAt

lemma contDiff_dyPiece_of_smooth {σ : E → ℂ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) (j : ℤ) :
    ContDiff ℝ ∞ (dyPiece σ j) := by
  refine contDiff_iff_contDiffAt.2 fun η => ?_
  by_cases hη : ‖η‖ < 1 / 2
  · exact contDiffAt_const.congr_of_eventuallyEq (dyPiece_eventuallyEq_zero σ j hη)
  · have hη0 : η ≠ 0 := by
      intro h; rw [h, norm_zero] at hη; norm_num at hη
    exact contDiff_lpPsiC.contDiffAt.mul ((contDiffOn_comp_smul hσ
      (zpow_ne_zero j two_ne_zero)).contDiffAt (isOpen_compl_singleton.mem_nhds hη0))

/-- The profile `ψ(η)/|η|`, a Schwartz function. -/
def invProfileS : 𝓢(E, ℂ) :=
  (hasCompactSupport_of_support_subset_closedBall (support_dyPiece invSym 0)).toSchwartzMap
    (contDiff_dyPiece_of_smooth contDiffOn_invSym 0)

lemma invProfileS_apply (η : E) : invProfileS η = dyPiece invSym 0 η := rfl

/-- `‖κ‖₁` for `κ = 𝓕⁻¹(ψ/|·|)`. -/
def invL1 (m : ℕ) : ℝ := ∫ w : EuclideanSpace ℝ (Fin m), ‖𝓕⁻ (invProfileS (m := m)) w‖

lemma invL1_nonneg : 0 ≤ invL1 m := integral_nonneg fun _ => norm_nonneg _

/-- The kernel `2^{−k} 2^{km} κ(2^k x)` of `ψ(2^{−k}D)Λ⁻¹`. -/
def invKer (k : ℤ) (x : E) : ℂ :=
  ((2 : ℝ) ^ (-k) * ((2 : ℝ) ^ k) ^ m : ℝ) • 𝓕⁻ (invProfileS (m := m)) ((2 : ℝ) ^ k • x)

lemma fourierInv_const_smul (c : ℂ) (g : E → ℂ) : 𝓕⁻ (fun η => c * g η) = fun x => c * 𝓕⁻ g x := by
  funext x
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
  congr 1; funext η
  simp only [Circle.smul_def, smul_eq_mul]; ring

/-- **`invKer k` is the kernel of `ψ(2^{−k}D)Λ⁻¹`**: it is the dyadic kernel of the symbol
`|ξ|⁻¹`, i.e. `𝓕⁻¹(ψ(2^{−k}ξ)|ξ|⁻¹)`. -/
theorem dyKernel_invSym_eq (k : ℤ) : dyKernel (invSym (m := m)) k = invKer k := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hpiece : dyPiece (invSym (m := m)) k = fun η => (((2 : ℝ) ^ (-k) : ℝ) : ℂ) * invProfileS η := by
    funext η
    rw [invProfileS_apply, dyPiece, dyPiece, invSym, invSym, zpow_zero, one_smul, norm_smul,
      Real.norm_of_nonneg h2.le, mul_inv, zpow_neg]
    push_cast; ring
  funext x
  rw [dyKernel_eq, hpiece, fourierInv_const_smul, invKer, SchwartzMap.fourierInv_coe]
  simp only [Complex.real_smul]
  push_cast; ring

lemma integrable_fourierInv_invProfileS :
    Integrable (fun w : E => 𝓕⁻ (invProfileS (m := m)) w) volume := by
  exact SchwartzMap.integrable _

lemma integral_norm_invKer (k : ℤ) :
    Integrable (invKer (m := m) k) volume ∧
      ∫ x, ‖invKer (m := m) k x‖ = (2 : ℝ) ^ (-k) * invL1 m := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hI := integrable_fourierInv_invProfileS (m := m)
  refine ⟨(hI.comp_smul h2.ne').smul ((2 : ℝ) ^ (-k) * ((2 : ℝ) ^ k) ^ m), ?_⟩
  simp only [invKer, norm_smul, Real.norm_of_nonneg (by positivity :
    (0 : ℝ) ≤ 2 ^ (-k) * (2 ^ k) ^ m)]
  rw [integral_const_mul, Measure.integral_comp_smul (volume : Measure E)
    (fun w => ‖𝓕⁻ (invProfileS (m := m)) w‖), finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity), invL1, mul_assoc, ← mul_assoc (((2 : ℝ) ^ k) ^ m),
    mul_inv_cancel₀ (by positivity), one_mul]

lemma eLpNorm_invKer_le (k : ℤ) :
    eLpNorm (invKer (m := m) k) 1 volume = ENNReal.ofReal ((2 : ℝ) ^ (-k) * invL1 m) := by
  obtain ⟨hI, hval⟩ := integral_norm_invKer (m := m) k
  rw [eLpNorm_one_eq_lintegral_eNorm hI.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hI, hval]

/-- The partial sums `Σ_{k = j₀}^{j₀+n−1} ψ(2^{−k}D)Λ⁻¹` of `(1 − S_{j₀})Λ⁻¹`. -/
def highInvKer (j₀ : ℤ) (n : ℕ) : E → ℂ := ∑ k ∈ Finset.range n, invKer (j₀ + k)

lemma sum_geom_le_two (j₀ : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ (-(j₀ + k)) ≤ 2 * (2 : ℝ) ^ (-j₀) := by
  have h : ∀ k : ℕ, (2 : ℝ) ^ (-(j₀ + k)) = (2 : ℝ) ^ (-j₀) * (1 / 2) ^ k := fun k => by
    rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg (2 : ℝ) (k : ℤ), zpow_natCast, one_div, inv_pow]
  simp_rw [h, ← Finset.mul_sum]
  rw [mul_comm 2]
  gcongr
  exact sum_geometric_two_le n

/-- **`‖(1 − S_{j₀})Λ⁻¹F‖_s ≤ 2‖κ‖₁ 2^{−j₀} ‖F‖_s`** for every partial sum, `1 ≤ s`. -/
theorem eLpNorm_kconv_highInvKer_le (j₀ : ℤ) (n : ℕ) {F : E → ℂ}
    (hF : AEStronglyMeasurable F volume) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    eLpNorm (kconv (highInvKer j₀ n) F) s volume
      ≤ ENNReal.ofReal (2 * invL1 m * (2 : ℝ) ^ (-j₀)) * eLpNorm F s volume := by
  have hI : Integrable (highInvKer (m := m) j₀ n) volume := by
    unfold highInvKer
    exact integrable_finsetSum' _ fun k _ => (integral_norm_invKer (j₀ + k)).1
  refine (eLpNorm_kconv_le hI hF hs).trans (mul_le_mul_left ?_ _)
  calc eLpNorm (highInvKer (m := m) j₀ n) 1 volume
      ≤ ∑ k ∈ Finset.range n, eLpNorm (invKer (m := m) (j₀ + k)) 1 volume :=
        eLpNorm_sum_le le_rfl
    _ = ∑ k ∈ Finset.range n, ENNReal.ofReal ((2 : ℝ) ^ (-(j₀ + k)) * invL1 m) := by
        simp_rw [eLpNorm_invKer_le]
    _ = ENNReal.ofReal (∑ k ∈ Finset.range n, (2 : ℝ) ^ (-(j₀ + k)) * invL1 m) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by have := invL1_nonneg (m := m); positivity).symm
    _ ≤ ENNReal.ofReal (2 * invL1 m * (2 : ℝ) ^ (-j₀)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        have := sum_geom_le_two j₀ n
        have := invL1_nonneg (m := m)
        nlinarith

/-- **Prop. M12, `X₁` discharged**: for `X₁ = Σ_{k = j₀}^{j₀+n−1} ψ(2^{−k}D)Λ⁻¹F` with
`‖F‖_{p/2} ≤ B` and `‖X₁‖_p ≤ M`, `3 < p < 6`, the hypothesis `‖X₁‖_{p/2} ≤ C₁ 2^{−j₀}` of
`M12_X1_interp` holds with `C₁ = 2‖κ‖₁ B`, whence `‖X₁‖₃ ≤ C₁^θ M^{1−θ} 2^{−j₀θ}`, `θ = p/3 − 1`. -/
theorem M12_X1_highFreq (j₀ : ℤ) (n : ℕ) {F : E → ℂ} (hF : AEStronglyMeasurable F volume)
    {p B M : ℝ} (hp3 : 3 < p) (hp6 : p < 6) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hFB : eLpNorm F (ENNReal.ofReal (p / 2)) volume ≤ ENNReal.ofReal B)
    (hX : eLpNorm (kconv (highInvKer j₀ n) F) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M) :
    eLpNorm (kconv (highInvKer j₀ n) F) 3 volume
      ≤ ENNReal.ofReal ((2 * invL1 m * B) ^ (p / 3 - 1) * M ^ (1 - (p / 3 - 1))
          * ((2 : ℝ) ^ (-j₀)) ^ (p / 3 - 1)) := by
  have hI : Integrable (highInvKer (m := m) j₀ n) volume := by
    unfold highInvKer
    exact integrable_finsetSum' _ fun k _ => (integral_norm_invKer (j₀ + k)).1
  have hκ := invL1_nonneg (m := m)
  refine M12_X1_interp (aestronglyMeasurable_kconv hI.aestronglyMeasurable hF) hp3 hp6
    (by positivity) hM (zpow_pos two_pos _).le ?_ hX
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  calc eLpNorm (kconv (highInvKer j₀ n) F) (ENNReal.ofReal (p / 2)) volume
      ≤ ENNReal.ofReal (2 * invL1 m * (2 : ℝ) ^ (-j₀)) * ENNReal.ofReal B := by
        refine (eLpNorm_kconv_highInvKer_le j₀ n hF h1).trans ?_
        gcongr
    _ = ENNReal.ofReal (2 * invL1 m * B * (2 : ℝ) ^ (-j₀)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

end Commutators

end VacuumTransport

end
