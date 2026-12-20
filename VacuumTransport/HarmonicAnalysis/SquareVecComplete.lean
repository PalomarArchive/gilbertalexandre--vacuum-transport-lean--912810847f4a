module

public import VacuumTransport.HarmonicAnalysis.FullBonyM7

/-!
# Lemmas `lem:vec` (all `1 < s < ∞`), `lem:sq` (translated, with converse), and `lem:maj`(4)

Section 2.2 of the manuscript: the analytic input of the general Bony proof of `(M7)`
(`BonyCommutatorComplete`).

* **Schwartz multipliers.** For a smooth compactly supported symbol `σ` (`IsCS σ`),
  `smult σ f = f ∗ 𝓕⁻σ` is the Schwartz function with `𝓕(σ(D) f) = σ 𝓕f` (`fourier_smult`);
  `fourier_mul_schwartz` is the product rule `𝓕(f g) = 𝓕f ∗ 𝓕g`, whence the support rules
  `FAnn.mul_FBall` and `exists_of_fourier_mul_ne_zero`. `Pj`/`Sj` are the Littlewood–Paley pieces
  `ψ(2^{-j}D)`, `ϑ(2^{-j}D)`.
* **Lemma `lem:vec`, countable families for every `1 < s < ∞`**
  (`vector_convolution_countable`). The new range `1 < s < 2`
  (`lintegral_sqFun_radial_le_low`) uses the explicit test family `h_k = G_k H^{s/2 - 1}`,
  `H = Σ_k G_k²`, `G_k = Ψ_k ∗ a_k`: `Σ_k ∫ G_k h_k = ∫ H^{s/2}` and `Σ_k h_k² = H^{s-1}`, so the
  Tonelli pairing, Cauchy–Schwarz, Hölder and the case `s' = s/(s-1) > 2` give
  `X ≤ K X^{1/s'}` for `X = ∫ H^{s/2}`, finite a priori by Jensen in the convolution and Young.
* **Translated Lemma `lem:sq`** (`translated_square_function_Lp`): for annular `χ` and any
  `a ∈ ℝ^m`, `‖(Σ_k |χ(2^{-k}D) f(· + 2^{-k}a)|²)^{1/2}‖_s ≤ C (1 + |a|)^{m+1} ‖f‖_s`, by dyadic
  reproduction, the translated kernel majorant, `lem:vec` and the Littlewood–Paley theorem.
* **Converse** (`converse_square_function_Lp`): `‖Σ_k g_k‖_s ≤ C ‖(Σ_k |g_k|²)^{1/2}‖_s` for
  `𝓕g_k` supported in `2^{k-3} ≤ |ξ| ≤ 2^{k+3}` (Parseval reproduction, Cauchy–Schwarz, duality).
* **Lemma `lem:maj`(4)** (`maj4_lowpass_bound`): `|𝒜₁ S_j v| ≤ C 2^j M v` for `a₁` smooth off `0`
  and homogeneous of degree one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

/-! ### Schwartz multipliers with compactly supported symbols -/

section SchwartzMultipliers

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Smooth compactly supported symbols. -/
structure IsCS (σ : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ σ
  cpt : HasCompactSupport σ

/-- A smooth compactly supported symbol as a Schwartz function. -/
def IsCS.toS {σ : E → ℂ} (h : IsCS σ) : 𝓢(E, ℂ) := h.cpt.toSchwartzMap h.smooth

@[simp] lemma IsCS.toS_apply {σ : E → ℂ} (h : IsCS σ) (ξ : E) : h.toS ξ = σ ξ := rfl

lemma IsCS.coe_toS {σ : E → ℂ} (h : IsCS σ) : ⇑h.toS = σ := rfl

/-- The dilation `σ(2^{-k} ·)` of a smooth compactly supported symbol. -/
lemma IsCS.dil {σ : E → ℂ} (h : IsCS σ) (k : ℤ) : IsCS (fun ξ => σ ((2 : ℝ) ^ (-k) • ξ)) :=
  ⟨h.smooth.comp (contDiff_const_smul _), h.cpt.comp_smul (zpow_ne_zero _ two_ne_zero)⟩

lemma IsCS.const_mul {σ : E → ℂ} (h : IsCS σ) (c : ℂ) : IsCS (fun ξ => c * σ ξ) :=
  ⟨contDiff_const.mul h.smooth, h.cpt.mul_left⟩

lemma IsCS.mul_left {σ τ : E → ℂ} (h : IsCS σ) (hτ : ContDiff ℝ ∞ τ) :
    IsCS (fun ξ => τ ξ * σ ξ) :=
  ⟨hτ.mul h.smooth, h.cpt.mul_left⟩

lemma IsCS.add {σ τ : E → ℂ} (h : IsCS σ) (h' : IsCS τ) : IsCS (fun ξ => σ ξ + τ ξ) :=
  ⟨h.smooth.add h'.smooth, h.cpt.add h'.cpt⟩

lemma IsCS.sub {σ τ : E → ℂ} (h : IsCS σ) (h' : IsCS τ) : IsCS (fun ξ => σ ξ - τ ξ) :=
  ⟨h.smooth.sub h'.smooth, h.cpt.sub h'.cpt⟩

/-- A symbol smooth off `0` times a smooth compactly supported symbol vanishing near `0`. -/
lemma IsCS.mul_of_vanish {σ τ : E → ℂ} (h : IsCS σ) (hτ : ContDiffOn ℝ ∞ τ {0}ᶜ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h0 : ∀ ξ : E, ‖ξ‖ < r₀ → σ ξ = 0) : IsCS (fun ξ => τ ξ * σ ξ) := by
  refine ⟨?_, h.cpt.mul_left⟩
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : η = 0
  · have hev : (fun ξ => τ ξ * σ ξ) =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
      filter_upwards [ball_mem_nhds η hr₀] with ξ hξ
      rw [hη, mem_ball, dist_zero_right] at hξ
      simp [h0 ξ hξ]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (hτ.contDiffAt (isOpen_compl_singleton.mem_nhds hη)).mul h.smooth.contDiffAt

lemma IsCS.exists_support_subset {σ : E → ℂ} (h : IsCS σ) :
    ∃ R, 0 ≤ R ∧ Function.support σ ⊆ closedBall 0 R := by
  obtain ⟨R, hR⟩ := h.cpt.isCompact.isBounded.subset_closedBall 0
  exact ⟨max R 0, le_max_right _ _, (subset_tsupport σ).trans (hR.trans
    (closedBall_subset_closedBall (le_max_left _ _)))⟩

/-- The multiplier `σ(D) f = f ∗ 𝓕⁻σ` with a Schwartz symbol, as a Schwartz function. -/
def smult (σ f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (𝓕⁻ σ)

lemma smult_eq_kconv (σ f : 𝓢(E, ℂ)) : ⇑(smult σ f) = kconv (𝓕⁻ ⇑σ) ⇑f := by
  rw [← SchwartzMap.fourierInv_coe, kconv_schwartz_eq]; rfl

lemma fourier_smult (σ f : 𝓢(E, ℂ)) (ξ : E) : 𝓕 (⇑(smult σ f)) ξ = σ ξ * 𝓕 (⇑f) ξ := by
  rw [← SchwartzMap.fourier_coe, smult, fourier_kconv_schwartz,
    ← SchwartzMap.fourier_coe (𝓕⁻ σ), FourierTransform.fourier_fourierInv_eq, mul_comm]

/-- Schwartz functions with the same Fourier transform are equal. -/
lemma schwartz_eq_of_fourier {f g : 𝓢(E, ℂ)} (h : ∀ ξ, 𝓕 (⇑f) ξ = 𝓕 (⇑g) ξ) : f = g := by
  ext x
  rw [← congrFun (fourierInv_fourier_schwartz f) x, ← congrFun (fourierInv_fourier_schwartz g) x,
    funext h]

lemma fourier_coe_sum {ι : Type*} (s : Finset ι) (g : ι → 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(∑ i ∈ s, g i)) ξ = ∑ i ∈ s, 𝓕 (⇑(g i)) ξ := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_sum, schwartz_sum_apply]
  rfl

lemma fourier_coe_sub (f g : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(f - g)) ξ = 𝓕 (⇑f) ξ - 𝓕 (⇑g) ξ := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_sub]; rfl

lemma fourier_coe_add (f g : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(f + g)) ξ = 𝓕 (⇑f) ξ + 𝓕 (⇑g) ξ := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_add]; rfl

lemma smult_smult (σ τ f : 𝓢(E, ℂ)) {ρ : 𝓢(E, ℂ)} (hρ : ∀ ξ, ρ ξ = σ ξ * τ ξ) :
    smult σ (smult τ f) = smult ρ f :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_smult, fourier_smult, fourier_smult, hρ]; ring

lemma smult_congr {σ τ f : 𝓢(E, ℂ)} (h : ∀ ξ, 𝓕 (⇑f) ξ ≠ 0 → σ ξ = τ ξ) :
    smult σ f = smult τ f :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_smult, fourier_smult]
    by_cases hξ : 𝓕 (⇑f) ξ = 0
    · rw [hξ, mul_zero, mul_zero]
    · rw [h ξ hξ]

lemma smult_eq_self {σ f : 𝓢(E, ℂ)} (h : ∀ ξ, 𝓕 (⇑f) ξ ≠ 0 → σ ξ = 1) : smult σ f = f :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_smult]
    by_cases hξ : 𝓕 (⇑f) ξ = 0
    · rw [hξ, mul_zero]
    · rw [h ξ hξ, one_mul]

lemma smult_eq_zero {σ f : 𝓢(E, ℂ)} (h : ∀ ξ, 𝓕 (⇑f) ξ ≠ 0 → σ ξ = 0) : smult σ f = 0 := by
  ext x
  have h0 : 𝓕 (⇑(smult σ f)) = fun _ => (0 : ℂ) := funext fun ξ => by
    rw [fourier_smult]
    by_cases hξ : 𝓕 (⇑f) ξ = 0
    · rw [hξ, mul_zero]
    · rw [h ξ hξ, zero_mul]
  rw [← congrFun (fourierInv_fourier_schwartz (smult σ f)) x, h0]
  simp [Real.fourierInv_eq]

lemma smult_sum {ι : Type*} (s : Finset ι) (σ : 𝓢(E, ℂ)) (g : ι → 𝓢(E, ℂ)) :
    smult σ (∑ i ∈ s, g i) = ∑ i ∈ s, smult σ (g i) := by
  simp [smult, map_sum]

lemma smult_sub (σ f g : 𝓢(E, ℂ)) : smult σ (f - g) = smult σ f - smult σ g := by
  simp [smult, map_sub]

/-- The symbol `σ` is recovered at the Schwartz level: `σ(D)f = 𝓕⁻(σ 𝓕f)`. -/
lemma smult_eq_symbolOp (σ f : 𝓢(E, ℂ)) : ⇑(smult σ f) = symbolOp ⇑σ ⇑f := by
  rw [← fourierInv_fourier_schwartz (smult σ f), symbolOp]
  congr 1; funext ξ; rw [fourier_smult]

/-- **Kernel majorants**: if `‖K‖ ≤ ψ` then `‖K ∗ f‖ ≤ ψ ∗ ‖f‖` pointwise. -/
lemma enorm_kconv_le_convMaj {K : E → ℂ} {ψ : E → ℝ} (hK : ∀ z, ‖K z‖ ≤ ψ z) (f : E → ℂ)
    (x : E) :
    ‖kconv K f x‖ₑ ≤ convMaj volume (fun z => ENNReal.ofReal (ψ z)) (fun y => ‖f y‖ₑ) x := by
  rw [kconv_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [eNorm_mul, ← ofReal_norm (K _)]
  gcongr
  exact ENNReal.ofReal_le_ofReal (hK _)

/-- The radial profile `r ↦ C 2^{km} (1 + 2^k r)^{-(m+1)}` of `C Φ_{k,m+1}`. -/
def phiRad (m : ℕ) (C : ℝ) (k : ℤ) (r : ℝ) : ℝ := C * ((2 : ℝ) ^ k) ^ m / (1 + 2 ^ k * r) ^ (m + 1)

lemma phiRad_norm (C : ℝ) (k : ℤ) (z : E) : phiRad m C k ‖z‖ = C * phiMaj m k (m + 1) z := by
  unfold phiRad phiMaj; ring

lemma phiRad_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℤ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ phiRad m C k r := by
  unfold phiRad; have := zpow_pos (two_pos : (0 : ℝ) < 2) k; positivity

lemma antitoneOn_phiRad {C : ℝ} (hC : 0 ≤ C) (k : ℤ) : AntitoneOn (phiRad m C k) (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  have := zpow_pos (two_pos : (0 : ℝ) < 2) k
  unfold phiRad
  gcongr

lemma measurable_phiRad (C : ℝ) (k : ℤ) : Measurable (phiRad m C k) := by
  unfold phiRad; fun_prop

lemma lintegral_phiRad {C : ℝ} (hC : 0 ≤ C) (k : ℤ) :
    ∫⁻ z : E, ENNReal.ofReal (phiRad m C k ‖z‖) = ENNReal.ofReal (C * phiL1 m) := by
  simp_rw [phiRad_norm, ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_phiMaj,
    ← ENNReal.ofReal_mul hC]

/-- **Lemma `lem:maj`(2) in convolution form**: for `σ ∈ C_c^∞(B̄(0,R))` with `‖D^b σ‖ ≤ B` for
`b ≤ m + 1`, `|σ(2^{-k}D) f(x)| ≤ (C Φ_{k,m+1} ∗ |f|)(x)`, `C = C_m R^m B`. -/
lemma enorm_smult_dil_le {σ : E → ℂ} (h : IsCS σ) {R B : ℝ} (hR : 0 ≤ R)
    (hsupp : Function.support σ ⊆ closedBall 0 R)
    (hB : ∀ b ≤ m + 1, ∀ v, ‖iteratedFDeriv ℝ b σ v‖ ≤ B) (k : ℤ) (f : 𝓢(E, ℂ)) (x : E) :
    ‖smult (h.dil k).toS f x‖ₑ ≤ convMaj volume
      (fun z => ENNReal.ofReal (phiRad m (maj2Const m (m + 1) * R ^ m * B) k ‖z‖))
      (fun y => ‖f y‖ₑ) x := by
  rw [smult_eq_kconv]
  refine enorm_kconv_le_convMaj (fun z => ?_) f x
  rw [phiRad_norm, IsCS.coe_toS]
  exact maj2_kernel_bound hR h.smooth hsupp hB k z

/-- **The convolution theorem for products**: `𝓕(f g) = 𝓕f ∗ 𝓕g` for Schwartz `f, g`. -/
lemma fourier_mul_schwartz (f g : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (fun x => f x * g x) ξ = kconv (𝓕 ⇑f) (𝓕 ⇑g) ξ := by
  set F : 𝓢(E, ℂ) := 𝓕 f with hF
  set G : 𝓢(E, ℂ) := 𝓕 g with hG
  set h : 𝓢(E, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) G F with hh
  have hFG : kconv (𝓕 ⇑f) (𝓕 ⇑g) = ⇑h := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, kconv_schwartz_eq]
  have hrec : ∀ (u : 𝓢(E, ℂ)) (x : E), 𝓕 (⇑(𝓕 u : 𝓢(E, ℂ))) (-x) = u x := by
    intro u x
    rw [← Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe,
      congrFun (fourierInv_fourier_schwartz u) x]
  have hprod : (fun x => f x * g x) = ⇑(𝓕⁻ h : 𝓢(E, ℂ)) := by
    funext x
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
      hh, fourier_kconv_schwartz, hrec, hrec, mul_comm]
  rw [hprod, hFG, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

/-- **Fourier support of a product**: if `𝓕(f g)(ξ) ≠ 0`, then `ξ = (ξ − η) + η` with
`𝓕f(ξ − η) ≠ 0` and `𝓕g(η) ≠ 0`. -/
lemma exists_of_fourier_mul_ne_zero (f g : 𝓢(E, ℂ)) {ξ : E}
    (h : 𝓕 (fun x => f x * g x) ξ ≠ 0) : ∃ η, 𝓕 (⇑f) (ξ - η) ≠ 0 ∧ 𝓕 (⇑g) η ≠ 0 := by
  rw [fourier_mul_schwartz, kconv_apply] at h
  by_contra hc
  push Not at hc
  refine h (integral_eq_zero_of_ae (Eventually.of_forall fun η => ?_))
  by_cases hη : 𝓕 (⇑f) (ξ - η) = 0
  · simp [hη]
  · simp [hc η hη]

/-- Annular Fourier support. -/
def FAnn (r R : ℝ) (f : 𝓢(E, ℂ)) : Prop := ∀ ξ, 𝓕 (⇑f) ξ ≠ 0 → r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R

/-- Fourier support in a ball. -/
def FBall (R : ℝ) (f : 𝓢(E, ℂ)) : Prop := ∀ ξ, 𝓕 (⇑f) ξ ≠ 0 → ‖ξ‖ ≤ R

/-- A low-frequency function times an annular one is annular (with the enlarged annulus). -/
lemma FAnn.mul_FBall {r R ρ : ℝ} {f g : 𝓢(E, ℂ)} {p : 𝓢(E, ℂ)} (hp : ∀ x, p x = f x * g x)
    (hf : FBall ρ f) (hg : FAnn r R g) : FAnn (r - ρ) (R + ρ) p := by
  intro ξ hξ
  have hpf : ⇑p = fun x => f x * g x := funext hp
  rw [hpf] at hξ
  obtain ⟨η, h1, h2⟩ := exists_of_fourier_mul_ne_zero f g hξ
  have a1 := hf _ h1
  have a2 := hg _ h2
  have t1 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
    calc ‖ξ‖ = ‖(ξ - η) + η‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have t2 : ‖η‖ ≤ ‖ξ‖ + ‖ξ - η‖ := by
    calc ‖η‖ = ‖ξ - (ξ - η)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  constructor <;> linarith [a2.1, a2.2]

lemma FBall.mul {ρ ρ' : ℝ} {f g p : 𝓢(E, ℂ)} (hp : ∀ x, p x = f x * g x) (hf : FBall ρ f)
    (hg : FBall ρ' g) : FBall (ρ + ρ') p := by
  intro ξ hξ
  have hpf : ⇑p = fun x => f x * g x := funext hp
  rw [hpf] at hξ
  obtain ⟨η, h1, h2⟩ := exists_of_fourier_mul_ne_zero f g hξ
  have t1 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
    calc ‖ξ‖ = ‖(ξ - η) + η‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith [hf _ h1, hg _ h2]

lemma FAnn.smult {r R : ℝ} {f : 𝓢(E, ℂ)} (hf : FAnn r R f) (σ : 𝓢(E, ℂ)) :
    FAnn r R (smult σ f) := fun ξ hξ => hf ξ fun h => hξ (by rw [fourier_smult, h, mul_zero])

lemma FBall.smult {R : ℝ} {f : 𝓢(E, ℂ)} (hf : FBall R f) (σ : 𝓢(E, ℂ)) :
    FBall R (smult σ f) := fun ξ hξ => hf ξ fun h => hξ (by rw [fourier_smult, h, mul_zero])

lemma fourier_ne_zero_of_smult {σ f : 𝓢(E, ℂ)} {ξ : E} (h : 𝓕 (⇑(smult σ f)) ξ ≠ 0) :
    σ ξ ≠ 0 := fun h0 => h (by rw [fourier_smult, h0, zero_mul])

end SchwartzMultipliers

/-! ### Lemma `lem:vec` for `1 < s < 2`, and for all `1 < s < ∞` -/

section VecAll

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Finite subadditivity of `t ↦ t^q`, `0 < q ≤ 1`. -/
lemma rpow_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) : (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (by gcongr)

/-- **Jensen in the convolution**: `(κ ∗ a)(x)^s ≤ (∫ κ(x − ·))^{s−1} (κ ∗ a^s)(x)`, `s > 1`. -/
lemma convMaj_rpow_le {κ a : E → ℝ≥0∞} (hκ : Measurable κ) (ha : Measurable a) {s : ℝ}
    (hs : 1 < s) (x : E) :
    convMaj μ κ a x ^ s ≤ (∫⁻ y, κ (x - y) ∂μ) ^ (s - 1) * convMaj μ κ (fun y => a y ^ s) x := by
  set s' := s.conjExponent with hs'
  have hss' : s.HolderConjugate s' := Real.HolderConjugate.conjExponent hs
  have hs0 : 0 < s := hss'.pos
  have hs'0 : 0 < s' := hss'.symm.pos
  have hκx : Measurable fun y => κ (x - y) := hκ.comp (measurable_const.sub measurable_id)
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hss'.symm
    (f := fun y => κ (x - y) ^ (1 / s')) (g := fun y => κ (x - y) ^ (1 / s) * a y)
    (hκx.pow_const _).aemeasurable ((hκx.pow_const _).mul ha).aemeasurable
  have hsum : 1 / s' + 1 / s = 1 := by
    have := hss'.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
  have e1 : ∫⁻ y, ((fun y => κ (x - y) ^ (1 / s')) * fun y => κ (x - y) ^ (1 / s) * a y) y ∂μ
      = convMaj μ κ a x := by
    unfold convMaj
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
      ENNReal.rpow_one]
  have e2 : ∫⁻ y, (κ (x - y) ^ (1 / s')) ^ s' ∂μ = ∫⁻ y, κ (x - y) ∂μ :=
    lintegral_congr fun y => by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs'0.ne', ENNReal.rpow_one]
  have e3 : ∫⁻ y, (κ (x - y) ^ (1 / s) * a y) ^ s ∂μ = convMaj μ κ (fun y => a y ^ s) x :=
    lintegral_congr fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
  rw [e1, e2, e3] at H
  have hexp : s / s' = s - 1 := by
    rw [hs', Real.conjExponent]; field_simp [show s - 1 ≠ 0 by linarith]
  calc convMaj μ κ a x ^ s
      ≤ ((∫⁻ y, κ (x - y) ∂μ) ^ (1 / s') * convMaj μ κ (fun y => a y ^ s) x ^ (1 / s)) ^ s := by
        gcongr
    _ = (∫⁻ y, κ (x - y) ∂μ) ^ (s - 1) * convMaj μ κ (fun y => a y ^ s) x := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs0.ne', ENNReal.rpow_one, ← hexp]
        congr 2; field_simp

/-- **Young's inequality in majorant form**: `∫ (κ ∗ a)^s ≤ B^s ∫ a^s` when both marginals of
`κ(x − y)` are at most `B`. -/
lemma lintegral_convMaj_rpow_le {κ a : E → ℝ≥0∞} (hκ : Measurable κ) (ha : Measurable a)
    {B : ℝ≥0∞} (hB : ∀ x, ∫⁻ y, κ (x - y) ∂μ ≤ B) (hB' : ∀ y, ∫⁻ x, κ (x - y) ∂μ ≤ B)
    {s : ℝ} (hs : 1 < s) :
    ∫⁻ x, convMaj μ κ a x ^ s ∂μ ≤ B ^ s * ∫⁻ y, a y ^ s ∂μ := by
  have hs1 : 0 ≤ s - 1 := by linarith
  have hm2 : Measurable fun z : E × E => κ (z.1 - z.2) * a z.2 ^ s :=
    (hκ.comp (measurable_fst.sub measurable_snd)).mul ((ha.comp measurable_snd).pow_const s)
  calc ∫⁻ x, convMaj μ κ a x ^ s ∂μ
      ≤ ∫⁻ x, B ^ (s - 1) * convMaj μ κ (fun y => a y ^ s) x ∂μ :=
        lintegral_mono fun x => (convMaj_rpow_le μ hκ ha hs x).trans (by gcongr; exact hB x)
    _ = B ^ (s - 1) * ∫⁻ x, ∫⁻ y, κ (x - y) * a y ^ s ∂μ ∂μ := by
        rw [lintegral_const_mul _ (measurable_convMaj μ hκ (ha.pow_const s))]; rfl
    _ = B ^ (s - 1) * ∫⁻ y, a y ^ s * ∫⁻ x, κ (x - y) ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hm2.aemeasurable]
        congr 1
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul _ (show Measurable fun x => κ (x - y) from
          hκ.comp (measurable_id.sub measurable_const))]
        exact lintegral_congr fun x => mul_comm _ _
    _ ≤ B ^ (s - 1) * ∫⁻ y, a y ^ s * B ∂μ := by gcongr with y; exact hB' y
    _ = B ^ s * ∫⁻ y, a y ^ s ∂μ := by
        rw [lintegral_mul_const _ (ha.pow_const s)]
        have hB1 : B ^ (s - 1) * B = B ^ s := by
          conv_rhs => rw [show s = (s - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ hs1 zero_le_one, ENNReal.rpow_one]
        rw [← hB1]; ring

lemma hlMaximalConst_ne_zero {d : ℕ} {p : ℝ} (hp : 1 < p) :
    hlMaximalConst d (ENNReal.ofReal p) ≠ 0 := by
  unfold hlMaximalConst
  split_ifs
  · exact one_ne_zero
  · rw [ENNReal.toReal_ofReal (by linarith)]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (div_pos (by positivity) (by linarith)))
      ENNReal.ofReal_ne_top).ne'

lemma hlMaximalConst_ne_top {d : ℕ} {p : ℝ} (hp : 1 < p) :
    hlMaximalConst d (ENNReal.ofReal p) ≠ ⊤ := by
  unfold hlMaximalConst
  split_ifs
  · exact ENNReal.one_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by rw [ENNReal.toReal_ofReal (by linarith)]; positivity)
      ENNReal.ofReal_ne_top

/-- The constant of `lem:vec` for `1 < s < 2`: `(B² C_M)^{s/2}` with `C_M` the maximal
constant at the dual exponent of `s'/2`, `s' = s/(s − 1)`. -/
def vecConstLow (d : ℕ) (s : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  (B ^ 2 * hlMaximalConst d (ENNReal.ofReal (s.conjExponent / 2).conjExponent)) ^ (s / 2)

/-- **Lemma `lem:vec` for `1 < s < 2`**: if `|K_k| ≤ Ψ_k = ψ_k(|·|)` with `ψ_k` nonincreasing and
`∫ Ψ_k ≤ B`, then `∫ (Σ_k (Ψ_k ∗ a_k)²)^{s/2} ≤ C ∫ (Σ_k a_k²)^{s/2}`. With
`G_k = Ψ_k ∗ a_k`, `H = Σ_k G_k²`, the explicit test family `h_k = G_k H^{s/2−1}` has
`Σ_k G_k h_k = H^{s/2}` and `Σ_k h_k² = H^{s−1}`; Tonelli moves `Ψ_k` onto `h_k`, and
Cauchy–Schwarz, Hölder and the case `s' = s/(s−1) > 2` give `X ≤ K X^{1/s'}` for
`X = ∫ H^{s/2}`, finite a priori by Young. -/
theorem lintegral_sqFun_radial_le_low [Nontrivial E] {ι : Type*} [Fintype ι] {ψ : ι → ℝ → ℝ}
    (hψ : ∀ k, AntitoneOn (ψ k) (Ici 0)) (hnn : ∀ k s, 0 ≤ s → 0 ≤ ψ k s)
    (hψm : ∀ k, Measurable (ψ k)) {B : ℝ≥0∞} (hBtop : B ≠ ⊤)
    (hB : ∀ k, ∫⁻ z, ENNReal.ofReal (ψ k ‖z‖) ∂μ ≤ B) {a : ι → E → ℝ≥0∞}
    (ha : ∀ k, Measurable (a k)) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∫⁻ x, (∑ k, convMaj μ (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ (s / 2) ∂μ ≤
      vecConstLow (finrank ℝ E) s B * ∫⁻ x, (∑ k, a k x ^ 2) ^ (s / 2) ∂μ := by
  classical
  set κ : ι → E → ℝ≥0∞ := fun k z => ENNReal.ofReal (ψ k ‖z‖) with hκdef
  have hκm : ∀ k, Measurable (κ k) := fun k =>
    ENNReal.measurable_ofReal.comp ((hψm k).comp measurable_norm)
  have hκsym : ∀ k (x y : E), κ k (x - y) = κ k (y - x) := fun k x y => by
    simp only [hκdef]; rw [norm_sub_rev]
  have hmarg1 : ∀ k x, ∫⁻ y, κ k (x - y) ∂μ ≤ B := fun k x => by
    calc ∫⁻ y, κ k (x - y) ∂μ = ∫⁻ y, κ k (y - x) ∂μ := lintegral_congr fun y => hκsym k x y
      _ = ∫⁻ z, κ k z ∂μ := lintegral_sub_right_eq_self (κ k) x
      _ ≤ B := hB k
  have hmarg2 : ∀ k y, ∫⁻ x, κ k (x - y) ∂μ ≤ B := fun k y => by
    calc ∫⁻ x, κ k (x - y) ∂μ = ∫⁻ z, κ k z ∂μ := lintegral_sub_right_eq_self (κ k) y
      _ ≤ B := hB k
  set G : ι → E → ℝ≥0∞ := fun k x => convMaj μ (κ k) (a k) x with hG
  -- The zero-mass case also covers unbounded input.  No division by the kernel norm.
  by_cases hB0 : B = 0
  · have hzero : ∀ k x, G k x = 0 := by
      intro k x
      have hz := (lintegral_eq_zero_iff ((hκm k).comp
        (show Measurable fun y : E => x - y from measurable_const.sub measurable_id))).mp
          (le_zero_iff.mp ((hmarg1 k x).trans_eq hB0))
      refine (lintegral_eq_zero_iff (((hκm k).comp
        (show Measurable fun y : E => x - y from measurable_const.sub measurable_id)).mul (ha k))).mpr ?_
      filter_upwards [hz] with y hy
      exact (congrArg (· * a k y) hy).trans (zero_mul _)
    change (∫⁻ x, (∑ k, G k x ^ 2) ^ (s / 2) ∂μ) ≤ _
    simp [hzero, ENNReal.zero_rpow_of_pos (show 0 < s / 2 by linarith)]
  have hGm : ∀ k, Measurable (G k) := fun k => measurable_convMaj μ (hκm k) (ha k)
  set H : E → ℝ≥0∞ := fun x => ∑ k, G k x ^ 2 with hH
  have hHm : Measurable H := Finset.measurable_sum _ fun k _ => (hGm k).pow_const 2
  set q := s / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  set R := ∫⁻ x, (∑ k, a k x ^ 2) ^ q ∂μ with hR
  set X := ∫⁻ x, H x ^ q ∂μ with hX
  set s' := s.conjExponent with hs'
  have hss' : s.HolderConjugate s' := Real.HolderConjugate.conjExponent hs1
  have hs0 : 0 < s := hss'.pos
  have hs'2 : 2 < s' := by
    rw [hs', Real.conjExponent, lt_div_iff₀ (by linarith)]; linarith
  set q₂ := s' / 2 with hq₂
  have hq₂1 : 1 < q₂ := by rw [hq₂]; linarith
  set CM := hlMaximalConst (finrank ℝ E) (ENNReal.ofReal q₂.conjExponent) with hCM
  have hCM0 : CM ≠ 0 := hlMaximalConst_ne_zero (Real.HolderConjugate.conjExponent hq₂1).symm.lt
  have hBC : B ^ 2 * CM ≠ 0 := mul_ne_zero (pow_ne_zero _ hB0) hCM0
  show X ≤ (B ^ 2 * CM) ^ q * R
  by_cases hRtop : R = ⊤
  · rw [hRtop, ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hBC) hq0.le).ne']
    exact le_top
  have hpow2 : ∀ t : ℝ≥0∞, (t ^ 2) ^ q = t ^ s := fun t => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; rw [hq]; ring
  have hGs : ∀ k, ∫⁻ x, G k x ^ s ∂μ ≤ B ^ s * R := fun k => by
    refine (lintegral_convMaj_rpow_le μ (hκm k) (ha k) (hmarg1 k) (hmarg2 k) hs1).trans ?_
    gcongr
    refine lintegral_mono fun y => ?_
    rw [← hpow2]
    gcongr
    exact Finset.single_le_sum (f := fun j => a j y ^ 2) (fun _ _ => zero_le)
      (Finset.mem_univ k)
  have hXfin : X ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑ _k : ι, B ^ s * R) ?_ ?_
    · exact ENNReal.sum_ne_top.2 fun k _ =>
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs0.le hBtop) hRtop
    · calc X ≤ ∫⁻ x, ∑ k, G k x ^ s ∂μ := lintegral_mono fun x => by
            refine (rpow_finset_sum_le _ _ hq0 hq1.le).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun k _ => hpow2 _
        _ = ∑ k, ∫⁻ x, G k x ^ s ∂μ := lintegral_finsetSum _ fun k _ => (hGm k).pow_const s
        _ ≤ ∑ _k : ι, B ^ s * R := Finset.sum_le_sum fun k _ => hGs k
  have hHfin : ∀ᵐ x ∂μ, H x ≠ ⊤ := by
    have := ae_lt_top' (hHm.pow_const q).aemeasurable hXfin
    filter_upwards [this] with x hx hxt
    rw [hxt, ENNReal.top_rpow_of_pos hq0] at hx
    exact lt_irrefl _ hx
  set h : ι → E → ℝ≥0∞ := fun k x => G k x * H x ^ (q - 1) with hhdef
  have hhm : ∀ k, Measurable (h k) := fun k => (hGm k).mul (hHm.pow_const _)
  have hGle : ∀ k x, G k x ^ 2 ≤ H x := fun k x =>
    Finset.single_le_sum (f := fun j => G j x ^ 2) (fun _ _ => zero_le) (Finset.mem_univ k)
  have hG0 : ∀ x, H x = 0 → ∀ k, G k x = 0 := fun x h0 k => by
    have := hGle k x
    rw [h0, nonpos_iff_eq_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hid1 : ∀ x, H x ≠ ⊤ → ∑ k, G k x * h k x = H x ^ q := by
    intro x hx
    by_cases h0 : H x = 0
    · simp [hhdef, hG0 x h0, h0, ENNReal.zero_rpow_of_pos hq0]
    · calc ∑ k, G k x * h k x = H x * H x ^ (q - 1) := by
            simp only [hhdef, hH, ← mul_assoc, ← sq, Finset.sum_mul]
        _ = H x ^ q := by
            conv_rhs => rw [show q = 1 + (q - 1) by ring]
            rw [ENNReal.rpow_add _ _ h0 hx, ENNReal.rpow_one]
  have hid2 : ∀ x, H x ≠ ⊤ → ∑ k, h k x ^ 2 = H x ^ (s - 1) := by
    intro x hx
    by_cases h0 : H x = 0
    · simp [hhdef, hG0 x h0, h0, ENNReal.zero_rpow_of_pos (show 0 < s - 1 by linarith)]
    · calc ∑ k, h k x ^ 2 = H x * (H x ^ (q - 1)) ^ 2 := by
            simp only [hhdef, hH, mul_pow, Finset.sum_mul]
        _ = H x ^ (1 : ℝ) * H x ^ ((q - 1) * 2) := by
            rw [ENNReal.rpow_one, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        _ = H x ^ (1 + (q - 1) * 2) := (ENNReal.rpow_add _ _ h0 hx).symm
        _ = H x ^ (s - 1) := by congr 1; rw [hq]; ring
  have hpair : ∀ k, ∫⁻ x, G k x * h k x ∂μ = ∫⁻ y, a k y * convMaj μ (κ k) (h k) y ∂μ := by
    intro k
    have hm2 : Measurable fun z : E × E => κ k (z.1 - z.2) * a k z.2 * h k z.1 :=
      (((hκm k).comp (measurable_fst.sub measurable_snd)).mul ((ha k).comp measurable_snd)).mul
        ((hhm k).comp measurable_fst)
    calc ∫⁻ x, G k x * h k x ∂μ = ∫⁻ x, ∫⁻ y, κ k (x - y) * a k y * h k x ∂μ ∂μ := by
          refine lintegral_congr fun x => ?_
          simp only [hG, convMaj]
          rw [← lintegral_mul_const _ (show Measurable fun y => κ k (x - y) * a k y from
            ((hκm k).comp (measurable_const.sub measurable_id)).mul (ha k))]
      _ = ∫⁻ y, ∫⁻ x, κ k (x - y) * a k y * h k x ∂μ ∂μ := lintegral_lintegral_swap hm2.aemeasurable
      _ = ∫⁻ y, a k y * convMaj μ (κ k) (h k) y ∂μ := by
          refine lintegral_congr fun y => ?_
          simp only [convMaj]
          rw [← lintegral_const_mul _ (show Measurable fun x => κ k (y - x) * h k x from
            ((hκm k).comp (measurable_const.sub measurable_id)).mul (hhm k))]
          refine lintegral_congr fun x => ?_
          rw [hκsym k x y]; ring
  set T : ι → E → ℝ≥0∞ := fun k y => convMaj μ (κ k) (h k) y with hT
  have hTm : ∀ k, Measurable (T k) := fun k => measurable_convMaj μ (hκm k) (hhm k)
  have h22 : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent one_lt_two).2 (by norm_num [Real.conjExponent])
  set A : E → ℝ≥0∞ := fun y => (∑ k, a k y ^ 2) ^ (1 / 2 : ℝ) with hA
  set Bf : E → ℝ≥0∞ := fun y => (∑ k, T k y ^ 2) ^ (1 / 2 : ℝ) with hBf
  have hAm : Measurable A := (Finset.measurable_sum _ fun k _ => (ha k).pow_const 2).pow_const _
  have hBfm : Measurable Bf :=
    (Finset.measurable_sum _ fun k _ => (hTm k).pow_const 2).pow_const _
  have hCS : ∀ y, ∑ k, a k y * T k y ≤ A y * Bf y := fun y => by
    have := ENNReal.inner_le_Lp_mul_Lq (s := Finset.univ) (fun k => a k y) (fun k => T k y) h22
    simpa only [ENNReal.rpow_two] using this
  have hvec : ∫⁻ y, (∑ k, T k y ^ 2) ^ q₂ ∂μ ≤
      (B ^ 2 * CM) ^ q₂ * ∫⁻ x, (∑ k, h k x ^ 2) ^ q₂ ∂μ := by
    have := lintegral_sqFun_radial_le μ hψ hnn hψm hB hhm hq₂1
    simpa only [tsum_fintype] using this
  have hhX : ∫⁻ x, (∑ k, h k x ^ 2) ^ q₂ ∂μ = X := by
    refine lintegral_congr_ae ?_
    filter_upwards [hHfin] with x hx
    rw [hid2 x hx, ← ENNReal.rpow_mul]
    congr 1
    rw [hq₂, hs', Real.conjExponent, hq]
    field_simp [show s - 1 ≠ 0 by linarith]
  have hmain : X ≤ (R ^ (1 / s) * (B ^ 2 * CM) ^ (1 / 2 : ℝ)) * X ^ (1 / s') := by
    calc X = ∫⁻ x, ∑ k, G k x * h k x ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hHfin] with x hx
          rw [hid1 x hx]
      _ = ∑ k, ∫⁻ x, G k x * h k x ∂μ := lintegral_finsetSum _ fun k _ => (hGm k).mul (hhm k)
      _ = ∑ k, ∫⁻ y, a k y * T k y ∂μ := Finset.sum_congr rfl fun k _ => hpair k
      _ = ∫⁻ y, ∑ k, a k y * T k y ∂μ :=
          (lintegral_finsetSum _ fun k _ => (ha k).mul (hTm k)).symm
      _ ≤ ∫⁻ y, A y * Bf y ∂μ := lintegral_mono hCS
      _ ≤ (∫⁻ y, A y ^ s ∂μ) ^ (1 / s) * (∫⁻ y, Bf y ^ s' ∂μ) ^ (1 / s') :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hss' hAm.aemeasurable hBfm.aemeasurable
      _ = R ^ (1 / s) * (∫⁻ y, (∑ k, T k y ^ 2) ^ q₂ ∂μ) ^ (1 / s') := by
          congr 2
          · refine lintegral_congr fun y => ?_
            rw [hA, ← ENNReal.rpow_mul]; congr 1; rw [hq]; ring
          · refine lintegral_congr fun y => ?_
            rw [hBf, ← ENNReal.rpow_mul]; congr 1; rw [hq₂]; ring
      _ ≤ R ^ (1 / s) * ((B ^ 2 * CM) ^ q₂ * X) ^ (1 / s') := by
          gcongr; rw [← hhX]; exact hvec
      _ = (R ^ (1 / s) * (B ^ 2 * CM) ^ (1 / 2 : ℝ)) * X ^ (1 / s') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show q₂ * (1 / s') = 1 / 2 by rw [hq₂]; field_simp [hss'.symm.pos.ne']]
          ring
  calc X ≤ (R ^ (1 / s) * (B ^ 2 * CM) ^ (1 / 2 : ℝ)) ^ s := le_rpow_of_le_mul_rpow hXfin hss' hmain
    _ = (B ^ 2 * CM) ^ q * R := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs0.ne', ENNReal.rpow_one, mul_comm]
        congr 2; rw [hq]; ring

/-- The constant of `lem:vec` for every `1 < s < ∞`. -/
def vecConst (d : ℕ) (s : ℝ) (B : ℝ≥0∞) : ℝ≥0∞ :=
  if s < 2 then vecConstLow d s B else if s = 2 then B ^ 2
  else (B ^ 2 * hlMaximalConst d (ENNReal.ofReal (s / 2).conjExponent)) ^ (s / 2)

lemma vecConst_ne_top {d : ℕ} {s : ℝ} (hs : 1 < s) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    vecConst d s B ≠ ⊤ := by
  unfold vecConst vecConstLow
  split_ifs with h1 h2
  · refine ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top hB) (hlMaximalConst_ne_top ?_))
    have hs' : 2 < s.conjExponent := by
      rw [Real.conjExponent, lt_div_iff₀ (by linarith)]; linarith
    exact (Real.HolderConjugate.conjExponent (show 1 < s.conjExponent / 2 by linarith)).symm.lt
  · exact ENNReal.pow_ne_top hB
  · have hs2 : 1 < s / 2 := by
      have : 2 < s := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
      linarith
    exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hB)
      (hlMaximalConst_ne_top (Real.HolderConjugate.conjExponent hs2).symm.lt))

/-- **Lemma `lem:vec` for every `1 < s < ∞`** (radial nonincreasing majorants `Ψ_k` with
`∫ Ψ_k ≤ B`): `∫ (Σ_k (Ψ_k ∗ a_k)²)^{s/2} ≤ C(d, s, B) ∫ (Σ_k a_k²)^{s/2}`. -/
theorem vector_convolution_all_s [Nontrivial E] {ι : Type*} [Fintype ι] {ψ : ι → ℝ → ℝ}
    (hψ : ∀ k, AntitoneOn (ψ k) (Ici 0)) (hnn : ∀ k s, 0 ≤ s → 0 ≤ ψ k s)
    (hψm : ∀ k, Measurable (ψ k)) {B : ℝ≥0∞} (hBtop : B ≠ ⊤)
    (hB : ∀ k, ∫⁻ z, ENNReal.ofReal (ψ k ‖z‖) ∂μ ≤ B) {a : ι → E → ℝ≥0∞}
    (ha : ∀ k, Measurable (a k)) {s : ℝ} (hs : 1 < s) :
    ∫⁻ x, (∑ k, convMaj μ (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ (s / 2) ∂μ ≤
      vecConst (finrank ℝ E) s B * ∫⁻ x, (∑ k, a k x ^ 2) ^ (s / 2) ∂μ := by
  unfold vecConst
  split_ifs with h1 h2
  · exact lintegral_sqFun_radial_le_low μ hψ hnn hψm hBtop hB ha hs h1
  · subst h2
    have hmeas : ∀ k, Measurable fun z : E => ENNReal.ofReal (ψ k ‖z‖) := fun k =>
      ENNReal.measurable_ofReal.comp ((hψm k).comp measurable_norm)
    have h := lintegral_sqFun_convMaj_le_two μ hmeas ha (B := B) (fun k x => ?_)
      (fun k h hh y => ?_)
    · simpa only [tsum_fintype, div_self (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h
    · calc ∫⁻ y, ENNReal.ofReal (ψ k ‖x - y‖) ∂μ = ∫⁻ y, ENNReal.ofReal (ψ k ‖y - x‖) ∂μ :=
            lintegral_congr fun y => by rw [norm_sub_rev]
        _ = ∫⁻ z, ENNReal.ofReal (ψ k ‖z‖) ∂μ :=
            lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (ψ k ‖z‖)) x
        _ ≤ B := hB k
    · calc ∫⁻ x, ENNReal.ofReal (ψ k ‖x - y‖) * ‖h x‖ₑ ∂μ =
            ∫⁻ x, ENNReal.ofReal (ψ k ‖y - x‖) * ‖h x‖ₑ ∂μ :=
            lintegral_congr fun x => by rw [norm_sub_rev]
        _ ≤ _ := (lintegral_radial_mul_le_hlMaximal μ (hψ k) (hnn k) hh.aestronglyMeasurable
            y).trans (by gcongr; exact hB k)
  · have hs2 : 1 < s / 2 := by
      have : 2 < s := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
      linarith
    have := lintegral_sqFun_radial_le μ hψ hnn hψm hB ha hs2
    simpa only [tsum_fintype] using this

/-- Scaling the kernel bound scales the integral constant by its `s`th power.
This includes zero kernel mass and exponents below two. -/
theorem vecConst_mul (d : ℕ) {s : ℝ} (hs : 1 < s) (t B : ℝ≥0∞) :
    vecConst d s (t * B) = t ^ s * vecConst d s B := by
  have hpow : (t ^ 2) ^ (s / 2) = t ^ s := by
    rw [← ENNReal.rpow_natCast_mul]
    congr 1
    push_cast
    ring
  unfold vecConst vecConstLow
  split_ifs with h h'
  · rw [mul_pow, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hpow]
  · rw [h', ENNReal.rpow_two, mul_pow]
  · rw [mul_pow, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hpow]

/-- **Lemma `lem:vec` for countable families**, including `1 < s ≤ 2`.
The same finite constant controls every finite subfamily, so monotone convergence
applies even when the majorants are unbounded and no summability is assumed. -/
theorem vector_convolution_countable [Nontrivial E] {ι : Type*} [Countable ι]
    {ψ : ι → ℝ → ℝ} (hψ : ∀ k, AntitoneOn (ψ k) (Ici 0))
    (hnn : ∀ k s, 0 ≤ s → 0 ≤ ψ k s) (hψm : ∀ k, Measurable (ψ k))
    {B : ℝ≥0∞} (hBtop : B ≠ ⊤) (hB : ∀ k, ∫⁻ z, ENNReal.ofReal (ψ k ‖z‖) ∂μ ≤ B)
    {a : ι → E → ℝ≥0∞} (ha : ∀ k, Measurable (a k)) {s : ℝ} (hs : 1 < s) :
    ∫⁻ x, (∑' k, convMaj μ (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ (s / 2) ∂μ ≤
      vecConst (finrank ℝ E) s B * ∫⁻ x, (∑' k, a k x ^ 2) ^ (s / 2) ∂μ := by
  classical
  let G := fun (k : ι) (x : E) => convMaj μ (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x
  let F := fun (S : Finset ι) (x : E) => (∑ k ∈ S, G k x ^ 2) ^ (s / 2)
  have hq : 0 < s / 2 := by linarith
  have hG : ∀ k, Measurable (G k) := fun k =>
    measurable_convMaj μ (ENNReal.measurable_ofReal.comp ((hψm k).comp measurable_norm)) (ha k)
  have hF : ∀ S, Measurable (F S) := fun S =>
    (Finset.measurable_sum S fun k _ => (hG k).pow_const 2).pow_const _
  have hmono : Monotone F := fun S T hST x =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; exact zero_le)) hq.le
  have hlim : ∀ x, (∑' k, G k x ^ 2) ^ (s / 2) = ⨆ S, F S x := fun x => by
    rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hq]
  change (∫⁻ x, (∑' k, G k x ^ 2) ^ (s / 2) ∂μ) ≤ _
  simp_rw [hlim]
  rw [lintegral_iSup_directed_of_measurable hF hmono.directed_le]
  refine iSup_le fun S => ?_
  have h := vector_convolution_all_s μ (ι := S) (ψ := fun k => ψ k) (fun k => hψ k)
    (fun k => hnn k) (fun k => hψm k) hBtop (fun k => hB k)
    (a := fun k => a k) (fun k => ha k) hs
  calc (∫⁻ x, F S x ∂μ) ≤
      vecConst (finrank ℝ E) s B * ∫⁻ x, (∑ k ∈ S, a k x ^ 2) ^ (s / 2) ∂μ := by
        simp only [F, G, ← Finset.sum_coe_sort S]
        exact h
    _ ≤ _ := by
      gcongr
      exact sum_le_tsum S

end VecAll

/-! ### Littlewood–Paley pieces as Schwartz multipliers -/

section LPPieces

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma nontrivial_euclidean (hm : 1 ≤ m) : Nontrivial E :=
  ⟨⟨0, EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), fun h => by
    have := congrArg (fun v : E => v ⟨0, hm⟩) h
    simp at this⟩⟩

lemma isCS_lpPsiC : IsCS (lpPsiC (m := m)) :=
  ⟨contDiff_lpPsiC, HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun ξ hξ =>
    lpPsiC_eq_zero_of_ge (by rw [mem_closedBall, dist_zero_right, not_le] at hξ; exact hξ.le)⟩

/-- The lowpass profile `ς` (`= 1` on `B̄(0,1)`, `= 0` off `B(0,2)`) as a complex symbol. -/
def bumpC (η : E) : ℂ := ((lpBump m η : ℝ) : ℂ)

lemma isCS_bumpC : IsCS (bumpC (m := m)) :=
  ⟨ofRealCLM.contDiff.comp (lpBump m).contDiff,
    HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun ξ hξ => by
      rw [mem_closedBall, dist_zero_right, not_le] at hξ
      simp [bumpC, lpBump_eq_zero hξ.le]⟩

lemma bumpC_eq_one {η : E} (h : ‖η‖ ≤ 1) : bumpC η = 1 := by simp [bumpC, lpBump_eq_one h]

lemma bumpC_eq_zero {η : E} (h : 2 ≤ ‖η‖) : bumpC η = 0 := by simp [bumpC, lpBump_eq_zero h]

/-- `P_j = ψ(2^{-j}D)`. -/
def Pj (j : ℤ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := smult (isCS_lpPsiC.dil j).toS f

/-- `S_j = ς(2^{-j}D)`. -/
def Sj (j : ℤ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := smult (isCS_bumpC.dil j).toS f

lemma fourier_Pj (j : ℤ) (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(Pj j f)) ξ = lpPsiC ((2 : ℝ) ^ (-j) • ξ) * 𝓕 (⇑f) ξ := fourier_smult _ _ _

lemma fourier_Sj (j : ℤ) (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(Sj j f)) ξ = bumpC ((2 : ℝ) ^ (-j) • ξ) * 𝓕 (⇑f) ξ := fourier_smult _ _ _

lemma lpDelta_eq_Pj (j : ℤ) (f : 𝓢(E, ℂ)) : lpDelta j ⇑f = ⇑(Pj j f) := by
  rw [lpDelta_schwartz]
  have : dySymbolS (mikhlinSymbol_one (m := m) 0) j = (isCS_lpPsiC.dil j).toS := by
    ext ξ; simp [dySymbolS, dySymbol]
  rw [this]; rfl

/-- Telescoping over an integer interval. -/
lemma sum_Icc_telescope {R : Type*} [AddCommGroup R] (g : ℤ → R) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.Icc a (a - 1 + n), (g i - g (i - 1)) = g (a - 1 + n) - g (a - 1) := by
  induction n with
  | zero => rw [Finset.Icc_eq_empty (by push_cast; omega)]; simp
  | succ n ih =>
    rw [show a - 1 + ((n + 1 : ℕ) : ℤ) = (a - 1 + n) + 1 by push_cast; ring,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih,
      add_sub_cancel_right]
    abel

lemma sum_Icc_telescope' {R : Type*} [AddCommGroup R] (g : ℤ → R) {a b : ℤ} (h : a ≤ b + 1) :
    ∑ i ∈ Finset.Icc a b, (g i - g (i - 1)) = g b - g (a - 1) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a - 1 + n := ⟨(b - a + 1).toNat, by omega⟩
  rw [hn]; exact sum_Icc_telescope g a n

lemma lpPsiC_dyadic (i : ℤ) (ξ : E) :
    lpPsiC ((2 : ℝ) ^ (-i) • ξ) =
      bumpC ((2 : ℝ) ^ (-i) • ξ) - bumpC ((2 : ℝ) ^ (-(i - 1)) • ξ) := by
  simp only [lpPsiC, bumpC, lpPsi_dyadic]; push_cast; ring

/-- `Σ_{a ≤ i ≤ b} ψ(2^{-i}ξ) = ς(2^{-b}ξ) − ς(2^{-(a-1)}ξ)`. -/
lemma sum_lpPsiC_Icc {a b : ℤ} (h : a ≤ b + 1) (ξ : E) :
    ∑ i ∈ Finset.Icc a b, lpPsiC ((2 : ℝ) ^ (-i) • ξ) =
      bumpC ((2 : ℝ) ^ (-b) • ξ) - bumpC ((2 : ℝ) ^ (-(a - 1)) • ξ) := by
  simp_rw [lpPsiC_dyadic]
  exact sum_Icc_telescope' (fun i => bumpC ((2 : ℝ) ^ (-i) • ξ)) h

/-- `Σ_{a ≤ i ≤ b} P_i = S_b − S_{a−1}`. -/
lemma sum_Pj_eq {a b : ℤ} (h : a ≤ b + 1) (f : 𝓢(E, ℂ)) :
    ∑ i ∈ Finset.Icc a b, Pj i f = Sj b f - Sj (a - 1) f :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_coe_sum, fourier_coe_sub, fourier_Sj, fourier_Sj]
    simp_rw [fourier_Pj]
    rw [← Finset.sum_mul, sum_lpPsiC_Icc h, sub_mul]

/-- **Dyadic reproduction**: if `χ` lives in `{2^{-L} ≤ |η| ≤ 2^L}`, then
`χ(2^{-k}D) = Σ_{|l| ≤ L} χ(2^{-k}D) P_{k+l}`. -/
lemma smult_dil_eq_sum {χ : E → ℂ} (hχ : IsCS χ) {L : ℕ}
    (hχL : ∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ (L : ℤ)) (k : ℤ)
    (f : 𝓢(E, ℂ)) :
    smult (hχ.dil k).toS f =
      ∑ l ∈ Finset.Icc (-(L : ℤ)) L, smult (hχ.dil k).toS (Pj (k + l) f) := by
  refine schwartz_eq_of_fourier fun ξ => ?_
  rw [fourier_smult, fourier_coe_sum]
  simp_rw [fourier_smult, fourier_Pj]
  have htel : ∑ l ∈ Finset.Icc (-(L : ℤ)) L, lpPsiC ((2 : ℝ) ^ (-(k + l)) • ξ) =
      bumpC ((2 : ℝ) ^ (-(k + L)) • ξ) - bumpC ((2 : ℝ) ^ (-(k + (-(L : ℤ) - 1))) • ξ) := by
    rw [← sum_Icc_telescope' (fun l => bumpC ((2 : ℝ) ^ (-(k + l)) • ξ))
      (show -(L : ℤ) ≤ L + 1 by omega)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lpPsiC_dyadic]
    congr 3; ring_nf
  have hs : ∀ l, (hχ.dil k).toS ξ * (lpPsiC ((2 : ℝ) ^ (-(k + l)) • ξ) * 𝓕 (⇑f) ξ) =
      χ ((2 : ℝ) ^ (-k) • ξ) * 𝓕 (⇑f) ξ * lpPsiC ((2 : ℝ) ^ (-(k + l)) • ξ) := fun l => by
    rw [IsCS.toS_apply]; ring
  simp_rw [hs]
  rw [← Finset.mul_sum, htel, IsCS.toS_apply]
  by_cases h0 : χ ((2 : ℝ) ^ (-k) • ξ) = 0
  · rw [h0]; ring
  obtain ⟨h1, h2⟩ := hχL _ h0
  rw [norm_zpow_smul] at h1 h2
  have e1 : bumpC ((2 : ℝ) ^ (-(k + L)) • ξ) = 1 := bumpC_eq_one (by
    rw [norm_zpow_smul, neg_add, zpow_add₀ two_ne_zero]
    calc (2 : ℝ) ^ (-k) * 2 ^ (-(L : ℤ)) * ‖ξ‖ = 2 ^ (-(L : ℤ)) * (2 ^ (-k) * ‖ξ‖) := by ring
      _ ≤ 2 ^ (-(L : ℤ)) * 2 ^ (L : ℤ) := by gcongr
      _ = 1 := by rw [← zpow_add₀ two_ne_zero]; simp)
  have e2 : bumpC ((2 : ℝ) ^ (-(k + (-(L : ℤ) - 1))) • ξ) = 0 := bumpC_eq_zero (by
    rw [norm_zpow_smul, show -(k + (-(L : ℤ) - 1)) = -k + ((L : ℤ) + 1) by ring,
      zpow_add₀ two_ne_zero]
    calc (2 : ℝ) = 2 ^ ((L : ℤ) + 1) * 2 ^ (-(L : ℤ)) := by
          rw [← zpow_add₀ two_ne_zero]; norm_num
      _ ≤ 2 ^ ((L : ℤ) + 1) * (2 ^ (-k) * ‖ξ‖) := by gcongr
      _ = _ := by ring)
  rw [e1, e2]; ring

/-- **Translated kernel majorants**: if `‖K(z + t)‖ ≤ ψ(z)`, then `‖(K ∗ f)(x + t)‖ ≤ ψ ∗ ‖f‖`. -/
lemma enorm_kconv_shift_le {K : E → ℂ} {ψ : E → ℝ} {t : E} (hK : ∀ z, ‖K (z + t)‖ ≤ ψ z)
    (f : E → ℂ) (x : E) :
    ‖kconv K f (x + t)‖ₑ ≤ convMaj volume (fun z => ENNReal.ofReal (ψ z)) (fun y => ‖f y‖ₑ) x := by
  rw [kconv_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [eNorm_mul, ← ofReal_norm (K _), show x + t - y = (x - y) + t by abel]
  gcongr
  exact ENNReal.ofReal_le_ofReal (hK _)

/-- `Φ_{k,m+1}(z + 2^{-k}a) ≤ (1 + |a|)^{m+1} Φ_{k,m+1}(z)`. -/
lemma phiMaj_shift_le (k : ℤ) (a z : E) :
    phiMaj m k (m + 1) (z + (2 : ℝ) ^ (-k) • a) ≤ (1 + ‖a‖) ^ (m + 1) * phiMaj m k (m + 1) z := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set w := z + (2 : ℝ) ^ (-k) • a with hw
  have ht : ‖z‖ ≤ ‖w‖ + 2 ^ (-k) * ‖a‖ := by
    calc ‖z‖ = ‖w - (2 : ℝ) ^ (-k) • a‖ := by rw [hw, add_sub_cancel_right]
      _ ≤ ‖w‖ + ‖(2 : ℝ) ^ (-k) • a‖ := norm_sub_le _ _
      _ = _ := by rw [norm_zpow_smul]
  have h3 : 2 ^ k * (2 ^ (-k) * ‖a‖) = ‖a‖ := by
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
  have hb : 1 + 2 ^ k * ‖z‖ ≤ (1 + ‖a‖) * (1 + 2 ^ k * ‖w‖) := by
    have := mul_le_mul_of_nonneg_left ht h2.le
    nlinarith [norm_nonneg a, norm_nonneg w, mul_nonneg (norm_nonneg a) (mul_nonneg h2.le
      (norm_nonneg w))]
  unfold phiMaj
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((2 : ℝ) ^ k) ^ m * (1 + 2 ^ k * ‖z‖) ^ (m + 1)
      ≤ ((2 : ℝ) ^ k) ^ m * ((1 + ‖a‖) * (1 + 2 ^ k * ‖w‖)) ^ (m + 1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Lemma `lem:maj`(2), translated**: `|σ(2^{-k}D) f(x + 2^{-k}a)| ≤ (C(1 + |a|)^{m+1}
Φ_{k,m+1} ∗ |f|)(x)`. -/
lemma enorm_smult_dil_shift_le {χ : E → ℂ} (hχ : IsCS χ) {R B : ℝ} (hR : 0 ≤ R)
    (hsupp : Function.support χ ⊆ closedBall 0 R)
    (hB : ∀ b ≤ m + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) (a : E) (k : ℤ) (f : 𝓢(E, ℂ))
    (x : E) :
    ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ≤ convMaj volume
      (fun z => ENNReal.ofReal
        (phiRad m (maj2Const m (m + 1) * R ^ m * B * (1 + ‖a‖) ^ (m + 1)) k ‖z‖))
      (fun y => ‖f y‖ₑ) x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hC : 0 ≤ maj2Const m (m + 1) * R ^ m * B := by
    have := maj2Const_nonneg (m := m) (m + 1); positivity
  rw [smult_eq_kconv]
  refine enorm_kconv_shift_le (fun z => ?_) f x
  rw [phiRad_norm, IsCS.coe_toS]
  calc _ ≤ maj2Const m (m + 1) * R ^ m * B * phiMaj m k (m + 1) (z + (2 : ℝ) ^ (-k) • a) :=
        maj2_kernel_bound hR hχ.smooth hsupp hB k _
    _ ≤ maj2Const m (m + 1) * R ^ m * B * ((1 + ‖a‖) ^ (m + 1) * phiMaj m k (m + 1) z) := by
        gcongr; exact phiMaj_shift_le k a z
    _ = _ := by ring

/-- **Lemma `lem:vec` for the dyadic majorants `C Φ_{k,m+1}`** on finite families. -/
theorem vec_phiRad (hm : 1 ≤ m) {ι : Type*} (F : Finset ι) (k : ι → ℤ) {C : ℝ} (hC : 0 ≤ C)
    {a : ι → E → ℝ≥0∞} (ha : ∀ i, Measurable (a i)) {s : ℝ} (hs : 1 < s) :
    ∫⁻ x, (∑ i ∈ F, convMaj volume (fun z => ENNReal.ofReal (phiRad m C (k i) ‖z‖)) (a i) x ^ 2)
        ^ (s / 2) ≤
      vecConst m s (ENNReal.ofReal (C * phiL1 m)) * ∫⁻ x, (∑ i ∈ F, a i x ^ 2) ^ (s / 2) := by
  have := nontrivial_euclidean hm
  have h := vector_convolution_all_s (volume : Measure E) (ι := F)
    (ψ := fun i => phiRad m C (k i)) (fun i => antitoneOn_phiRad hC _)
    (fun i r hr => phiRad_nonneg hC _ hr) (fun i => measurable_phiRad _ _) ENNReal.ofReal_ne_top
    (fun i => (lintegral_phiRad hC _).le) (a := fun i => a i) (fun i => ha i) hs
  rw [finrank_euclideanSpace_fin] at h
  simp only [← Finset.sum_coe_sort F]
  exact h

/-- `(Σ_{i∈S} Y_i)^q ≤ |S|^q Σ_{i∈S} Y_i^q`, `q > 0`. -/
lemma rpow_sum_le_card_rpow_mul {ι : Type*} (S : Finset ι) (Y : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ S, Y i) ^ q ≤ (S.card : ℝ≥0∞) ^ q * ∑ i ∈ S, Y i ^ q := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [ENNReal.zero_rpow_of_pos hq]
  have hc : (1 : ℝ≥0∞) ≤ S.card := by exact_mod_cast hS.card_pos
  rcases le_or_gt q 1 with hq1 | hq1
  · calc (∑ i ∈ S, Y i) ^ q ≤ ∑ i ∈ S, Y i ^ q := rpow_finset_sum_le S Y hq hq1
      _ = 1 * ∑ i ∈ S, Y i ^ q := (one_mul _).symm
      _ ≤ _ := by gcongr; exact ENNReal.one_le_rpow hc hq
  · calc (∑ i ∈ S, Y i) ^ q ≤ (S.card : ℝ≥0∞) ^ (q - 1) * ∑ i ∈ S, Y i ^ q :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow S Y hq1.le
      _ ≤ _ := by gcongr ?_ * _; exact ENNReal.rpow_le_rpow_of_exponent_le hc (by linarith)

/-- The constant of the square-function bound `lem:sq`. -/
def sqConst (m : ℕ) (s : ℝ) (L : ℕ) (C : ℝ) : ℝ≥0∞ :=
  (((2 * L + 1 : ℕ) : ℝ≥0∞) ^ (2 : ℝ)) ^ (s / 2) * ((2 * L + 1 : ℕ) : ℝ≥0∞) ^ (s / 2) *
    (((2 * L + 1 : ℕ) : ℝ≥0∞) * (vecConst m s (ENNReal.ofReal (C * phiL1 m)) *
      ENNReal.ofReal (lpSquareConst m 2 (mikhlinSmoothConst m) s)))

lemma sqConst_ne_top {s : ℝ} (hs : 1 < s) (L : ℕ) (C : ℝ) : sqConst m s L C ≠ ⊤ := by
  have hn : ((2 * L + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold sqConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) (ENNReal.mul_ne_top hn
    (ENNReal.mul_ne_top (vecConst_ne_top hs ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top))
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) hn)
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) hn

/-- **Lemma `lem:sq` on finitely many bands** (translated form): for `χ ∈ C_c^∞` supported in
`{2^{-L} ≤ |η| ≤ 2^L}` with `‖D^b χ‖ ≤ B` (`b ≤ m + 1`), `a ∈ ℝ^m` and `1 < s < ∞`,
`∫ (Σ_{k∈F} |(χ(2^{-k}D) f)(x + 2^{-k}a)|²)^{s/2} ≤ C ∫ |f|^s`, with
`C = sqConst m s L (C_m 2^{Lm} B (1 + |a|)^{m+1})` independent of `F`. Proof: the dyadic
reproduction `χ(2^{-k}D) = Σ_{|l| ≤ L} χ(2^{-k}D) P_{k+l}`, the translated majorant
`(1 + |a|)^{m+1} Φ_{k,m+1}`, Lemma `lem:vec` and the Littlewood–Paley inequality. -/
theorem sq_finset (hm : 1 ≤ m) {χ : E → ℂ} (hχ : IsCS χ) {L : ℕ}
    (hχL : ∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ (L : ℤ)) {B : ℝ}
    (hB : ∀ b ≤ m + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) (a : E) {s : ℝ} (hs : 1 < s)
    (F : Finset ℤ) (f : 𝓢(E, ℂ)) :
    ∫⁻ x, (∑ k ∈ F, ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ (s / 2) ≤
      sqConst m s L (maj2Const m (m + 1) * ((2 : ℝ) ^ (L : ℤ)) ^ m * B * (1 + ‖a‖) ^ (m + 1)) *
        ∫⁻ x, ‖f x‖ₑ ^ s := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  set R : ℝ := (2 : ℝ) ^ (L : ℤ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hsupp : Function.support χ ⊆ closedBall 0 R := fun η hη =>
    mem_closedBall_zero_iff.2 (hχL η hη).2
  set C : ℝ := maj2Const m (m + 1) * R ^ m * B * (1 + ‖a‖) ^ (m + 1) with hCdef
  have hC : 0 ≤ C := by have := maj2Const_nonneg (m := m) (m + 1); positivity
  set I := Finset.Icc (-(L : ℤ)) L with hI
  have hIcard : (I.card : ℝ≥0∞) = ((2 * L + 1 : ℕ) : ℝ≥0∞) := by
    rw [hI, Int.card_Icc]; congr 1; omega
  set q := s / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  set b : ℤ → ℤ → E → ℝ≥0∞ := fun k l x => convMaj volume
    (fun z => ENNReal.ofReal (phiRad m C k ‖z‖)) (fun y => ‖Pj (k + l) f y‖ₑ) x with hbdef
  have hpt : ∀ k x, ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ≤ ∑ l ∈ I, b k l x :=
    fun k x => by
      rw [smult_dil_eq_sum hχ hχL k f, schwartz_sum_apply]
      exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
        enorm_smult_dil_shift_le hχ hR0 hsupp hB a k _ x)
  have hpt2 : ∀ x, ∑ k ∈ F, ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2 ≤
      (I.card : ℝ≥0∞) ^ (2 : ℝ) * ∑ l ∈ I, ∑ k ∈ F, b k l x ^ 2 := fun x => by
    calc ∑ k ∈ F, ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2
        ≤ ∑ k ∈ F, (∑ l ∈ I, b k l x) ^ 2 :=
          Finset.sum_le_sum fun k _ => by gcongr; exact hpt k x
      _ ≤ ∑ k ∈ F, (I.card : ℝ≥0∞) ^ (2 : ℝ) * ∑ l ∈ I, b k l x ^ 2 :=
          Finset.sum_le_sum fun k _ => by
            have := rpow_sum_le_card_rpow_mul I (fun l => b k l x) (q := 2) two_pos
            simpa only [ENNReal.rpow_two] using this
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hκm : ∀ k : ℤ, Measurable fun z : E => ENNReal.ofReal (phiRad m C k ‖z‖) := fun k =>
    ENNReal.measurable_ofReal.comp ((measurable_phiRad C k).comp measurable_norm)
  have hbm : ∀ k l, Measurable (b k l) := fun k l =>
    measurable_convMaj volume (hκm k) (Pj (k + l) f).continuous.measurable.eNorm
  set V := vecConst m s (ENNReal.ofReal (C * phiL1 m)) with hV
  set CLP := ENNReal.ofReal (lpSquareConst m 2 (mikhlinSmoothConst m) s) with hCLP
  have hY : ∀ l ∈ I, ∫⁻ x, (∑ k ∈ F, b k l x ^ 2) ^ q ≤ V * (CLP * ∫⁻ x, ‖f x‖ₑ ^ s) :=
    fun l _ => by
      refine (vec_phiRad hm F (fun k => k) hC (a := fun k y => ‖Pj (k + l) f y‖ₑ)
        (fun k => (Pj (k + l) f).continuous.measurable.eNorm) hs).trans ?_
      gcongr
      calc ∫⁻ x, (∑ k ∈ F, ‖Pj (k + l) f x‖ₑ ^ 2) ^ (s / 2)
          ≤ ∫⁻ x, lpSquare (⇑f) x ^ s := lintegral_mono fun x => by
            rw [lpSquare, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * s = s / 2 by ring]
            gcongr
            calc ∑ k ∈ F, ‖Pj (k + l) f x‖ₑ ^ 2
                = ∑ j ∈ F.image (· + l), ‖lpDelta j f x‖ₑ ^ 2 := by
                  rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
                  simp_rw [lpDelta_eq_Pj]
              _ ≤ ∑' j, ‖lpDelta j f x‖ₑ ^ 2 := sum_le_tsum _
        _ ≤ CLP * ∫⁻ x, ‖f x‖ₑ ^ s := lintegral_lpSquare_le hm hs (f.memLp _ _)
  have hcq : ((I.card : ℝ≥0∞) ^ (2 : ℝ)) ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.natCast_ne_top _))
  have hcq' : (I.card : ℝ≥0∞) ^ q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.natCast_ne_top _)
  calc ∫⁻ x, (∑ k ∈ F, ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ q
      ≤ ∫⁻ x, ((I.card : ℝ≥0∞) ^ (2 : ℝ) * ∑ l ∈ I, ∑ k ∈ F, b k l x ^ 2) ^ q :=
        lintegral_mono fun x => by gcongr; exact hpt2 x
    _ ≤ ∫⁻ x, ((I.card : ℝ≥0∞) ^ (2 : ℝ)) ^ q *
          ((I.card : ℝ≥0∞) ^ q * ∑ l ∈ I, (∑ k ∈ F, b k l x ^ 2) ^ q) :=
        lintegral_mono fun x => by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          gcongr
          exact rpow_sum_le_card_rpow_mul I _ hq0
    _ = ((I.card : ℝ≥0∞) ^ (2 : ℝ)) ^ q *
          ((I.card : ℝ≥0∞) ^ q * ∑ l ∈ I, ∫⁻ x, (∑ k ∈ F, b k l x ^ 2) ^ q) := by
        rw [lintegral_const_mul' _ _ hcq, lintegral_const_mul' _ _ hcq',
          lintegral_finsetSum _ fun l _ =>
            (Finset.measurable_sum _ fun k _ => (hbm k l).pow_const 2).pow_const q]
    _ ≤ ((I.card : ℝ≥0∞) ^ (2 : ℝ)) ^ q *
          ((I.card : ℝ≥0∞) ^ q * ∑ _l ∈ I, V * (CLP * ∫⁻ x, ‖f x‖ₑ ^ s)) := by
        gcongr with l hl; exact hY l hl
    _ = sqConst m s L C * ∫⁻ x, ‖f x‖ₑ ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul, hIcard, sqConst, hq]; ring

/-- **Lemma `lem:sq`, translated form, all bands**: for `χ ∈ C_c^∞(\{2^{-L} ≤ |η| ≤ 2^L\})`,
`a ∈ ℝ^m`, `1 < s < ∞` and Schwartz `f`,
`∫ (Σ_{k∈ℤ} |(χ(2^{-k}D) f)(x + 2^{-k}a)|²)^{s/2} ≤ C ‖χ‖_{C^{m+1}}^s (1 + |a|)^{(m+1)s} ∫ |f|^s`
(the constant `sqConst` is homogeneous of degree `s` in `B (1 + |a|)^{m+1}` through `vecConst`;
monotone convergence from `sq_finset`). -/
theorem translated_square_function_Lp (hm : 1 ≤ m) {χ : E → ℂ} (hχ : IsCS χ) {L : ℕ}
    (hχL : ∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ (L : ℤ)) {B : ℝ}
    (hB : ∀ b ≤ m + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) (a : E) {s : ℝ} (hs : 1 < s)
    (f : 𝓢(E, ℂ)) :
    ∫⁻ x, (∑' k : ℤ, ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ (s / 2) ≤
      sqConst m s L (maj2Const m (m + 1) * ((2 : ℝ) ^ (L : ℤ)) ^ m * B * (1 + ‖a‖) ^ (m + 1)) *
        ∫⁻ x, ‖f x‖ₑ ^ s := by
  set u : ℤ → E → ℝ≥0∞ := fun k x => ‖smult (hχ.dil k).toS f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2
    with hu
  set G : ℕ → E → ℝ≥0∞ := fun J x => (∑ k ∈ Finset.Icc (-(J : ℤ)) J, u k x) ^ (s / 2) with hG
  have hpt : ∀ x, (∑' k, u k x) ^ (s / 2) = liminf (fun J => G J x) atTop := fun x =>
    (((ENNReal.continuous_rpow_const (y := s / 2)).tendsto _).comp
      (tendsto_sum_Icc_tsum fun k => u k x)).liminf_eq.symm
  have hum : ∀ k, Measurable (u k) := fun k =>
    ((smult (hχ.dil k).toS f).continuous.comp (continuous_id.add continuous_const)).measurable.eNorm.pow_const 2
  have hGm : ∀ J, AEMeasurable (G J) volume := fun J =>
    ((Finset.measurable_sum _ fun k _ => hum k).pow_const _).aemeasurable
  calc ∫⁻ x, (∑' k, u k x) ^ (s / 2) = ∫⁻ x, liminf (fun J => G J x) atTop :=
        lintegral_congr hpt
    _ ≤ liminf (fun J => ∫⁻ x, G J x) atTop := lintegral_liminf_le' hGm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun J =>
        sq_finset hm hχ hχL hB a hs _ f)

/-- **Uniform translated square function.** The constant is fixed before choosing
the symbol, its seminorm bound or the translation vector. -/
theorem translated_square_function_uniform (hm : 1 ≤ m) {s : ℝ} (hs : 1 < s) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (χ : E → ℂ), IsCS χ →
      (∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ (L : ℤ)) →
      ∀ (B : ℝ), (∀ b ≤ m + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) →
      ∀ (a : E) (f : 𝓢(E, ℂ)),
      ∫⁻ x, (∑' k : ℤ, ‖symbolOp (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) f
        (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ (s / 2) ≤
        K * ENNReal.ofReal (B * (1 + ‖a‖) ^ (m + 1)) ^ s * ∫⁻ x, ‖f x‖ₑ ^ s := by
  let C := maj2Const m (m + 1) * ((2 : ℝ) ^ (L : ℤ)) ^ m
  refine ⟨sqConst m s L C, sqConst_ne_top hs L _, fun χ hχ hχL B hB a f => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have he : sqConst m s L (C * B * (1 + ‖a‖) ^ (m + 1)) =
      sqConst m s L C * ENNReal.ofReal (B * (1 + ‖a‖) ^ (m + 1)) ^ s := by
    have hscale : C * B * (1 + ‖a‖) ^ (m + 1) * phiL1 m =
        B * (1 + ‖a‖) ^ (m + 1) * (C * phiL1 m) := by ring
    unfold sqConst
    rw [hscale, ENNReal.ofReal_mul (by positivity), vecConst_mul m hs]
    ring
  have h := translated_square_function_Lp hm hχ hχL hB a hs f
  have e : ∀ k : ℤ,
      ⇑(smult (hχ.dil k).toS f) = symbolOp (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) ⇑f :=
    fun k => smult_eq_symbolOp _ _
  rw [← he]
  simpa only [e] using h

/-- **`L^p` by duality against Schwartz functions**: if `|∫ f g| ≤ K ‖g‖_{p'}` for every
Schwartz `g`, then `‖f‖_p ≤ K` (norming by simple functions approximated in `L^{p'}`). -/
theorem eLpNorm_le_of_pairing {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) {K : ℝ≥0∞}
    (hS : ∀ g : 𝓢(E, ℂ),
      ‖∫ x, f x * g x‖ₑ ≤ K * eLpNorm (⇑g) (ENNReal.ofReal p.conjExponent) volume) :
    eLpNorm (⇑f) (ENNReal.ofReal p) volume ≤ K := by
  set q := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 := hpq.symm.pos
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    holderConjugate_ennreal_ofReal hpq
  have hqne0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  refine eLpNorm_le_of_forall_simpleFunc (q' := ENNReal.ofReal q)
    f.continuous.aestronglyMeasurable fun g hg _ => ?_
  have hgq : MemLp (⇑g) (ENNReal.ofReal q) volume := eLpNorm_simpleFunc_lt_top hg _
  have hfp : MemLp (⇑f) (ENNReal.ofReal p) volume := f.memLp _ _
  by_cases hg0 : eLpNorm (⇑g) (ENNReal.ofReal q) volume = 0
  · have hz : (⇑g : E → ℂ) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hqne0).1 hg0
    have : ∫ x, f x * g x = 0 := by
      have h' : (fun x => f x * g x) =ᵐ[volume] fun _ => (0 : ℂ) := hz.mono fun x hx => by
        simp only [Pi.zero_apply] at hx; simp [hx]
      rw [integral_congr_ae h', integral_zero]
    rw [this, eNorm_zero]; exact zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
  have hKfin : K ≠ ⊤ := by
    intro h; rw [h, ENNReal.top_mul hg0] at hb; exact lt_irrefl _ hb
  have hffin : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≠ ⊤ := hfp.eLpNorm_ne_top
  set L := (K + eLpNorm (⇑f) (ENNReal.ofReal p) volume).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  set δ : ℝ := ε / (L + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hpq.symm.lt.le
  obtain ⟨g₀, hg1, hg2, hg3⟩ := hgq.exist_eLpNorm_sub_le hqtop hq1 hδ0
  set g' : 𝓢(E, ℂ) := hg1.toSchwartzMap hg2 with hg'
  have hgc : (⇑g' : E → ℂ) = g₀ := rfl
  rw [← hgc] at hg3
  have hdiff : MemLp ((⇑g : E → ℂ) - ⇑g') (ENNReal.ofReal q) volume := hgq.sub (g'.memLp _ _)
  have hsplit : ∫ x, f x * g x = (∫ x, f x * g' x) + ∫ x, f x * ((⇑g : E → ℂ) - ⇑g') x := by
    have h1 : Integrable (fun x => f x * g' x) volume :=
      hfp.integrable_mul (g'.memLp (ENNReal.ofReal q) volume)
    have h2 : Integrable (fun x => f x * ((⇑g : E → ℂ) - ⇑g') x) volume :=
      hfp.integrable_mul hdiff
    rw [← integral_add h1 h2]
    congr 1; funext x; simp [mul_sub]
  have hg'le : eLpNorm (⇑g') (ENNReal.ofReal q) volume
      ≤ eLpNorm (⇑g) (ENNReal.ofReal q) volume + ENNReal.ofReal δ := by
    have e : (⇑g' : E → ℂ) = ⇑g - (⇑g - ⇑g') := by abel
    rw [e]
    exact (eLpNorm_sub_le hq1).trans (by gcongr)
  calc ‖∫ x, f x * g x‖ₑ
      ≤ ‖(∫ x, f x * g' x)‖ₑ + ‖∫ x, f x * ((⇑g : E → ℂ) - ⇑g') x‖ₑ := by
        rw [hsplit]; exact eNorm_add_le _ _
    _ ≤ K * eLpNorm (⇑g') (ENNReal.ofReal q) volume
          + eLpNorm (⇑f) (ENNReal.ofReal p) volume
            * eLpNorm ((⇑g : E → ℂ) - ⇑g') (ENNReal.ofReal q) volume := by
        gcongr
        · exact hS g'
        · exact enorm_integral_mul_le hfp.aestronglyMeasurable hdiff.aestronglyMeasurable
    _ ≤ K * (eLpNorm (⇑g) (ENNReal.ofReal q) volume + ENNReal.ofReal δ)
          + eLpNorm (⇑f) (ENNReal.ofReal p) volume * ENNReal.ofReal δ := by gcongr
    _ = K * eLpNorm (⇑g) (ENNReal.ofReal q) volume
          + (K + eLpNorm (⇑f) (ENNReal.ofReal p) volume) * ENNReal.ofReal δ := by ring
    _ ≤ K * eLpNorm (⇑g) (ENNReal.ofReal q) volume + ε := by
        gcongr
        rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hKfin, hffin⟩), ← hL,
          ← ENNReal.ofReal_mul hL0, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
          ENNReal.coe_toReal, hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Reproduction under the pairing**: if `σ = 1` wherever `𝓕G(−ξ) ≠ 0`, then
`∫ G · σ(D)h = ∫ G h` (Parseval `∫ 𝓕⁻G · 𝓕u = ∫ G u`). -/
lemma integral_mul_smult_eq {G h σ : 𝓢(E, ℂ)} (hσ : ∀ ξ, 𝓕 (⇑G) (-ξ) ≠ 0 → σ ξ = 1) :
    ∫ x, G x * smult σ h x = ∫ x, G x * h x := by
  have key : ∀ u : 𝓢(E, ℂ), ∫ x, G x * u x = ∫ ξ, 𝓕⁻ (⇑G) ξ * 𝓕 (⇑u) ξ := fun u => by
    have := SchwartzMap.integral_fourierInv_mul_eq G (𝓕 u)
    rw [FourierTransform.fourierInv_fourier_eq, SchwartzMap.fourierInv_coe,
      SchwartzMap.fourier_coe] at this
    exact this.symm
  rw [key, key]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [fourier_smult]
  by_cases hξ : 𝓕⁻ (⇑G) ξ = 0
  · rw [hξ, zero_mul, zero_mul]
  · rw [hσ ξ (by rwa [Real.fourierInv_eq_fourier_neg] at hξ), one_mul]

/-- Outer plateau of the annular cutoff `d̃`. -/
def dtOut : ContDiffBump (0 : E) := ⟨8, 16, by norm_num, by norm_num⟩

/-- Inner plateau of the annular cutoff `d̃`. -/
def dtIn : ContDiffBump (0 : E) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- **The annular cutoff `d̃`**: `= 1` on `{1/8 ≤ |η| ≤ 8}`, supported in `{1/16 < |η| < 16}`. -/
def dtilC (η : E) : ℂ := ((dtOut η - dtIn η : ℝ) : ℂ)

lemma isCS_dtilC : IsCS (dtilC (m := m)) :=
  ⟨ofRealCLM.contDiff.comp (dtOut.contDiff.sub dtIn.contDiff),
    HasCompactSupport.intro (isCompact_closedBall (0 : E) 16) fun ξ hξ => by
      rw [mem_closedBall, dist_zero_right, not_le] at hξ
      have h1 : dtOut ξ = 0 := dtOut.zero_of_le_dist (by
        rw [dist_zero_right]; exact (show dtOut.rOut = (16 : ℝ) from rfl) ▸ hξ.le)
      have h2 : dtIn ξ = 0 := dtIn.zero_of_le_dist (by
        rw [dist_zero_right, show dtIn.rOut = (1 / 8 : ℝ) from rfl]; linarith)
      simp [dtilC, h1, h2]⟩

lemma dtilC_eq_one {η : E} (h1 : 1 / 8 ≤ ‖η‖) (h2 : ‖η‖ ≤ 8) : dtilC η = 1 := by
  have e1 : dtOut η = 1 := dtOut.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]; exact h2)
  have e2 : dtIn η = 0 := dtIn.zero_of_le_dist (by rw [dist_zero_right]; exact h1)
  simp [dtilC, e1, e2]

lemma dtilC_support {η : E} (h : dtilC η ≠ 0) :
    (2 : ℝ) ^ (-((4 : ℕ) : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ ((4 : ℕ) : ℤ) := by
  have e4 : (2 : ℝ) ^ (-((4 : ℕ) : ℤ)) = 1 / 16 := by norm_num
  have e4' : (2 : ℝ) ^ ((4 : ℕ) : ℤ) = 16 := by norm_num
  rw [e4, e4']
  constructor
  · by_contra hc
    push Not at hc
    have e1 : dtOut η = 1 := dtOut.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, show dtOut.rIn = (8 : ℝ) from rfl]; linarith)
    have e2 : dtIn η = 1 := dtIn.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, show dtIn.rIn = (1 / 16 : ℝ) from rfl]; linarith)
    exact h (by simp [dtilC, e1, e2])
  · by_contra hc
    push Not at hc
    have e1 : dtOut η = 0 := dtOut.zero_of_le_dist (by
      rw [dist_zero_right, show dtOut.rOut = (16 : ℝ) from rfl]; linarith)
    have e2 : dtIn η = 0 := dtIn.zero_of_le_dist (by
      rw [dist_zero_right, show dtIn.rOut = (1 / 8 : ℝ) from rfl]; linarith)
    exact h (by simp [dtilC, e1, e2])

/-- The cutoff `d̃(2^{-k}·)` is `1` on the annulus `{2^{k-3} ≤ |ξ| ≤ 2^{k+3}}`. -/
lemma dtilC_dil_eq_one {k : ℤ} {ξ : E} (h1 : (2 : ℝ) ^ (k - 3) ≤ ‖ξ‖)
    (h2 : ‖ξ‖ ≤ (2 : ℝ) ^ (k + 3)) : dtilC ((2 : ℝ) ^ (-k) • ξ) = 1 := by
  have hk : (0 : ℝ) < 2 ^ (-k) := zpow_pos two_pos _
  refine dtilC_eq_one ?_ ?_
  · rw [norm_zpow_smul]
    calc (1 / 8 : ℝ) = 2 ^ (-k) * 2 ^ (k - 3) := by
          rw [← zpow_add₀ two_ne_zero, show -k + (k - 3) = -3 by ring]; norm_num
      _ ≤ _ := by gcongr
  · rw [norm_zpow_smul]
    calc 2 ^ (-k) * ‖ξ‖ ≤ 2 ^ (-k) * 2 ^ (k + 3) := by gcongr
      _ = 8 := by rw [← zpow_add₀ two_ne_zero, show -k + (k + 3) = 3 by ring]; norm_num

/-- **The converse square-function bound of Lemma `lem:sq`**: if `𝓕F_k` lives in
`{2^{k-3} ≤ |ξ| ≤ 2^{k+3}}` for every `k` in the finite set `F`, then
`‖Σ_k F_k‖_s ≤ C_s ‖(Σ_k |F_k|²)^{1/2}‖_s`. Pair with Schwartz `g`, insert `d̃_k` on `g`
(`integral_mul_smult_eq`), Cauchy–Schwarz in `k`, Hölder `(s, s')`, the direct bound at `s'`
(`sq_finset`, `a = 0`) and duality (`eLpNorm_le_of_pairing`). -/
theorem converse_square_function_Lp (hm : 1 ≤ m) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : Finset ℤ) (g : ℤ → 𝓢(E, ℂ)),
      (∀ k ∈ F, FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (g k)) →
      eLpNorm (⇑(∑ k ∈ F, g k)) (ENNReal.ofReal s) volume ≤
        C * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) := by
  obtain ⟨B, -, hB⟩ := (isCS_dtilC (m := m)).cpt.exists_bound_iteratedFDeriv
    isCS_dtilC.smooth (m + 1)
  set s' := s.conjExponent with hs'
  have hss' : s.HolderConjugate s' := Real.HolderConjugate.conjExponent hs
  have hs'1 : 1 < s' := hss'.symm.lt
  have hs0 := hss'.pos
  have hs'0 := hss'.symm.pos
  set K := sqConst m s' 4
    (maj2Const m (m + 1) * ((2 : ℝ) ^ ((4 : ℕ) : ℤ)) ^ m * B * (1 + ‖(0 : E)‖) ^ (m + 1))
    with hK
  refine ⟨K ^ (1 / s'), ENNReal.rpow_ne_top_of_nonneg (by positivity) (sqConst_ne_top hs'1 _ _),
    fun F g hg => ?_⟩
  set D : ℤ → 𝓢(E, ℂ) → 𝓢(E, ℂ) := fun k h => smult (isCS_dtilC.dil k).toS h with hD
  have hsq : ∀ h : 𝓢(E, ℂ),
      ∫⁻ x, (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (s' / 2) ≤ K * ∫⁻ x, ‖h x‖ₑ ^ s' := fun h => by
    have := sq_finset hm isCS_dtilC (L := 4) (fun η hη => dtilC_support hη) hB 0 hs'1 F h
    simpa only [smul_zero, add_zero] using this
  refine eLpNorm_le_of_pairing hs _ fun h => ?_
  have hrep : ∀ k ∈ F, ∫ x, g k x * h x = ∫ x, g k x * D k h x := fun k hk =>
    (integral_mul_smult_eq fun ξ hξ => by
      obtain ⟨h1, h2⟩ := hg k hk _ hξ
      rw [norm_neg] at h1 h2
      exact dtilC_dil_eq_one h1 h2).symm
  have hint : ∀ k ∈ F, Integrable (fun x => g k x * D k h x) := fun k _ =>
    ((g k).memLp 2 volume).integrable_mul ((D k h).memLp 2 volume)
  have hsum : ∫ x, (∑ k ∈ F, g k) x * h x = ∫ x, ∑ k ∈ F, g k x * D k h x := by
    simp_rw [schwartz_sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => (show Integrable (fun x => g k x * h x) volume from
        ((g k).memLp 2 volume).integrable_mul (h.memLp 2 volume)), integral_finsetSum _ hint]
    exact Finset.sum_congr rfl hrep
  have hAm : AEMeasurable (fun x => (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    ((Finset.measurable_sum _ fun k _ => (g k).continuous.measurable.eNorm.pow_const 2).pow_const
      _).aemeasurable
  have hBm : AEMeasurable (fun x => (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    ((Finset.measurable_sum _ fun k _ => (D k h).continuous.measurable.eNorm.pow_const 2).pow_const
      _).aemeasurable
  calc ‖∫ x, (∑ k ∈ F, g k) x * h x‖ₑ = ‖∫ x, ∑ k ∈ F, g k x * D k h x‖ₑ := by rw [hsum]
    _ ≤ ∫⁻ x, ‖∑ k ∈ F, g k x * D k h x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        lintegral_mono fun x => enorm_sum_mul_le F _ _
    _ ≤ (∫⁻ x, ((∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ s) ^ (1 / s) *
          (∫⁻ x, ((∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ s') ^ (1 / s') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hss' hAm hBm
    _ = (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) *
          (∫⁻ x, (∑ k ∈ F, ‖D k h x‖ₑ ^ 2) ^ (s' / 2)) ^ (1 / s') := by
        congr 1
        · congr 1; refine lintegral_congr fun x => ?_; rw [← ENNReal.rpow_mul]; congr 1; ring
        · congr 1; refine lintegral_congr fun x => ?_; rw [← ENNReal.rpow_mul]; congr 1; ring
    _ ≤ (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) *
          (K * ∫⁻ x, ‖h x‖ₑ ^ s') ^ (1 / s') := by gcongr; exact hsq h
    _ = K ^ (1 / s') * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s) *
          eLpNorm (⇑h) (ENNReal.ofReal s.conjExponent) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hs'0) ENNReal.ofReal_ne_top
          h.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hs'0.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        ring

end LPPieces

/-! ### The operator `𝒜₁ = i a₁(D)` on Schwartz functions, and Lemma `lem:maj`(4) lowpass -/

section OpASchwartz

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `|a₁(ξ)| ≤ C_a |ξ|` for `a₁` homogeneous of degree one and continuous off `0`. -/
lemma exists_bound_a₁ {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ ξ, |a₁ ξ| ≤ Ca * ‖ξ‖ := by
  have hcont : ContinuousOn a₁ (sphere (0 : E) 1) := ha.continuousOn.mono fun η hη => by
    simp only [mem_compl_iff, mem_singleton_iff]; rintro rfl; simp at hη
  obtain ⟨Ca, hCa⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hcont
  refine ⟨max Ca 0, le_max_right _ _, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp [a₁_zero hhom]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hu : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have e : a₁ ξ = ‖ξ‖ * a₁ (‖ξ‖⁻¹ • ξ) := by
    rw [hhom _ (inv_pos.2 hn), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [e, abs_mul, abs_of_pos hn, mul_comm]
  gcongr
  have := hCa _ hu
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma measurable_a₁ {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) : Measurable a₁ :=
  measurable_of_continuousOn_compl_singleton 0 ha.continuousOn

lemma contDiffOn_Ia₁ {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun ξ => I * (a₁ ξ : ℂ)) {0}ᶜ :=
  contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn ha)

/-- `i a₁ 𝓕f` is integrable for Schwartz `f`. -/
lemma integrable_opA_symbol {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f : 𝓢(E, ℂ)) :
    Integrable (fun ξ => I * (a₁ ξ : ℂ) * 𝓕 (⇑f) ξ) := by
  obtain ⟨Ca, -, hCa⟩ := exists_bound_a₁ ha hhom
  have hFc : Continuous (𝓕 (⇑f)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
  have hm : AEStronglyMeasurable (fun ξ => I * (a₁ ξ : ℂ) * 𝓕 (⇑f) ξ) volume :=
    (aestronglyMeasurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_a₁ ha)).aestronglyMeasurable).mul
      hFc.aestronglyMeasurable
  refine Integrable.mono' (((𝓕 f).integrable_pow_mul volume 1).const_mul Ca) hm
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_one,
    SchwartzMap.fourier_coe]
  calc |a₁ ξ| * ‖𝓕 (⇑f) ξ‖ ≤ Ca * ‖ξ‖ * ‖𝓕 (⇑f) ξ‖ := by gcongr; exact hCa ξ
    _ = _ := by ring

lemma integrable_exp_smul {g : E → ℂ} (hg : Integrable g) (x : E) :
    Integrable (fun ξ => 𝐞 (inner ℝ ξ x) • g ξ) := by
  have h := hg.bdd_mul (c := 1) (f := fun ξ => ((𝐞 (inner ℝ ξ x) : Circle) : ℂ)) (by fun_prop)
    (Eventually.of_forall fun ξ => by simp)
  simpa only [Circle.smul_def, smul_eq_mul] using h

/-- Linearity of `𝒜₁` on finite sums of Schwartz functions. -/
lemma opA_sum {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {ι : Type*} (s : Finset ι)
    (g : ι → 𝓢(E, ℂ)) (x : E) :
    opA a₁ ⇑(∑ i ∈ s, g i) x = ∑ i ∈ s, opA a₁ ⇑(g i) x := by
  have h := sum_symbolOp s (fun _ => fun ξ => I * (a₁ ξ : ℂ)) (fun i => ⇑(g i))
    (fun i _ => integrable_opA_symbol ha hhom (g i)) x
  simp only [opA]
  rw [h, symbolOp]
  refine congrArg (fun G : E → ℂ => 𝓕⁻ G x) (funext fun ξ => ?_)
  rw [fourier_coe_sum, Finset.mul_sum]

lemma opA_sub {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f g : 𝓢(E, ℂ)) (x : E) :
    opA a₁ ⇑(f - g) x = opA a₁ ⇑f x - opA a₁ ⇑g x := by
  simp only [opA, symbolOp, Real.fourierInv_eq]
  rw [← integral_sub (integrable_exp_smul (integrable_opA_symbol ha hhom f) x)
    (integrable_exp_smul (integrable_opA_symbol ha hhom g) x)]
  congr 1; funext ξ; rw [fourier_coe_sub, ← smul_sub, mul_sub]

lemma opA_add {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f g : 𝓢(E, ℂ)) (x : E) :
    opA a₁ ⇑(f + g) x = opA a₁ ⇑f x + opA a₁ ⇑g x := by
  simp only [opA, symbolOp, Real.fourierInv_eq]
  rw [← integral_add (integrable_exp_smul (integrable_opA_symbol ha hhom f) x)
    (integrable_exp_smul (integrable_opA_symbol ha hhom g) x)]
  congr 1; funext ξ; rw [fourier_coe_add, ← smul_add, mul_add]

/-- The symbol `i a₁ σ` of `𝒜₁ σ(D)`, for `σ ∈ C_c^∞` vanishing near `0`. -/
lemma IsCS.mulA {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) {σ : E → ℂ} (hσ : IsCS σ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h0 : ∀ ξ : E, ‖ξ‖ < r₀ → σ ξ = 0) :
    IsCS (fun ξ => I * (a₁ ξ : ℂ) * σ ξ) :=
  hσ.mul_of_vanish (contDiffOn_Ia₁ ha) hr₀ h0

/-- **`𝒜₁` on band-limited functions** is a Schwartz multiplier: `𝒜₁ σ(D) f = (i a₁ σ)(D) f`. -/
lemma opA_smult {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) {σ : E → ℂ} (hσ : IsCS σ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h0 : ∀ ξ : E, ‖ξ‖ < r₀ → σ ξ = 0) (f : 𝓢(E, ℂ)) :
    opA a₁ ⇑(smult hσ.toS f) = ⇑(smult (hσ.mulA ha hr₀ h0).toS f) := by
  funext x
  rw [smult_eq_symbolOp (hσ.mulA ha hr₀ h0).toS f]
  simp only [opA, symbolOp]
  refine congrArg (fun G : E → ℂ => 𝓕⁻ G x) (funext fun ξ => ?_)
  rw [fourier_smult, IsCS.toS_apply, IsCS.toS_apply]; ring

/-- `𝒜₁ f = (i a₁ σ)(D) f` whenever `σ = 1` on the Fourier support of `f`. -/
lemma opA_eq_smult_of_eq_one {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) {σ : E → ℂ}
    (hσ : IsCS σ) {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ ξ : E, ‖ξ‖ < r₀ → σ ξ = 0) {f : 𝓢(E, ℂ)}
    (hf : ∀ ξ, 𝓕 (⇑f) ξ ≠ 0 → σ ξ = 1) :
    opA a₁ ⇑f = ⇑(smult (hσ.mulA ha hr₀ h0).toS f) := by
  conv_lhs => rw [← smult_eq_self (σ := hσ.toS) hf]
  exact opA_smult ha hσ hr₀ h0 f

/-- `|(K ∗ f)(x)| ≤ ‖Ψ‖₁ M f(x)` for the majorant `C Φ_{k,m+1}` (Lemma `lem:maj`(1)). -/
lemma convMaj_phiRad_le_maximal (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C) (k : ℤ) {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (x : E) :
    convMaj volume (fun z => ENNReal.ofReal (phiRad m C k ‖z‖)) (fun y => ‖f y‖ₑ) x ≤
      ENNReal.ofReal (C * phiL1 m) * hlMaximal volume f x := by
  have := nontrivial_euclidean hm
  have h := lintegral_radial_mul_le_hlMaximal volume (antitoneOn_phiRad (m := m) hC k)
    (fun r hr => phiRad_nonneg (m := m) hC k hr) hf x
  rw [lintegral_phiRad hC] at h
  exact h

/-- **Dyadic pieces of `𝒜₁`** (Lemma `lem:maj`(4), kernel claim, applied): for a real smooth
profile `dt` vanishing near `0` and compactly supported,
`|(i a₁ dt(2^{-k}·))(D) f(x)| ≤ C 2^k M f(x)`, uniformly in `k`. -/
lemma opA_dyadic_bound (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {dt : E → ℝ}
    (hdt : ContDiff ℝ ∞ dt) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : 0 ≤ R)
    (hdt0 : ∀ ξ : E, ‖ξ‖ < r₀ → dt ξ = 0) (hdtR : Function.support dt ⊆ closedBall 0 R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (f : 𝓢(E, ℂ)) (x : E),
      ‖𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * (dt ((2 : ℝ) ^ (-k) • ξ) : ℂ) * 𝓕 (⇑f) ξ) x‖ₑ ≤
        ENNReal.ofReal (C * 2 ^ k) * hlMaximal volume (⇑f) x := by
  obtain ⟨C, hC0, hC⟩ := maj4_kernel_bound ha hhom hdt hr₀ hR hdt0 hdtR (m + 1)
  refine ⟨C * phiL1 m, mul_nonneg hC0 phiL1_nonneg, fun k f x => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hdtc : IsCS (fun ξ : E => ((dt ξ : ℝ) : ℂ)) :=
    ⟨ofRealCLM.contDiff.comp hdt, HasCompactSupport.intro (isCompact_closedBall 0 R)
      fun ξ hξ => by
        have : dt ξ = 0 := by
          by_contra h; exact hξ (hdtR h)
        simp [this]⟩
  have hv : ∀ ξ : E, ‖ξ‖ < r₀ * 2 ^ k → ((dt ((2 : ℝ) ^ (-k) • ξ) : ℝ) : ℂ) = 0 := fun ξ hξ => by
    rw [hdt0 _ (by
      rw [norm_zpow_smul, zpow_neg, inv_mul_lt_iff₀ h2]; linarith)]; simp
  set hσ := (hdtc.dil k).mulA ha (mul_pos hr₀ h2) hv with hσdef
  have e : 𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * (dt ((2 : ℝ) ^ (-k) • ξ) : ℂ) * 𝓕 (⇑f) ξ) =
      ⇑(smult hσ.toS f) := by
    rw [smult_eq_symbolOp, symbolOp]; rfl
  rw [e, smult_eq_kconv]
  refine (enorm_kconv_le_convMaj (ψ := fun z => phiRad m (C * 2 ^ k) k ‖z‖) (fun z => ?_) _ x).trans ?_
  · rw [IsCS.coe_toS]
    refine (hC k z).trans (le_of_eq ?_)
    unfold phiRad
    rw [pow_succ]; ring
  · refine (convMaj_phiRad_le_maximal hm (by positivity) k f.continuous.aestronglyMeasurable
      x).trans (le_of_eq ?_)
    congr 2; ring

/-- `Σ_{a ≤ i ≤ b} 2^i ≤ 2^{b+1}`. -/
lemma sum_zpow_Icc_le (a b : ℤ) : ∑ i ∈ Finset.Icc a b, (2 : ℝ) ^ i ≤ 2 ^ (b + 1) := by
  by_cases hab : a ≤ b + 1
  · have h := sum_Icc_telescope' (fun i => (2 : ℝ) ^ (i + 1)) hab
    have e : ∀ i : ℤ, (2 : ℝ) ^ (i + 1) - 2 ^ (i - 1 + 1) = 2 ^ i := fun i => by
      rw [sub_add_cancel, zpow_add_one₀ two_ne_zero]; ring
    simp only [e] at h
    rw [h, sub_add_cancel]
    linarith [zpow_pos (two_pos : (0 : ℝ) < 2) a]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- **Lemma `lem:maj`(4), second claim**: for `a₁` homogeneous of degree one and smooth off `0`,
`|𝒜₁ S_j v(x)| ≤ C 2^j M v(x)` for every Schwartz `v`, `j ∈ ℤ`, `x`. Write
`S_j = S_L + Σ_{L < l ≤ j} P_l`; each `𝒜₁ P_l` has kernel `≤ C 2^l Φ_{l,m+1}`
(`opA_dyadic_bound`, from `maj4_kernel_bound`), so it contributes `C 2^l M v`, and the geometric
sum is `≤ C 2^{j+1} M v`; the remainder `|𝒜₁ S_L v(x)| ≤ C_a 2^{L+1} ‖𝓕v‖₁ → 0` as `L → −∞`.
No smoothness of `a₁` at `ξ = 0` is used. -/
theorem maj4_lowpass_bound (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (v : 𝓢(E, ℂ)) (x : E),
      ‖opA a₁ ⇑(Sj j v) x‖ₑ ≤ ENNReal.ofReal (C * 2 ^ j) * hlMaximal volume (⇑v) x := by
  obtain ⟨C, hC0, hC⟩ := opA_dyadic_bound hm ha hhom (dt := lpPsi) contDiff_lpPsi
    (r₀ := 1 / 2) (R := 2) (by norm_num) (by norm_num)
    (fun ξ hξ => lpPsi_eq_zero_of_le hξ.le)
    (fun ξ hξ => mem_closedBall_zero_iff.2 (by
      by_contra h; exact hξ (lpPsi_eq_zero_of_ge (not_le.1 h).le)))
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_a₁ ha hhom
  refine ⟨2 * C, by positivity, fun j v x => ?_⟩
  set N := ∫ ξ, ‖𝓕 (⇑v) ξ‖ with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hFi : Integrable (𝓕 (⇑v)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 v).integrable
  have hP : ∀ i : ℤ, ‖opA a₁ ⇑(Pj i v) x‖ₑ ≤ ENNReal.ofReal (C * 2 ^ i) * hlMaximal volume (⇑v) x :=
    fun i => by
      refine le_of_eq_of_le ?_ (hC i v x)
      simp only [opA, symbolOp]
      refine congrArg (fun G : E → ℂ => ‖𝓕⁻ G x‖ₑ) (funext fun ξ => ?_)
      rw [fourier_Pj, lpPsiC]; ring
  have hlow : ∀ L : ℤ, ‖opA a₁ ⇑(Sj L v) x‖ ≤ Ca * 2 ^ (L + 1) * N := fun L => by
    simp only [opA, symbolOp]
    rw [Real.fourierInv_eq_fourier_neg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
    rw [hN, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hFi.norm.const_mul _) (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [fourier_Sj, norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    by_cases hb : bumpC ((2 : ℝ) ^ (-L) • ξ) = 0
    · rw [hb, norm_zero, zero_mul, mul_zero]; positivity
    have hξ : ‖ξ‖ < 2 ^ (L + 1) := by
      by_contra hc
      refine hb (bumpC_eq_zero ?_)
      rw [norm_zpow_smul]
      calc (2 : ℝ) = 2 ^ (-L) * 2 ^ (L + 1) := by
            rw [← zpow_add₀ two_ne_zero, show -L + (L + 1) = 1 by ring, zpow_one]
        _ ≤ _ := by gcongr; exact not_lt.1 hc
    have hb1 : ‖bumpC ((2 : ℝ) ^ (-L) • ξ)‖ ≤ 1 := by
      rw [bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lpBump m).nonneg]
      exact (lpBump m).le_one
    calc |a₁ ξ| * (‖bumpC ((2 : ℝ) ^ (-L) • ξ)‖ * ‖𝓕 (⇑v) ξ‖)
        ≤ (Ca * ‖ξ‖) * (1 * ‖𝓕 (⇑v) ξ‖) := by gcongr; exact hCa ξ
      _ ≤ (Ca * 2 ^ (L + 1)) * (1 * ‖𝓕 (⇑v) ξ‖) := by gcongr
      _ = Ca * 2 ^ (L + 1) * ‖𝓕 (⇑v) ξ‖ := by ring
  have hdec : ∀ L : ℤ, L < j → ‖opA a₁ ⇑(Sj j v) x‖ₑ ≤
      ENNReal.ofReal (Ca * 2 ^ (L + 1) * N) +
        ENNReal.ofReal (2 * C * 2 ^ j) * hlMaximal volume (⇑v) x := fun L hL => by
    have hsplit : Sj j v = Sj L v + ∑ i ∈ Finset.Icc (L + 1) j, Pj i v := by
      rw [sum_Pj_eq (by omega), add_sub_cancel_right]; abel
    rw [hsplit, opA_add ha hhom, opA_sum ha hhom]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hlow L)
    · refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hP i).trans ?_)
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      gcongr
      rw [← Finset.mul_sum]
      calc C * ∑ i ∈ Finset.Icc (L + 1) j, (2 : ℝ) ^ i ≤ C * 2 ^ (j + 1) := by
            gcongr; exact sum_zpow_Icc_le _ _
        _ = 2 * C * 2 ^ j := by rw [zpow_add_one₀ two_ne_zero]; ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / (2 * (Ca + 1) * (N + 1)) by
    positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  set L : ℤ := min (j - 1) (-(n : ℤ) - 1) with hL
  have hLj : L < j := lt_of_le_of_lt (min_le_left _ _) (by omega)
  have hsmall : Ca * 2 ^ (L + 1) * N ≤ ε := by
    have h1 : (2 : ℝ) ^ (L + 1) ≤ (1 / 2) ^ n := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    have h2 : (0 : ℝ) < 2 ^ (L + 1) := zpow_pos two_pos _
    calc Ca * 2 ^ (L + 1) * N ≤ (Ca + 1) * (N + 1) * 2 ^ (L + 1) := by nlinarith
      _ ≤ (Ca + 1) * (N + 1) * (ε / (2 * (Ca + 1) * (N + 1))) := by
          gcongr; exact h1.trans hn.le
      _ = ε / 2 := by field_simp
      _ ≤ ε := by linarith [hε]
  refine (hdec L hLj).trans ?_
  rw [add_comm]
  gcongr
  exact (ENNReal.ofReal_le_ofReal hsmall).trans (by simp)

end OpASchwartz

end VacuumTransport
