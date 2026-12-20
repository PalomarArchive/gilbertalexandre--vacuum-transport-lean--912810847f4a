module

public import VacuumTransport.HarmonicAnalysis.Commutators
public import VacuumTransport.HarmonicAnalysis.RieszThorin
public import VacuumTransport.LpAndDiagonalCollar.DiagonalCollar
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Lemma 20 (`caploc`) for concrete Fourier-side trilinear forms

* **The trilinear form** (`triForm`): `Λ_σ(f₁, f₂, f₃) = ∫∫ σ(ξ₁, ξ₂) 𝓕f₁(ξ₁) 𝓕f₂(ξ₂) 𝓕f₃(−ξ₁ − ξ₂)`
  on Schwartz inputs (`𝓕` normalized by `e^{−2πi⟨x,ξ⟩}`).
* **Separation of product symbols** (`triForm_prod`, Fubini on `E × (E × E)`):
  `Λ_{a⊗b}(f₁, f₂, f₃) = ∫ (a(D)f₁)(b(D)f₂) f₃`; modulations act as translations
  (`symbolOp_modulate`), Schwartz multipliers as convolutions (`symbolOp_schwartz_eq_kconv`), and
  three-factor Hölder (`enorm_integral_mul3_le`) bounds one Fourier mode
  (`enorm_triForm_modulated_le`).
* **Fourier separation of variables** (`enorm_triForm_superposition_le`): a symbol that is an
  `L¹` superposition of modulated product cutoffs (the continuous form of an absolutely convergent
  Fourier series) gives `|Λ_Φ| ≤ ‖Ψ‖₁ ‖𝓕⁻¹χ₁‖₁ ‖𝓕⁻¹χ₂‖₁ ‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}`.
* **Anisotropic box cutoffs** (`boxCut`, `fourierInv_boxCut`, `eLpNorm_fourierInv_boxCut`): for
  self-adjoint `L` (e.g. `A_δ⁻¹`) and any centre `c`, `‖𝓕⁻¹(φ(L(· − c)))‖₁ = ‖𝓕⁻¹φ‖₁`.
* **Coefficient decay in `L¹` form** (`lintegral_fourierInv_joint_le`): a smooth joint symbol on
  `ℝ^{2m}` supported in `B(0, 2)` with `C^{2m+1}` norm `B` has `‖𝓕⁻¹Φ̃‖_{L¹} ≤ C_m B`
  (Fourier integration by parts `2m + 1` times).
* **Lemma 20** (`caploc_trilinear_bound`, `caploc_trilinear_bound_caps`,
  `caploc_trilinear_bound_three`): for `Φ(ξ₁, ξ₂) = Φ̃(L₁(ξ₁ − c₁), L₂(ξ₂ − c₂))`,
  `|Λ_Φ(f₁, f₂, f₃)| ≤ C_m B ‖𝓕⁻¹φ‖₁² ‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}` uniformly in the box maps and
  centres (hence in `δ`), and with cap multipliers equal to one on the slot supports inserted
  (`triForm_capOp`).
* **Theorem 32 from concrete forms** (`CollarCaplocData`, `CollarCaplocData.toInputs`,
  `CollarCaplocData.collar_bound`): a `DiagonalCollarInputs` record whose `caploc` field is proved
  by Lemma 20 for the genuine forms `Re Λ_{Φ_{γγ'}}(u_i, u_i, u_i)`, giving
  `|T_{i,K}(χ_δΨ)| ≤ C_diag δ^{1−(m−1)/(q−2)}`.

The expansion of `Φ̃` uses the Fourier integral on `ℝ^{2m}` (Schwartz inversion) in place of a
periodic Fourier series; the two are equivalent for symbols supported strictly inside the box.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

section TrilinearForm

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The Fourier-side trilinear form** of Section 4.2, in the normalization of `𝓕`
(`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`):
`Λ_σ(f₁, f₂, f₃) = ∫∫ σ(ξ₁, ξ₂) 𝓕f₁(ξ₁) 𝓕f₂(ξ₂) 𝓕f₃(−ξ₁ − ξ₂) dξ₁ dξ₂`, so that the symbol `1`
gives `∫ f₁ f₂ f₃` (`triForm_one`). -/
def triForm (σ : E → E → ℂ) (f₁ f₂ f₃ : E → ℂ) : ℂ :=
  ∫ ξ : E × E, σ ξ.1 ξ.2 * 𝓕 f₁ ξ.1 * 𝓕 f₂ ξ.2 * 𝓕 f₃ (-(ξ.1 + ξ.2))

lemma continuous_fourier_schwartz (f : 𝓢(E, ℂ)) : Continuous (𝓕 (⇑f)) := by
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 f : 𝓢(E, ℂ)).continuous

lemma integrable_fourier_schwartz (f : 𝓢(E, ℂ)) : Integrable (𝓕 (⇑f)) volume := by
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 f : 𝓢(E, ℂ)).integrable

/-- `𝐞(s) 𝐞(t) = 𝐞(s + t)` in `ℂ`. -/
lemma fourierChar_mul (s t : ℝ) : (𝐞 s : ℂ) * (𝐞 t : ℂ) = (𝐞 (s + t) : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

/-- A bounded continuous multiplier times the Fourier transform of a Schwartz function is
integrable. -/
lemma integrable_mul_fourier {a : E → ℂ} (ha : Continuous a) {A : ℝ} (haB : ∀ ξ, ‖a ξ‖ ≤ A)
    (f : 𝓢(E, ℂ)) : Integrable (fun ξ => a ξ * 𝓕 (⇑f) ξ) volume :=
  (integrable_fourier_schwartz f).bdd_mul ha.aestronglyMeasurable
    (Eventually.of_forall fun ξ => haB ξ)

/-- **Product symbols separate (Fubini)**: for bounded continuous `a, b` and Schwartz inputs,
`Λ_{a ⊗ b}(f₁, f₂, f₃) = ∫ (a(D)f₁)(b(D)f₂) f₃ dx`, with `a(D) = symbolOp a`. -/
theorem triForm_prod {a b : E → ℂ} (ha : Continuous a) (hb : Continuous b) {A B : ℝ}
    (haB : ∀ ξ, ‖a ξ‖ ≤ A) (hbB : ∀ ξ, ‖b ξ‖ ≤ B) (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    triForm (fun ξ₁ ξ₂ => a ξ₁ * b ξ₂) f₁ f₂ f₃
      = ∫ x, symbolOp a f₁ x * symbolOp b f₂ x * f₃ x := by
  set G₁ : E → ℂ := fun ξ => a ξ * 𝓕 (⇑f₁) ξ with hG₁
  set G₂ : E → ℂ := fun ξ => b ξ * 𝓕 (⇑f₂) ξ with hG₂
  have hI₁ : Integrable G₁ volume := integrable_mul_fourier ha haB f₁
  have hI₂ : Integrable G₂ volume := integrable_mul_fourier hb hbB f₂
  have hc₁ : Continuous G₁ := ha.mul (continuous_fourier_schwartz f₁)
  have hc₂ : Continuous G₂ := hb.mul (continuous_fourier_schwartz f₂)
  set F : E → E × E → ℂ := fun x ξ =>
    (𝐞 ⟪ξ.1, x⟫ : ℂ) * G₁ ξ.1 * ((𝐞 ⟪ξ.2, x⟫ : ℂ) * G₂ ξ.2) * f₃ x with hF
  -- integrability on `E × (E × E)`
  have hFint : Integrable (Function.uncurry F) ((volume : Measure E).prod (volume : Measure (E × E)))
      := by
    have hdom : Integrable (fun z : E × (E × E) => f₃ z.1 * (G₁ z.2.1 * G₂ z.2.2))
        ((volume : Measure E).prod (volume : Measure (E × E))) :=
      Integrable.mul_prod (f₃.integrable) (Integrable.mul_prod hI₁ hI₂)
    refine hdom.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF]
      have he : Continuous fun t : ℝ => (𝐞 t : ℂ) :=
        continuous_subtype_val.comp Real.continuous_fourierChar
      fun_prop
    · simp only [Function.uncurry, hF, norm_mul, Circle.norm_coe, one_mul]
      rw [mul_comm ‖f₃ z.1‖]
  -- the right side as an iterated integral
  have hR : ∀ x, symbolOp a f₁ x * symbolOp b f₂ x * f₃ x = ∫ ξ : E × E, F x ξ := fun x => by
    have h := integral_prod_mul (μ := (volume : Measure E)) (ν := (volume : Measure E))
      (fun ξ₁ => (𝐞 ⟪ξ₁, x⟫ : ℂ) * G₁ ξ₁) (fun ξ₂ => (𝐞 ⟪ξ₂, x⟫ : ℂ) * G₂ ξ₂)
    simp only [hF]
    rw [integral_mul_const, show ((volume : Measure (E × E))) = (volume : Measure E).prod volume
      from rfl, h]
    simp only [symbolOp, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, hG₁, hG₂]
  -- the inner integrals in `x`
  have hL : ∀ ξ : E × E, ∫ x, F x ξ = G₁ ξ.1 * G₂ ξ.2 * 𝓕 (⇑f₃) (-(ξ.1 + ξ.2)) := fun ξ => by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, Circle.smul_def, smul_eq_mul]
    have hph : (𝐞 ⟪ξ.1, x⟫ : ℂ) * (𝐞 ⟪ξ.2, x⟫ : ℂ) = (𝐞 (-⟪x, -(ξ.1 + ξ.2)⟫) : ℂ) := by
      rw [fourierChar_mul, inner_neg_right, neg_neg, inner_add_right, real_inner_comm x ξ.1,
        real_inner_comm x ξ.2]
    rw [← hph]
    ring
  rw [integral_congr_ae (Eventually.of_forall hR), integral_integral_swap hFint, triForm]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show _ = ∫ x, F x ξ
  rw [hL ξ]
  simp only [hG₁, hG₂]
  ring

/-- **Modulation is translation**: `(e^{−2πi⟨y,ξ⟩} a)(D) f(x) = a(D) f(x − y)`. -/
lemma symbolOp_modulate (a f : E → ℂ) (y x : E) :
    symbolOp (fun ξ => (𝐞 (-⟪y, ξ⟫) : ℂ) * a ξ) f x = symbolOp a f (x - y) := by
  simp only [symbolOp, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h : (𝐞 ⟪ξ, x⟫ : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) = (𝐞 ⟪ξ, x - y⟫ : ℂ) := by
    rw [fourierChar_mul, inner_sub_right, real_inner_comm y ξ, sub_eq_add_neg]
  change (𝐞 ⟪ξ, x⟫ : ℂ) * ((𝐞 (-⟪y, ξ⟫) : ℂ) * a ξ * 𝓕 f ξ) = (𝐞 ⟪ξ, x - y⟫ : ℂ) * (a ξ * 𝓕 f ξ)
  rw [← h]
  ring

/-- **A Schwartz multiplier is convolution with its inverse Fourier transform**:
`φ(D) f = 𝓕⁻¹φ ∗ f` for Schwartz `φ, f`. -/
theorem symbolOp_schwartz_eq_kconv (φ f : 𝓢(E, ℂ)) :
    symbolOp φ f = kconv (𝓕⁻ (⇑φ)) f := by
  rw [← SchwartzMap.fourierInv_coe, kconv_schwartz_eq]
  set c := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (𝓕⁻ φ) with hc
  have hinv : (⇑c : E → ℂ) = 𝓕⁻ (⇑(𝓕 c : 𝓢(E, ℂ))) := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [hinv, symbolOp]
  congr 1
  funext ξ
  rw [fourier_kconv_schwartz, ← SchwartzMap.fourier_coe (𝓕⁻ φ : 𝓢(E, ℂ)),
    FourierTransform.fourier_fourierInv_eq, mul_comm]

/-- **Three-factor Hölder for complex functions**: `‖∫ g₁g₂g₃‖ ≤ ‖g₁‖_{p₁} ‖g₂‖_{p₂} ‖g₃‖_{p₃}`
for `p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1`. -/
theorem enorm_integral_mul3_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p₁ p₂ p₃ : ℝ≥0∞} (hp : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) {g₁ g₂ g₃ : α → ℂ}
    (h₁ : AEStronglyMeasurable g₁ μ) (h₂ : AEStronglyMeasurable g₂ μ)
    (h₃ : AEStronglyMeasurable g₃ μ) :
    ‖∫ x, g₁ x * g₂ x * g₃ x ∂μ‖ₑ ≤ eLpNorm g₁ p₁ μ * eLpNorm g₂ p₂ μ * eLpNorm g₃ p₃ μ := by
  have : ENNReal.HolderTriple p₁ p₂ (p₁⁻¹ + p₂⁻¹)⁻¹ := ENNReal.HolderTriple.of p₁ p₂
  have : ENNReal.HolderTriple (p₁⁻¹ + p₂⁻¹)⁻¹ p₃ 1 := ⟨by rw [inv_inv, hp, inv_one]⟩
  have h12 : eLpNorm (fun x => g₁ x * g₂ x) (p₁⁻¹ + p₂⁻¹)⁻¹ μ
      ≤ eLpNorm g₁ p₁ μ * eLpNorm g₂ p₂ μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := p₁) (q := p₂)
      (fun x y : ℂ => x * y) 1 continuous_mul h₁ h₂ (Eventually.of_forall fun x => by simp)
  have h123 : eLpNorm (fun x => g₁ x * g₂ x * g₃ x) 1 μ
      ≤ eLpNorm (fun x => g₁ x * g₂ x) (p₁⁻¹ + p₂⁻¹)⁻¹ μ * eLpNorm g₃ p₃ μ := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := (p₁⁻¹ + p₂⁻¹)⁻¹) (q := p₃)
      (r := 1) (f := fun x => g₁ x * g₂ x) (g := g₃) (fun x y : ℂ => x * y) 1 continuous_mul
      (h₁.mul h₂) h₃ (Eventually.of_forall fun x => by simp)
    rwa [ENNReal.coe_one, one_mul] at this
  calc ‖∫ x, g₁ x * g₂ x * g₃ x ∂μ‖ₑ ≤ ∫⁻ x, ‖g₁ x * g₂ x * g₃ x‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm (fun x => g₁ x * g₂ x * g₃ x) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm g₁ p₁ μ * eLpNorm g₂ p₂ μ * eLpNorm g₃ p₃ μ :=
        h123.trans (mul_le_mul_left h12 _)

/-- Translations preserve `L^p` norms. -/
lemma eLpNorm_comp_sub_right {g : E → ℂ} (hg : AEStronglyMeasurable g volume) (y : E)
    (p : ℝ≥0∞) : eLpNorm (fun x => g (x - y)) p volume = eLpNorm g p volume :=
  eLpNorm_comp_measurePreserving (g := g) (f := fun x : E => x - y) hg
    (measurePreserving_sub_right volume y)

/-- **A single modulated product term**: for Schwartz cutoffs `χ₁, χ₂`, translations `y₁, y₂` and a
Hölder triple, `|Λ_{(e_{y₁}χ₁) ⊗ (e_{y₂}χ₂)}(f₁, f₂, f₃)|
≤ ‖𝓕⁻¹χ₁‖₁ ‖𝓕⁻¹χ₂‖₁ ‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}`: modulations act as translations, Schwartz
multipliers as convolutions (Young), and Hölder closes. -/
theorem enorm_triForm_modulated_le (χ₁ χ₂ : 𝓢(E, ℂ)) (y₁ y₂ : E) {p₁ p₂ p₃ : ℝ≥0∞}
    (hp : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) (h1 : 1 ≤ p₁) (h2 : 1 ≤ p₂) (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    ‖triForm (fun ξ₁ ξ₂ => (𝐞 (-⟪y₁, ξ₁⟫) : ℂ) * χ₁ ξ₁ * ((𝐞 (-⟪y₂, ξ₂⟫) : ℂ) * χ₂ ξ₂))
        f₁ f₂ f₃‖ₑ
      ≤ eLpNorm (𝓕⁻ (⇑χ₁)) 1 volume * eLpNorm (𝓕⁻ (⇑χ₂)) 1 volume
        * eLpNorm (⇑f₁) p₁ volume * eLpNorm (⇑f₂) p₂ volume * eLpNorm (⇑f₃) p₃ volume := by
  have he : Continuous fun t : ℝ => (𝐞 t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  have hb : ∀ (χ : 𝓢(E, ℂ)) (y : E) (ξ : E),
      ‖(𝐞 (-⟪y, ξ⟫) : ℂ) * χ ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 χ := fun χ y ξ => by
    rw [norm_mul, Circle.norm_coe, one_mul]; exact SchwartzMap.norm_le_seminorm ℝ χ ξ
  have hc : ∀ (χ : 𝓢(E, ℂ)) (y : E), Continuous fun ξ : E => (𝐞 (-⟪y, ξ⟫) : ℂ) * χ ξ :=
    fun χ y => by fun_prop
  rw [triForm_prod (hc χ₁ y₁) (hc χ₂ y₂) (hb χ₁ y₁) (hb χ₂ y₂)]
  simp_rw [symbolOp_modulate, symbolOp_schwartz_eq_kconv]
  have hK₁ : Integrable (𝓕⁻ (⇑χ₁)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ χ₁ : 𝓢(E, ℂ)).integrable
  have hK₂ : Integrable (𝓕⁻ (⇑χ₂)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ χ₂ : 𝓢(E, ℂ)).integrable
  have hm₁ := aestronglyMeasurable_kconv hK₁.aestronglyMeasurable
    (f₁.continuous.aestronglyMeasurable (μ := volume))
  have hm₂ := aestronglyMeasurable_kconv hK₂.aestronglyMeasurable
    (f₂.continuous.aestronglyMeasurable (μ := volume))
  have hs₁ : AEStronglyMeasurable (fun x => kconv (𝓕⁻ (⇑χ₁)) f₁ (x - y₁)) volume :=
    hm₁.comp_quasiMeasurePreserving (measurePreserving_sub_right volume y₁).quasiMeasurePreserving
  have hs₂ : AEStronglyMeasurable (fun x => kconv (𝓕⁻ (⇑χ₂)) f₂ (x - y₂)) volume :=
    hm₂.comp_quasiMeasurePreserving (measurePreserving_sub_right volume y₂).quasiMeasurePreserving
  refine (enorm_integral_mul3_le hp hs₁ hs₂ f₃.continuous.aestronglyMeasurable).trans ?_
  rw [eLpNorm_comp_sub_right hm₁, eLpNorm_comp_sub_right hm₂]
  have y1 := eLpNorm_kconv_le hK₁ (f₁.continuous.aestronglyMeasurable (μ := volume)) h1
  have y2 := eLpNorm_kconv_le hK₂ (f₂.continuous.aestronglyMeasurable (μ := volume)) h2
  calc eLpNorm (kconv (𝓕⁻ (⇑χ₁)) f₁) p₁ volume * eLpNorm (kconv (𝓕⁻ (⇑χ₂)) f₂) p₂ volume
        * eLpNorm (⇑f₃) p₃ volume
      ≤ (eLpNorm (𝓕⁻ (⇑χ₁)) 1 volume * eLpNorm (⇑f₁) p₁ volume)
        * (eLpNorm (𝓕⁻ (⇑χ₂)) 1 volume * eLpNorm (⇑f₂) p₂ volume) * eLpNorm (⇑f₃) p₃ volume := by
        gcongr
    _ = _ := by ring

/-- The product symbol `(e_{y₁}χ₁) ⊗ (e_{y₂}χ₂)` of one Fourier mode. -/
def modSym (χ₁ χ₂ : E → ℂ) (y₁ y₂ ξ₁ ξ₂ : E) : ℂ :=
  (𝐞 (-⟪y₁, ξ₁⟫) : ℂ) * χ₁ ξ₁ * ((𝐞 (-⟪y₂, ξ₂⟫) : ℂ) * χ₂ ξ₂)

lemma norm_modSym_le (χ₁ χ₂ : 𝓢(E, ℂ)) (y₁ y₂ ξ₁ ξ₂ : E) :
    ‖modSym χ₁ χ₂ y₁ y₂ ξ₁ ξ₂‖ ≤ SchwartzMap.seminorm ℝ 0 0 χ₁ * SchwartzMap.seminorm ℝ 0 0 χ₂ := by
  rw [modSym, norm_mul, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]
  exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ χ₁ ξ₁) (SchwartzMap.norm_le_seminorm ℝ χ₂ ξ₂)
    (norm_nonneg _) (apply_nonneg _ _)

/-- The Fourier-side density `𝓕f₁(ξ₁) 𝓕f₂(ξ₂) 𝓕f₃(−ξ₁ − ξ₂)` of `Λ`. -/
def triDens (f₁ f₂ f₃ : E → ℂ) (ξ : E × E) : ℂ := 𝓕 f₁ ξ.1 * 𝓕 f₂ ξ.2 * 𝓕 f₃ (-(ξ.1 + ξ.2))

lemma triForm_eq (σ : E → E → ℂ) (f₁ f₂ f₃ : E → ℂ) :
    triForm σ f₁ f₂ f₃ = ∫ ξ : E × E, σ ξ.1 ξ.2 * triDens f₁ f₂ f₃ ξ := by
  simp only [triForm, triDens, mul_assoc]

lemma continuous_triDens (f₁ f₂ f₃ : 𝓢(E, ℂ)) : Continuous (triDens (⇑f₁) (⇑f₂) (⇑f₃)) := by
  have := continuous_fourier_schwartz f₁
  have := continuous_fourier_schwartz f₂
  have := continuous_fourier_schwartz f₃
  unfold triDens; fun_prop

lemma norm_triDens_le (f₁ f₂ f₃ : 𝓢(E, ℂ)) (ξ : E × E) :
    ‖triDens (⇑f₁) (⇑f₂) (⇑f₃) ξ‖ ≤ ‖𝓕 (⇑f₁) ξ.1‖ * ‖𝓕 (⇑f₂) ξ.2‖ * ∫ x, ‖f₃ x‖ := by
  rw [triDens, norm_mul, norm_mul]
  gcongr
  exact Real.norm_fourier_le_integral_norm _ _

lemma continuous_modSym (χ₁ χ₂ : 𝓢(E, ℂ)) :
    Continuous fun w : (E × E) × (E × E) => modSym χ₁ χ₂ w.2.1 w.2.2 w.1.1 w.1.2 := by
  have he : Continuous fun t : ℝ => (𝐞 t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  unfold modSym; fun_prop

/-- Integrability of the superposition integrand on `(E × E) × X`. -/
lemma integrable_superposition {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {Ψ : X → ℂ} (hΨ : Integrable Ψ ν) {Y₁ Y₂ : X → E} (hY₁ : Measurable Y₁)
    (hY₂ : Measurable Y₂) (χ₁ χ₂ f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    Integrable (fun z : (E × E) × X => Ψ z.2 * (modSym χ₁ χ₂ (Y₁ z.2) (Y₂ z.2) z.1.1 z.1.2
      * triDens (⇑f₁) (⇑f₂) (⇑f₃) z.1)) ((volume : Measure (E × E)).prod ν) := by
  have hdom : Integrable (fun z : (E × E) × X => (𝓕 (⇑f₁) z.1.1 * 𝓕 (⇑f₂) z.1.2) * Ψ z.2)
      ((volume : Measure (E × E)).prod ν) :=
    Integrable.mul_prod (Integrable.mul_prod (integrable_fourier_schwartz f₁)
      (integrable_fourier_schwartz f₂)) hΨ
  have hS : Measurable fun z : (E × E) × X =>
      modSym χ₁ χ₂ (Y₁ z.2) (Y₂ z.2) z.1.1 z.1.2 * triDens (⇑f₁) (⇑f₂) (⇑f₃) z.1 :=
    ((continuous_modSym χ₁ χ₂).measurable.comp (measurable_fst.prodMk
      ((hY₁.comp measurable_snd).prodMk (hY₂.comp measurable_snd)))).mul
      ((continuous_triDens f₁ f₂ f₃).measurable.comp measurable_fst)
  refine (hdom.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 χ₁ * SchwartzMap.seminorm ℝ 0 0 χ₂
    * ∫ x, ‖f₃ x‖)).mono' (hΨ.aestronglyMeasurable.comp_snd.mul hS.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul]
  have hS' := norm_modSym_le χ₁ χ₂ (Y₁ z.2) (Y₂ z.2) z.1.1 z.1.2
  have hD := norm_triDens_le f₁ f₂ f₃ z.1
  have hs1 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) χ₁
  have hs2 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) χ₂
  have hI : 0 ≤ ∫ x, ‖f₃ x‖ := integral_nonneg fun _ => norm_nonneg _
  calc ‖Ψ z.2‖ * (‖modSym χ₁ χ₂ (Y₁ z.2) (Y₂ z.2) z.1.1 z.1.2‖
        * ‖triDens (⇑f₁) (⇑f₂) (⇑f₃) z.1‖)
      ≤ ‖Ψ z.2‖ * ((SchwartzMap.seminorm ℝ 0 0 χ₁ * SchwartzMap.seminorm ℝ 0 0 χ₂)
        * (‖𝓕 (⇑f₁) z.1.1‖ * ‖𝓕 (⇑f₂) z.1.2‖ * ∫ x, ‖f₃ x‖)) := by gcongr
    _ = _ := by rw [norm_mul, norm_mul]; ring

/-- **Lemma 20, Fourier separation of variables**: if the symbol is a superposition of modulated
product cutoffs, `Φ(ξ₁, ξ₂) = ∫ Ψ(x) e^{−2πi⟨Y₁x, ξ₁⟩}χ₁(ξ₁) e^{−2πi⟨Y₂x, ξ₂⟩}χ₂(ξ₂) dν(x)` with
`Ψ ∈ L¹(ν)` (the continuous form of an absolutely convergent Fourier series), then
`|Λ_Φ(f₁, f₂, f₃)| ≤ ‖Ψ‖_{L¹} ‖𝓕⁻¹χ₁‖₁ ‖𝓕⁻¹χ₂‖₁ ‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}` for every Hölder
triple. The bound sees the cutoffs only through the `L¹` norms of their kernels. -/
theorem enorm_triForm_superposition_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] {Ψ : X → ℂ} (hΨ : Integrable Ψ ν) {Y₁ Y₂ : X → E} (hY₁ : Measurable Y₁)
    (hY₂ : Measurable Y₂) (χ₁ χ₂ : 𝓢(E, ℂ)) {Φ : E → E → ℂ}
    (hΦ : ∀ ξ₁ ξ₂, Φ ξ₁ ξ₂ = ∫ x, Ψ x * modSym χ₁ χ₂ (Y₁ x) (Y₂ x) ξ₁ ξ₂ ∂ν)
    {p₁ p₂ p₃ : ℝ≥0∞} (hp : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) (h1 : 1 ≤ p₁) (h2 : 1 ≤ p₂)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    ‖triForm Φ f₁ f₂ f₃‖ₑ ≤ (∫⁻ x, ‖Ψ x‖ₑ ∂ν) * (eLpNorm (𝓕⁻ (⇑χ₁)) 1 volume
      * eLpNorm (𝓕⁻ (⇑χ₂)) 1 volume * eLpNorm (⇑f₁) p₁ volume * eLpNorm (⇑f₂) p₂ volume
      * eLpNorm (⇑f₃) p₃ volume) := by
  have hGint := integrable_superposition hΨ hY₁ hY₂ χ₁ χ₂ f₁ f₂ f₃
  have hswap : triForm Φ f₁ f₂ f₃
      = ∫ x, Ψ x * triForm (modSym χ₁ χ₂ (Y₁ x) (Y₂ x)) f₁ f₂ f₃ ∂ν := by
    have h1' : triForm Φ f₁ f₂ f₃ = ∫ ξ : E × E, ∫ x, Ψ x * (modSym χ₁ χ₂ (Y₁ x) (Y₂ x) ξ.1 ξ.2
        * triDens (⇑f₁) (⇑f₂) (⇑f₃) ξ) ∂ν := by
      rw [triForm_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [hΦ]
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    rw [h1', integral_integral_swap (f := fun ξ x => Ψ x * (modSym χ₁ χ₂ (Y₁ x) (Y₂ x) ξ.1 ξ.2
        * triDens (⇑f₁) (⇑f₂) (⇑f₃) ξ)) hGint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_const_mul, triForm_eq]
  rw [hswap]
  calc ‖∫ x, Ψ x * triForm (modSym χ₁ χ₂ (Y₁ x) (Y₂ x)) f₁ f₂ f₃ ∂ν‖ₑ
      ≤ ∫⁻ x, ‖Ψ x * triForm (modSym χ₁ χ₂ (Y₁ x) (Y₂ x)) f₁ f₂ f₃‖ₑ ∂ν :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ‖Ψ x‖ₑ * (eLpNorm (𝓕⁻ (⇑χ₁)) 1 volume * eLpNorm (𝓕⁻ (⇑χ₂)) 1 volume
          * eLpNorm (⇑f₁) p₁ volume * eLpNorm (⇑f₂) p₂ volume * eLpNorm (⇑f₃) p₃ volume) ∂ν := by
        refine lintegral_mono fun x => ?_
        rw [eNorm_mul]
        gcongr
        exact enorm_triForm_modulated_le χ₁ χ₂ (Y₁ x) (Y₂ x) hp h1 h2 f₁ f₂ f₃
    _ = _ := lintegral_mul_const'' _ hΨ.aestronglyMeasurable.eNorm

end TrilinearForm

/-! ### Anisotropic box cutoffs: kernels with `δ`-independent `L¹` norm -/

section BoxCut

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The anisotropic box cutoff `ξ ↦ φ(L(ξ − c))`; for `L = A_δ⁻¹` (`aniso`) and `φ = 1` on
`B(0, 2)` it equals one on the box of scale `(1, δ, …, δ)` about `c`. -/
def boxCut (φ : 𝓢(E, ℂ)) (L : E ≃L[ℝ] E) (c : E) : 𝓢(E, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ c (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L φ)

lemma boxCut_apply (φ : 𝓢(E, ℂ)) (L : E ≃L[ℝ] E) (c ξ : E) : boxCut φ L c ξ = φ (L (ξ - c)) :=
  rfl

/-- A self-adjoint automorphism has self-adjoint inverse. -/
lemma inner_symm_comm {L : E ≃L[ℝ] E} (hL : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) (x y : E) :
    ⟪L.symm x, y⟫ = ⟪x, L.symm y⟫ := by
  conv_lhs => rw [← L.apply_symm_apply y, ← hL, L.apply_symm_apply]

/-- **The kernel of a box cutoff**: `𝓕⁻¹(φ(L(· − c)))(x) = e^{2πi⟨c,x⟩} |det L|⁻¹ 𝓕⁻¹φ(L⁻¹x)` for
self-adjoint `L`. -/
theorem fourierInv_boxCut (φ : 𝓢(E, ℂ)) {L : E ≃L[ℝ] E} (hL : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫)
    (c x : E) : 𝓕⁻ (⇑(boxCut φ L c)) x = (𝐞 ⟪c, x⟫ : ℂ) * kdil L (𝓕⁻ (⇑φ)) x := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, boxCut_apply, kdil]
  -- translate by `c`
  have htr := integral_add_right_eq_self (μ := (volume : Measure E))
    (fun ξ => (𝐞 ⟪ξ, x⟫ : ℂ) * φ (L (ξ - c))) c
  simp only [add_sub_cancel_right] at htr
  rw [← htr]
  have hsplit : (fun ξ : E => (𝐞 ⟪ξ + c, x⟫ : ℂ) * φ (L ξ))
      = fun ξ => (𝐞 ⟪c, x⟫ : ℂ) * ((𝐞 ⟪ξ, x⟫ : ℂ) * φ (L ξ)) := by
    funext ξ
    rw [inner_add_left, ← fourierChar_mul]; ring
  rw [hsplit, integral_const_mul]
  congr 1
  -- rescale by `L`
  have h := integral_comp_clm L (fun η => (𝐞 ⟪L.symm η, x⟫ : ℂ) * φ η)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only
  rw [inner_symm_comm hL]

/-- **Lemma 20, uniformity of the box cutoffs**: for self-adjoint `L` and any centre `c`,
`‖𝓕⁻¹(φ(L(· − c)))‖₁ = ‖𝓕⁻¹φ‖₁`; in particular the anisotropic cutoffs of scale
`(1, δ, …, δ)` have kernels of `δ`-independent `L¹` norm. -/
theorem eLpNorm_fourierInv_boxCut (φ : 𝓢(E, ℂ)) {L : E ≃L[ℝ] E}
    (hL : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) (c : E) :
    eLpNorm (𝓕⁻ (⇑(boxCut φ L c))) 1 volume = eLpNorm (𝓕⁻ (⇑φ)) 1 volume := by
  have hK : Integrable (𝓕⁻ (⇑φ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ φ : 𝓢(E, ℂ)).integrable
  have hKc : Integrable (𝓕⁻ (⇑(boxCut φ L c))) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ (boxCut φ L c) : 𝓢(E, ℂ)).integrable
  rw [eLpNorm_one_eq_lintegral_eNorm hKc.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable, ← lintegral_kdil L (𝓕⁻ (⇑φ))]
  refine lintegral_congr fun x => ?_
  rw [fourierInv_boxCut φ hL c x, eNorm_mul, ← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one,
    one_mul]

/-- `A_δ` is self-adjoint. -/
lemma aniso_selfAdjoint {δ : ℝ} (hδ : δ ≠ 0) (x y : E) :
    ⟪aniso hδ x, y⟫ = ⟪x, aniso hδ y⟫ :=
  inner_aniso_comm hδ x y

end BoxCut

/-! ### Joint symbols on `ℝ^{2m}` and the full Lemma 20 bound -/

section JointSymbol

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- The joint frequency `(ξ₁, ξ₂) ∈ ℝ^{2m}`. -/
def jn (ξ₁ ξ₂ : E) : E2 := WithLp.toLp 2 (Fin.append (fun i => ξ₁ i) (fun i => ξ₂ i))

/-- The first block of a vector of `ℝ^{2m}`. -/
def pr₁ (x : E2) : E := WithLp.toLp 2 fun i => x (Fin.castAdd m i)

/-- The second block of a vector of `ℝ^{2m}`. -/
def pr₂ (x : E2) : E := WithLp.toLp 2 fun i => x (Fin.natAdd m i)

lemma inner_jn (x : E2) (ξ₁ ξ₂ : E) : ⟪x, jn ξ₁ ξ₂⟫ = ⟪pr₁ x, ξ₁⟫ + ⟪pr₂ x, ξ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, jn, pr₁, pr₂,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma norm_le_norm_jn_left (a b : E) : ‖a‖ ≤ ‖jn a b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [jn, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_le_norm_jn_right (a b : E) : ‖b‖ ≤ ‖jn a b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [jn, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma continuous_pr₁ : Continuous (pr₁ (m := m)) := by
  unfold pr₁; fun_prop

lemma continuous_pr₂ : Continuous (pr₂ (m := m)) := by
  unfold pr₂; fun_prop

/-- The decay integral `∫_{ℝ^{2m}} (1 + |x|)^{−(2m+1)} dx`. -/
def capJ (m : ℕ) : ℝ := ∫ x : EuclideanSpace ℝ (Fin (m + m)), (1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ))

lemma integrable_capJ :
    Integrable (fun x : E2 => (1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ))) volume :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

lemma capJ_nonneg : 0 ≤ capJ m :=
  integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _

/-- **The constant `C_m` of Lemma 20**. -/
def capConst (m : ℕ) : ℝ :=
  2 ^ (m + m + 1) * (fdConst (m + m) 0 0 + fdConst (m + m) 0 (m + m + 1)) * capJ m

lemma capConst_nonneg : 0 ≤ capConst m := by
  unfold capConst
  have := fdConst_nonneg (m := m + m) 0 0
  have := fdConst_nonneg (m := m + m) 0 (m + m + 1)
  have := capJ_nonneg (m := m)
  positivity

/-- **Fourier coefficient decay in `L¹` form** (Fourier integration by parts `2m + 1` times):
a smooth joint symbol supported in `B(0, 2) ⊂ ℝ^{2m}` with `‖D^b Φ‖ ≤ B` for `b ≤ 2m + 1` has
`‖𝓕⁻¹Φ‖_{L¹(ℝ^{2m})} ≤ C_m B`. -/
theorem lintegral_fourierInv_joint_le {Φt : E2 → ℂ} (hΦ : ContDiff ℝ ∞ Φt)
    (hsupp : Function.support Φt ⊆ closedBall 0 2) {B : ℝ}
    (hB : ∀ b ≤ m + m + 1, ∀ v, ‖iteratedFDeriv ℝ b Φt v‖ ≤ B) :
    ∫⁻ x, ‖𝓕⁻ Φt x‖ₑ ≤ ENNReal.ofReal (capConst m * B) := by
  set K := 2 ^ (m + m + 1) * (fdConst (m + m) 0 0 + fdConst (m + m) 0 (m + m + 1)) with hK
  have hK0 : 0 ≤ K := by
    have := fdConst_nonneg (m := m + m) 0 0
    have := fdConst_nonneg (m := m + m) 0 (m + m + 1)
    positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hpt : ∀ x : E2, ‖𝓕⁻ Φt x‖ ≤ K * B * (1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ)) := fun x => by
    have h := one_add_pow_mul_norm_iteratedFDeriv_fourierInv_le hΦ hsupp hB 0 x
    rw [norm_iteratedFDeriv_zero] at h
    have hpos : 0 < (1 + ‖x‖) ^ (m + m + 1) := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ hpos, mul_comm]
    exact h
  calc ∫⁻ x, ‖𝓕⁻ Φt x‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (K * B * (1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ))) :=
        lintegral_mono fun x => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x : E2, K * B * (1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ))) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_capJ.const_mul (K * B))
          (Eventually.of_forall fun x => by
            have : 0 ≤ (1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ)) := Real.rpow_nonneg (by positivity) _
            positivity)).symm
    _ = ENNReal.ofReal (capConst m * B) := by
        rw [integral_const_mul]
        congr 1
        simp only [capConst, capJ, hK]
        ring

/-- **Lemma 20 (`caploc`), the trilinear bound for anisotropic box symbols**: let
`Φ(ξ₁, ξ₂) = Φ̃(L₁(ξ₁ − c₁), L₂(ξ₂ − c₂))` where `Φ̃` is smooth on `ℝ^{2m}`, supported in `B(0, 2)`,
with `C^{2m+1}` norm `≤ B` (the `δ`-rescaled `C^{N₀}` norm when `L_j = A_δ⁻¹`), the `L_j` are
self-adjoint automorphisms and `c_j` arbitrary centres. Then for every Hölder triple
`p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1` (`p₁, p₂ ≥ 1`) and Schwartz inputs,
`|Λ_Φ(f₁, f₂, f₃)| ≤ C_m B ‖𝓕⁻¹φ‖₁² ‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}`,
where `φ` is any Schwartz cutoff equal to `1` on `B(0, 2)`. The constant is independent of
`L₁, L₂, c₁, c₂`, hence uniform in `δ ∈ (0, 1]` and in the cap centres. -/
theorem caploc_trilinear_bound {Φt : E2 → ℂ} (hΦ : ContDiff ℝ ∞ Φt)
    (hsupp : Function.support Φt ⊆ closedBall 0 2) {B : ℝ}
    (hB : ∀ b ≤ m + m + 1, ∀ v, ‖iteratedFDeriv ℝ b Φt v‖ ≤ B)
    {L₁ L₂ : E ≃L[ℝ] E} (hL₁ : ∀ x y, ⟪L₁ x, y⟫ = ⟪x, L₁ y⟫) (hL₂ : ∀ x y, ⟪L₂ x, y⟫ = ⟪x, L₂ y⟫)
    (c₁ c₂ : E) (φ : 𝓢(E, ℂ)) (hφ : ∀ ξ, ‖ξ‖ ≤ 2 → φ ξ = 1)
    {p₁ p₂ p₃ : ℝ≥0∞} (hp : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) (h1 : 1 ≤ p₁) (h2 : 1 ≤ p₂)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    ‖triForm (fun ξ₁ ξ₂ => Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂)))) f₁ f₂ f₃‖ₑ
      ≤ ENNReal.ofReal (capConst m * B) * (eLpNorm (𝓕⁻ (⇑φ)) 1 volume ^ 2
        * eLpNorm (⇑f₁) p₁ volume * eLpNorm (⇑f₂) p₂ volume * eLpNorm (⇑f₃) p₃ volume) := by
  set ΦS : 𝓢(E2, ℂ) :=
    (hasCompactSupport_of_support_subset_closedBall hsupp).toSchwartzMap hΦ with hΦS
  have hΦS_apply : ∀ η, ΦS η = Φt η := fun _ => rfl
  set Ψ₀ : E2 → ℂ := ⇑(𝓕⁻ ΦS : 𝓢(E2, ℂ)) with hΨ₀
  have hΨ₀eq : Ψ₀ = 𝓕⁻ Φt := by
    rw [hΨ₀, SchwartzMap.fourierInv_coe]; rfl
  have hinv : ∀ η, Φt η = ∫ x, (𝐞 (-⟪x, η⟫) : ℂ) * Ψ₀ x := fun η => by
    have hF : (𝓕 (𝓕⁻ ΦS : 𝓢(E2, ℂ)) : 𝓢(E2, ℂ)) = ΦS := FourierTransform.fourier_fourierInv_eq ΦS
    have h : (𝓕 (𝓕⁻ ΦS : 𝓢(E2, ℂ)) : 𝓢(E2, ℂ)) η = ΦS η := by rw [hF]
    rw [← hΦS_apply, ← h, SchwartzMap.fourier_coe, Real.fourier_eq]
    exact integral_congr_ae (Eventually.of_forall fun x => Circle.smul_def _ _)
  set ph : E2 → ℂ := fun x => (𝐞 (⟪pr₁ x, L₁ c₁⟫ + ⟪pr₂ x, L₂ c₂⟫) : ℂ) with hph
  set Ψ : E2 → ℂ := fun x => ph x * Ψ₀ x with hΨ
  have he : Continuous fun t : ℝ => (𝐞 t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  have hphc : Continuous ph := by
    have := continuous_pr₁ (m := m); have := continuous_pr₂ (m := m)
    simp only [hph]; fun_prop
  have hΨint : Integrable Ψ volume :=
    (𝓕⁻ ΦS : 𝓢(E2, ℂ)).integrable.bdd_mul hphc.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp only [hph, Circle.norm_coe]; exact le_rfl)
  have hY₁ : Measurable fun x : E2 => L₁ (pr₁ x) := (L₁.continuous.comp continuous_pr₁).measurable
  have hY₂ : Measurable fun x : E2 => L₂ (pr₂ x) := (L₂.continuous.comp continuous_pr₂).measurable
  -- the superposition representation
  have hrep : ∀ ξ₁ ξ₂, Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))) = ∫ x, Ψ x
      * modSym (boxCut φ L₁ c₁) (boxCut φ L₂ c₂) (L₁ (pr₁ x)) (L₂ (pr₂ x)) ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    have hphase : ∀ x : E2, ph x * ((𝐞 (-⟪L₁ (pr₁ x), ξ₁⟫) : ℂ) * (𝐞 (-⟪L₂ (pr₂ x), ξ₂⟫) : ℂ))
        = (𝐞 (-⟪x, jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))⟫) : ℂ) := fun x => by
      rw [hph, fourierChar_mul, fourierChar_mul, inner_jn, hL₁, hL₂, map_sub, map_sub,
        inner_sub_right, inner_sub_right]
      congr 2; ring
    have hint : ∫ x, Ψ x * modSym (boxCut φ L₁ c₁) (boxCut φ L₂ c₂) (L₁ (pr₁ x)) (L₂ (pr₂ x)) ξ₁ ξ₂
        = boxCut φ L₁ c₁ ξ₁ * boxCut φ L₂ c₂ ξ₂ * Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))) := by
      rw [hinv, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hΨ, modSym]
      rw [← hphase x]; ring
    rw [hint]
    by_cases h0 : Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))) = 0
    · rw [h0, mul_zero]
    · have hmem := hsupp (Function.mem_support.2 h0)
      rw [mem_closedBall, dist_zero_right] at hmem
      rw [boxCut_apply, boxCut_apply, hφ _ ((norm_le_norm_jn_left _ _).trans hmem),
        hφ _ ((norm_le_norm_jn_right _ _).trans hmem), one_mul, one_mul]
  refine (enorm_triForm_superposition_le hΨint hY₁ hY₂ (boxCut φ L₁ c₁) (boxCut φ L₂ c₂) hrep hp
    h1 h2 f₁ f₂ f₃).trans ?_
  rw [eLpNorm_fourierInv_boxCut φ hL₁, eLpNorm_fourierInv_boxCut φ hL₂]
  have hΨn : ∫⁻ x, ‖Ψ x‖ₑ = ∫⁻ x, ‖𝓕⁻ Φt x‖ₑ := by
    refine lintegral_congr fun x => ?_
    simp only [hΨ, hph, eNorm_mul, ← hΨ₀eq]
    rw [← ofReal_norm (𝐞 _ : ℂ), Circle.norm_coe, ENNReal.ofReal_one, one_mul]
  rw [hΨn]
  calc (∫⁻ x, ‖𝓕⁻ Φt x‖ₑ) * (eLpNorm (𝓕⁻ (⇑φ)) 1 volume * eLpNorm (𝓕⁻ (⇑φ)) 1 volume
        * eLpNorm (⇑f₁) p₁ volume * eLpNorm (⇑f₂) p₂ volume * eLpNorm (⇑f₃) p₃ volume)
      ≤ ENNReal.ofReal (capConst m * B) * (eLpNorm (𝓕⁻ (⇑φ)) 1 volume
        * eLpNorm (𝓕⁻ (⇑φ)) 1 volume * eLpNorm (⇑f₁) p₁ volume * eLpNorm (⇑f₂) p₂ volume
        * eLpNorm (⇑f₃) p₃ volume) := by
        gcongr; exact lintegral_fourierInv_joint_le hΦ hsupp hB
    _ = _ := by ring

end JointSymbol

/-! ### Inserting cap multipliers into the slots -/

section Insertion

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- The cap multiplier `χ(D)f` as a Schwartz function (convolution with `𝓕⁻¹χ`). -/
def capOp (χ f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (𝓕⁻ χ)

lemma capOp_eq_symbolOp (χ f : 𝓢(E, ℂ)) : ⇑(capOp χ f) = symbolOp χ f := by
  rw [symbolOp_schwartz_eq_kconv, ← SchwartzMap.fourierInv_coe, kconv_schwartz_eq]; rfl

lemma fourier_capOp (χ f : 𝓢(E, ℂ)) (ξ : E) : 𝓕 (⇑(capOp χ f)) ξ = χ ξ * 𝓕 (⇑f) ξ := by
  rw [← SchwartzMap.fourier_coe, capOp, fourier_kconv_schwartz, ← SchwartzMap.fourier_coe (𝓕⁻ χ),
    FourierTransform.fourier_fourierInv_eq, mul_comm]

/-- **Inserting cap multipliers**: `Λ_σ(χ₁(D)f₁, χ₂(D)f₂, χ₃(D)f₃) = Λ_{σ χ₁ ⊗ χ₂ ⊗ χ₃}(f₁, f₂, f₃)`;
if the cutoffs equal one on the support of `σ` (in the three slots `ξ₁, ξ₂, −ξ₁ − ξ₂`), the
form is unchanged. -/
theorem triForm_capOp (σ : E → E → ℂ) (χ₁ χ₂ χ₃ f₁ f₂ f₃ : 𝓢(E, ℂ))
    (hσ : ∀ ξ₁ ξ₂, σ ξ₁ ξ₂ * (χ₁ ξ₁ * χ₂ ξ₂ * χ₃ (-(ξ₁ + ξ₂))) = σ ξ₁ ξ₂) :
    triForm σ (capOp χ₁ f₁) (capOp χ₂ f₂) (capOp χ₃ f₃) = triForm σ f₁ f₂ f₃ := by
  simp only [triForm, fourier_capOp]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change σ ξ.1 ξ.2 * (χ₁ ξ.1 * 𝓕 (⇑f₁) ξ.1) * (χ₂ ξ.2 * 𝓕 (⇑f₂) ξ.2)
      * (χ₃ (-(ξ.1 + ξ.2)) * 𝓕 (⇑f₃) (-(ξ.1 + ξ.2)))
    = σ ξ.1 ξ.2 * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 * 𝓕 (⇑f₃) (-(ξ.1 + ξ.2))
  calc _ = σ ξ.1 ξ.2 * (χ₁ ξ.1 * χ₂ ξ.2 * χ₃ (-(ξ.1 + ξ.2)))
        * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 * 𝓕 (⇑f₃) (-(ξ.1 + ξ.2)) := by ring
    _ = _ := by rw [hσ ξ.1 ξ.2]

/-- **Lemma 20 with the enlarged cap multipliers on the right**: under the hypotheses of
`caploc_trilinear_bound`, if `χ♯₁, χ♯₂, χ♭` equal one on the slot supports of `Φ`, then
`|Λ_Φ(f₁, f₂, f₃)| ≤ C_m B ‖𝓕⁻¹φ‖₁² ‖χ♯₁(D)f₁‖_{p₁} ‖χ♯₂(D)f₂‖_{p₂} ‖χ♭(D)f₃‖_{p₃}`. -/
theorem caploc_trilinear_bound_caps {Φt : E2 → ℂ} (hΦ : ContDiff ℝ ∞ Φt)
    (hsupp : Function.support Φt ⊆ closedBall 0 2) {B : ℝ}
    (hB : ∀ b ≤ m + m + 1, ∀ v, ‖iteratedFDeriv ℝ b Φt v‖ ≤ B)
    {L₁ L₂ : E ≃L[ℝ] E} (hL₁ : ∀ x y, ⟪L₁ x, y⟫ = ⟪x, L₁ y⟫) (hL₂ : ∀ x y, ⟪L₂ x, y⟫ = ⟪x, L₂ y⟫)
    (c₁ c₂ : E) (φ : 𝓢(E, ℂ)) (hφ : ∀ ξ, ‖ξ‖ ≤ 2 → φ ξ = 1) (χ₁ χ₂ χ₃ : 𝓢(E, ℂ))
    (hχ : ∀ ξ₁ ξ₂, Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))) * (χ₁ ξ₁ * χ₂ ξ₂ * χ₃ (-(ξ₁ + ξ₂)))
      = Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))))
    {p₁ p₂ p₃ : ℝ≥0∞} (hp : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1) (h1 : 1 ≤ p₁) (h2 : 1 ≤ p₂)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    ‖triForm (fun ξ₁ ξ₂ => Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂)))) f₁ f₂ f₃‖ₑ
      ≤ ENNReal.ofReal (capConst m * B) * (eLpNorm (𝓕⁻ (⇑φ)) 1 volume ^ 2
        * eLpNorm (symbolOp χ₁ f₁) p₁ volume * eLpNorm (symbolOp χ₂ f₂) p₂ volume
        * eLpNorm (symbolOp χ₃ f₃) p₃ volume) := by
  rw [← triForm_capOp _ χ₁ χ₂ χ₃ f₁ f₂ f₃ hχ, ← capOp_eq_symbolOp, ← capOp_eq_symbolOp,
    ← capOp_eq_symbolOp]
  exact caploc_trilinear_bound hΦ hsupp hB hL₁ hL₂ c₁ c₂ φ hφ hp h1 h2 _ _ _

/-- The exponent triple `(3, 3, 3)`. -/
lemma three_inv_sum : (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 1 := by
  rw [← ENNReal.inv_mul_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)]
  ring

/-- **Lemma 20 in real form on `L³ × L³ × L³`**:
`|Λ_Φ(f₁, f₂, f₃)| ≤ C_loc B ‖χ♯₁(D)f₁‖₃ ‖χ♯₂(D)f₂‖₃ ‖χ♭(D)f₃‖₃`, `C_loc = C_m ‖𝓕⁻¹φ‖₁²`. -/
theorem caploc_trilinear_bound_three {Φt : E2 → ℂ} (hΦ : ContDiff ℝ ∞ Φt)
    (hsupp : Function.support Φt ⊆ closedBall 0 2) {B : ℝ}
    (hB : ∀ b ≤ m + m + 1, ∀ v, ‖iteratedFDeriv ℝ b Φt v‖ ≤ B)
    {L₁ L₂ : E ≃L[ℝ] E} (hL₁ : ∀ x y, ⟪L₁ x, y⟫ = ⟪x, L₁ y⟫) (hL₂ : ∀ x y, ⟪L₂ x, y⟫ = ⟪x, L₂ y⟫)
    (c₁ c₂ : E) (φ : 𝓢(E, ℂ)) (hφ : ∀ ξ, ‖ξ‖ ≤ 2 → φ ξ = 1) (χ₁ χ₂ χ₃ : 𝓢(E, ℂ))
    (hχ : ∀ ξ₁ ξ₂, Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂))) * (χ₁ ξ₁ * χ₂ ξ₂ * χ₃ (-(ξ₁ + ξ₂)))
      = Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂)))) (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    ‖triForm (fun ξ₁ ξ₂ => Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂)))) f₁ f₂ f₃‖
      ≤ capConst m * ((eLpNorm (𝓕⁻ (⇑φ)) 1 volume).toReal ^ 2) * B
        * (eLpNorm (symbolOp χ₁ f₁) 3 volume).toReal
        * (eLpNorm (symbolOp χ₂ f₂) 3 volume).toReal
        * (eLpNorm (symbolOp χ₃ f₃) 3 volume).toReal := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have h := caploc_trilinear_bound_caps hΦ hsupp hB hL₁ hL₂ c₁ c₂ φ hφ χ₁ χ₂ χ₃ hχ three_inv_sum
    (by norm_num) (by norm_num) f₁ f₂ f₃
  have hfin : ∀ χ f : 𝓢(E, ℂ), eLpNorm (symbolOp χ f) 3 volume ≠ ⊤ := fun χ f => by
    rw [← capOp_eq_symbolOp]; exact ((capOp χ f).memLp 3 volume).eLpNorm_ne_top
  have hK : eLpNorm (𝓕⁻ (⇑φ)) 1 volume ≠ ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ φ : 𝓢(E, ℂ)).memLp 1 volume).eLpNorm_ne_top
  have hR := ENNReal.toReal_mono (by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hK) (hfin χ₁ f₁)) (hfin χ₂ f₂)) (hfin χ₃ f₃))) h
  rw [toReal_eNorm] at hR
  refine hR.trans (le_of_eq ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (mul_nonneg capConst_nonneg hB0)]
  ring

end Insertion

/-! ### A concrete `DiagonalCollarInputs` record (Theorem 32) -/

section Collar

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- **Concrete data of the diagonal collar**: genuine Schwartz inputs `u_i`, the cap and pair
families, for each active pair `(γ, γ')` a smooth joint symbol `Φ̃_{γγ'}` supported in `B(0, 2)`
whose `C^{2m+1}` norm is the `δ`-rescaled norm `𝔅_{γγ'} ≤ C_σ δ`, self-adjoint box maps and
centres, a cutoff `φ = 1` on `B(0, 2)`, and the enlarged cap multipliers `χ♯_γ, χ♯_{γ'}, χ♭_{γ'}`
equal to one on the slot supports. `(M13)` is required for these concrete multipliers (it follows
from `M13_capSum_le_rieszThorin` and the cap count). The pairings are
`T_{i,K}(Φ_{γγ'}) = Re Λ_{Φ_{γγ'}}(u_i, u_i, u_i)`. -/
structure CollarCaplocData (m : ℕ) (q : ℝ) (ι : Type*) [DecidableEq ι] where
  u : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  caps : ℝ → Finset ι
  pairs : ℝ → Finset (ι × ι)
  pairs_sub : ∀ δ, pairs δ ⊆ caps δ ×ˢ caps δ
  Mov : ℕ
  partners_fst : ∀ δ γ, ((pairs δ).filter fun pr => pr.1 = γ).card ≤ Mov
  partners_snd : ∀ δ γ, ((pairs δ).filter fun pr => pr.2 = γ).card ≤ Mov
  Φt : ℕ → ℝ → ι → ι → EuclideanSpace ℝ (Fin (m + m)) → ℂ
  smooth : ∀ K δ γ γ', ContDiff ℝ ∞ (Φt K δ γ γ')
  supp : ∀ K δ γ γ', Function.support (Φt K δ γ γ') ⊆ closedBall 0 2
  Bnorm : ℝ → ι → ι → ℝ
  deriv_le : ∀ K δ γ γ', ∀ b ≤ m + m + 1, ∀ v, ‖iteratedFDeriv ℝ b (Φt K δ γ γ') v‖ ≤ Bnorm δ γ γ'
  Cσ : ℝ
  Cσ_nonneg : 0 ≤ Cσ
  Bnorm_le : ∀ δ γ γ', 0 < δ → δ ≤ 1 → Bnorm δ γ γ' ≤ Cσ * δ
  L₁ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  L₂ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  L₁_sa : ∀ δ γ γ' x y, ⟪L₁ δ γ γ' x, y⟫ = ⟪x, L₁ δ γ γ' y⟫
  L₂_sa : ∀ δ γ γ' x y, ⟪L₂ δ γ γ' x, y⟫ = ⟪x, L₂ δ γ γ' y⟫
  c₁ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m)
  c₂ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m)
  φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  φ_one : ∀ ξ, ‖ξ‖ ≤ 2 → φ ξ = 1
  χa : ℝ → ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  χb : ℝ → ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  χc : ℝ → ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  insert : ∀ K δ γ γ' ξ₁ ξ₂,
    Φt K δ γ γ' (jn (L₁ δ γ γ' (ξ₁ - c₁ δ γ γ')) (L₂ δ γ γ' (ξ₂ - c₂ δ γ γ')))
      * (χa δ γ ξ₁ * χb δ γ' ξ₂ * χc δ γ' (-(ξ₁ + ξ₂)))
    = Φt K δ γ γ' (jn (L₁ δ γ γ' (ξ₁ - c₁ δ γ γ')) (L₂ δ γ γ' (ξ₂ - c₂ δ γ γ')))
  Cq : ℝ
  Cq_nonneg : 0 ≤ Cq
  U : ℝ
  M13_a : ∀ i δ, 0 < δ → δ ≤ 1 → ∑ γ ∈ caps δ, (eLpNorm (symbolOp (χa δ γ) (u i)) 3 volume).toReal ^ 3
    ≤ Cq * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3
  M13_b : ∀ i δ, 0 < δ → δ ≤ 1 → ∑ γ ∈ caps δ, (eLpNorm (symbolOp (χb δ γ) (u i)) 3 volume).toReal ^ 3
    ≤ Cq * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3
  M13_c : ∀ i δ, 0 < δ → δ ≤ 1 → ∑ γ ∈ caps δ, (eLpNorm (symbolOp (χc δ γ) (u i)) 3 volume).toReal ^ 3
    ≤ Cq * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3

namespace CollarCaplocData

variable {q : ℝ} {ι : Type*} [DecidableEq ι] (D : CollarCaplocData m q ι)

/-- The concrete collar symbol `Φ_{γγ'}(ξ₁, ξ₂) = Φ̃_{γγ'}(L₁(ξ₁ − c₁), L₂(ξ₂ − c₂))`. -/
def sym (K : ℕ) (δ : ℝ) (γ γ' : ι) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  D.Φt K δ γ γ' (jn (D.L₁ δ γ γ' (ξ₁ - D.c₁ δ γ γ')) (D.L₂ δ γ γ' (ξ₂ - D.c₂ δ γ γ')))

/-- The pairing `T_{i,K}(Φ_{γγ'}) = Re Λ_{Φ_{γγ'}}(u_i, u_i, u_i)`. -/
def pairing (i K : ℕ) (δ : ℝ) (γ γ' : ι) : ℝ := (triForm (D.sym K δ γ γ') (D.u i) (D.u i) (D.u i)).re

/-- **The concrete `DiagonalCollarInputs`**: its `caploc` field is Lemma 20
(`caploc_trilinear_bound_three`), with `C_loc = C_m ‖𝓕⁻¹φ‖₁²`, for the genuine trilinear forms. -/
def toInputs : DiagonalCollarInputs m q ι where
  Diag i K δ := ∑ pr ∈ D.pairs δ, D.pairing i K δ pr.1 pr.2
  caps := D.caps
  pairs := D.pairs
  pairs_sub := D.pairs_sub
  Mov := D.Mov
  partners_fst := D.partners_fst
  partners_snd := D.partners_snd
  T := D.pairing
  diag_eq _ _ _ := rfl
  a i δ γ := (eLpNorm (symbolOp (D.χa δ γ) (D.u i)) 3 volume).toReal
  b i δ γ := (eLpNorm (symbolOp (D.χb δ γ) (D.u i)) 3 volume).toReal
  c i δ γ := (eLpNorm (symbolOp (D.χc δ γ) (D.u i)) 3 volume).toReal
  a_nonneg _ _ _ := ENNReal.toReal_nonneg
  b_nonneg _ _ _ := ENNReal.toReal_nonneg
  c_nonneg _ _ _ := ENNReal.toReal_nonneg
  Cloc := capConst m * (eLpNorm (𝓕⁻ (⇑D.φ)) 1 volume).toReal ^ 2
  Cloc_nonneg := mul_nonneg capConst_nonneg (sq_nonneg _)
  Bnorm := D.Bnorm
  caploc i K δ _ _ _ pr _ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have h := caploc_trilinear_bound_three (D.smooth K δ pr.1 pr.2) (D.supp K δ pr.1 pr.2)
      (D.deriv_le K δ pr.1 pr.2) (D.L₁_sa δ pr.1 pr.2) (D.L₂_sa δ pr.1 pr.2) (D.c₁ δ pr.1 pr.2)
      (D.c₂ δ pr.1 pr.2) D.φ D.φ_one (D.χa δ pr.1) (D.χb δ pr.2) (D.χc δ pr.2)
      (D.insert K δ pr.1 pr.2) (D.u i) (D.u i) (D.u i)
    refine h.trans (le_of_eq ?_)
    ring
  Cσ := D.Cσ
  Cσ_nonneg := D.Cσ_nonneg
  Bnorm_le δ γ γ' hδ0 hδ1 :=
    ⟨(norm_nonneg _).trans (D.deriv_le 0 δ γ γ' 0 (Nat.zero_le _) 0), D.Bnorm_le δ γ γ' hδ0 hδ1⟩
  Cq := D.Cq
  Cq_nonneg := D.Cq_nonneg
  U := D.U
  M13_a := D.M13_a
  M13_b := D.M13_b
  M13_c := D.M13_c

/-- **Theorem 32 (`thm:diag`) for the concrete trilinear forms**: whenever `2^{3−K} ≤ δ ≤ 1`,
`|Σ_{(γ,γ')} Re Λ_{Φ_{γγ'}}(u_i, u_i, u_i)| ≤ C_diag δ^{1−(m−1)/(q−2)}`, uniformly in `i`, with
Lemma 20 proved (not assumed) for the cap-localized forms. -/
theorem collar_bound (i K : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 8 * (1 / 2 : ℝ) ^ K ≤ δ) :
    |∑ pr ∈ D.pairs δ, D.pairing i K δ pr.1 pr.2|
      ≤ D.toInputs.Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2)) :=
  D.toInputs.diag_bound i K hδ0 hδ1 hK

end CollarCaplocData

end Collar

end VacuumTransport

end

