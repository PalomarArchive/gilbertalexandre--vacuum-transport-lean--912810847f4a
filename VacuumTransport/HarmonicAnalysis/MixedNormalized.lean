module

public import VacuumTransport.HarmonicAnalysis.MixedSeries
public import VacuumTransport.HarmonicAnalysis.MixedVariation
public import VacuumTransport.HarmonicAnalysis.LambdaL3
public import VacuumTransport.HarmonicAnalysis.RadialError
public import VacuumTransport.HarmonicAnalysis.AngularLimits

/-!
# Exact normalized subprincipal identity

The Fourier convention contributes a factor of `2π` per derivative. After
symmetrization the two derivatives and one homogeneous multiplier are
converted to the three genuine densities of the fields `Λw`. The remaining
radial correction vanishes at zero and has a uniform dyadic estimate.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


open Microlocal

/-- The homogeneous complex multiplier associated with a real angular test. -/
def lowSymbol (f : E → ℝ) (ξ : E) := (f (dirN ξ) : ℂ)

lemma lowSymbol_smooth {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ContDiffOn ℝ ∞ (lowSymbol f) {0}ᶜ := by
  intro ξ hξ
  apply ContDiffAt.contDiffWithinAt
  have h := hf.contDiffAt (isOpen_compl_singleton.mem_nhds (dirN_ne_zero hξ))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (h.comp ξ (dirN_contDiffAt hξ))

lemma lowSymbol_hom (f : E → ℝ) (c : ℝ) (hc : 0 < c) (ξ : E) (_ : ξ ≠ 0) :
    lowSymbol f (c • ξ) = lowSymbol f ξ := by rw [lowSymbol, dirN_smul hc, lowSymbol]

lemma second_frequency (α β : Fin m) (w : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(dj α (dj β w))) ξ =
      -(2 * Real.pi : ℂ) ^ 2 * (ξ α : ℂ) * (ξ β : ℂ) * 𝓕 (⇑w) ξ := by
  rw [fourier_lineDeriv_apply, fourier_lineDeriv_apply]
  calc
    _ = I ^ 2 * (2 * Real.pi : ℂ) ^ 2 * (ξ α : ℂ) * (ξ β : ℂ) * 𝓕 (⇑w) ξ := by ring
    _ = _ := by rw [I_sq]; ring

/-- Oddness produces the sign change between the two high evaluations. -/
lemma symDensity_eval {r : E → ℝ} (ho : ∀ ξ, r (-ξ) = -r ξ) (f : E → ℝ)
    (α β : Fin m) (z u v : 𝓢(E, ℂ)) (ξ η : E) :
    symDensity r (lowSymbol f) α β z u v (ξ,η) =
      (2 * Real.pi : ℂ) ^ 2 * I *
        ((f (dirN ξ) * ((ξ+η) α * (ξ+η) β * r η - η α * η β * r (ξ+η)) : ℝ) : ℂ) *
          𝓕 (⇑z) ξ * 𝓕 (⇑u) η * 𝓕 (⇑v) (-(ξ+η)) := by
  simp only [symDensity, lowFreq, lowSymbol, firstFreq, second_frequency, ho, PiLp.neg_apply,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg]
  ring

def correctionSymbol (d : E → ℂ) (K : ℤ) (α β : Fin m) (r f : E → ℝ) :=
  sepSym bumpC d K (fun ξ η =>
    (radialCorrection α β r f (‖ξ‖ / ‖η‖) (dirN ξ) (dirN η) : ℂ))

/-- The three normalized Fourier inputs paired with a two-direction symbol. -/
def normalizedDensity (σ : E → E → ℂ) (z u v : 𝓢(E, ℂ)) (p : E × E) :=
  σ p.1 p.2 * lamDensity z p.1 * lamDensity u p.2 * lamDensity v (-(p.1+p.2))

lemma band_ratio {d : E → ℂ} (ha : Annular d) {K : ℤ} (hK : 8 ≤ K)
    {ξ η : E} (h : sepSym bumpC d K (fun _ _ => 1) ξ η ≠ 0) :
    η ≠ 0 ∧ |‖ξ‖ / ‖η‖| < 1/4 := by
  obtain ⟨-, hη, -, hr, -⟩ := sepSym_geometry (fun _ hb => (bumpC_ne_zero_bound hb).le) ha h
  refine ⟨hη, ?_⟩
  have hn := norm_pos_iff.mpr hη
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖ξ‖ / ‖η‖), div_lt_iff₀ hn]
  have h₁ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 3-K ≤ (-5 : ℤ) by omega)
  norm_num at h₁
  linarith [mul_le_mul_of_nonneg_right h₁ hn.le]

/-- Pointwise identity on the entire Fourier plane. At zero low frequency
the antisymmetrized numerator and the normalized density both vanish. -/
theorem normalized_symbol (D : SepBands m) (hlow : D.low = bumpC) {K : ℤ} (hK : 8 ≤ K)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (α β : Fin m) (z u v : 𝓢(E, ℂ)) (p : E × E) :
    (2 * Real.pi : ℂ) * (sepSym bumpC D.band K (fun _ _ => 1) p.1 p.2 *
      symDensity r (lowSymbol f) α β z u v p) =
      I * (normalizedDensity (D.symbol K (variationTest α β hr hf)) z u v p +
        normalizedDensity (correctionSymbol D.band K α β r f) z u v p) := by
  obtain ⟨ξ,η⟩ := p
  simp only [normalizedDensity, SepBands.symbol, hlow, correctionSymbol, variationTest]
  rw [sepSym_eq_mul _ _ _ (VacuumTransport.angularTest _), sepSym_eq_mul _ _ _
    (fun ξ η => (radialCorrection α β r f (‖ξ‖ / ‖η‖) (dirN ξ) (dirN η) : ℂ))]
  by_cases h : sepSym bumpC D.band K (fun _ _ => 1) ξ η = 0
  · simp [h]
  rw [symDensity_eval ho]
  by_cases hξ : ξ = 0
  · simp [hξ, lamDensity]
  obtain ⟨hη, hρ⟩ := band_ratio D.bandSupport hK h
  rw [VacuumTransport.angularTest, ite_eq_left ⟨hξ, hη⟩, ← variation_eq α β hr hh f hξ hη hρ]
  simp only [lamDensity, norm_neg, Complex.ofReal_mul, Complex.ofReal_add]
  ring


variable [NeZero m]

/-- The Fourier integral of the remainder, before contraction with the
frozen tensor coefficients. -/
def correctionEntry (D : SepBands m) (K : ℤ) (α β : Fin m) (r f : E → ℝ)
    (z u v : 𝓢(E, ℂ)) :=
  ∫ p : E × E, normalizedDensity (correctionSymbol D.band K α β r f) z u v p

/-- The radial estimate applies on the completed normalized fields. In
particular the integral defining the correction is absolutely convergent. -/
theorem correction_bound (D : SepBands m) (α β : Fin m) {r f : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ K : ℤ, 8 ≤ K → ∀ z u v : 𝓢(E, ℂ),
      Integrable (normalizedDensity (correctionSymbol D.band K α β r f) z u v) ∧
      ∀ M : ℝ, ‖LambdaL3 z‖ ≤ M → ‖LambdaL3 u‖ ≤ M → ‖LambdaL3 v‖ ≤ M →
        ‖correctionEntry D K α β r f z u v‖ ≤ L * (2 : ℝ) ^ (-K) * M ^ 3 := by
  obtain ⟨L, hL, h⟩ := sepRadialError_bound D.dim D.bandCS D.bandSupport
    (radialCorrection_smooth α β hr hf) (radialCorrection_zero α β r f)
  refine ⟨L, hL, fun K hK z u v => ?_⟩
  obtain ⟨⟨A, hσ⟩, htri⟩ := h K hK
  obtain ⟨T, ht, hT⟩ := hσ.complete (by positivity : 0 ≤ L * (2 : ℝ) ^ (-K)) htri
  obtain ⟨hi, he⟩ := ht.apply_LambdaL3 hσ z u v
  refine ⟨hi, fun M hz hu hv => ?_⟩
  change _ = correctionEntry D K α β r f z u v at he
  rw [← he]
  exact norm_tri_bound hT hz hu hv

/-- The separated action on angular tests gives the main term of the
symmetrized integral, with its exact sign and normalization. -/
theorem normalized_entry (D : SepBands m) (hlow : D.low = bumpC) {K : ℤ} (hK : 8 ≤ K)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (α β : Fin m) (z u v : 𝓢(E, ℂ)) :
    (2 * Real.pi : ℂ) * (∫ p : E × E, sepSym bumpC D.band K (fun _ _ => 1) p.1 p.2 *
      symDensity r (lowSymbol f) α β z u v p) =
      I * (D.action K (variationTest α β hr hf) (LambdaL3 z) (LambdaL3 u) (LambdaL3 v) +
        correctionEntry D K α β r f z u v) := by
  obtain ⟨A, hσ⟩ := D.triSymbol K (variationTest α β hr hf)
  obtain ⟨hi, e⟩ := (D.realizes K (variationTest α β hr hf)).apply_LambdaL3 hσ z u v
  obtain ⟨L, -, h⟩ := correction_bound D α β hr hf
  rw [e, correctionEntry, ← integral_add hi (h K hK z u v).1, ← integral_const_mul,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (normalized_symbol D hlow hK hr hh ho hf α β z u v))

end VacuumTransport.Mixed
