module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import VacuumTransport.Microlocal.GaugeFreeStress

/-!
# Fourier normalization of the microlocal variables

Plancherel inversion on integrable data agrees with integration against the inverse character.
The actual variable `lam f` built from Riesz transforms and derivatives has Fourier density
`2π|ξ| 𝓕f`. These statements identify the bounded `L²` multiplier with a convergent integral
after differentiation, including for non-Schwartz outputs.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- On integrable Fourier data, Plancherel inversion agrees almost everywhere with
the convergent Fourier integral. Equality is tested against smooth compact functions,
so there is no pointwise choice of an `L²` representative. -/
theorem coeFn_FTiL_integrable {u : L2 m} (hu : Integrable (⇑u)) :
    (⇑(FTiL m u)) =ᵐ[volume] 𝓕⁻ (⇑u) := by
  have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 :=
    (innerSL ℝ).continuous₂.neg
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hcont : Continuous (𝓕⁻ (⇑u)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hu
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (FTiL m u)).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
  intro g hg hgc
  let s : 𝓢(E, ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have h := congrArg (fun T : TemperedDistribution E ℂ => T s)
    (Lp.fourierInv_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.fourierInv_coe] at h
  have hi := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume)
    Real.continuous_fourierChar hL s.integrable hu
  rw [hflip] at hi
  simp only [Complex.real_smul]
  exact h.symm.trans hi

/-- Use a specified integrable Fourier representative instead of `⇑u`. -/
theorem FTiL_eq_fourierInv_of_ae {u : L2 m} {g : E → ℂ}
    (hu : (⇑u) =ᵐ[volume] g) (hg : Integrable g) :
    (⇑(FTiL m u)) =ᵐ[volume] 𝓕⁻ g :=
  (coeFn_FTiL_integrable (hg.congr hu.symm)).trans
    (Eventually.of_forall (Real.fourierInv_congr_ae hu))

/-- The Fourier density of `Λ f`. Mathlib's frequency `ξ` has angular frequency `2π ξ`. -/
def lamDensity (f : 𝓢(E, ℂ)) (ξ : E) : ℂ :=
  (2 * Real.pi : ℂ) * (‖ξ‖ : ℂ) * 𝓕 (⇑f) ξ

lemma integrable_lamDensity (f : 𝓢(E, ℂ)) : Integrable (lamDensity f) := by
  have hc : Continuous (lamDensity f) := by
    unfold lamDensity
    rw [← SchwartzMap.fourier_coe]
    fun_prop
  refine Integrable.mono' (((𝓕 f).integrable_pow_mul volume 1).const_mul (2 * Real.pi))
    hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  simp only [lamDensity, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_norm,
    Real.norm_of_nonneg Real.pi_pos.le, pow_one, SchwartzMap.fourier_coe, mul_assoc, le_refl]

section Lambda

variable [NeZero m]

/-- The Riesz definition of `Λ` has multiplier `2π|ξ|` under the Plancherel transform.
A nonzero coordinate suffices for the comparison with the derivative, almost everywhere. -/
theorem FTL_lam (f : 𝓢(E, ℂ)) :
    (⇑(FTL m (lam f))) =ᵐ[volume] lamDensity f := by
  have hα (α : Fin m) : ∀ᵐ ξ ∂(volume : Measure E),
      homExt (rzS α) ξ * FTL m (lam f) ξ =
        (2 * Real.pi * Complex.I) * (ξ α : ℂ) * 𝓕 f ξ := by
    have h := congrArg (FTL m) (dS_eq_rz_lam f α)
    rw [FTL_toLp, FTL_fmult] at h
    filter_upwards [coeFn_mulOp (bdd_homExt (continuous_rzS α)).memLp (FTL m (lam f)),
      (𝓕 (dS f α)).coeFn_toLp 2 (volume : Measure E)] with ξ h1 h2
    rw [← h1, ← h, h2, fourier_dS]
  filter_upwards [Measure.ae_ne volume 0, ae_all_iff.2 hα] with ξ hξ hd
  obtain ⟨α, hα⟩ : ∃ α, ξ α ≠ 0 := by
    by_contra! hn
    exact hξ (PiLp.ext fun α => hn α)
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have hα' : (ξ α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  have h := hd α
  rw [homExt_of_ne hξ, rzS, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv] at h
  apply mul_left_cancel₀ (show Complex.I * ((‖ξ‖ : ℂ)⁻¹ * (ξ α : ℂ)) ≠ 0 from
    mul_ne_zero Complex.I_ne_zero (mul_ne_zero (inv_ne_zero hn) hα'))
  rw [h, lamDensity, ← SchwartzMap.fourier_coe]
  field_simp

lemma memLp_lamDensity (f : 𝓢(E, ℂ)) : MemLp (lamDensity f) 2 volume :=
  (memLp_congr_ae (FTL_lam f)).1 (Lp.memLp _)

/-- Physical representative of `Λ f` by an absolutely convergent inverse transform. -/
theorem lam_eq_fourierInv (f : 𝓢(E, ℂ)) :
    (⇑(lam f)) =ᵐ[volume] 𝓕⁻ (lamDensity f) := by
  have h := FTiL_eq_fourierInv_of_ae (FTL_lam f) (integrable_lamDensity f)
  rwa [FTiL_FTL] at h

end Lambda

/-- A bounded symbol on integrable Plancherel data has a convergent inverse integral. -/
lemma Bdd.integrable_mul {σ g : E → ℂ} (hσ : Bdd σ) (hg : Integrable g) :
    Integrable (fun ξ => σ ξ * g ξ) := by
  obtain ⟨hm, C, hC⟩ := hσ
  refine Integrable.mono' (hg.norm.const_mul C) (hm.mul hg.1)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

/-- The bounded `L²` Fourier multiplier can be computed by the integral whenever a Fourier
density is integrable. No Schwartz assumption on `u` or on the product is needed. -/
theorem fmult_eq_fourierInv_of_ae {σ : E → ℂ} (hσ : Bdd σ) {u : L2 m} {g : E → ℂ}
    (hu : (⇑(FTL m u)) =ᵐ[volume] g) (hg : Integrable g) :
    (⇑(fmult σ u)) =ᵐ[volume] 𝓕⁻ (fun ξ => σ ξ * g ξ) := by
  have h : (⇑(mulOp σ (FTL m u))) =ᵐ[volume] fun ξ => σ ξ * g ξ := by
    filter_upwards [coeFn_mulOp hσ.memLp (FTL m u), hu] with ξ h1 h2
    rw [h1, h2]
  exact FTiL_eq_fourierInv_of_ae h (hσ.integrable_mul hg)

theorem fmult_lam_eq_fourierInv [NeZero m] {σ : E → ℂ} (hσ : Bdd σ) (f : 𝓢(E, ℂ)) :
    (⇑(fmult σ (lam f))) =ᵐ[volume] 𝓕⁻ (fun ξ => σ ξ * lamDensity f ξ) :=
  fmult_eq_fourierInv_of_ae hσ (FTL_lam f) (integrable_lamDensity f)

end VacuumTransport.Microlocal
