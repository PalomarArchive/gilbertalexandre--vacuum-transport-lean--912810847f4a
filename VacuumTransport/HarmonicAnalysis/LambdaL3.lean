module

public import VacuumTransport.HarmonicAnalysis.FourierData
public import VacuumTransport.HarmonicAnalysis.PhysicalMultiplier

/-!
# The normalized unknown on the common `L²` and `L³` domain

The field `Λw` is the inverse transform of the angular frequency `2π|ξ|` times
the Fourier transform of `w`. Its completed trilinear pairing is evaluated
directly on those densities.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

open Microlocal

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem lamDensity_fourierData (f : 𝓢(E, ℂ)) : FourierData (lamDensity f) := by
  have hc : Continuous (lamDensity f) := by
    unfold lamDensity
    rw [← SchwartzMap.fourier_coe]
    fun_prop
  refine ⟨?_, by simp [lamDensity], hc.measurable, ?_, integrable_lamDensity f,
    memLp_lamDensity f⟩
  · have hn : ContDiffOn ℝ ∞ (fun ξ : E => ‖ξ‖) {0}ᶜ :=
      fun ξ hξ => (contDiffAt_id.norm ℝ hξ).contDiffWithinAt
    unfold lamDensity
    rw [← SchwartzMap.fourier_coe]
    exact (contDiffOn_const.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hn)).mul (𝓕 f).smooth'.contDiffOn
  · refine ⟨(2 * Real.pi) * SchwartzMap.seminorm ℝ 1 0 (𝓕 f), fun ξ => ?_⟩
    have h := SchwartzMap.le_seminorm ℝ 1 0 (𝓕 f) ξ
    rw [norm_iteratedFDeriv_zero, pow_one, SchwartzMap.fourier_coe] at h
    simp only [lamDensity, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_norm,
      Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h Real.pi_pos.le) (by norm_num)

/-- The actual normalized field `Λf` in the completed cubic space. -/
def LambdaL3 (f : 𝓢(E, ℂ)) : L3Field m := (lamDensity_fourierData f).field

lemma LambdaL3_coe (f : 𝓢(E, ℂ)) : ⇑(LambdaL3 f) =ᵐ[volume] 𝓕⁻ (lamDensity f) :=
  (lamDensity_fourierData f).coe_field

/-- Both the microlocal measure and the trilinear form see the same field. -/
theorem LambdaL3_eq_lam (f : 𝓢(E, ℂ)) : ⇑(LambdaL3 f) =ᵐ[volume] ⇑(lam f) :=
  (LambdaL3_coe f).trans (lam_eq_fourierInv f).symm

theorem LambdaL3_bound (hm : 1 ≤ m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(E, ℂ),
      ‖LambdaL3 f‖ₑ ≤ C * ∑ α, eLpNorm (⇑(dj α f)) (ENNReal.ofReal 3) volume := by
  obtain ⟨C, _, hc⟩ := lamDensity_Lp hm (p := 3) (by norm_num)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun f => ?_⟩
  rw [Lp.eNorm_def, eLpNorm_congr_ae (LambdaL3_coe f)]
  simpa only [ENNReal.ofReal_ofNat] using hc f

theorem RealizesTri.apply_LambdaL3 {σ : E → E → ℂ} {T : L3Tri m} (hT : RealizesTri σ T)
    {A : ℝ} (hσ : TriSymbol σ A) (f g h : 𝓢(E, ℂ)) :
    Integrable (fun p : E × E => σ p.1 p.2 * lamDensity f p.1 * lamDensity g p.2 *
      lamDensity h (-(p.1+p.2))) ∧
    T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h) =
      ∫ p : E × E, σ p.1 p.2 * lamDensity f p.1 * lamDensity g p.2 *
        lamDensity h (-(p.1+p.2)) :=
  hT.apply_FourierData hσ (lamDensity_fourierData f) (lamDensity_fourierData g)
    (lamDensity_fourierData h)

end VacuumTransport
