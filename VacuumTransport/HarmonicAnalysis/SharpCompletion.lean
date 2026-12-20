module

public import VacuumTransport.HarmonicAnalysis.SharpTranslation
public import VacuumTransport.HarmonicAnalysis.MultiplierCompletion

/-!
# The sharp multiplier on completed Lebesgue spaces
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {N : ℕ} {A q : ℝ} {σ : EuclideanSpace ℝ (Fin m) → ℂ}
local notation "L" p:max => Lp ℂ p (volume : Measure E)

lemma inverse_sub {g h : E → ℂ} (hg : Integrable g) (hh : Integrable h) :
    𝓕⁻ (g - h) = 𝓕⁻ g - 𝓕⁻ h := by
  funext x
  simp only [Pi.sub_apply, Real.fourierInv_eq, smul_sub]
  exact integral_sub (integrable_exp_smul hg _) (integrable_exp_smul hh _)

lemma difference_Lp (hm : 1 ≤ m) (hN : m < 2 * N) (hσ : Symbol σ N A)
    (hq : 1 < q) {g : E → ℂ} (hg : Integrable g) (f : 𝓢(E,ℂ)) :
    eLpNorm (symbolOp σ f - 𝓕⁻ (fun ξ => σ ξ * g ξ)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (mikhlinConst m N q * A) * eLpNorm (⇑f - 𝓕⁻ g) (ENNReal.ofReal q) volume := by
  have hf : Integrable (𝓕 (⇑f)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f : 𝓢(E,ℂ)).integrable
  have h := mikhlin_inverse_Lp hm hN hσ hq (hf.sub hg)
  have hmul : (fun ξ => σ ξ * (𝓕 (⇑f) - g) ξ) = (fun ξ => σ ξ * 𝓕 (⇑f) ξ) -
      (fun ξ => σ ξ * g ξ) := by funext ξ; simp [mul_sub]
  rw [hmul, inverse_sub (hσ.integrable_mul hm hf) (hσ.integrable_mul hm hg),
    inverse_sub hf hg, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq, SchwartzMap.fourier_coe] at h
  exact h

/-- The continuous extension agrees with the literal inverse transform whenever
the original Fourier density is integrable. No spectral regularity is needed. -/
theorem realizes_inverse (hm : 1 ≤ m) (hN : m < 2 * N) (hσ : Symbol σ N A)
    (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {T : L (ENNReal.ofReal q) →L[ℂ] L (ENNReal.ofReal q)} (hT : RealizesMultiplier σ T)
    {g : E → ℂ} (hg : Integrable g) (hi : MemLp (𝓕⁻ g) (ENNReal.ofReal q) volume) :
    ⇑(T (hi.toLp _)) =ᵐ[volume] 𝓕⁻ (fun ξ => σ ξ * g ξ) := by
  let D := mikhlinConst m N q * A
  have hD : 0 ≤ D := mul_nonneg (mikhlinConst_pos _ _ _).le hσ.nonneg
  have hmul : MemLp (𝓕⁻ (fun ξ => σ ξ * g ξ)) (ENNReal.ofReal q) volume :=
    (mikhlin_inverse_Lp hm hN hσ hq hg).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top hi.eLpNorm_lt_top)
  let y := hmul.toLp _
  let z := hi.toLp _
  have hclosed : IsClosed {x : L (ENNReal.ofReal q) | ‖T x - y‖ ≤ D * ‖x - z‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hest (x : L (ENNReal.ofReal q)) : ‖T x - y‖ ≤ D * ‖x - z‖ := by
    refine (dense_schwartz_complex ENNReal.ofReal_ne_top).induction ?_ hclosed x
    rintro _ ⟨f,rfl⟩
    let v := f.toLp (ENNReal.ofReal q) volume
    have hleft : ⇑(T v - y) =ᵐ[volume] symbolOp σ f - 𝓕⁻ (fun ξ => σ ξ * g ξ) :=
      (Lp.coeFn_sub _ _).trans ((hT f).2.sub hmul.coeFn_toLp)
    have hright : ⇑(v - z) =ᵐ[volume] ⇑f - 𝓕⁻ g :=
      (Lp.coeFn_sub _ _).trans ((f.coeFn_toLp _ _).sub hi.coeFn_toLp)
    have hfin : eLpNorm (⇑f - 𝓕⁻ g) (ENNReal.ofReal q) volume ≠ ⊤ :=
      ((f.memLp _ _).sub hi).eLpNorm_ne_top
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := D)) hfin) (difference_Lp hm hN hσ hq hg f)
    change ‖T v - y‖ ≤ D * ‖v - z‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hleft, eLpNorm_congr_ae hright]
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] at h
  have ht : T z = y := by
    have h := hest z
    simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] using h
  change ⇑(T z) =ᵐ[volume] _
  rw [ht]
  exact hmul.coeFn_toLp

/-- A bounded multiplier on all of Lᵠ at the optimal integer regularity.
The formula specifies its action on every inverse transform with L¹ density. -/
theorem mikhlin_operator (hm : 1 ≤ m) (hN : m < 2 * N) (hσ : Symbol σ N A)
    (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ T : L (ENNReal.ofReal q) →L[ℂ] L (ENNReal.ofReal q), RealizesMultiplier σ T ∧
      ‖T‖ ≤ mikhlinConst m N q * A ∧
      ∀ (g : E → ℂ), Integrable g → ∀ hi : MemLp (𝓕⁻ g) (ENNReal.ofReal q) volume,
        Integrable (fun ξ => σ ξ * g ξ) ∧
          ⇑(T (hi.toLp _)) =ᵐ[volume] 𝓕⁻ (fun ξ => σ ξ * g ξ) := by
  have h (f : 𝓢(E,ℂ)) : Integrable (fun ξ => σ ξ * 𝓕 (⇑f) ξ) := by
    rw [← SchwartzMap.fourier_coe]
    exact hσ.integrable_mul hm (𝓕 f : 𝓢(E,ℂ)).integrable
  obtain ⟨T,hT,hb⟩ := exists_multiplier_completion ENNReal.ofReal_ne_top h
    (mul_nonneg (mikhlinConst_pos _ _ _).le hσ.nonneg) (mikhlin_Lp hm hN hσ hq)
  exact ⟨T,hT,hb,fun _ hg hi => ⟨hσ.integrable_mul hm hg,
    realizes_inverse hm hN hσ hq hT hg hi⟩⟩

end VacuumTransport.Sharp
