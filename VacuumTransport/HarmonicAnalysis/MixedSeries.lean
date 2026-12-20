module

public import VacuumTransport.HarmonicAnalysis.MixedFourier

/-!
# Summing the mixed Fourier identity

Finite overlap of the second high band gives absolute summability against any
integrable density. In particular, neither the leading symbol nor its Taylor
correction needs to be estimated in order to exchange the physical sum and
the Fourier integral.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma sepBand_hasSum {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (ha : Annular d) (K : ℤ) {F : E × E → ℂ} (hF : Integrable F) :
    HasSum (fun k => ∫ p : E × E, sepBand χ d K k p.1 p.2 * F p)
      (∫ p : E × E, sepSym χ d K (fun _ _ => 1) p.1 p.2 * F p) := by
  obtain ⟨A, hA⟩ := hχ.cpt.exists_bound_of_continuous hχ.smooth.continuous
  obtain ⟨B, hB⟩ := hd.cpt.exists_bound_of_continuous hd.smooth.continuous
  have hb : ∀ k, TriSymbol (sepBand χ d K k) (A * B * B) :=
    fun k => triFactors_sym (hχ.dil (k-K)).smooth.continuous.measurable
      (hd.dil k).smooth.continuous.measurable (hd.dil k).smooth.continuous.measurable
      (fun _ => hA _) (fun _ => hB _) (fun _ => hB _)
  let L := ENNReal.ofReal (((2 * 1 + 1 : ℕ) : ℝ) * (A * B * B))
  let G := fun k (p : E × E) => sepBand χ d K k p.1 p.2 * F p
  have hG (k) : AEStronglyMeasurable (G k) volume :=
    (hb k).meas.aestronglyMeasurable.mul hF.aestronglyMeasurable
  have hs (p : E × E) : ∑' k, ‖sepBand χ d K k p.1 p.2‖ₑ ≤ L := by
    refine annular_tsum_le (fun k => (hb k).bound _ _) 1 0 p.2 fun k hk => ?_
    have hne : d ((2 : ℝ) ^ (-k) • p.2) ≠ 0 := fun hz =>
      hk (by simp only [sepBand, triFactors, hz, mul_zero, zero_mul])
    simpa using ha _ hne
  have hfin : ∑' k, (∫⁻ p, ‖G k p‖ₑ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun k => (hG k).eNorm)]
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (show L ≠ ⊤ from ENNReal.ofReal_ne_top) hF.hasFiniteIntegral.ne) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    simp only [G, eNorm_mul, ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hs p) _
  have hsum : Summable (fun k => ∫ p, G k p) :=
    Summable.of_eNorm (ne_top_of_le_ne_top hfin
      (tsum_le_tsum (fun k => eNorm_integral_le_lintegral_eNorm (G k))))
  have he : sepSym χ d K (fun _ _ => 1) = fun ξ η => ∑' k, sepBand χ d K k ξ η := by
    funext ξ η
    simp only [sepSym, sepBand, triFactors, neg_sub, mul_one]
  simp_rw [he, ← tsum_mul_right]
  rw [integral_tsum hG hfin]
  exact hsum.hasSum

lemma sepSym_density_integrable {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (ha : Annular d) (K : ℤ) {F : E × E → ℂ} (hF : Integrable F) :
    Integrable (fun p : E × E => sepSym χ d K (fun _ _ => 1) p.1 p.2 * F p) := by
  obtain ⟨A, h⟩ := sepBand_series hχ hd ha
  exact hF.bdd_mul (h K).1.meas.aestronglyMeasurable
    (Eventually.of_forall fun _ => (h K).1.bound _ _)

variable {ι : Type*} [Fintype ι]
local notation "J" => (Fin m × ι)

/-- Summed mixed integral in symmetrized Fourier form. -/
theorem M19_fourier (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (ha : Annular d)
    {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    {C : J → J → ℂ} (hC : ∀ i j, C i j = C j i) (w : ι → 𝓢(E, ℂ)) (A : ι) (K : ℤ) :
    2 * (∑' k : ℤ, M19Band hd r f C w A K k) =
      ∑ i : J, ∑ j : J, C i j * ∫ p : E × E, sepSym bumpC d K (fun _ _ => 1) p.1 p.2 *
        symDensity r f i.1 j.1 (w A) (w i.2) (w j.2) p := by
  rw [← tsum_mul_left]
  simp_rw [M19Band_fourier hm hd ha hr hf hz hC]
  refine HasSum.tsum_eq (hasSum_sum fun i _ => hasSum_sum fun j _ => ?_)
  exact (sepBand_hasSum isCS_bumpC hd ha K
    (symDensity_integrable hr hh hf hz i.1 j.1 (w A) (w i.2) (w j.2))).mul_left (C i j)

end VacuumTransport.Mixed
