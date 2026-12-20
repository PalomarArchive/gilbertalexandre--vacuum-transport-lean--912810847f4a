module

public import VacuumTransport.HarmonicAnalysis.MixedScale
public import VacuumTransport.HarmonicAnalysis.MixedPulseBands

/-!
# A nonzero mixed sequence with the four-dimensional Minkowski symbol

The real symmetric wave and the real coefficient perturbation are both
compactly supported. Every mixed sum is strictly positive, tending to
zero uniformly in the separation as required by (M19).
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
namespace Pulse

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J4" => (Fin 4 × FI 4)

def amplitude (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

lemma amplitude_bound (n : ℕ) : ‖(amplitude n : ℂ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (amplitude_pos n).le]
  exact (ENNReal.ofReal_le_ofReal (show amplitude n ≤ 1 from
    (div_le_one (by positivity)).mpr (by simp))).trans ENNReal.ofReal_one.le

lemma amplitude_small : Tendsto (fun n => (amplitude n : ℂ)) atTop (𝓝 0) := by
  simpa only [amplitude, Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def perturbation (n : ℕ) (_ _ : J4) : 𝓢(E4, ℂ) := (amplitude n : ℂ) • base

lemma perturbation_ne_zero (n : ℕ) (i j : J4) : perturbation n i j 0 ≠ 0 := by
  simp [perturbation, base_apply, lpBump_eq_one (by simp : ‖(0 : E4)‖ ≤ 1), (amplitude_pos n).ne']

lemma system {p : ℝ} (hp : 3 < p) :
    Nonempty (M9Sequence p (Principal.frozen minkowskiMetric) perturbation
      (fun n => wave (amplitude n))) := by
  have h := scaled_M9 (by linarith : 2 ≤ p) (Principal.frozen minkowskiMetric)
    (B := fun _ _ => base) (fun _ _ => rfl) (w := wave 1) (wave_cpt 1)
    amplitude_bound amplitude_small
  simp only [wave, Complex.ofReal_one, one_smul] at h
  exact h

/-- A nonconstant coefficient path with infinitely many active mixed bands.
The forcing is the divergence of the same flux, and the strictly positive
quantity is the tested physical sum itself. -/
theorem M19_witness {p : ℝ} (hp : 3 < p) :
    Nonempty (M9Sequence p (Principal.frozen minkowskiMetric) perturbation
      (fun n => wave (amplitude n))) ∧
    (∀ n i j, perturbation n i j 0 ≠ 0) ∧
    (∀ n a b, wave (amplitude n) (a,b) = wave (amplitude n) (b,a)) ∧
    (∀ n P x, (wave (amplitude n) P x).im = 0) ∧
    (∀ n K k, Integrable (mixedIntegrand FlatCubic.band_cs temporal
      (lowSymbol (fun _ => 1)) (Principal.frozen minkowskiMetric)
      (wave (amplitude n)) (1,1) K k)) ∧
    (∀ᶠ k : ℤ in atBot, ∀ n K, 0 < (value (amplitude n) K k).re) ∧
    (∀ n K, 8 ≤ K → Summable (fun k => ‖value (amplitude n) K k‖) ∧
      0 < (∑' k, value (amplitude n) K k).re) ∧
    TendstoUniformlyOn (fun n K => ∑' k, value (amplitude n) K k)
      (fun _ => 0) atTop (Ici 8) := by
  obtain ⟨H⟩ := system hp
  obtain ⟨hi, hs, ht⟩ := M19 (by norm_num) FlatCubic.band_cs FlatCubic.band_core
    temporal_smooth temporal_hom temporal_odd (lowSymbol_smooth contDiffOn_const)
    (lowSymbol_hom _) hp H (1,1)
  exact ⟨⟨H⟩, perturbation_ne_zero, fun n => wave_symm _, fun n => wave_real _, hi,
    active_tail.mono fun k hk n K => hk _ (amplitude_pos n) K,
    fun n K hK => ⟨hs n K hK, sum_positive (amplitude_pos n) (hs n K hK).of_norm⟩, ht⟩

end Pulse

end VacuumTransport.Mixed
