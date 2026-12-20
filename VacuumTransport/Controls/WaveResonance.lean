module

public import VacuumTransport.Controls.WaveTranslation
public import VacuumTransport.HarmonicAnalysis.MixedFourier

/-!
# Resonant triples of modulated packets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

open FlatCubic

variable (U V W : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
  {σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ}

lemma packet_integral :
    (∫ p : E × E, 𝓕 χ p.1 * 𝓕 χ p.2 * 𝓕 χ (third p)) = ∫ x, χ x ^ 3 := by
  have h := Mixed.triple_product (𝓕 χ).integrable χ χ
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h
  simpa only [third,SchwartzMap.fourier_coe,pow_succ,pow_zero,one_mul,mul_assoc] using h.symm

variable [NeZero m]

theorem resonant (hσ : BoundedTri σ) {a : ℂ}
    (hs : ∀ x y, Tendsto (fun i => σ (x + U.p i) (y + V.p i)) atTop (𝓝 a))
    (hr : ∀ i, U.p i + V.p i + W.p i = 0) :
    Tendsto (fun i => act σ (U.wave χ i) (V.wave χ i) (W.wave χ i)) atTop
      (𝓝 (a * (‖U.v‖ : ℂ) * ‖V.v‖ * ‖W.v‖ * ∫ x, χ x ^ 3)) := by
  rw [← packet_integral,← integral_const_mul]
  apply act_limit U V W χ hσ
  intro p
  have h (i : ℕ) : third (p + (U.p i,V.p i)) = third p + W.p i := by
    simp only [third, Prod.fst_add, Prod.snd_add]
    rw [show W.p i = -(U.p i + V.p i) from eq_neg_of_add_eq_zero_right (hr i)]
    abel
  simp_rw [shiftedProduct,h]
  convert (((hs p.1 p.2).mul (U.shifted_limit χ p.1)).mul (V.shifted_limit χ p.2)).mul
    (W.shifted_limit χ (third p)) using 2
  ring

end Beats

end VacuumTransport
