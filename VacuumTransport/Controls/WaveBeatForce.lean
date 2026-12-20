module

public import VacuumTransport.Controls.WaveRemainder

/-!
# The off-diagonal Einstein coefficient of the beat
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

open Principal FlatCubic Microlocal.VacuumSequence
open Control1 (s H e n)
namespace First

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "H₁" => Control1.H
local notation "H₂" => Control1.E

open scoped Matrix

lemma polar_pair {U : Mat 4} (hU : IsSymmM U) (ξ : V) (P : FI 4) :
    projection minkowskiMetric (components U) P ξ =
      (Pop (toCov ξ) U P.1 P.2 : ℂ) := by
  have hh := (isBilinArr_Pform minkowskiMetric (toCov ξ)).symForm.expand_right (Eu P) U
  simp only [symForm,symPart_of_isSymm hU] at hh
  have h0 : Pform_g minkowskiMetric (toCov ξ) (Principal.unit P) U =
      Pop (toCov ξ) U P.1 P.2 := by
    rw [Principal.unit,Pform_g_symPart_Eu _ _ hU,Pop_g_minkowski]
  rw [← h0,Principal.unit,hh,Complex.ofReal_sum,projection]
  exact Finset.sum_congr rfl fun Q _ => by rw [Complex.ofReal_mul,mul_comm]; rfl

lemma shifted (N L : ℝ) :
    projection minkowskiMetric (components H₂) (1,2) (L • light + N • fast) =
      (N:ℂ) * L / 4 := by
  have he : toCov (L • light + N • fast) = N • n + L • e := by
    rw [add_comm]; rfl
  rw [polar_pair sym_high,he,Control1.unnormalized_entry]
  push_cast
  rfl

lemma pure_slow (L : ℝ) :
    projection minkowskiMetric (components H₁) (1,2) (L • light) = 0 := by
  have he : projection minkowskiMetric (components H₁) (1,2) light = 0 :=
    projection_kernel _ sym_low (by rw [Pop_g_minkowski]; exact Control1.Pop_e_H) _
  rw [← mul_zero ((L:ℂ)^2),← he,projection,projection,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only [coefficient,show toCov (L • light) = L • toCov light from rfl,
    Pform_g_smul, Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]

end First

end Beats

end VacuumTransport
