module

public import VacuumTransport.Controls.WaveResponse

/-!
# All four angular contributions to the physical leading form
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

lemma entry_weight (A B C : FI 4) :
    Mode.weights (leadingTest minkowskiMetric test A B C) light fast =
      (4 * (s:ℂ) ^ 3) * dMetricP_g minkowskiMetric (Principal.unit A) n
        (Principal.unit B) (Principal.unit C) := by
  have h1 : light ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_light]; norm_num)
  have h2 : fast ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_fast]; norm_num)
  have he : dMetricP_g minkowskiMetric (Principal.unit A) (toCov (-fast))
      (Principal.unit B) (Principal.unit C) =
      dMetricP_g minkowskiMetric (Principal.unit A) n (Principal.unit B) (Principal.unit C) := by
    rw [show toCov (-fast) = -n from rfl, ← neg_one_smul ℝ n, dMetricP_g_smul]
    norm_num
  simp only [Mode.weights,angularTest,h1,h2,neg_ne_zero,ne_eq,not_false_eq_true,
    and_self,ite_true]
  simp only [dirN,norm_neg,norm_light,norm_fast,inv_one,one_smul]
  simp only [leadingTest_eq _ _ _ _ _ _ h2,leadingTest_eq _ _ _ _ _ _ (neg_ne_zero.mpr h2),
    test.odd light,test_value,flat_jet,flat_jet_neg,he,
    show toCov fast = n from rfl,zero_apply,sub_zero]
  push_cast
  ring

lemma four_entries (Z : ℂ) :
    (∑ A, ∑ B, ∑ C, components H₁ A * components H₂ B * components H₂ C *
      (Z / (8*Complex.I)) * Mode.weights (leadingTest minkowskiMetric test A B C) light fast) =
      (s:ℂ)^3 / (4*Complex.I) * Z := by
  have ha : (∑ A, components H₁ A *
      (dMetricP_g minkowskiMetric (Principal.unit A) (toCov fast) H₂ H₂ : ℂ)) = 1/2 :=
    response_sum
  let r := Z / (8*Complex.I) * (4*(s:ℂ)^3)
  trans r * (∑ A, components H₁ A *
    (dMetricP_g minkowskiMetric (Principal.unit A) (toCov fast) H₂ H₂ : ℂ))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← vary_components minkowskiMetric A fast sym_high]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => ?_
    rw [entry_weight,show toCov fast = n from rfl]
    unfold r
    ring
  rw [ha]
  unfold r
  ring

end First

end Beats

end VacuumTransport
