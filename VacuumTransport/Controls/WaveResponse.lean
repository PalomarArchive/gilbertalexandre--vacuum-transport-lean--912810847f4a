module

public import VacuumTransport.Controls.WaveExample

/-!
# The nonzero metric variation of the selected physical polarizations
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

lemma response {X : Mat 4} (hs : IsSymmM X) :
    dMetricP_g minkowskiMetric X n H₂ H₂ = bdot n (contr X n) := by
  have hp (W : Mat 4) : Pform_g minkowskiMetric n H₂ W = 0 := by
    rw [Pform_g,PformI_symm _ _ minkowskiMetric.inv_symM, ← Pform_g,
      Pform_g_minkowski, Pform,Control1.contr_E_n,Control1.trb_E,Control1.qb_n]
    simp [bdot]
  have hp' (W : Mat 4) : Pform_g minkowskiMetric n W H₂ = 0 :=
    (PformI_symm _ _ minkowskiMetric.inv_symM _ _).trans (hp W)
  rw [cov1_g _ hs,hp,hp,hp',dP_g_minkowski,contr_g_minkowski,dP,
    Control1.contr_E_n,Control1.trb_E,Control1.ipb_E_E]
  simp only [bdot_zero_left,bdot_zero_right]
  ring

lemma response_sum :
    (∑ A, components H₁ A * (dMetricP_g minkowskiMetric (Principal.unit A) n H₂ H₂ : ℂ)) = 1/2 := by
  simp_rw [response (unit_symm _)]
  have hx : H₁ = Matrix.single 2 2 1 - Matrix.single 3 3 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.single,H]
  have ha (f : FI 4 → ℂ) :
      (∑ A, components H₁ A * f A) = f (2,2) - f (3,3) := by
    simp [components,hx,Fintype.sum_prod_type,Matrix.single,Fin.sum_univ_four,sub_eq_add_neg]
  rw [ha]
  have hv : contr (Principal.unit ((2,2) : FI 4)) n = ![0,0,s,0] := by
    obtain ⟨h0,h1,h2,h3⟩ := Control1.η4
    funext i; fin_cases i <;>
      norm_num [contr,n,Fin.sum_univ_four,h0,h1,h2,h3,Principal.unit,symPart_apply,Eu,Matrix.single]
  have hw : contr (Principal.unit ((3,3) : FI 4)) n = 0 := by
    obtain ⟨h0,h1,h2,h3⟩ := Control1.η4
    funext i; fin_cases i <;>
      norm_num [contr,n,Fin.sum_univ_four,h0,h1,h2,h3,Principal.unit,symPart_apply,Eu,Matrix.single]
  obtain ⟨h0,h1,h2,h3⟩ := Control1.η4
  have he : bdot n ![0,0,s,0] = 1/2 := by
    simp [n,bdot,h0,h1,h2,h3,Fin.sum_univ_four]
    nlinarith [Control1.s_sq]
  simp [hv,hw,he,bdot_zero_right]

end First

end Beats

end VacuumTransport
