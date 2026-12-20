module

public import VacuumTransport.Controls.WaveSlope

/-!
# The unreduced forcing and its quadratic symbol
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

open Principal Mixed SchwartzPDE

variable [NeZero m] (g : LorentzMetric m) (P Q : FI m)

lemma force_sum (w : FI m → S) (x : E) :
    forcing (frozen g) 0 w P x =
      ∑ Q, ∑ a, ∑ b, frozen g (a,P) (b,Q) * dS (dS (w Q) b) a x := by
  have hf (a : Fin m) (j : Fin m × FI m) : flux (frozen g) 0 w (a,P) j =
      frozen g (a,P) j • dS (w j.2) j.1 := by
    ext1 y
    simp only [flux,Mixed.slope,Pi.zero_apply,smul2_apply,smul_apply,add_apply,zero_apply,
      zero_mul,add_zero]
    rfl
  have hd (a : Fin m) (v : S) : dj a v = dS v a := rfl
  simp only [forcing,hf,dj_sum]
  simp only [hd,dS_smul,sum_apply,smul_apply,smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]

lemma unscaled_symbol (ξ : E) :
    (∑ a, ∑ b, frozen g (a,P) (b,Q) * (Dmult b ξ * Dmult a ξ)) =
      -(2 * Real.pi:ℂ)^2 * (Pform_g g (toCov ξ) (Principal.unit P) (Principal.unit Q):ℂ) := by
  simp only [Principal.unit,Pform_g_symPart_eq,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.mul_sum,frozen,Dmult_apply,toCov]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  linear_combination (2 * Real.pi:ℂ)^2 * (ξ a:ℂ) * (ξ b:ℂ) *
    (symCoefB g a b P Q:ℂ) * Complex.I_sq

lemma unscaled_projection (ξ : E) (A : FI m → ℂ) :
    (∑ Q, ∑ a, ∑ b, frozen g (a,P) (b,Q) *
        (A Q * (Dmult b ξ * Dmult a ξ))) = -(2 * Real.pi:ℂ)^2 * projection g A P ξ := by
  simp only [projection,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← mul_assoc]
  change _ = -(2 * Real.pi:ℂ)^2 *
    (Pform_g g (toCov ξ) (Principal.unit P) (Principal.unit Q):ℂ) * A Q
  rw [← unscaled_symbol]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Beats

end VacuumTransport
