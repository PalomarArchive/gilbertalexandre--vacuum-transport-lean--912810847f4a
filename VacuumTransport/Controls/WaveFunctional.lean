module

public import VacuumTransport.Controls.WaveWeights
public import VacuumTransport.HarmonicAnalysis.M10Family

/-!
# The separated three-wave functional at every fixed gap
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
namespace Mode

variable (i j k : Mode)
variable {e n : EuclideanSpace ℝ (Fin m)}
variable (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
variable (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (hm : 3 ≤ m)
  {K : ℤ} (hK : 8 ≤ K) (Ψ : AngularFn m)

include he hn hK
variable [NeZero m]

/-- Each scalar entry of the limiting functional. -/
theorem field_limit (u v w u' v' w' : ℂ) :
    Tendsto (fun r => act ((bands hm).symbol K Ψ)
      (field e n χ u u' r) (field e n χ v v' r) (field e n χ w w' r)) atTop
      (𝓝 (u * v' * w' * ((∫ x, χ x ^ 3) / (8*Complex.I)) * weights Ψ e n)) := by
  have h (r : ℕ) := act_expand ((bands hm).triSymbol K Ψ) ((bands hm).realizes K Ψ)
    (fun i : Mode => (i.tone e n).wave χ r) (component u u') (component v v') (component w w')
  simp only [field,h]
  rw [← final_sum Ψ e n u v w u' v' w']
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => (ordered_limit i j k he hn χ hm hK Ψ).const_mul _

omit he hn hK in
def tensor (e n : E) (χ : S) (U V : FI m → ℂ) (r : ℕ) (A : FI m) : S :=
  field e n χ (U A) (V A) r

/-- All components are tested on a single compactly supported perturbation
when the scalar envelope has compact support. -/
theorem trilinear_limit (U V : FI m → ℂ) (P : FI m → FI m → FI m → AngularFn m) :
    Tendsto (fun r => finSum (fun A B C => (bands hm).symbol K (P A B C))
      (tensor e n χ U V r)) atTop
      (𝓝 (∑ A, ∑ B, ∑ C, U A * V B * V C *
        ((∫ x, χ x ^ 3) / (8*Complex.I)) * weights (P A B C) e n)) :=
  tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ =>
    tendsto_finsetSum _ fun C _ => field_limit he hn χ hm hK (P A B C) _ _ _ _ _ _

end Mode

end Beats

end VacuumTransport
