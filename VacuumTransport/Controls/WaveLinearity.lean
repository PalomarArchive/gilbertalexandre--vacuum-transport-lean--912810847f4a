module

public import VacuumTransport.HarmonicAnalysis.M10Action
public import VacuumTransport.Microlocal.PlaneWaveWitness

/-!
# Complex linearity of the cubic packet operator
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

variable [NeZero m]

lemma lam_add (f g : S) : lam (f+g) = lam f + lam g := by
  simp only [lam,dS_add,toLp_add_schwartz,map_add,Finset.sum_add_distrib]

def lambdaOp : 𝓢(E, ℂ) →ₗ[ℂ] L3Field m where
  toFun := LambdaL3
  map_add' f g := by
    apply Lp.ext
    refine (LambdaL3_eq_lam _).trans ?_
    rw [lam_add]
    exact (Lp.coeFn_add _ _).trans
      (((LambdaL3_eq_lam f).symm.add (LambdaL3_eq_lam g).symm).trans (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    apply Lp.ext
    refine (LambdaL3_eq_lam _).trans ?_
    rw [lam_smul, RingHom.id_apply]
    exact (Lp.coeFn_smul _ _).trans
      (((LambdaL3_eq_lam f).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm)

open FlatCubic

lemma act_expand {σ : E → E → ℂ} {T : L3Tri m}
    (hσ : BoundedTri σ) (hT : RealizesTri σ T)
    {ι : Type*} [Fintype ι] (f : ι → S) (u v w : ι → ℂ) :
    act σ (∑ i, u i • f i) (∑ j, v j • f j) (∑ k, w k • f k) =
      ∑ i, ∑ j, ∑ k, u i * v j * w k * act σ (f i) (f j) (f k) := by
  have he (a b c : S) : act σ a b c = T (lambdaOp a) (lambdaOp b) (lambdaOp c) :=
    act_eq hσ hT _ _ _
  simp only [he, map_sum, map_smul, sum_apply,
    smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp_rw [show ∀ k, (∑ j, ∑ i, w k * (v j * (u i * T (lambdaOp (f i)) (lambdaOp (f j)) (lambdaOp (f k))))) =
    ∑ i, ∑ j, w k * (v j * (u i * T (lambdaOp (f i)) (lambdaOp (f j)) (lambdaOp (f k)))) from
      fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end Beats

end VacuumTransport
