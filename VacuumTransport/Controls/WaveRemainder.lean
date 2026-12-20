module

public import VacuumTransport.Controls.WaveSymbolForce

/-!
# A pointwise forcing expansion with bounded remainder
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

variable [NeZero m] (g : LorentzMetric m) (P : FI m)
variable (T : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (A : FI m → ℂ)

def mainTerm (i : ℕ) (x : E) : ℂ :=
  -(2 * Real.pi:ℂ)^2 * projection g A P (T.p i) * T.wave χ i x

lemma packet_remainder : Uniform (fun i x =>
    forcing (frozen g) 0 (packet T χ A i) P x - mainTerm g P T χ A i x) := by
  have he (i : ℕ) (x : E) :
      forcing (frozen g) 0 (packet T χ A i) P x - mainTerm g P T χ A i x =
        ∑ Q, ∑ a, ∑ b, frozen g (a,P) (b,Q) * (A Q *
          (dS (dS (T.wave χ i) b) a x - Dmult b (T.p i) * (Dmult a (T.p i) * T.wave χ i x))) := by
    rw [force_sum,mainTerm,← unscaled_projection]
    simp only [packet,dS_smul,smul_apply,smul_eq_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [he]
  exact Uniform.sum fun Q => Uniform.sum fun a => Uniform.sum fun b =>
    ((T.bounded_second χ a b).const_mul (A Q)).const_mul (frozen g (a,P) (b,Q))

omit [NeZero m] in
lemma dS_sum {ι : Type*} [Fintype ι] (f : ι → S) (a : Fin m) :
    dS (∑ i, f i) a = ∑ i, dS (f i) a := dj_sum a _ _

lemma forcing_additive {ι : Type*} [Fintype ι] (f : ι → FI m → S) (x : E) :
    forcing (frozen g) 0 (fun Q => ∑ i, f i Q) P x =
      ∑ i, forcing (frozen g) 0 (f i) P x := by
  simp only [force_sum,dS_sum,sum_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma sum_remainder {ι : Type*} [Fintype ι] (T : ι → Carrier m) (A : ι → FI m → ℂ) :
    Uniform (fun i x => forcing (frozen g) 0 (fun Q => ∑ t, packet (T t) χ (A t) i Q) P x -
      ∑ t, mainTerm g P (T t) χ (A t) i x) := by
  have he (i : ℕ) := forcing_additive g P (fun t => packet (T t) χ (A t) i)
  simp only [he,← Finset.sum_sub_distrib]
  exact Uniform.sum fun t => packet_remainder g P (T t) χ (A t)

end Beats

end VacuumTransport
