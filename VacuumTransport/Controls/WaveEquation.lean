module

public import VacuumTransport.Controls.WaveM12
public import VacuumTransport.Controls.WaveFunctional

/-!
# The normalized equation for the three-wave example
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

open Principal
variable [NeZero m] (g : LorentzMetric m) (U V : FI m → ℂ)

def pol (U V : FI m → ℂ) (i : Mode) (Q : FI m) := component (U Q) (V Q) i

omit [NeZero m] in
lemma pol_symm (hu : ∀ i j, U (i,j) = U (j,i)) (hv : ∀ i j, V (i,j) = V (j,i))
    (s t : Fin m) : pol U V i (s,t) = pol U V i (t,s) := by
  simp only [pol,hu s t,hv s t]

lemma project_mode (P : FI m) (e n : E)
    (hu : projection g U P e = 0) (hv : projection g V P n = 0) :
    projection g (pol U V i) P (i.tone e n).v = 0 := by
  by_cases hi : i.h = 0
  · have h : ∀ Q, coefficient g P Q (i.tone e n).v = coefficient g P Q e := by
      cases i <;> simp [h] at hi
      all_goals simp [tone,l,h,slow,coefficient_even]
    convert congrArg (fun z => (i.l : ℂ) * z / (2*Complex.I)) hu using 1
    · simp only [projection,h,pol,component,ite_eq_left hi, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun Q _ => by ring
    · simp
  have hh : ∀ Q, coefficient g P Q (i.tone e n).v = coefficient g P Q n := by
    cases i <;> simp [h] at hi
    all_goals simp [tone,h,rapid,coefficient_even]
  convert congrArg (fun z => z/2) hv using 1
  · simp only [projection,hh,pol,component,ite_eq_right hi,Finset.sum_div]
    exact Finset.sum_congr rfl fun Q _ => by ring
  · simp

include he hn in
theorem tensor_m12 (hu : ∀ i j, U (i,j) = U (j,i)) (hv : ∀ i j, V (i,j) = V (j,i))
    (h₁ : ∀ P, projection g U P e = 0) (h₂ : ∀ P, projection g V P n = 0) :
    M12Sequence g (tensor e n χ U V) := by
  refine sum_m12 g (w := fun i : Mode => packet (i.tone e n) χ (pol U V i)) ?_
  intro i
  have h := i.unit he hn
  refine packet_m12 _ _ _ _ (i.pol_symm U V hu hv) (norm_ne_zero_iff.mp (by rw [h]; norm_num))
    (fun P => ?_)
  rw [show dirN (i.tone e n).v = (i.tone e n).v by simp [dirN,h]]
  exact i.project_mode g U V P e n (h₁ P) (h₂ P)

end Mode

end Beats

end VacuumTransport
