module

public import VacuumTransport.Controls.BeatPullbackSelect
public import VacuumTransport.Controls.WaveBeatForce

/-!
# Failure of third-slot kernel annihilation

The third polarization belongs to the gauge kernel at its own direction.
The fixed-gap action evaluates the row of the principal symbol at the
other high direction instead, giving an explicit nonzero result.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open Microlocal Microlocal.VacuumSequence FlatCubic

local notation "E" => Rm 4
local notation "S" => 𝓢(E, ℂ)

variable {t r : ℝ} (χ : Cut 4) (D : SepBands 4) (K : ℤ) {Ψ : AngularFn 4}


open Principal

lemma toCov_B : toCov B = Control2.b₀ := by
  funext a
  fin_cases a <;> simp [toCov,B,ev,Control2.b₀]

lemma toCov_C (t : ℝ) : toCov (C t) = Control2.c t := by
  funext a
  fin_cases a <;> simp [toCov,A,B,C,ev,Control2.c,Control2.a,Control2.b₀]

lemma polar_W (t : ℝ) (Q : FI 4) : (polar (C t) Q : ℂ) = components (Control2.W t) Q := by
  have he (a : Fin 4) : C t a = Control2.c t a := congrFun (toCov_C t) a
  have hd : Endpoint.axis (2 : Fin 4) = Control2.dx2 := by
    funext a
    fin_cases a <;> simp [Endpoint.axis,Control2.dx2]
  simp only [components,polar,Control2.W,sym,Matrix.of_apply,he,hd]
  rw [mul_comm (Control2.dx2 Q.2),add_comm]

lemma W_symm (t : ℝ) : IsSymmM (Control2.W t) := by
  intro a b
  simp only [Control2.W,sym,Matrix.of_apply]
  ring

theorem projection_gauge (t : ℝ) (P : FI 4) :
    projection minkowskiMetric (components (Control2.W t)) P (C t) = 0 := by
  rw [First.polar_pair (W_symm t),toCov_C,Control2.Pop_c_W]
  simp

theorem projection_beat (t : ℝ) :
    projection minkowskiMetric (components (Control2.W t)) (0,0) B = -(t : ℂ) := by
  rw [First.polar_pair (W_symm t),toCov_B]
  exact (congrArg Complex.ofReal (Control2.Pop_b0_W_entry t)).trans (Complex.ofReal_neg t)

theorem Isolates.third (hΨ : Isolates t r Ψ) (ht : 0 < t) :
    (∑ Q, pairing χ D K (Ψ.mul (highDir minkowskiMetric (0,0) Q)) (2,2) (1,2) Q t) =
      amplitude χ D K t * -(t:ℂ) := by
  rw [← projection_beat,projection,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [hΨ.entry_mul χ D K Q ht,polar_W,mul_assoc]
  rfl

theorem Isolates.third_limit (hΨ : Isolates t r Ψ) (ht : 0 < t) :
    Tendsto (fun j => ∑ Q, act (D.symbol K (Ψ.mul (highDir minkowskiMetric (0,0) Q)))
      (wave χ t j (2,2)) (wave χ t j (1,2)) (wave χ t j Q)) atTop
      (𝓝 (amplitude χ D K t * -(t:ℂ))) := by
  rw [← hΨ.third χ D K ht]
  exact tendsto_finsetSum _ fun Q _ => fixed_gap_integral χ D K _ _ _ Q ht.ne'

end VacuumTransport.Beats.Exchange
