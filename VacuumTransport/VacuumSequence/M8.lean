module

public import VacuumTransport.VacuumSequence.PrincipalTransport
public import VacuumTransport.VacuumSequence.ActionCommutator

/-!
# Both variations for a vacuum metric sequence

The commutator uses the full symmetric Hessian of the action. Its
terms of lower order vanish by the paired skew cancellation and the
strong convergence of the undifferentiated perturbation. The remaining
term gives the signed bracket for the physical defect measure.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


def values (k : ℕ) (x : Rm m) :=
  Jet.second (baseJet V.seq.g x) (Jet.pack (V.W k x) 0) (Jet.pack (V.T k x) 0)

def lowerCoef (P Q : FI m) : Cut m :=
  V.window.mul (Jet.smooth_second (smooth_baseJet V.seq.reg)
    (contDiff_const (c := Jet.pack (symPart (Eu P)) 0))
    (contDiff_const (c := Jet.pack (symPart (Eu Q)) 0))
    (base_valid V.seq.g))

lemma values_vanish : Remainder V.values := by
  have hr := Remainder.sum fun P => Remainder.sum fun Q =>
    ((((V.controlled P).three.mul (r := dual3) (V.test_bound Q)).mul (r := 1)
      (LBound.cut (V.lowerCoef P Q) p3))).rem
  refine hr.congr fun k x => ?_
  rw [values, values_second ((V.sym k).value x) ((V.test_sym k).value x) (base_valid _ _)]
  refine sum_congr rfl fun P _ => sum_congr rfl fun Q _ => ?_
  simp only [lowerCoef, Cut.mul, wAt, Prod.mk.eta]
  rw [← mul_assoc, mul_assoc (V.w k P x), mul_comm (V.test k Q x), V.test_kept]


/-- Pairing of the actual second-order commutator with the perturbation. -/
def comm (k : ℕ) :=
  tensorPair (actionComm V.seq.reg V.angular V.outer V.space (V.w k)) (V.w k)

lemma comm_integral (k : ℕ) :
    V.comm k / 2 = ∫ x, hessian V.seq.g (V.w k) (V.test k) x := by
  rw [comm, comm_eq_second V.seq.reg _ _ _ (V.sym k)]
  unfold test
  ring

lemma lower_vanish :
    Tendsto (fun k => V.comm k / 2 - ∫ x, V.principal k x) atTop (𝓝 0) := by
  have he : Remainder fun k x =>
      hessian V.seq.g (V.w k) (V.test k) x - V.principal k x := by
    refine (V.values_vanish.add V.cross_vanish).congr fun k x => ?_
    rw [hessian_expansion]
    exact (add_sub_cancel_right (V.values k x + V.cross k x) (V.principal k x)).symm
  have ht := Remainder.limit_sub (fun k => hessian_integrable V.seq.reg (V.w k) (V.test k))
    V.principal_integrable he
  exact ht.congr fun k => by rw [V.comm_integral]

lemma m8_variation :
    Tendsto (fun k => V.comm k / 2 + V.cubic k / 2) atTop (𝓝 0) := by
  have ht := V.lower_vanish.add V.m8_principal
  rw [add_zero] at ht
  exact ht.congr fun k => by ring

lemma comm_limit :
    Tendsto (fun k => V.comm (V.data.MD.φ k) / 2) atTop
      (𝓝 (-∫ z, exactBracket V.seq.g V.a z ∂V.data.muPhys)) := by
  have ht := (V.lower_vanish.comp V.data.MD.mono.tendsto_atTop).add V.principal_bracket
  rw [zero_add] at ht
  exact ht.congr fun _ => by simp only [Function.comp_apply, sub_add_cancel]

/-- Both assertions of the two-variations proposition (M8). -/
theorem m8 :
    Tendsto (fun k => V.comm k / 2 + V.cubic k / 2) atTop (𝓝 0) ∧
    Integrable (exactBracket V.seq.g V.a) V.data.muPhys ∧
    Tendsto (fun k => V.comm (V.data.MD.φ k) / 2) atTop
      (𝓝 (-∫ z, exactBracket V.seq.g V.a z ∂V.data.muPhys)) :=
  ⟨V.m8_variation,V.bracket_integrable,V.comm_limit⟩

end VacuumTransport.Microlocal.GaugeFreeTransportExact
