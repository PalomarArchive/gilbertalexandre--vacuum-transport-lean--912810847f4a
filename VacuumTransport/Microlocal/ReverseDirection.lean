module

public import VacuumTransport.Microlocal.Gerard

/-!
# Direction reversal on the phase space

The antipodal involution on the sphere fibers fixes the base point.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}


def reverseDirection (z : Xs m) : Xs m := (z.1, ⟨-(z.2 : Rm m),
  mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp z.2.property))⟩)

@[simp] lemma reverseDirection_fst (z : Xs m) : (reverseDirection z).1 = z.1 := rfl

@[simp] lemma reverseDirection_snd (z : Xs m) :
    ((reverseDirection z).2 : Rm m) = -(z.2 : Rm m) := rfl

lemma reverseDirection_involutive :
    Function.Involutive (reverseDirection (m := m)) := fun z =>
  Prod.ext rfl (Subtype.ext (neg_neg (z.2 : Rm m)))

@[simp] lemma reverseDirection_reverseDirection (z : Xs m) :
    reverseDirection (reverseDirection z) = z := reverseDirection_involutive z

lemma continuous_reverseDirection : Continuous (reverseDirection (m := m)) :=
  continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).neg).subtype_mk _)

lemma measurable_reverseDirection : Measurable (reverseDirection (m := m)) :=
  continuous_reverseDirection.measurable

def directionInvolution : Xs m ≃ₜ Xs m where
  toFun := reverseDirection
  invFun := reverseDirection
  left_inv := reverseDirection_involutive
  right_inv := reverseDirection_involutive
  continuous_toFun := continuous_reverseDirection
  continuous_invFun := continuous_reverseDirection

end VacuumTransport.Microlocal
