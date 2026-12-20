module

public import VacuumTransport.VacuumSequence.HessianOperator
public import VacuumTransport.VacuumSequence.M11

/-!
# The commutator of the Hessian with the skew probe

All operators act on smooth compact tensor fields. Self-adjointness
of the Hessian and skewness of the probe yield the factor two.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable [NeZero m]

lemma values_second {B T : Mat m} (hB : IsSymmM B) (hT : IsSymmM T)
    {u : Jet m} (hu : Jet.valid u) :
    Jet.second u (Jet.pack B 0) (Jet.pack T 0) =
      ∑ P : FI m, ∑ Q : FI m, B P.1 P.2 * T Q.1 Q.2 *
        Jet.second u (Jet.pack (symPart (Eu P)) 0) (Jet.pack (symPart (Eu Q)) 0) := by
  have h : ∀ v : Jet m, ∀ W : Mat m, IsSymmM W →
      Jet.second u v (Jet.pack W 0) =
        ∑ P : FI m, W P.1 P.2 * Jet.second u v (Jet.pack (symPart (Eu P)) 0) :=
    fun _ _ hw => linear_values hw _
  rw [Jet.second_symm hu, h _ _ hB]
  refine sum_congr rfl fun P _ => ?_
  rw [Jet.second_symm hu, h _ _ hT, mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

omit [NeZero m] in
lemma probe_symm (a : Angular m) (χ φ : Cut m) {w : FI m → Cut m} (hw : SymTest w) :
    SymTest (probe a χ φ w) := fun i j => by
  unfold probe
  rw [hw i j]

omit [NeZero m] in
lemma probe_skew (a : Angular m) (χ φ : Cut m) (w t : FI m → Cut m) :
    tensorPair (probe a χ φ w) t = -tensorPair w (probe a χ φ t) := by
  rw [tensorPair_symm w, tensorPair, tensorPair, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => skew_adjoint _ _ _ _ _

variable {g : Rm m → LorentzMetric m} (hg : Reg (chart g))

/-- The literal commutator `L(Aw) − A(Lw)`. -/
def actionComm (a : Angular m) (χ φ : Cut m) (w : FI m → Cut m) (P : FI m) :=
  (actionL hg (probe a χ φ w) P).sub (probe a χ φ (actionL hg w) P)

lemma comm_pair (a : Angular m) (χ φ : Cut m) (w : FI m → Cut m) :
    tensorPair (actionComm hg a χ φ w) w =
      tensorPair (actionL hg (probe a χ φ w)) w - tensorPair (probe a χ φ (actionL hg w)) w := by
  rw [tensorPair, tensorPair, tensorPair, ← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  simp only [actionComm, Cut.sub, mul_sub]
  exact integral_sub ((w P).left (actionL hg (probe a χ φ w) P).smooth.continuous)
    ((w P).left (probe a χ φ (actionL hg w) P).smooth.continuous)

theorem comm_eq_second (a : Angular m) (χ φ : Cut m) {w : FI m → Cut m} (hw : SymTest w) :
    tensorPair (actionComm hg a χ φ w) w = 2 * ∫ x, hessian g w (probe a χ φ w) x := by
  rw [comm_pair, probe_skew, actionL_pair hg _ hw, hessian_symm, actionL_pair hg _ (probe_symm _ _ _ hw)]
  ring

end VacuumTransport.Microlocal.VacuumSequence
