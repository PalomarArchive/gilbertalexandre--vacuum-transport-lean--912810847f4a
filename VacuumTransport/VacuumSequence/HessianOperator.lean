module

public import VacuumTransport.VacuumSequence.ActionFields
public import VacuumTransport.VacuumSequence.Flux

/-!
# The symmetric Hessian differential operator

Integration by parts in the second variation moves the derivative
onto its flux. Symmetric matrix units give the projection to symmetric
two-tensors in the coordinate pairing.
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

lemma linear_values {U : Mat m} (hU : IsSymmM U) (l : Jet m →L[ℝ] ℝ) :
    l (Jet.pack U 0) = ∑ P : FI m, U P.1 P.2 * l (Jet.pack (symPart (Eu P)) 0) := by
  let b := fun V => l (Jet.pack V 0)
  have ha : ∀ V W, b (V+W) = b V + b W := by
    intro V W
    simp only [b, ← map_add, Jet.add_pack, add_zero]
  have hm : ∀ (r : ℝ) V, b (r • V) = r * b V := by
    intro r V
    simp only [b, ← smul_eq_mul, ← map_smul, Jet.smul_pack, smul_zero]
  rw [show l (Jet.pack U 0) = b U from rfl, lin_mat_sum b ha hm,
    ← sum_symmetric_contraction hU (fun P => b (Eu P))]
  refine sum_congr rfl fun P _ => ?_
  change _ = U P.1 P.2 * b (symPart (Eu P))
  rw [SymGaugeFreeData.symPart_Eu, hm, ha]
  ring

lemma linear_grad {Y : Arr m} (hY : ∀ r, IsSymmM (Y r)) (l : Jet m →L[ℝ] ℝ) :
    l (Jet.pack 0 Y) = ∑ P : FI m, ∑ r, Y r P.1 P.2 * l (Jet.pack 0 (testArr r P)) := by
  let b := fun Z => l (Jet.pack 0 Z)
  have ha : ∀ Z W, b (Z+W) = b Z + b W := by
    intro Z W
    simp only [b, ← map_add, Jet.add_pack, add_zero]
  have hm : ∀ (r : ℝ) Z, b (r • Z) = r * b Z := by
    intro r Z
    simp only [b, ← smul_eq_mul, ← map_smul, Jet.smul_pack, smul_zero]
  rw [show l (Jet.pack 0 Y) = b Y from rfl, lin_arr_sum b ha hm]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_symmetric_contraction (hY r) (fun P => b (unitArr r P.1 P.2))]
  refine sum_congr rfl fun P _ => ?_
  change _ = Y r P.1 P.2 * b (testArr r P)
  rw [testArr, rankOne_symEu, hm, ha]
  simp only [Prod.swap]
  ring


variable {g : Rm m → LorentzMetric m} (hg : Reg (chart g))

def response (w : FI m → Cut m) (e : Jet m) : Cut m :=
  ⟨fun x => Jet.second (baseJet g x) (testJet w x) e,
    Jet.smooth_second (smooth_baseJet hg) (smooth_testJet w) contDiff_const (base_valid g),
    HasCompactSupport.intro (isCompact_iUnion fun P => (w P).compact) fun x hx => by
      simp only [Jet.second, testJet_zero w hx, map_zero, zero_apply]⟩

abbrev sourceL (w : FI m → Cut m) (P : FI m) : Cut m :=
  response hg w (Jet.pack (symPart (Eu P)) 0)

abbrev fluxL (w : FI m → Cut m) (P : FI m) (r : Fin m) : Cut m :=
  response hg w (Jet.pack 0 (testArr r P))

/-- The Euler operator for the second variation, on symmetric test tensors. -/
def actionL (w : FI m → Cut m) (P : FI m) : Cut m :=
  (sourceL hg w P).sub (Cut.total fun r => (fluxL hg w P r).diff r)

lemma sym_actionL (w : FI m → Cut m) : SymTest (actionL hg w) := by
  intro i j
  have hs : symPart (Eu (i,j)) = symPart (Eu (j,i)) := by
    rw [SymGaugeFreeData.symPart_Eu, SymGaugeFreeData.symPart_Eu, add_comm]
    rfl
  simp only [actionL, sourceL, fluxL, testArr, hs]

lemma hessian_coordinates (w : FI m → Cut m) {t : FI m → Cut m} (ht : SymTest t) (x : Rm m) :
    hessian g w t x = ∑ P, (t P x * sourceL hg w P x +
      ∑ r, D r (t P) x * fluxL hg w P r x) := by
  rw [hessian, testJet, testJet, Jet.split_pack (wAt t x), Jet.second_add_right,
    sum_add_distrib]
  exact congrArg₂ (· + ·) (linear_values (ht.value x) _) (linear_grad (ht.deriv x) _)

lemma component_integrable (w t : FI m → Cut m) (P : FI m) :
    Integrable fun x => t P x * sourceL hg w P x +
      ∑ r, D r (t P) x * fluxL hg w P r x :=
  ((t P).left (sourceL hg w P).smooth.continuous).add
    (integrable_finsetSum _ fun r _ => ((t P).diff r).left (fluxL hg w P r).smooth.continuous)


lemma operator_component (w t : FI m → Cut m) (P : FI m) :
    (∫ x, t P x * actionL hg w P x) =
      ∫ x, t P x * sourceL hg w P x + ∑ r, D r (t P) x * fluxL hg w P r x := by
  have hr : ∀ r, Integrable fun x => t P x * D r (fluxL hg w P r) x :=
    fun r => (t P).left ((fluxL hg w P r).diff r).smooth.continuous
  have hs : ∀ r, Integrable fun x => D r (t P) x * fluxL hg w P r x :=
    fun r => ((t P).diff r).left (fluxL hg w P r).smooth.continuous
  have he : ∀ x, t P x * actionL hg w P x =
      t P x * sourceL hg w P x - ∑ r, t P x * D r (fluxL hg w P r) x := by
    intro x
    rw [← mul_sum, ← mul_sub]
    rfl
  have hi := (t P).left (sourceL hg w P).smooth.continuous
  simp_rw [he]
  rw [integral_sub hi (integrable_finsetSum _ fun r _ => hr r),
    integral_add hi (integrable_finsetSum _ fun r _ => hs r),
    integral_finsetSum _ (fun r _ => hr r), integral_finsetSum _ (fun r _ => hs r)]
  simp_rw [(t P).ibp (fluxL hg w P _).smooth, sum_neg_distrib, sub_neg_eq_add]

def tensorPair (u v : FI m → Cut m) := ∑ P, ∫ x, v P x * u P x

omit [NeZero m] in
lemma tensorPair_symm (u v : FI m → Cut m) : tensorPair u v = tensorPair v u := by
  unfold tensorPair
  simp only [mul_comm]

theorem actionL_pair (w : FI m → Cut m) {t : FI m → Cut m} (ht : SymTest t) :
    tensorPair (actionL hg w) t = ∫ x, hessian g w t x := by
  simp_rw [tensorPair, operator_component hg, hessian_coordinates hg w ht]
  exact (integral_finsetSum _ fun P _ => component_integrable hg w t P).symm

/-- Formal self-adjointness in the coordinate pairing. -/
theorem actionL_symm {w t : FI m → Cut m} (hw : SymTest w) (ht : SymTest t) :
    tensorPair (actionL hg w) t = tensorPair w (actionL hg t) := by
  rw [actionL_pair hg w ht, tensorPair_symm, actionL_pair hg t hw, hessian_symm]

end VacuumTransport.Microlocal.VacuumSequence
