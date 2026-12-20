module

public import VacuumTransport.VacuumSequence.Components

/-!
# The exact vacuum equation on compact tensor tests

The symmetrized coordinate Euler–Lagrange equation is applied to every
entry of a compact tensor test, including sequence-dependent tests.
The tested tensor and all derivatives are genuine smooth functions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

def SymTest (u : FI m → Cut m) : Prop := ∀ i j, u (i,j) = u (j,i)

lemma SymTest.value {u : FI m → Cut m} (hu : SymTest u) (x : Rm m) :
    IsSymmM (wAt u x) := fun i j => by simp only [wAt, hu i j]

lemma SymTest.deriv {u : FI m → Cut m} (hu : SymTest u) (x : Rm m) (a : Fin m) :
    IsSymmM (gradAt u x a) := fun i j => by simp only [gradAt, hu i j]

lemma smooth_value (u : FI m → Cut m) (i j : Fin m) : Smooth fun x => wAt u x i j :=
  (u (i,j)).smooth

lemma smooth_grad (u : FI m → Cut m) (a i j : Fin m) : Smooth fun x => gradAt u x a i j :=
  ((u (i,j)).diff a).smooth

variable [NeZero m]

lemma Family.comp_sym (S : Family m) (χ : Cut m) (k : ℕ) : SymTest (S.comp χ k) :=
  fun i j => Cut.ext_fn fun x => by
    change χ x * S.H k (coord m x) i j = χ x * S.H k (coord m x) j i
    rw [S.H_symm k _ i j]

lemma sym_flux_sum (g : Rm m → LorentzMetric m) {u : FI m → Cut m} (hu : SymTest u) (x : Rm m) :
    ∑ P, ∑ a, D a (u P) x * flux g (chart g) a P x =
      Cform (g x).mat (dgF (chart g) (coord m x)) (gradAt u x) := by
  rw [Cform_comm, lin_arr_sum (fun W => Cform (g x).mat W _)
    (fun _ _ => Cform_add_left _ _ _ _) (fun _ _ => Cform_smul_left _ _ _ _) (gradAt u x)]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have h := sum_symmetric_contraction (hu.deriv x a)
    (fun P => Cform (g x).mat (unitArr a P.1 P.2) (dgF (chart g) (coord m x)))
  refine Eq.trans ?_ h
  refine sum_congr rfl fun P _ => ?_
  simp only [flux, testArr, rankOne_symEu, Cform_smul_left, Cform_add_left,
    gradAt, Cut.diff, Prod.swap, Prod.mk.eta]
  ring

lemma sym_reaction_sum (g : Rm m → LorentzMetric m) {u : FI m → Cut m} (hu : SymTest u)
    (x : Rm m) :
    ∑ P, u P x * reaction g P x =
      dCform (g x).mat (wAt u x) (dgF (chart g) (coord m x)) (dgF (chart g) (coord m x)) / 2 := by
  rw [← dC_sym_sum _ (hu.value x), Finset.sum_div]
  exact sum_congr rfl fun P _ => by
    simp only [reaction, wAt, Prod.mk.eta, mul_div_assoc]

def firstDensity (g : Rm m → LorentzMetric m) (t : FI m → Cut m) (x : Rm m) :=
  dCform (g x).mat (wAt t x) (dgF (chart g) (coord m x)) (dgF (chart g) (coord m x)) / 2 +
    Cform (g x).mat (dgF (chart g) (coord m x)) (gradAt t x)

lemma firstDensity_sum (g : Rm m → LorentzMetric m) {u : FI m → Cut m} (hu : SymTest u)
    (x : Rm m) :
    firstDensity g u x =
      ∑ P, (u P x * reaction g P x + ∑ a, D a (u P) x * flux g (chart g) a P x) := by
  rw [sum_add_distrib, sym_flux_sum g hu, sym_reaction_sum g hu, firstDensity]

variable {g : Rm m → LorentzMetric m} {u : FI m → Cut m}

lemma first_component_integrable (hg : Reg (chart g)) (u : FI m → Cut m) (P : FI m) :
    Integrable fun x => u P x * reaction g P x +
      ∑ a, D a (u P) x * flux g (chart g) a P x :=
  ((u P).left (smooth_reaction hg P).continuous).add
    (integrable_finsetSum _ (fun a _ => ((u P).diff a).left (smooth_flux hg hg a P).continuous))

lemma first_integrable (hg : Reg (chart g)) (hu : SymTest u) : Integrable (firstDensity g u) := by
  rw [show firstDensity g u = _ from funext (firstDensity_sum g hu)]
  exact integrable_finsetSum _ fun P _ => first_component_integrable hg u P

lemma first_exact (hg : Reg (chart g)) (hu : SymTest u) :
    (∫ x, firstDensity g u x) = -(∑ P, ∫ x, u P x * einstein g P x) := by
  rw [show firstDensity g u = _ from funext (firstDensity_sum g hu),
    integral_finsetSum _ (fun P _ => first_component_integrable hg u P), ← sum_neg_distrib]
  refine sum_congr rfl fun P _ => ?_
  have h : ∀ a, Integrable fun x => D a (u P) x * flux g (chart g) a P x :=
    fun a => ((u P).diff a).left (smooth_flux hg hg a P).continuous
  rw [integral_add ((u P).left (smooth_reaction hg P).continuous)
    (integrable_finsetSum _ (fun a _ => h a)), integral_finsetSum _ (fun a _ => h a)]
  exact integrated_variation hg P (u P)

theorem Family.vacuum_test (S : Family m) (k : ℕ) (hu : SymTest u) :
    (∫ x, firstDensity (S.G k) u x) = 0 := by
  rw [first_exact (S.regG k) hu]
  simp only [einstein_vacuum, mul_zero, integral_zero, sum_const_zero, neg_zero]
end VacuumTransport.Microlocal.VacuumSequence
