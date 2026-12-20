module

public import VacuumTransport.VacuumSequence.Remainders

/-!
# Paired-index coordinates of the cubic vertex

The index of one first derivative consists of one symmetric matrix
coordinate and one derivative direction. The pairing includes every
ordered matrix coordinate, consistently with the polarized action.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

abbrev Slot (m : ℕ) := FI m × Fin m

def basisArr (I : Slot m) := unitArr I.2 I.1.1 I.1.2

def pick (X : Arr m) (I : Slot m) := X I.2 I.1.1 I.1.2

def entry (B : Mat m) (I J : Slot m) := Cform B (basisArr I) (basisArr J)

def dEntry (B V : Mat m) (I J : Slot m) :=
  dCform B V (basisArr I) (basisArr J)

lemma entry_sum (B : Mat m) (X Y : Arr m) :
    Cform B X Y = ∑ I, ∑ J, entry B I J * (pick X I * pick Y J) := by
  rw [Cform_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun P _ => sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun Q _ => sum_congr rfl fun b _ => by
    simp only [entry, basisArr, pick]
    ring

lemma dEntry_sum (B V : Mat m) (X Y : Arr m) :
    dCform B V X Y = ∑ I, ∑ J, dEntry B V I J * (pick X I * pick Y J) := by
  rw [dCform_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun P _ => sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun Q _ => sum_congr rfl fun b _ => by
    simp only [dEntry, basisArr, pick]
    ring

lemma dEntry_sym (B V : Mat m) (I J : Slot m) : dEntry B V I J = dEntry B V J I :=
  dCform_comm _ _ _ _

lemma entry_sym (B : Mat m) (I J : Slot m) : entry B I J = entry B J I :=
  Cform_comm _ _ _

lemma dEntry_dir (B V : Mat m) (I J : Slot m) :
    dEntry B V I J = ∑ T : FI m, V T.1 T.2 * dEntry B (Eu T) I J :=
  dC_dir_sum _ _ _ _

lemma dC_paired (B V : Mat m) (X Y : Arr m) :
    dCform B V X Y = ∑ T : FI m, ∑ I, ∑ J,
      dEntry B (Eu T) I J * (V T.1 T.2 * pick X I * pick Y J) := by
  rw [dC_dir_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [dEntry_sum]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

/-- The cubic tested by any compact tensor field. -/
def testedDensity (g : Rm m → Mat m) (w t : FI m → Cut m) (x : Rm m) :=
  dCform (g x) (wAt t x) (gradAt w x) (gradAt w x) +
    2 * dCform (g x) (wAt w x) (gradAt w x) (gradAt t x)

def vertex (u v w : Cut m) (r s : Fin m) (a : Angular m) (x : Rm m) :=
  u.A a x * D r v x * D s w x + 2 * (u x * D r v x * (w.diff s).A a x)

def testedVertex (u v w t z : Cut m) (r s : Fin m) (x : Rm m) :=
  t x * D r v x * D s w x + 2 * (u x * D r v x * D s z x)

def Avalue (a : Angular m) (w : FI m → Cut m) (x : Rm m) : Mat m :=
  fun i j => (w (i,j)).A a x

def Agrad (a : Angular m) (w : FI m → Cut m) (x : Rm m) : Arr m :=
  fun r i j => ((w (i,j)).diff r).A a x

lemma raw_density (g : Rm m → Mat m) (a : Angular m) (w : FI m → Cut m) (x : Rm m) :
    cubicDensity g a w x =
      dCform (g x) (Avalue a w x) (gradAt w x) (gradAt w x) +
        2 * dCform (g x) (wAt w x) (gradAt w x) (Agrad a w x) := rfl

lemma cubic_components (g : Rm m → Mat m) (w : FI m → Cut m) (a : Angular m) (x : Rm m) :
    cubicDensity g a w x =
      ∑ T, ∑ I, ∑ J, dEntry (g x) (Eu T) I J *
        vertex (w T) (w I.1) (w J.1) I.2 J.2 a x := by
  rw [raw_density g a w]
  rw [dC_paired, dC_paired]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  simp only [wAt, gradAt, pick, Cut.diff, Avalue, Agrad, vertex, Prod.mk.eta]
  ring

lemma tested_components (g : Rm m → Mat m) (w t : FI m → Cut m) (x : Rm m) :
    testedDensity g w t x =
      ∑ T, ∑ I, ∑ J, dEntry (g x) (Eu T) I J *
        testedVertex (w T) (w I.1) (w J.1) (t T) (t J.1) I.2 J.2 x := by
  unfold testedDensity
  rw [dC_paired, dC_paired]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  simp only [wAt, gradAt, pick, Cut.diff, testedVertex, Prod.mk.eta]
  ring

lemma compact_grad (w : FI m → Cut m) {x : Rm m}
    (h : x ∉ ⋃ P, tsupport (w P).fn) : gradAt w x = 0 := by
  funext a i j
  exact Cut.D_zero (χ := w (i,j)) (fun h' => h (Set.mem_iUnion.mpr ⟨_,h'⟩)) a

lemma compact_value (w : FI m → Cut m) {x : Rm m}
    (h : x ∉ ⋃ P, tsupport (w P).fn) : wAt w x = 0 := by
  funext i j
  exact Cut.zero (χ := w (i,j)) (fun h' => h (Set.mem_iUnion.mpr ⟨_,h'⟩))

variable {g : Rm m → Mat m}

lemma cubic_continuous (hg : ∀ i j, Smooth fun x => g x i j) (hne : ∀ x, (g x).det ≠ 0)
    (a : Angular m) (w : FI m → Cut m) : Continuous (cubicDensity g a w) := by
  rw [show cubicDensity g a w = _ from funext (cubic_components g w a)]
  refine continuous_finsetSum _ fun T _ => continuous_finsetSum _ fun I _ =>
    continuous_finsetSum _ fun J _ => ?_
  exact (smooth_dC_entry hg hne (Eu T) (basisArr I) (basisArr J)).continuous.mul
    (((((w T).smooth_A a).continuous.mul (smooth_D (w I.1).smooth I.2).continuous).mul
      (smooth_D (w J.1).smooth J.2).continuous).add
      (continuous_const.mul ((((w T).smooth.continuous.mul
        (smooth_D (w I.1).smooth I.2).continuous)).mul
        (((w J.1).diff J.2).smooth_A a).continuous)))

lemma cubic_integrable (hg : ∀ i j, Smooth fun x => g x i j) (hne : ∀ x, (g x).det ≠ 0)
    (a : Angular m) (w : FI m → Cut m) : Integrable (cubicDensity g a w) := by
  have hc := cubic_continuous hg hne a w
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_iUnion fun P => (w P).compact) fun x hx => ?_)
  simp only [raw_density g a w, compact_grad w hx, dCform_zero_left, mul_zero, add_zero]

lemma tested_integrable (hg : ∀ i j, Smooth fun x => g x i j) (hne : ∀ x, (g x).det ≠ 0)
    (w t : FI m → Cut m) : Integrable (testedDensity g w t) := by
  have hs : ∀ v : FI m → Cut m, ∀ a i j, Smooth fun x => gradAt v x a i j :=
    fun v a i j => (v (i,j)).diff a |>.smooth
  have hv : ∀ v : FI m → Cut m, ∀ i j, Smooth fun x => wAt v x i j :=
    fun v i j => (v (i,j)).smooth
  have hc : Continuous (testedDensity g w t) :=
    ((smooth_dCform hg hne (hv t) (hs w) (hs w)).add
      (contDiff_const.mul (smooth_dCform hg hne (hv w) (hs w) (hs t)))).continuous
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_iUnion fun P => (w P).compact) fun x hx => ?_)
  simp only [testedDensity, compact_grad w hx, dCform_zero_left, mul_zero, add_zero]
end VacuumTransport.Microlocal.VacuumSequence
