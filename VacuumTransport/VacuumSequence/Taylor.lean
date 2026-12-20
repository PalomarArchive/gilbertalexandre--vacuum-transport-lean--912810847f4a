module

public import VacuumTransport.VacuumSequence.Components

/-!
# The coefficient remainder in the two variations

Differentiating the first-order coefficient error cancels the entire
background derivative of the perturbation. Only a coefficient difference
times a first derivative and a smooth coefficient times an amplitude
remain. This proves smallness of the localized error in W¹˒³.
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

lemma D_entry {g : Rm m → LorentzMetric m} (hg : Reg (chart g))
    (I J : Slot m) (r : Fin m) (x : Rm m) :
    D r (fun y => entry (g y).mat I J) x =
      dEntry (g x).mat (dgF (chart g) (coord m x) r) I J := by
  let F := fun y => Cform (chart g y) (basisArr I) (basisArr J)
  have h : Smooth F := smooth_C_entry hg (chart_det g) _ _
  have he : (fun y => entry (g y).mat I J) = fun y => F (coord m y) := by
    funext y
    simp only [F, chart_pull, entry]
  rw [he, D_coord h]
  have h0 : ((fun t : ℝ => chart g (coord m x + t • Pi.single r 1)) 0).det ≠ 0 := chart_det _ _
  have hd := hasDerivAt_Cform_path (hasMatDeriv_g_line (x := coord m x) hg.two r)
    h0 (basisArr I) (basisArr J)
  simp only [zero_smul, add_zero, chart_pull] at hd
  exact hd.deriv

namespace Family

variable (S : Family m)

abbrev Hx (k : ℕ) (x : Rm m) := S.H k (coord m x)

def errC (I J : Slot m) (k : ℕ) (x : Rm m) :=
  entry (S.G k x).mat I J - entry (S.g x).mat I J - dEntry (S.g x).mat (S.Hx k x) I J

lemma smooth_entry (I J : Slot m) : Smooth fun x => entry (S.g x).mat I J :=
  smooth_C_entry S.smooth_g (fun x => (S.g x).det_mat_neg.ne) _ _

lemma smooth_dEntry (T : FI m) (I J : Slot m) :
    Smooth fun x => dEntry (S.g x).mat (Eu T) I J :=
  smooth_dC_entry S.smooth_g (fun x => (S.g x).det_mat_neg.ne) _ _ _

lemma smooth_entry_G (I J : Slot m) (k : ℕ) : Smooth fun x => entry (S.G k x).mat I J :=
  smooth_C_entry (S.smooth_G k) (fun x => (S.G k x).det_mat_neg.ne) _ _

lemma smooth_dEntry_H (I J : Slot m) (k : ℕ) :
    Smooth fun x => dEntry (S.g x).mat (S.Hx k x) I J := by
  conv => arg -1; ext x; rw [dEntry_dir]
  exact ContDiff.sum fun T _ => ((S.regH k).pull T.1 T.2).mul (S.smooth_dEntry T I J)

lemma smooth_errC (I J : Slot m) (k : ℕ) : Smooth (S.errC I J k) :=
  ((S.smooth_entry_G I J k).sub (S.smooth_entry I J)).sub (S.smooth_dEntry_H I J k)

lemma D_dEntry_H (I J : Slot m) (k : ℕ) (r : Fin m) (x : Rm m) :
    D r (fun y => dEntry (S.g y).mat (S.Hx k y) I J) x =
      dEntry (S.g x).mat (S.Y k x r) I J + ∑ T : FI m,
        S.Hx k x T.1 T.2 * D r (fun y => dEntry (S.g y).mat (Eu T) I J) x := by
  let f := fun (T : FI m) y => S.Hx k y T.1 T.2 * dEntry (S.g y).mat (Eu T) I J
  have h : ∀ T, Smooth (f T) := fun T => ((S.regH k).pull T.1 T.2).mul (S.smooth_dEntry T I J)
  have he : (fun y => dEntry (S.g y).mat (S.Hx k y) I J) = fun y => ∑ T, f T y :=
    funext fun y => dEntry_dir _ _ _ _
  rw [he, D_sum h, dEntry_dir, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have hT := D_mul ((S.regH k).pull T.1 T.2) (S.smooth_dEntry T I J) r x
  rw [D_coord ((S.regH k) T.1 T.2)] at hT
  exact hT

lemma D_errC (I J : Slot m) (k : ℕ) (r : Fin m) (x : Rm m) :
    D r (S.errC I J k) x =
      ∑ T : FI m, (S.U k x r T.1 T.2 *
        (dEntry (S.G k x).mat (Eu T) I J - dEntry (S.g x).mat (Eu T) I J) +
          S.Hx k x T.1 T.2 * (-D r (fun y => dEntry (S.g y).mat (Eu T) I J) x)) := by
  unfold errC
  rw [D_sub ((S.smooth_entry_G I J k).sub (S.smooth_entry I J)) (S.smooth_dEntry_H I J k),
    D_sub (S.smooth_entry_G I J k) (S.smooth_entry I J),
    D_entry (S.regG k), D_entry S.reg, S.D_dEntry_H]
  change dEntry (S.G k x).mat (S.U k x r) I J - dEntry (S.g x).mat (S.X x r) I J - _ = _
  rw [dEntry_dir, dEntry_dir (S.g x).mat (S.X x r), dEntry_dir (S.g x).mat (S.Y k x r)]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun T _ => by
    simp only [U, ← S.Y_add_X, Pi.add_apply, Matrix.add_apply]
    ring

variable {K : Set (Rm m)}

lemma small_errC (hK : IsCompact K) (I J : Slot m) : S.Small K 0 (S.errC I J) := by
  have h1 := S.small_C_entry hK (basisArr I) (basisArr J)
  have h2 : S.Small K 0 (fun k x => ∑ T : FI m, S.Hx k x T.1 T.2 *
      (-dEntry (S.g x).mat (Eu T) I J)) :=
    Small.sum fun T => (S.small_H hK T.1 T.2).mul
      (S.bound_fixed hK (S.smooth_dEntry T I J).continuous.neg)
  unfold errC
  conv => arg -1; ext k x; rw [dEntry_dir, sub_eq_add_neg (_ - _), ← sum_neg_distrib]
  simp only [← mul_neg]
  exact h1.add h2

lemma small_D_errC (hK : IsCompact K) (I J : Slot m) (r : Fin m) :
    S.Small K 1 (fun k x => D r (S.errC I J k) x) := by
  simp only [S.D_errC]
  exact Small.sum fun T => ((S.bound_U hK r T.1 T.2).mul_small
    (S.small_dC_entry hK (Eu T) (basisArr I) (basisArr J))).add
      (((S.small_H hK T.1 T.2).mul
        (S.bound_fixed hK (smooth_D (S.smooth_dEntry T I J) r).continuous.neg)).up zero_le_one)

def coeffError (χ : Cut m) (I J : Slot m) (k : ℕ) : Cut m :=
  χ.mul (S.smooth_errC I J k)

lemma coeffError_deriv (χ : Cut m) (I J : Slot m) (k : ℕ) (r : Fin m) (x : Rm m) :
    (S.coeffError χ I J k).diff r x = D r χ x * S.errC I J k x +
      χ x * D r (S.errC I J k) x :=
  D_mul χ.smooth (S.smooth_errC I J k) r x

lemma error_small (χ : Cut m) (I J : Slot m) :
    LNull ∞ (fun k => (S.coeffError χ I J k).fn) :=
  ((S.bound_fixed χ.compact χ.smooth.continuous).mul_small (S.small_errC χ.compact I J)).linfty
    (fun k => (S.coeffError χ I J k).smooth.continuous)
    (fun _ _ hx => by rw [Cut.zero hx, zero_mul])

lemma error_deriv_small (χ : Cut m) (I J : Slot m) (r : Fin m) :
    LNull p3 (fun k => ((S.coeffError χ I J k).diff r).fn) := by
  refine Small.L3 (S := S) ?_ χ.compact (fun k x hx => ?_)
  · change S.Small _ 1 (fun k x => (S.coeffError χ I J k).diff r x)
    simp only [S.coeffError_deriv]
    exact (((S.bound_fixed χ.compact (smooth_D χ.smooth r).continuous).mul_small
      (S.small_errC χ.compact I J)).up zero_le_one).add
        ((S.bound_fixed χ.compact χ.smooth.continuous).mul_small (S.small_D_errC χ.compact I J r))
  · rw [S.coeffError_deriv, Cut.zero hx, Cut.D_zero hx, zero_mul, zero_mul, add_zero]

end Family
end VacuumTransport.Microlocal.VacuumSequence
