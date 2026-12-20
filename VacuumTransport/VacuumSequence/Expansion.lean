module

public import VacuumTransport.VacuumSequence.Transport

/-!
# Expansion of the vacuum equation for the skew probe

The first variation is expanded pointwise before any limit is taken.
The two Taylor errors retain the full metric and its first derivatives.
All probe terms agree with the raw variation wherever the probe can
be nonzero.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


def principal (k : ℕ) (x : Rm m) :=
  Cform (V.mat x) (V.Y k x) (V.Z k x)

def cross (k : ℕ) (x : Rm m) :=
  dCform (V.mat x) (V.T k x) (V.seq.X x) (V.Y k x) +
  dCform (V.mat x) (V.W k x) (V.seq.X x) (V.Z k x)

def reactionError (k : ℕ) (x : Rm m) :=
  (dCform (V.seq.G k x).mat (V.T k x) (V.seq.U k x) (V.seq.U k x) -
    dCform (V.mat x) (V.T k x) (V.seq.U k x) (V.seq.U k x)) / 2

abbrev c (I J : Slot m) := V.seq.coeffError V.window I J

def fluxError (k : ℕ) (x : Rm m) :=
  ∑ I, ∑ J, V.c I J k x *
    ((pick (V.seq.X x) I + pick (V.Y k x) I) * pick (V.Z k x) J)

lemma fluxError_eq (k : ℕ) {x : Rm m} (hx : x ∈ tsupport V.outer.fn) :
    V.fluxError k x = Cform (V.seq.G k x).mat (V.seq.U k x) (V.Z k x) -
      Cform (V.mat x) (V.seq.U k x) (V.Z k x) -
      dCform (V.mat x) (V.W k x) (V.seq.U k x) (V.Z k x) := by
  rw [fluxError, entry_sum, entry_sum, dEntry_sum, V.W_eq k hx, V.Y_eq k hx]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  have hu : V.seq.U k x = V.seq.X x + V.seq.Y k x := (V.seq.Y_add_X k x).symm
  simp only [c, Family.coeffError, Cut.mul, Family.errC, mat, V.window_one hx, one_mul, hu]
  simp only [pick, Pi.add_apply, Matrix.add_apply]
  ring

lemma expansion (k : ℕ) (x : Rm m) :
    firstDensity (V.seq.G k) (V.test k) x =
      firstDensity V.seq.g (V.test k) x + V.reactionError k x +
      V.fluxError k x + V.cross k x + V.principal k x +
      testedDensity V.mat (V.w k) (V.test k) x / 2 := by
  change dCform (V.seq.G k x).mat (V.T k x) (V.seq.U k x) (V.seq.U k x) / 2 +
      Cform (V.seq.G k x).mat (V.seq.U k x) (V.Z k x) =
    dCform (V.mat x) (V.T k x) (V.seq.X x) (V.seq.X x) / 2 +
      Cform (V.mat x) (V.seq.X x) (V.Z k x) + V.reactionError k x +
      V.fluxError k x + V.cross k x + V.principal k x +
      (dCform (V.mat x) (V.T k x) (V.Y k x) (V.Y k x) +
        2 * dCform (V.mat x) (V.W k x) (V.Y k x) (V.Z k x)) / 2
  by_cases hx : x ∈ tsupport V.outer.fn
  · have hu : V.seq.U k x = V.seq.X x + V.Y k x := by
      rw [V.Y_eq k hx]
      exact (V.seq.Y_add_X k x).symm
    rw [V.fluxError_eq k hx, reactionError, principal, cross, hu]
    simp only [dCform_add_left, dCform_add_right, Cform_add_left]
    rw [dCform_comm (V.mat x) (V.T k x) (V.Y k x) (V.seq.X x)]
    ring
  · simp only [reactionError, principal, cross, fluxError,
      V.T_zero k hx, V.Z_zero k hx, dCform_zero_dir, dCform_zero_right,
      Cform_zero_right, pick, Pi.zero_apply, Matrix.zero_apply, mul_zero, sum_const_zero]
    ring

lemma principal_integrable (k : ℕ) : Integrable (V.principal k) := by
  have hc : Continuous (V.principal k) :=
    (smooth_Cform V.seq.smooth_g (fun x => (V.seq.g x).det_mat_neg.ne)
      (smooth_grad (V.w k)) (smooth_grad (V.test k))).continuous
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro V.outer.compact
    fun x hx => ?_)
  rw [principal, V.Z_zero k hx, Cform_zero_right]

end VacuumTransport.Microlocal.GaugeFreeTransportExact
