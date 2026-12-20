module

public import VacuumTransport.VacuumSequence.Expansion

/-!
# Negligible terms of the metric expansion

There are three distinct mechanisms. The perturbation of the reaction
coefficient vanishes uniformly. Mixed terms cancel by skewness. The
Taylor error in the flux is paired before applying the commutator
estimate, so the varying metric needs no second derivative bound.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


def localU (I : Slot m) (k : ℕ) : Cut m :=
  V.window.mul (V.seq.smooth_U k I.2 I.1.1 I.1.2)

lemma localU_bound (I : Slot m) : LBound p3 (fun k => (V.localU I k).fn) :=
  ((V.seq.bound_fixed V.window.compact V.window.smooth.continuous).mul
    (V.seq.bound_U V.window.compact I.2 I.1.1 I.1.2)).L3
      (f := V.localU I) V.window.compact (fun _ _ hx => by
        simp only [localU, Cut.mul, Cut.zero hx, zero_mul])

def localDerivativeError (P : FI m) (I J : Slot m) (k : ℕ) : Cut m :=
  V.window.mul ((smooth_dC_entry (V.seq.smooth_G k)
    (fun x => (V.seq.G k x).det_mat_neg.ne) (Eu P) (basisArr I) (basisArr J)).sub
      (V.seq.smooth_dEntry P I J))

lemma localDerivativeError_small (P : FI m) (I J : Slot m) :
    LNull ∞ (fun k => (V.localDerivativeError P I J k).fn) :=
  ((V.seq.bound_fixed V.window.compact V.window.smooth.continuous).mul_small
    (V.seq.small_dC_entry V.window.compact (Eu P) (basisArr I) (basisArr J))).linfty
      (fun k => (V.localDerivativeError P I J k).smooth.continuous)
      (fun _ _ hx => by rw [Cut.zero hx, zero_mul])


lemma reaction_vanish : Remainder V.reactionError := by
  have hr := Remainder.sum fun P => Remainder.sum fun I => Remainder.sum fun J =>
    ((((V.localDerivativeError_small P I J).mul (r := p3) (V.test_bound P)).mul
      (r := dual3) (V.localU_bound I)).mul (r := 1) (V.localU_bound J)).rem
  refine (hr.scale (1/2)).congr fun k x => ?_
  rw [reactionError, dC_paired, dC_paired]
  simp only [div_eq_mul_inv, one_mul, ← sum_sub_distrib, mul_sum, sum_mul]
  refine sum_congr rfl fun P _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  simp only [T, wAt, localDerivativeError, Cut.mul, localU, dEntry, pick, mat, Prod.mk.eta]
  by_cases hx : x ∈ tsupport V.outer.fn
  · rw [V.window_one hx]
    ring
  · rw [V.test_zero k P hx]
    ring

lemma cross_vanish : Remainder V.cross := by
  have hr := Remainder.sum fun P => Remainder.sum fun I => Remainder.sum fun J =>
    (V.controlled P).cross V.angular V.outer V.space (V.controlled J.1)
      (V.window.mul ((V.seq.smooth_dEntry P I J).mul
        (V.seq.smooth_X I.2 I.1.1 I.1.2))) J.2
  refine hr.congr fun k x => ?_
  rw [cross, dC_paired, dC_paired]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun P _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  change V.window x * (dEntry (V.mat x) (Eu P) I J * pick (V.seq.X x) I) *
      (V.test k P x * pick (V.Y k x) J + V.w k P x * pick (V.Z k x) J) =
    dEntry (V.mat x) (Eu P) I J * (V.test k P x * pick (V.seq.X x) I * pick (V.Y k x) J) +
    dEntry (V.mat x) (Eu P) I J * (V.w k P x * pick (V.seq.X x) I * pick (V.Z k x) J)
  rw [mul_assoc, mul_left_comm, mul_add, ← mul_assoc, V.test_kept,
    mul_left_comm (V.window x), V.grad_kept]
  ring


lemma c_small (I J : Slot m) {p : ℝ≥0∞} (hp : 0 < p) : LNull p (fun k => (V.c I J k).fn) :=
  ((V.seq.bound_fixed V.window.compact V.window.smooth.continuous).mul_small
    (V.seq.small_errC V.window.compact I J)).lp V.window.compact
      (fun k => (V.c I J k).smooth.continuous) (fun _ _ hx => by rw [Cut.zero hx, zero_mul]) hp

lemma c_sym (I J : Slot m) (k : ℕ) (x : Rm m) : V.c I J k x = V.c J I k x := by
  simp only [c, Family.coeffError, Cut.mul, Family.errC]
  rw [entry_sym _ I J, entry_sym _ I J, dEntry_sym _ _ I J]

lemma c_deriv (I J : Slot m) (r : Fin m) :
    LNull dual3 (fun k => ((V.c I J k).diff r).fn) := by
  refine lnull_local_dual (V.seq.error_deriv_small V.window I J r) V.window.compact
    (fun k x hx => ?_)
  rw [Family.coeffError_deriv, Cut.zero hx, Cut.D_zero hx, zero_mul, zero_mul, add_zero]

lemma fixed_vanish (I J : Slot m) :
    Remainder fun k x => V.c I J k x * pick (V.seq.X x) I * pick (V.Z k x) J := by
  have h := (V.controlled J.1).fixed_error V.angular V.outer V.space
    (V.c_small I J (by norm_num [dual3])) (V.c_deriv I J)
    (V.window.mul (V.seq.smooth_X I.2 I.1.1 I.1.2)) J.2
  refine h.congr fun k x => ?_
  change V.c I J k x * (V.window x * pick (V.seq.X x) I) * pick (V.Z k x) J = _
  rw [mul_assoc, mul_assoc, mul_left_comm (V.window x), V.grad_kept, mul_assoc]


lemma paired_vanish (I J : Slot m) :
    Remainder fun k x => V.c I J k x *
      (pick (V.Y k x) I * pick (V.Z k x) J + pick (V.Y k x) J * pick (V.Z k x) I) := by
  have hi := fun K : Slot m => (V.controlled K.1).deriv K.2
  have hx := error_pair (u := fun k => (V.w k I.1).diff I.2)
    (v := fun k => (V.w k J.1).diff J.2) (hi I) (hi J)
    (V.seq.error_deriv_small V.window I J) V.angular V.outer V.space
  have hy := fun K L : Slot m => (V.controlled L.1).low_error
    (v := fun k => (V.w k K.1).diff K.2) V.angular V.outer V.space
    (V.c_small I J (by norm_num [p3])) (hi K) L.2
  refine ((hx.add (hy I J)).add (hy J I)).congr fun k x => ?_
  simp only [Y, Z, pick, gradAt, test, probe, Cut.diff, c, Prod.mk.eta]
  ring

lemma sum_paired_vanish : Remainder fun k x =>
    ∑ I, ∑ J, V.c I J k x * (pick (V.Y k x) I * pick (V.Z k x) J) := by
  have h := Remainder.sum fun I => Remainder.sum fun J => V.paired_vanish I J
  refine (h.scale (1/2)).congr fun k x => ?_
  have hs : (∑ I, ∑ J, V.c I J k x * (pick (V.Y k x) J * pick (V.Z k x) I)) =
      ∑ I, ∑ J, V.c I J k x * (pick (V.Y k x) I * pick (V.Z k x) J) := by
    rw [sum_comm]
    exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by rw [V.c_sym]
  simp only [mul_add, sum_add_distrib]
  rw [hs]
  ring

lemma flux_vanish : Remainder V.fluxError := by
  have h := Remainder.sum fun I => Remainder.sum fun J => V.fixed_vanish I J
  refine (h.add V.sum_paired_vanish).congr fun k x => ?_
  simp only [fluxError, ← sum_add_distrib]
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring


/-- Integrated form of (M8) with the principal part of the Hessian.
Every input to this expansion is fixed by the metric sequence and test. -/
theorem m8_principal :
    Tendsto (fun k => (∫ x, V.principal k x) + V.cubic k / 2) atTop (𝓝 0) := by
  have hv : Remainder fun k => firstDensity (V.seq.G k) (V.test k) :=
    ⟨fun k => first_integrable (V.seq.regG k) (V.test_sym k),
      tendsto_const_nhds.congr fun k => (V.vacuum k).symm⟩
  have he := hv.sub (((V.first_vanish.add V.reaction_vanish).add V.flux_vanish).add
    V.cross_vanish)
  have hr : Remainder fun k x =>
      V.principal k x + testedDensity V.mat (V.w k) (V.test k) x / 2 :=
    he.congr fun k x => by rw [V.expansion]; ring
  refine hr.limit.congr fun k => ?_
  rw [integral_add (V.principal_integrable k) ((V.integrable_cubic k).div_const 2),
    integral_div]

lemma principal_zero (h : Tendsto V.cubic atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, V.principal k x) atTop (𝓝 0) := by
  have ht := V.m8_principal.sub (h.div_const (2 : ℝ))
  simpa only [zero_div, sub_zero, add_sub_cancel_right] using ht

end VacuumTransport.Microlocal.GaugeFreeTransportExact
