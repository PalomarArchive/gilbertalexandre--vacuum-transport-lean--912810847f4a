module

public import VacuumTransport.VacuumSequence.M8Remainders
public import VacuumTransport.VacuumSequence.PrincipalSkew

/-!
# Integrated principal symbol of the second variation

The commutator is paired on the derivative indices before passing to
the limit. Its two contributions are the derivative of the spatial
test and the derivative of the principal metric coefficients.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


def coef (I J : Slot m) : Cut m := V.window.mul (V.seq.smooth_entry I J)

lemma coef_sym (I J : Slot m) (x : Rm m) : V.coef I J x = V.coef J I x :=
  congrArg (V.window x * ·) (entry_sym (V.mat x) I J)

lemma coef_apply (I J : Slot m) (x : Rm m) :
    V.coef I J x = V.window x * entry (V.mat x) I J := rfl

lemma outer_space : V.outer.mul V.space.smooth = V.space :=
  Cut.ext_fn V.outer_mul

abbrev slot (I : Slot m) (k : ℕ) := (V.w k I.1).diff I.2

lemma slot_eq (I : Slot m) (k : ℕ) (x : Rm m) :
    V.slot I k x = pick (V.Y k x) I := rfl

def pair (I J : Slot m) (r : Fin m) (b : Cut m) (k : ℕ) (x : Rm m) :=
  V.slot I k x * b x * V.angular.zeroth r (V.slot J k) x

def spatial (I J : Slot m) : Cut m :=
  (V.space.diff J.2).mul (V.coef I J).smooth

def metric (I J : Slot m) (r : Fin m) : Cut m :=
  V.space.mul ((V.coef I J).diff r).smooth

def leading (I J : Slot m) (k : ℕ) (x : Rm m) :=
  2 * (∑ r, V.pair I (J.1,r) r (V.spatial I J) k x) -
  ∑ r, V.pair I J r (V.metric I J r) k x

def leadingSum (k : ℕ) (x : Rm m) := ∑ I, ∑ J, V.leading I J k x

lemma pair_integrable (I J : Slot m) (r : Fin m) (b : Cut m) (k : ℕ) :
    Integrable (V.pair I J r b k) :=
  ((V.slot I k).mul b.smooth).left (V.angular.zeroth_cont _ _)

lemma leading_integrable (I J : Slot m) (k : ℕ) :
    Integrable (V.leading I J k) :=
  ((integrable_finsetSum _ fun r _ => V.pair_integrable I (J.1,r) r (V.spatial I J) k).const_mul
    2).sub (integrable_finsetSum _ fun r _ => V.pair_integrable I J r (V.metric I J r) k)

lemma leadingSum_integrable (k : ℕ) :
    Integrable (V.leadingSum k) :=
  integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => V.leading_integrable I J k

lemma leading_eq (I J : Slot m) (k : ℕ) (x : Rm m) :
    V.leading I J k x =
      2 * (V.slot I k x * (D J.2 V.space x * V.coef I J x) * (V.w k J.1).A V.angular x) -
      V.slot I k x * V.space x *
        ∑ r, D r (V.coef I J) x * V.angular.zeroth r (V.slot J k) x := by
  rw [leading, V.angular.divergence]
  congr 1
  · congr 1
    conv_rhs => rw [mul_sum]
    rfl
  · rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    change V.slot I k x * (V.space x * D r (V.coef I J) x) *
        V.angular.zeroth r (V.slot J k) x = _
    ring

def lhs (I J : Slot m) (k : ℕ) (x : Rm m) :=
  2 * V.coef I J x * V.slot I k x * pick (V.Z k x) J

def extra (I J : Slot m) (k : ℕ) (x : Rm m) :=
  V.coef I J x * V.slot I k x * skew V.angular V.outer V.space (V.slot J k) x

lemma principal_pair (I J : Slot m) :
    Remainder fun k x => (V.lhs I J k x - V.leading I J k x) +
      (V.extra J I k x - V.extra I J k x) := by
  have hu : LBound p3 (fun k => (V.slot I k).fn) := V.grad_bound I
  have hd := (V.controlled J.1).derivative_remainder hu V.angular V.outer V.space
    (V.coef I J) J.2
  have hc := (V.controlled J.1).skew_principal hu V.angular V.outer V.space
    (V.coef I J) J.2
  have hs := skew_pair_zero V.angular V.outer V.space
    (fun k => (V.coef I J).mul (V.slot J k).smooth) (V.slot I)
  refine (((hd.scale 2).sub hc).add hs).congr fun k x => ?_
  rw [V.leading_eq, lhs, extra, extra, V.coef_sym J I, V.outer_space]
  have hm : (V.coef I J).mul (V.slot J k).smooth x = V.coef I J x * V.slot J k x := rfl
  have hz : pick (V.Z k x) J = D J.2 (skew V.angular V.outer V.space (V.w k J.1)) x := rfl
  rw [hm, hz, V.outer_mul]
  unfold slot
  ring


lemma sum_lhs (k : ℕ) (x : Rm m) :
    (∑ I, ∑ J, V.lhs I J k x) = 2 * V.principal k x := by
  rw [principal, entry_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  rw [lhs, V.coef_apply, V.slot_eq]
  by_cases hx : x ∈ tsupport V.outer.fn
  · rw [V.window_one hx]; ring
  · rw [V.Z_zero k hx]; simp [pick]

theorem leading_remainder : Remainder fun k x => 2 * V.principal k x - V.leadingSum k x := by
  have hs := Remainder.sum fun I => Remainder.sum fun J => V.principal_pair I J
  refine hs.congr fun k x => ?_
  simp only [sum_add_distrib, sum_sub_distrib, V.sum_lhs, leadingSum]
  rw [sum_comm (f := fun I J => V.extra J I k x), sub_self, add_zero]

theorem leading_limit :
    Tendsto (fun k => 2 * (∫ x, V.principal k x) - ∫ x, V.leadingSum k x) atTop (𝓝 0) := by
  refine V.leading_remainder.limit.congr fun k => ?_
  rw [integral_sub ((V.principal_integrable k).const_mul 2) (V.leadingSum_integrable k),
    integral_const_mul]

end VacuumTransport.Microlocal.GaugeFreeTransportExact
