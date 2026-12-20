module

public import VacuumTransport.VacuumSequence.ChartMetric

/-!
# Pullback of the coordinate connection

The connection acquires one inhomogeneous term supported on the
full diagonal of its three indices. The metric inverse cancels
the remaining contraction exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence
namespace Compression

variable {m : ℕ}
local notation "V" => (Fin m → ℝ)
local notation "E" => Rm m


namespace Axes

variable (A : Axes m)
variable {g : Field m} {x : Fin m → ℝ}

/-- The non-tensorial term in the pulled-back connection. -/
def drift (a b c : Fin m) (x : V) := if a = b ∧ b = c then A.tilt a x else 0

lemma drift_smooth (a b c : Fin m) : Smooth (A.drift a b c) := by
  by_cases h : a = b ∧ b = c
  · rw [show A.drift a b c = A.tilt a from funext fun _ => ite_eq_left h]
    exact A.tilt_smooth a
  · have he : A.drift a b c = fun _ => 0 := funext fun _ => ite_eq_right h
    rw [he]
    exact contDiff_const

lemma pdv_drift (x : V) (i a b c : Fin m) :
    pdv i (A.drift a b c) x =
      if a = b ∧ b = c then
        if i = a then deriv (A.logarithmic a) (x a) else 0
      else 0 := by
  by_cases h : a = b ∧ b = c
  · rw [ite_eq_left h, show A.drift a b c = A.tilt a from funext fun _ => ite_eq_left h,
      A.pdv_tilt]
  · rw [ite_eq_right h, show A.drift a b c = fun _ => 0 from funext fun _ => ite_eq_right h]
    simp [pdv]

lemma pull_lowered (hg : RegAt g (A.map x)) (hs : IsSymmM (g (A.map x))) (b c e : Fin m) :
    dgF (A.pull g) x b e c + dgF (A.pull g) x c e b - dgF (A.pull g) x e b c =
      A.pair b c x * A.slope e x *
        (dgF g (A.map x) b e c + dgF g (A.map x) c e b - dgF g (A.map x) e b c) +
      2 * A.slope e x * A.slope b x * (if b = c then A.tilt b x else 0) *
        g (A.map x) e b := by
  simp only [A.pull_dg hg, pair]
  by_cases h : b = c
  · subst c
    by_cases hb : b = e
    · subst e; simp only [ite_true]; ring
    · simp only [hb, Ne.symm hb, ite_false, ite_true]; ring
  by_cases hb : b = e
  · subst e; simp only [h, Ne.symm h, ite_true, ite_false]; ring
  by_cases hc : c = e
  · subst e; simp only [h, Ne.symm h, ite_true, ite_false, hs b c]; ring
  simp only [h, Ne.symm h, hb, Ne.symm hb, hc, Ne.symm hc, ite_false]
  ring

lemma pull_connection_term (hg : RegAt g (A.map x)) (hs : IsSymmM (g (A.map x)))
    (a b c e : Fin m) :
    GF (A.pull g) x a e *
        (dgF (A.pull g) x b e c + dgF (A.pull g) x c e b - dgF (A.pull g) x e b c) / 2 =
      A.factor a b c x * (GF g (A.map x) a e *
        (dgF g (A.map x) b e c + dgF g (A.map x) c e b - dgF g (A.map x) e b c) / 2) +
      (A.slope b x / A.slope a x * (if b = c then A.tilt b x else 0)) *
        (GF g (A.map x) a e * g (A.map x) e b) := by
  rw [A.pull_inv, A.pull_lowered hg hs, factor, pair]
  have ha := A.slope_ne a x
  have he := A.slope_ne e x
  field_simp

theorem pull_connection (hg : RegAt g (A.map x)) (hs : IsSymmM (g (A.map x)))
    (hd : (g (A.map x)).det ≠ 0) (a b c : Fin m) :
    ChrF (A.pull g) x a b c =
      A.factor a b c x * ChrF g (A.map x) a b c + A.drift a b c x := by
  have hi : ∑ e, GF g (A.map x) a e * g (A.map x) e b = (1 : Mat m) a b := by
    rw [← Matrix.mul_apply, GF, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  simp only [ChrF, ChrA, A.pull_connection_term hg hs, Finset.sum_add_distrib,
    ← Finset.mul_sum, hi]
  congr 1
  rw [Matrix.one_apply, drift]
  by_cases h : a = b
  · subst a
    simp [div_self (A.slope_ne b x)]
  · simp [h]

/-- First derivative of the pulled-back connection. -/
theorem pull_connection_pdv (hg : ∀ x, RegAt g (A.map x))
    (hs : ∀ y, IsSymmM (g y)) (hd : ∀ y, (g y).det ≠ 0) (x : V) (i a b c : Fin m) :
    pdv i (fun y => ChrF (A.pull g) y a b c) x =
      A.factor a b c x *
        (A.slope i x * pdv i (fun y => ChrF g y a b c) (A.map x) +
          ((if i = b then A.tilt b x else 0) + (if i = c then A.tilt c x else 0)
            - (if i = a then A.tilt a x else 0)) * ChrF g (A.map x) a b c) +
      pdv i (A.drift a b c) x := by
  have he : (fun y => ChrF (A.pull g) y a b c) =
      fun y => A.factor a b c y * ChrF g (A.map y) a b c + A.drift a b c y :=
    funext fun y => A.pull_connection (hg y) (hs _) (hd _) a b c
  have hc := ((hg x).christoffel (hd _) a b c).differentiableAt (by simp)
  have h' : DifferentiableAt ℝ (fun y => ChrF g (A.map y) a b c) x :=
    hc.comp x (A.map_smooth.differentiable (by simp) x)
  have hm := (A.factor_smooth a b c).differentiable (by simp) x
  rw [he, pdv_add_at (hm.fun_mul h') ((A.drift_smooth a b c).differentiable (by simp) x),
    pdv_mul_at hm h', A.pdv_factor, A.pdv_comp_at hc]
  ring

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
