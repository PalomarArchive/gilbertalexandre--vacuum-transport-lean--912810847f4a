module

public import VacuumTransport.VacuumSequence.Taylor

/-!
# Scalar cancellations in the tested vacuum equation

The first-order terms with one fixed background derivative cancel by
skewness. The quadratic coefficient remainder is treated using paired
symmetry, which places the derivative on that coefficient by (M7).
The large differentiated probe is never estimated in isolation.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

lemma skew_pair_zero (a : Angular m) (χ φ : Cut m) (u v : ℕ → Cut m) :
    Remainder (fun k x => u k x * skew a χ φ (v k) x + v k x * skew a χ φ (u k) x) := by
  have hf := fun k => (u k).left (skew a χ φ (v k)).smooth.continuous
  have hg := fun k => (v k).left (skew a χ φ (u k)).smooth.continuous
  refine ⟨fun k => (hf k).add (hg k), tendsto_const_nhds.congr fun k => ?_⟩
  rw [integral_add (hf k) (hg k), skew_adjoint, neg_add_cancel]

variable [NeZero m]

namespace Controlled

variable {u v : ℕ → Cut m} (hu : Controlled u) (a : Angular m) (χ φ : Cut m)
include hu

lemma skew_comm_dual (c : Cut m) :
    LNull dual3 fun k x => skew a χ φ (c.mul (u k).smooth) x - c x * skew a χ φ (u k) x := by
  simp only [skew_mul]
  exact (LBound.const (1/2)).mul_null
    (((LBound.cut φ p3).mul_null (r := dual3) ((hu.mul χ).comm a c)).add
      ((LBound.cut χ p3).mul_null (r := dual3) ((hu.mul φ).comm a c)))

omit [NeZero m] in
lemma skew_weak (c : Cut m) :
    Remainder fun k x => c x * skew a χ φ (u k) x := by
  have h1 := (hu.sup.mul (r := 1) (LBound.cut (skew a χ φ c) 1)).rem
  refine (h1.scale (-1)).of_integral (fun k => c.left (skew a χ φ (u k)).smooth.continuous)
    fun k => ?_
  rw [integral_const_mul, neg_one_mul, skew_adjoint a χ φ c]

/-- Cancellation of the two first-order terms with the background gradient. -/
lemma cross (hv : Controlled v) (c : Cut m) (r : Fin m) :
    Remainder fun k x => c x * (skew a χ φ (u k) x * D r (v k) x +
      u k x * D r (skew a χ φ (v k)) x) := by
  have h1 := ((hu.skew_comm_dual a χ φ c).mul (r := 1) (hv.deriv r)).rem
  have h2 := (((LBound.cut c p3).mul_null (r := dual3) hu.three).mul (r := 1)
    (hv.derivative_commutator a χ φ r)).rem
  have h3 := skew_pair_zero a χ φ (fun k => c.mul (u k).smooth) (fun k => (v k).diff r)
  exact ((h2.sub h1).add h3).congr fun k x => by
    simp only [Cut.diff,Cut.mul]
    ring

/-- The lower-order part of the coefficient error after differentiating
the skew probe. -/
lemma low_error {c : ℕ → Cut m} (hc : LNull p3 (fun k => (c k).fn))
    (hv : LBound p3 (fun k => (v k).fn)) (r : Fin m) :
    Remainder fun k x => c k x * v k x * (D r (skew a χ φ (u k)) x -
      skew a χ φ ((u k).diff r) x) :=
  ((hc.mul (r := dual3) hv).mul (hu.derivative_commutator a χ φ r)).rem

lemma fixed_error {c : ℕ → Cut m} (hc : LNull dual3 (fun k => (c k).fn))
    (hd : ∀ r, LNull dual3 (fun k => ((c k).diff r).fn)) (b : Cut m) (r : Fin m) :
    Remainder fun k x => c k x * b x * D r (skew a χ φ (u k)) x := by
  let z := fun k => (c k).mul b.smooth
  have hz : LNull dual3 (fun k x => D r (z k) x) := by
    refine (((hd r).mul (r := dual3) (LBound.cut b ∞)).add
      (hc.mul (r := dual3) (LBound.cut (b.diff r) ∞))).congr fun k x => ?_
    exact (D_mul (c k).smooth b.smooth r x).symm
  refine ((hz.mul (r := 1) (hu.skew_bound a χ φ)).rem.scale (-1)).of_integral
    (fun k => (z k).left (smooth_D (skew a χ φ (u k)).smooth r).continuous) fun k => ?_
  rw [integral_const_mul, neg_one_mul]
  exact ((z k).ibp (skew a χ φ (u k)).smooth r).symm

end Controlled

/-- The paired contraction equals minus one half of the coefficient
commutator after integration. -/
lemma error_pair {u v c : ℕ → Cut m} (hu : LBound p3 (fun k => (u k).fn))
    (hv : LBound p3 (fun k => (v k).fn))
    (hc : ∀ r, LNull p3 (fun k => ((c k).diff r).fn)) (a : Angular m) (χ φ : Cut m) :
    Remainder fun k x => c k x * (u k x * skew a χ φ (v k) x +
      v k x * skew a χ φ (u k) x) := by
  have h1 := ((skew_coeff_vanish hu hc a χ φ).mul (r := 1) hv).rem
  have h2 := skew_pair_zero a χ φ (fun k => (c k).mul (u k).smooth) v
  exact (h2.sub h1).congr fun k x => by
    simp only [Cut.mul]
    ring

omit [NeZero m] in
lemma lnull_local_dual {f : ℕ → Rm m → ℝ} (h : LNull p3 f)
    {K : Set (Rm m)} (hK : IsCompact K) (hs : ∀ k, ∀ x ∉ K, f k x = 0) :
    LNull dual3 f := by
  obtain ⟨θ,hθ⟩ := enclosing_cut hK
  refine (h.mul (r := dual3) (LBound.cut θ p3)).congr fun k x => ?_
  by_cases hx : x ∈ K
  · rw [hθ _ hx, mul_one]
  · rw [hs k x hx, zero_mul]
end VacuumTransport.Microlocal.VacuumSequence
