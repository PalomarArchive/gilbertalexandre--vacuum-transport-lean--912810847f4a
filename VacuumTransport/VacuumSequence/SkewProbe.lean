module

public import VacuumTransport.VacuumSequence.Controlled

/-!
# The compact skew probe and the fixed-cutoff commutator

The multiplier stays unsmoothed at the origin. Its commutation with
ordinary differentiation gives the coordinate commutator formula and
removes the outer cutoff from the cubic up to a controlled error.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


namespace Cut

lemma ext_fn {u v : Cut m} (h : ∀ x, u x = v x) : u = v := by
  cases u; cases v
  congr
  exact funext h

lemma A_add (a : Angular m) {u v w : Cut m} (h : ∀ x, w x = u x + v x) (x : Rm m) :
    w.A a x = u.A a x + v.A a x := by
  have he : w.sch = u.sch + v.sch := by
    ext y
    simp only [add_apply, sch_apply, h, Complex.ofReal_add]
  have hd : a.density w = a.density u + a.density v := by
    funext ξ
    simp only [Angular.density, he, FourierTransform.fourier_add, add_apply, Pi.add_apply, mul_add]
  simp only [Cut.A, a.A_eq, hd, Real.fourierInv_eq_fourier_neg]
  rw [← Complex.add_re]
  have hL : Continuous fun p : Rm m × Rm m => (innerₗ (Rm m)) p.1 p.2 :=
    (innerSL ℝ).continuous₂
  exact congrArg Complex.re (congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    hL (a.density_int u) (a.density_int v)) (-x))

/-- Smoothness and fixed-cutoff commutation, with the derivative of the
coefficient included. -/
lemma smooth_comm (a : Angular m) (c u : Cut m) : Smooth (comm a c u) :=
  ((c.mul u.smooth).smooth_A a).sub (c.smooth.mul (u.smooth_A a))

lemma A_mul_diff (a : Angular m) (c u : Cut m) (r : Fin m) (x : Rm m) :
    ((c.mul u.smooth).diff r).A a x =
      ((c.diff r).mul u.smooth).A a x + (c.mul (u.diff r).smooth).A a x :=
  A_add a (fun y => D_mul c.smooth u.smooth r y) x

variable [NeZero m]

lemma D_comm (a : Angular m) (c u : Cut m) (r : Fin m) (x : Rm m) :
    D r (comm a c u) x = comm a (c.diff r) u x + comm a c (u.diff r) x := by
  unfold comm
  rw [D_sub ((c.mul u.smooth).smooth_A a) (c.smooth.mul (u.smooth_A a)),
    D_mul c.smooth (u.smooth_A a), A_diff, A_diff, A_mul_diff]
  change _ = _ - D r c x * _ + _
  ring

end Cut

/-- The operator (φ A₁ χ + χ A₁ φ)/2. When χφ = φ this is precisely the
skew test with χ on both sides. -/
def skew (a : Angular m) (χ φ u : Cut m) : Cut m :=
  let v := φ.mul ((χ.mul u.smooth).smooth_A a)
  let w := χ.mul ((φ.mul u.smooth).smooth_A a)
  ⟨fun x => (1/2 : ℝ) * (v x + w x), contDiff_const.mul (v.smooth.add w.smooth),
    (v.compact.add w.compact).mul_left⟩

lemma skew_apply (a : Angular m) (χ φ u : Cut m) (x : Rm m) :
    skew a χ φ u x =
      (1/2 : ℝ) * (φ x * (χ.mul u.smooth).A a x + χ x * (φ.mul u.smooth).A a x) := rfl

lemma skew_comm (a : Angular m) (χ φ u : Cut m) (x : Rm m) :
    skew a χ φ u x = χ x * φ x * u.A a x + (1/2 : ℝ) *
      (φ x * Cut.comm a χ u x + χ x * Cut.comm a φ u x) := by
  rw [skew_apply]
  unfold Cut.comm
  ring

lemma skew_int (a : Angular m) (χ φ u v : Cut m) :
    (∫ x, u x * skew a χ φ v x) =
      (1/2 : ℝ) * ((∫ x, (φ.mul u.smooth) x * (χ.mul v.smooth).A a x) +
        ∫ x, (χ.mul u.smooth) x * (φ.mul v.smooth).A a x) := by
  rw [← integral_add ((φ.mul u.smooth).left ((χ.mul v.smooth).smooth_A a).continuous)
    ((χ.mul u.smooth).left ((φ.mul v.smooth).smooth_A a).continuous), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [skew_apply, Cut.mul]
  ring

theorem skew_adjoint (a : Angular m) (χ φ u v : Cut m) :
    (∫ x, u x * skew a χ φ v x) = -(∫ x, v x * skew a χ φ u x) := by
  rw [skew_int, skew_int, Cut.skew_A a.smooth a.hom a.odd (φ.mul u.smooth),
    Cut.skew_A a.smooth a.hom a.odd (χ.mul u.smooth)]
  ring

variable [NeZero m]

lemma D_skew (a : Angular m) (χ φ u : Cut m) (r : Fin m) (x : Rm m) :
    D r (skew a χ φ u) x = skew a χ φ (u.diff r) x +
      skew a (χ.diff r) φ u x + skew a χ (φ.diff r) u x := by
  have h1 := (χ.mul u.smooth).smooth_A a
  have h2 := (φ.mul u.smooth).smooth_A a
  rw [show (skew a χ φ u).fn = _ from funext (skew_apply a χ φ u),
    D_const_mul ((φ.smooth.mul h1).add (χ.smooth.mul h2)), D_add (φ.smooth.mul h1)
      (χ.smooth.mul h2), D_mul φ.smooth h1, D_mul χ.smooth h2,
    Cut.A_diff, Cut.A_diff, Cut.A_mul_diff, Cut.A_mul_diff]
  simp only [skew_apply, Cut.diff]
  ring

namespace Controlled

variable {u : ℕ → Cut m} (hu : Controlled u) (a : Angular m) (χ φ : Cut m)
include hu

lemma Dcomm (r : Fin m) : LBound dual3 fun k x => D r (Cut.comm a χ (u k)) x := by
  simp only [Cut.D_comm]
  exact (comm_bound a (χ.diff r) hu.three.bound).add (comm_bound a χ (hu.deriv r))

lemma skew_bound : LBound p3 fun k => (skew a χ φ (u k)).fn := by
  simp only [show ∀ k, (skew a χ φ (u k)).fn = _ from fun k => funext (skew_apply a χ φ (u k))]
  exact (LBound.const (1/2)).mul (((LBound.cut φ ∞).mul (r := p3) ((hu.mul χ).A a)).add
    ((LBound.cut χ ∞).mul (r := p3) ((hu.mul φ).A a)))

lemma skew_error :
    LNull p3 fun k x => skew a χ φ (u k) x - χ x * φ x * (u k).A a x := by
  simp only [skew_comm, add_sub_cancel_left]
  exact (LBound.const (1/2)).mul_null (((LBound.cut φ ∞).mul_null (r := p3) (hu.comm a χ)).add
    ((LBound.cut χ ∞).mul_null (r := p3) (hu.comm a φ)))


lemma skew_dual : LBound dual3 fun k => (skew a χ φ (u k)).fn := by
  simp only [show ∀ k, (skew a χ φ (u k)).fn = _ from fun k => funext (skew_apply a χ φ (u k))]
  exact (LBound.const (1/2)).mul (((LBound.cut φ p3).mul (r := dual3) ((hu.mul χ).A a)).add
    ((LBound.cut χ p3).mul (r := dual3) ((hu.mul φ).A a)))

lemma derivative_commutator (r : Fin m) :
    LBound p3 (fun k x => D r (skew a χ φ (u k)) x - skew a χ φ ((u k).diff r) x) := by
  refine ((hu.skew_bound a (χ.diff r) φ).add (hu.skew_bound a χ (φ.diff r))).congr
    fun k x => ?_
  rw [D_skew]
  ring

lemma derivative_principal (r : Fin m) :
    LNull p3 (fun k x => D r (skew a χ φ (u k)) x - skew a χ φ ((u k).diff r) x -
      D r (χ.mul φ.smooth) x * (u k).A a x) := by
  refine ((hu.skew_error a (χ.diff r) φ).add (hu.skew_error a χ (φ.diff r))).congr
    fun k x => ?_
  rw [D_skew]
  simp only [Cut.diff, Cut.mul, D_mul χ.smooth φ.smooth]
  ring

lemma derivative_error (r : Fin m) :
    LBound dual3 (fun k x => D r (skew a χ φ (u k)) x -
      χ x * φ x * ((u k).diff r).A a x) := by
  have h1 := comm_bound a χ (u := fun k => (u k).diff r) (hu.deriv r)
  have h2 := comm_bound a φ (u := fun k => (u k).diff r) (hu.deriv r)
  have h3 : LBound dual3 fun k x => skew a χ φ ((u k).diff r) x -
      χ x * φ x * ((u k).diff r).A a x := by
    simp only [skew_comm, add_sub_cancel_left]
    exact (LBound.const (1/2)).mul (((LBound.cut φ ∞).mul (r := dual3) h1).add
      ((LBound.cut χ ∞).mul (r := dual3) h2))
  refine ((h3.add (hu.skew_dual a (χ.diff r) φ)).add (hu.skew_dual a χ (φ.diff r))).congr
    fun k x => ?_
  rw [D_skew]
  ring

end Controlled

omit [NeZero m] in
lemma skew_zero (a : Angular m) {χ φ : Cut m} (u : Cut m) {x : Rm m}
    (hχ : χ x = 0) (hφ : φ x = 0) : skew a χ φ u x = 0 := by
  simp only [skew_apply, hχ, hφ, zero_mul, add_zero, mul_zero]

omit [NeZero m] in
lemma skew_mul (a : Angular m) (χ φ c u : Cut m) (x : Rm m) :
    skew a χ φ (c.mul u.smooth) x - c x * skew a χ φ u x =
      (1/2 : ℝ) * (φ x * Cut.comm a c (χ.mul u.smooth) x +
        χ x * Cut.comm a c (φ.mul u.smooth) x) := by
  have he : ∀ d : Cut m, d.mul (c.mul u.smooth).smooth = c.mul (d.mul u.smooth).smooth :=
    fun d => Cut.ext_fn fun y => by simp only [Cut.mul]; ring
  simp only [skew_apply, he, Cut.comm]
  ring

lemma skew_comm_vanish {u : ℕ → Cut m} (hu : Controlled u) (a : Angular m) (χ φ c : Cut m) :
    LNull p3 fun k x => skew a χ φ (c.mul (u k).smooth) x - c x * skew a χ φ (u k) x := by
  simp only [skew_mul]
  exact (LBound.const (1/2)).mul_null
    (((LBound.cut φ ∞).mul_null (r := p3) ((hu.mul χ).comm a c)).add
      ((LBound.cut χ ∞).mul_null (r := p3) ((hu.mul φ).comm a c)))

lemma skew_coeff_vanish {u v : ℕ → Cut m} (hu : LBound p3 (fun k => (u k).fn))
    (hv : ∀ r, LNull p3 (fun k => ((v k).diff r).fn)) (a : Angular m) (χ φ : Cut m) :
    LNull dual3 fun k x =>
      skew a χ φ ((v k).mul (u k).smooth) x - v k x * skew a χ φ (u k) x := by
  have hn : ∀ c : Cut m, LNull dual3 fun k => Cut.comm a (v k) (c.mul (u k).smooth) :=
    fun c => coeff_comm_vanish a (u := fun k => c.mul (u k).smooth) hv
      ((LBound.cut c ∞).mul hu)
  simp only [skew_mul]
  exact (LBound.const (1/2)).mul_null (((LBound.cut φ ∞).mul_null (r := dual3) (hn χ)).add
    ((LBound.cut χ ∞).mul_null (r := dual3) (hn φ)))
end VacuumTransport.Microlocal.VacuumSequence
