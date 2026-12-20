module

public import VacuumTransport.VacuumSequence.OpenChart

/-!
# Coordinatewise smooth reparametrizations

Each coordinate map is strictly increasing. The Jacobian is diagonal
and nonsingular everywhere. Only its local bounds on compact sets
are needed for transfer of derivative estimates.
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


/-- Independent increasing reparametrizations of the coordinate axes. -/
structure Axes (m : ℕ) where
  fn : Fin m → ℝ → ℝ
  smooth : ∀ i, Smooth (fn i)
  positive : ∀ i t, 0 < deriv (fn i) t

namespace Axes

variable (A : Axes m)

/-- Coordinate map in the array norm used by `RicF`. -/
def map (x : V) (i : Fin m) : ℝ := A.fn i (x i)

/-- The same point map in Euclidean coordinates. -/
def point (x : E) : E := (coord m).symm (A.map (coord m x))

lemma point_coord (x : E) : coord m (A.point x) = A.map (coord m x) :=
  (coord m).apply_symm_apply _

lemma map_smooth : Smooth A.map :=
  contDiff_pi.mpr fun i => (A.smooth i).comp (contDiff_apply ℝ _ i)

lemma point_smooth : Smooth A.point :=
  (coord m).symm.contDiff.comp (A.map_smooth.comp (coord m).contDiff)

lemma map_injective : Function.Injective A.map :=
  fun _ _ h => funext fun i => (strictMono_of_deriv_pos (A.positive i)).injective (congrFun h i)

lemma point_injective : Function.Injective A.point :=
  (coord m).symm.injective.comp (A.map_injective.comp (coord m).injective)

/-- The diagonal entry in the derivative of the coordinate change. -/
def slope (i : Fin m) (x : V) : ℝ := deriv (A.fn i) (x i)

lemma slope_pos (i : Fin m) (x : V) : 0 < A.slope i x := A.positive i _

lemma slope_ne (i : Fin m) (x : V) : A.slope i x ≠ 0 := (A.slope_pos i x).ne'

lemma slope_smooth (i : Fin m) : Smooth (A.slope i) :=
  (contDiff_infty_iff_deriv.mp (A.smooth i)).2.comp (contDiff_apply ℝ _ i)

/-- The logarithmic derivative of a positive slope. -/
def logarithmic (i : Fin m) (t : ℝ) : ℝ := deriv (deriv (A.fn i)) t / deriv (A.fn i) t

lemma logarithmic_smooth (i : Fin m) : Smooth (A.logarithmic i) := by
  have hj := (contDiff_infty_iff_deriv.mp (A.smooth i)).2
  exact (contDiff_infty_iff_deriv.mp hj).2.div hj (fun t => (A.positive i t).ne')

def tilt (i : Fin m) (x : V) : ℝ := A.logarithmic i (x i)

lemma tilt_smooth (i : Fin m) : Smooth (A.tilt i) :=
  (A.logarithmic_smooth i).comp (contDiff_apply ℝ _ i)

lemma hasFDerivAt_map (x : V) :
    HasFDerivAt A.map (ContinuousLinearMap.pi fun i => A.slope i x •
      (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x := by
  exact hasFDerivAt_pi.mpr fun i =>
    (((A.smooth i).differentiable (by simp) (x i)).hasDerivAt).comp_hasFDerivAt x
      (hasFDerivAt_apply i x)

lemma map_deriv_apply (x y : V) (i : Fin m) :
    fderiv ℝ A.map x y i = A.slope i x * y i := by
  rw [(A.hasFDerivAt_map x).fderiv]
  rfl

lemma map_deriv_injective (x : V) : Function.Injective (fderiv ℝ A.map x) := by
  intro u v h
  funext i
  have e := congrFun h i
  rw [A.map_deriv_apply, A.map_deriv_apply] at e
  exact mul_left_cancel₀ (A.slope_ne i x) e

lemma point_deriv_injective (x : E) : Function.Injective (fderiv ℝ A.point x) := by
  have h := ((coord m).symm.hasFDerivAt.comp x
    ((A.map_smooth.differentiable (by simp) (coord m x)).hasFDerivAt.comp x
      (coord m).hasFDerivAt))
  change Function.Injective (fderiv ℝ ((coord m).symm ∘ (A.map ∘ coord m)) x)
  rw [h.fderiv]
  exact (coord m).symm.injective.comp
    ((A.map_deriv_injective (coord m x)).comp (coord m).injective)

lemma point_det_ne (x : E) : (fderiv ℝ A.point x).det ≠ 0 := by
  change LinearMap.det (fderiv ℝ A.point x).toLinearMap ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact A.point_deriv_injective x

/-- The Jacobian matrix in the coordinate frame. -/
def jac (x : V) : Mat m := Matrix.diagonal (fun i => A.slope i x)

lemma jac_det_ne (x : V) : (A.jac x).det ≠ 0 := by
  rw [jac, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => A.slope_ne i x)

/-- On compact sets the inverse Jacobian is bounded. The change of variables
inequality applies to arbitrary nonnegative densities, including the gradient
density known only on the original open chart. -/
theorem lintegral_point {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : E → ℝ≥0∞,
      (∫⁻ x in K, w (A.point x)) ≤ C * ∫⁻ y in A.point '' K, w y := by
  have hc : Continuous (fun x => (fderiv ℝ A.point x).det) :=
    ContinuousLinearMap.continuous_det.comp (A.point_smooth.continuous_fderiv (by simp))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hc.inv₀ A.point_det_ne).continuousOn
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun w => ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK.measurableSet
      (f' := fderiv ℝ A.point)
      (fun x _ => (A.point_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      A.point_injective.injOn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
  have h := hC x hx
  simp only [Pi.inv_apply, Real.norm_eq_abs, abs_inv] at h
  have hd := abs_pos.mpr (A.point_det_ne x)
  have hm : 1 ≤ ENNReal.ofReal C * ENNReal.ofReal |(fderiv ℝ A.point x).det| := by
    rw [← ENNReal.ofReal_mul ((inv_nonneg.mpr hd.le).trans h), ENNReal.one_le_ofReal]
    exact (inv_mul_cancel₀ hd.ne').symm.trans_le (mul_le_mul_of_nonneg_right h hd.le)
  rw [← mul_assoc]
  exact (one_mul _).symm.trans_le (mul_le_mul_left hm _)

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
