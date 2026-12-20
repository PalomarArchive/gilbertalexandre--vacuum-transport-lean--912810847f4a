module

public import VacuumTransport.Controls.EndpointLogarithm
public import VacuumTransport.Controls.EndpointMetric

/-!
# Differentiating the regularized radial distance

The Euclidean gradient has norm at most one and the coordinate Hessian
is bounded by twice the inverse core radius. The derivative identities
hold at the origin as well.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

lemma core_pos (ε : ℝ) (x : E) : 0 < core ε x := radius_pos _ _

lemma norm_le_core (ε : ℝ) (x : E) : ‖x‖ ≤ core ε x := le_radius _ _

lemma δ_le_core (ε : ℝ) (x : E) : δ ε ≤ core ε x := by
  unfold core
  nlinarith [radius_sq ε ‖x‖, radius_pos ε ‖x‖,sq_nonneg ‖x‖]

lemma core_le_three {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ 2) : core ε x ≤ 3 :=
  (radius_le ε (norm_nonneg _)).trans (by linarith [δ_le hε])

lemma core_grad (ε : ℝ) (x v : E) :
    core ε x * fderiv ℝ (core ε) x v = ⟪x,v⟫ := by
  have hd := ((core_smooth ε).differentiable (by simp) x).hasFDerivAt
  have h := (hd.fun_mul hd).fderiv
  have he : (fun y : E => core ε y * core ε y) =
      (fun y => ‖y‖ ^ 2 + δ ε ^ 2) :=
    funext fun y => (sq (core ε y)).symm.trans (radius_sq _ _)
  rw [he,fderiv_add_const,fderiv_norm_sq_apply] at h
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) h
  simp only [two_smul,add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply] at hv
  linarith

lemma core_grad_le (ε : ℝ) (x : E) : ‖fderiv ℝ (core ε) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (core_pos ε x)
  rw [← abs_of_pos (core_pos ε x),← abs_mul,core_grad,abs_of_pos (core_pos ε x)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_le_core ε x) (norm_nonneg _))

lemma core_partial (ε : ℝ) (x : E) (i : Fin m) :
    core ε x * D i (core ε) x = x i := by
  rw [D,core_grad,inner_coordDir]

lemma core_partial_le (ε : ℝ) (x : E) (i : Fin m) :
    |D i (core ε) x| ≤ 1 := by
  simpa only [D,Real.norm_eq_abs,unit_ev,one_mul] using
    (((fderiv ℝ (core ε) x).le_opNorm (ev i)).trans
      (mul_le_mul_of_nonneg_right (core_grad_le ε x) (norm_nonneg _)))

lemma core_hessian (ε : ℝ) (x : E) (j i : Fin m) :
    core ε x * D j (D i (core ε)) x = axis j i - D j (core ε) x * D i (core ε) x := by
  have h := D_mul (core_smooth ε) (smooth_D (core_smooth ε) i) j x
  rw [show (fun y : E => core ε y * D i (core ε) y) = fun y => y i
    from funext fun y => core_partial ε y i] at h
  have he : D j (fun y => y i) x = axis j i := by
    change fderiv ℝ (EuclideanSpace.proj i) x (ev j) = _
    rw [ContinuousLinearMap.fderiv]
    exact ev_apply _ _
  linarith

lemma axis_le (j i : Fin m) : |axis j i| ≤ 1 := by
  unfold axis
  split <;> simp

lemma core_hessian_le (ε : ℝ) (x : E) (j i : Fin m) :
    core ε x * |D j (D i (core ε)) x| ≤ 2 := by
  rw [← abs_of_pos (core_pos ε x),← abs_mul,core_hessian]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (axis_le j i)
    (mul_le_mul (core_partial_le ε x j) (core_partial_le ε x i)
      (abs_nonneg _) zero_le_one)).trans (by norm_num)

end VacuumTransport.Endpoint
