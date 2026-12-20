module

public import VacuumTransport.VacuumSequence.ChartPartial

/-!
# Pullback metric and first derivatives

Only regularity at the image points is used to differentiate the old
coordinate fields. This avoids imposing conditions at the boundary
of the open chart.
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


/-- Smoothness of the metric coefficients at a point of the original chart. -/
def RegAt (g : Field m) (x : V) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x

variable {g : Field m} {x : Fin m → ℝ}

lemma RegAt.inv (hg : RegAt g x) (hdet : (g x).det ≠ 0) (i j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => GF g y i j) x := by
  let f := fun y => toArr (g y) - toArr (g x)
  have hf : ContDiffAt ℝ ∞ f x :=
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hg i j).sub contDiffAt_const
  have h := contDiffAt_inv_entry hdet (n := ∞) i j
  rw [← show f x = 0 from sub_self _] at h
  have he (y : V) : g x + Matrix.of (f y) = g y := by
    change g x + (g y - g x) = _
    abel
  simpa only [Function.comp_def, he, GF] using h.comp x hf

lemma RegAt.dg (hg : RegAt g x) (a i j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => dgF g y a i j) x := smoothAt_pdv (hg i j) a

lemma RegAt.christoffel (hg : RegAt g x) (hdet : (g x).det ≠ 0) (a i j : Fin m) :
    ContDiffAt ℝ ∞ (fun y => ChrF g y a i j) x := by
  unfold ChrF ChrA
  refine ContDiffAt.sum fun e _ => ?_
  exact ((hg.inv hdet a e).mul (((hg.dg i e j).add (hg.dg j e i)).sub
    (hg.dg e i j))).div_const _

namespace Axes

variable (A : Axes m)

/-- The metric pulled back by the diagonal derivative. -/
def pull (g : Field m) (x : V) : Mat m :=
  (A.jac x).transpose * g (A.map x) * A.jac x

lemma pull_apply (g : Field m) (x : V) (i j : Fin m) :
    A.pull g x i j = A.pair i j x * g (A.map x) i j := by
  rw [pull, jac, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, pair]
  ring

lemma pull_reg (hg : ∀ x, RegAt g (A.map x)) : Reg (A.pull g) := by
  intro i j
  simp only [A.pull_apply]
  refine (A.pair_smooth i j).mul (contDiff_iff_contDiffAt.mpr fun x => ?_)
  exact (hg x i j).comp x A.map_smooth.contDiffAt

lemma jac_inv (x : V) : (A.jac x)⁻¹ = Matrix.diagonal (fun i => (A.slope i x)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [jac, Matrix.diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (A.slope_ne _ _), Matrix.diagonal_one]

lemma pull_inv (g : Field m) (x : V) (i j : Fin m) :
    GF (A.pull g) x i j = GF g (A.map x) i j / A.pair i j x := by
  have ht : (A.jac x).transpose = A.jac x := Matrix.diagonal_transpose _
  rw [GF, pull, ht, Matrix.mul_inv_rev, Matrix.mul_inv_rev, A.jac_inv, Matrix.diagonal_mul,
    Matrix.mul_diagonal, GF, pair, div_eq_mul_inv, mul_inv]
  ring

lemma pull_dg (hg : RegAt g (A.map x)) (a i j : Fin m) :
    dgF (A.pull g) x a i j = A.pair i j x *
        (A.slope a x * dgF g (A.map x) a i j +
          ((if a = i then A.tilt i x else 0) + (if a = j then A.tilt j x else 0)) *
            g (A.map x) i j) := by
  have h := (hg i j).differentiableAt (by simp)
  have h' : DifferentiableAt ℝ (fun y => g (A.map y) i j) x :=
    h.comp x (A.map_smooth.differentiable (by simp) x)
  simp only [dgF, Matrix.of_apply, A.pull_apply]
  rw [pdv_mul_at ((A.pair_smooth i j).differentiable (by simp) x) h',
    A.pdv_pair, A.pdv_comp_at h]
  ring

variable [NeZero m]

/-- Coordinatewise pullback, including the chosen Lorentz frame. -/
def metric (g : E → LorentzMetric m) (x : E) : LorentzMetric m :=
  (g (A.point x)).pullback (A.jac (coord m x)) (A.jac_det_ne _)

lemma metric_mat (g : E → LorentzMetric m) (x : E) (i j : Fin m) :
    (A.metric g x).mat i j = A.pair i j (coord m x) * (g (A.point x)).mat i j := by
  rw [metric, LorentzMetric.pullback_mat, jac, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, pair]
  ring

lemma chart_metric (g : E → LorentzMetric m) : chart (A.metric g) = A.pull (chart g) := by
  funext x
  simp only [chart, metric, LorentzMetric.pullback_mat, point, pull,
    ContinuousLinearEquiv.apply_symm_apply]

lemma metric_eq (g : E → LorentzMetric m) (x : E) (hp : A.point x = x)
    (hJ : ∀ i, A.slope i (coord m x) = 1) : A.metric g x = g x := by
  apply LorentzMetric.ext_frame
  rw [metric, LorentzMetric.pullback_frame, hp, jac]
  simp only [hJ, Matrix.diagonal_one, Matrix.mul_one]

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
