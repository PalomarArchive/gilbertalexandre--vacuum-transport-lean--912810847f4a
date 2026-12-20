module

public import VacuumTransport.VacuumSequence.RosenMetric

/-!
# Exact first derivatives of the Rosen wave

All partial derivatives here are the coordinate derivatives used
in the vacuum hypothesis, evaluated in the open wave region.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


def n : Pt := ![1, -1, 0, 0]
def l : Pt := ![1, 1, 0, 0]

lemma phase_line (x : Pt) (t : ℝ) (i : Ix) :
    phase (x + t • Pi.single i 1) = phase x + t * n i := by
  fin_cases i <;> norm_num [phase,n,Pi.single_apply] <;> ring

lemma phase_derivative {x : Pt} {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d (phase x))
    (i : Ix) :
    HasDerivAt (fun t : ℝ => f (phase (x + t • Pi.single i 1))) (d * n i) 0 := by
  have h : HasDerivAt f d (phase x + 0 * n i) := by simpa using hf
  simpa only [Function.comp_def, phase_line, one_mul] using
    h.comp 0 (((hasDerivAt_id' (0 : ℝ)).mul_const (n i)).const_add (phase x))

lemma pdv_phase {x : Pt} {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d (phase x))
    (i : Ix) : pdv i (fun y => f (phase y)) x = d * n i :=
  (phase_derivative hf i).deriv

lemma scale_deriv {u : ℝ} (hu : 0 < cos u) : HasDerivAt scale (-sin u) u :=
  (Real.hasDerivAt_cos _).congr_of_eventuallyEq (scale_near hu)

lemma half_deriv {u : ℝ} (hu : 0 < cos u) {F : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt F (2 * D) u) :
    HasDerivAt (fun t => scale t ^ 2 * F t) (2 * (-sin u * cos u * F u + cos u ^ 2 * D)) u := by
  refine (((scale_deriv hu).pow 2).fun_mul hf).congr_deriv ?_
  norm_num [scale_eq hu]
  ring

namespace Wave

variable (W : Wave)

def rate := W.b * W.k / 2

def Lp (u : ℝ) := -sin u * cos u * W.P u + cos u ^ 2 * (-W.rate * sin (W.k * u))
def Lq (u : ℝ) := -sin u * cos u * W.Q u + cos u ^ 2 * (W.rate * cos (W.k * u))
def Lr (u : ℝ) := -sin u * cos u * W.R u + cos u ^ 2 * (W.rate * sin (W.k * u))

def L (u : ℝ) := transverse (W.Lp u) (W.Lq u) (W.Lq u) (W.Lr u)

lemma P_deriv (u : ℝ) :
    HasDerivAt W.P (2 * (-W.rate * sin (W.k * u))) u := by
  refine (((((hasDerivAt_id' u).const_mul W.k).cos).const_mul W.b).const_add W.a).congr_deriv ?_
  unfold rate
  ring

lemma Q_deriv (u : ℝ) :
    HasDerivAt W.Q (2 * (W.rate * cos (W.k * u))) u := by
  refine ((((hasDerivAt_id' u).const_mul W.k).sin).const_mul W.b).congr_deriv ?_
  unfold rate
  ring

lemma R_deriv (u : ℝ) :
    HasDerivAt W.R (2 * (W.rate * sin (W.k * u))) u := by
  refine (((((hasDerivAt_id' u).const_mul W.k).cos).const_mul W.b).const_sub W.a).congr_deriv ?_
  unfold rate
  ring


lemma field_deriv {u : ℝ} (hu : 0 < cos u) (i j : Ix) :
    HasDerivAt (fun t => W.field t i j) (2 * W.L u i j) u := by
  have hp := half_deriv hu (W.P_deriv u)
  have hq := half_deriv hu (W.Q_deriv u)
  have hr := half_deriv hu (W.R_deriv u)
  fin_cases i <;> fin_cases j <;>
    norm_num [field,block,L,transverse] <;>
    first | exact hp | exact hq | exact hr | exact hasDerivAt_const _ _

theorem gradient {x : Pt} (hx : 0 < cos (phase x)) (a i j : Ix) :
    dgF (chart W.metric) x a i j = 2 * W.L (phase x) i j * n a := by
  simp only [dgF,Matrix.of_apply,W.chart_eq]
  exact pdv_phase (W.field_deriv hx i j) a

lemma L_smooth (i j : Ix) : Smooth (fun u => W.L u i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [L,transverse,Lp,Lq,Lr,P,Q,R,Smooth] <;> fun_prop

lemma field_smooth {u : ℝ} (hu : 0 < cos u) (i j : Ix) :
    ContDiffAt ℝ ∞ (fun t => W.field t i j) u := by
  have hs : ContDiffAt ℝ ∞ scale u := contDiff_cos.contDiffAt.congr_of_eventuallyEq (scale_near hu)
  fin_cases i <;> fin_cases j <;>
    norm_num [field,block,P,Q,R] <;> fun_prop

theorem regular (i j : Ix) : ContDiffOn ℝ ∞ (fun x => (W.metric x).mat i j) dom := by
  intro x hx
  have hp : ContDiff ℝ ∞ (fun y => phase (coord 4 y)) := by unfold phase; fun_prop
  simp only [W.mat_eq]
  exact ((W.field_smooth hx i j).comp x hp.contDiffAt).contDiffWithinAt

end Wave

end VacuumTransport.Microlocal.VacuumSequence.Rosen
