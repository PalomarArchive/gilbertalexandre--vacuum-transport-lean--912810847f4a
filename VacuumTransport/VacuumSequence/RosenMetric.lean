module

public import VacuumTransport.VacuumSequence.RosenFrame

/-!
# The rotating polarization metric

Write `u = t - z`. Near `u = 0`, the common transverse scale is
`cos u`. The total metric field is defined everywhere by changing
this scale only at its zeros. All differentiations below are on the
open set where the cosine is positive.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


def phase (x : Pt) := x 0 - x 1

def dom : Set E := {x | 0 < cos (phase (coord 4 x))}

lemma open_dom : IsOpen dom := by
  unfold dom phase
  exact isOpen_lt continuous_const (by fun_prop)

lemma zero_mem_dom : (0 : E) ∈ dom := by simp [dom, phase]

def scale (u : ℝ) : ℝ := if cos u = 0 then 1 else cos u

lemma scale_ne (u : ℝ) : scale u ≠ 0 := by
  unfold scale
  split
  · exact one_ne_zero
  assumption

lemma scale_eq {u : ℝ} (h : 0 < cos u) : scale u = cos u := ite_eq_right h.ne'

lemma scale_near {u : ℝ} (h : 0 < cos u) : scale =ᶠ[𝓝 u] cos := by
  filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with v hv
  exact scale_eq hv

namespace Wave

variable (W : Wave)

def a := √(1 + W.b ^ 2)
def P (u : ℝ) := W.a + W.b * cos (W.k * u)
def Q (u : ℝ) := W.b * sin (W.k * u)
def R (u : ℝ) := W.a - W.b * cos (W.k * u)

lemma a_sq : W.a ^ 2 = 1 + W.b ^ 2 := Real.sq_sqrt (by positivity)

lemma a_pos : 0 < W.a := Real.sqrt_pos.mpr (by positivity)

lemma a_ge : 1 ≤ W.a := by nlinarith [W.a_sq,W.a_pos,sq_nonneg W.b]

lemma abs_lt_a : |W.b| < W.a := by
  nlinarith [W.a_sq,W.a_pos,sq_abs W.b,abs_nonneg W.b]

lemma P_pos (u : ℝ) : 0 < W.P u := by
  have h := neg_le_abs (W.b * cos (W.k * u))
  rw [abs_mul] at h
  have hs := mul_le_of_le_one_right (abs_nonneg W.b) (abs_cos_le_one (W.k * u))
  unfold P
  linarith [W.abs_lt_a]

lemma det_one (u : ℝ) : W.P u * W.R u - W.Q u ^ 2 = 1 := by
  unfold P Q R
  linear_combination W.a_sq - W.b ^ 2 * Real.sin_sq_add_cos_sq (W.k * u)

def frame (u : ℝ) : Mat 4 := triangular (scale u) (√(W.P u)) (W.Q u)

lemma frame_det (u : ℝ) : (W.frame u).det = scale u ^ 2 :=
  triangular_det _ _ _ (Real.sqrt_pos.mpr (W.P_pos u)).ne'

lemma frame_det_ne (u : ℝ) : (W.frame u).det ≠ 0 := by
  rw [W.frame_det]
  exact pow_ne_zero _ (scale_ne u)

def metric (x : E) : LorentzMetric 4 :=
  LorentzMetric.ofFrame (W.frame (phase (coord 4 x))) (W.frame_det_ne _)

def field (u : ℝ) : Mat 4 :=
  block (scale u ^ 2 * W.P u) (scale u ^ 2 * W.Q u) (scale u ^ 2 * W.R u)

theorem chart_eq (x : Pt) : chart W.metric x = W.field (phase x) :=
  triangular_metric _ _ _ _ (W.P_pos _) (W.det_one _)

theorem mat_eq (x : E) : (W.metric x).mat = W.field (phase (coord 4 x)) :=
  W.chart_eq _

theorem inverse (x : Pt) :
    GF (chart W.metric) x =
      block (W.R (phase x) / scale (phase x) ^ 2) (-W.Q (phase x) / scale (phase x) ^ 2)
        (W.P (phase x) / scale (phase x) ^ 2) := by
  rw [GF, W.chart_eq]
  exact block_inverse _ _ _ _ (scale_ne _) (W.det_one _)

end Wave

end VacuumTransport.Microlocal.VacuumSequence.Rosen
