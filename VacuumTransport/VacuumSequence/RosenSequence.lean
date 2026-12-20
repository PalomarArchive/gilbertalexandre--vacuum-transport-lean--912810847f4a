module

public import VacuumTransport.VacuumSequence.RosenRicci

/-!
# Uniform estimates and the nonvacuum limit

The oscillation amplitude is `1/(k+1)` and the frequency is
`2(k+1)`. Every metric has zero Ricci curvature in the chart. The
limit retains a nonzero null Ricci tensor. The first derivatives
are bounded uniformly even in the pointwise norm.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


def background : Wave := ⟨0,0⟩

def oscillation (k : ℕ) : Wave := ⟨1 / ((k : ℝ) + 1), 2 * ((k : ℝ) + 1)⟩

variable (k : ℕ)

lemma b_pos : 0 < (oscillation k).b := by unfold oscillation; dsimp; positivity

lemma b_le : (oscillation k).b ≤ 1 :=
  by
    change 1 / ((k : ℝ) + 1) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    simp

lemma rate_one : (oscillation k).rate = 1 := by
  simp only [Wave.rate,oscillation]
  field_simp

lemma background_rate : background.rate = 0 := by norm_num [background,Wave.rate]

theorem vacuum {x : Pt} (hx : 0 < cos (phase x)) (i j : Ix) :
    RicF (chart (oscillation k).metric) x i j = 0 := by
  rw [(oscillation k).ricci hx,rate_one]
  ring

theorem background_ricci {x : Pt} (hx : 0 < cos (phase x)) (i j : Ix) :
    RicF (chart background.metric) x i j = 2 * n i * n j := by
  rw [background.ricci hx, background_rate]
  ring

lemma a_sub_one : |(oscillation k).a - 1| ≤ (oscillation k).b := by
  have ha := (oscillation k).a_ge
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  nlinarith [(oscillation k).a_sq, b_pos k]

lemma b_mul_abs {v : ℝ} (h : |v| ≤ 1) :
    |(oscillation k).b * v| ≤ (oscillation k).b := by
  rw [abs_mul,abs_of_pos (b_pos k)]
  exact mul_le_of_le_one_right (b_pos k).le h

lemma P_bound (u : ℝ) : |(oscillation k).P u - 1| ≤ 2 * (oscillation k).b := by
  unfold Wave.P
  rw [add_sub_right_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (a_sub_one k) (b_mul_abs k (abs_cos_le_one _)))

lemma R_bound (u : ℝ) : |(oscillation k).R u - 1| ≤ 2 * (oscillation k).b := by
  unfold Wave.R
  rw [sub_right_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (a_sub_one k) (b_mul_abs k (abs_cos_le_one _)))

lemma Q_bound (u : ℝ) : |(oscillation k).Q u| ≤ 2 * (oscillation k).b :=
  (b_mul_abs k (abs_sin_le_one _)).trans (by linarith [b_pos k])

lemma scale_sq_le (u : ℝ) : scale u ^ 2 ≤ 1 := by
  unfold scale
  split
  · norm_num
  nlinarith [Real.sin_sq_add_cos_sq u,sq_nonneg (sin u)]

lemma entry_bound (u : ℝ) (i j : Ix) :
    |background.field u i j - (oscillation k).field u i j| ≤ 2 * (oscillation k).b := by
  have hp : |scale u ^ 2 - scale u ^ 2 * (oscillation k).P u| ≤ 2 * (oscillation k).b := by
    rw [show scale u ^ 2 - scale u ^ 2 * (oscillation k).P u =
      scale u ^ 2 * (1 - (oscillation k).P u) by ring]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_sq_le u)).trans (P_bound k u)
  have hr : |scale u ^ 2 - scale u ^ 2 * (oscillation k).R u| ≤ 2 * (oscillation k).b := by
    rw [show scale u ^ 2 - scale u ^ 2 * (oscillation k).R u =
      scale u ^ 2 * (1 - (oscillation k).R u) by ring]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_sq_le u)).trans (R_bound k u)
  have hq : scale u ^ 2 * |(oscillation k).Q u| ≤ 2 * (oscillation k).b := by
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_sq_le u)).trans (Q_bound k u)
  have hbg : background.field u = block (scale u ^ 2) 0 (scale u ^ 2) := by
    simp [background, Wave.field, Wave.P, Wave.Q, Wave.R, Wave.a]
  have ho : (oscillation k).field u = block (scale u ^ 2 * (oscillation k).P u)
      (scale u ^ 2 * (oscillation k).Q u) (scale u ^ 2 * (oscillation k).R u) := rfl
  rw [hbg,ho]
  have hb := (b_pos k).le
  fin_cases i <;> fin_cases j <;> norm_num [block] <;>
    first | exact hp | exact hq | exact hr | positivity

theorem uniform (i j : Ix) (K : Set E) :
    TendstoUniformlyOn (fun k x => ((oscillation k).metric x).mat i j)
      (fun x => (background.metric x).mat i j) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun k => 2 * (oscillation k).b) atTop (𝓝 (0 : ℝ)) := by
    have hb : Tendsto (fun k => (oscillation k).b) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using hb.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk x _
  rw [Real.dist_eq,Wave.mat_eq, Wave.mat_eq]
  exact (entry_bound k _ i j).trans_lt hk


end VacuumTransport.Microlocal.VacuumSequence.Rosen
