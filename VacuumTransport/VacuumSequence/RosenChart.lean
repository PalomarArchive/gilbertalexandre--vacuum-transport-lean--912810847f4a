module

public import VacuumTransport.VacuumSequence.RosenSequence

/-!
# A vacuum sequence with nonzero limit curvature

The real-power gradient hypothesis follows from a pointwise bound
uniform in frequency. The resulting `OpenChart` uses the actual
coordinate Ricci tensor and the rotating Rosen metrics.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


private lemma abs_three {x : ℝ} {k : ℕ} (h : |x - 1| ≤ 2 * (oscillation k).b) :
    |x| ≤ 3 := by
  rw [← sub_add_cancel x 1]
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [b_le k])

private lemma half_bound {u x y : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 1) :
    |-sin u * cos u * x + cos u ^ 2 * y| ≤ 4 := by
  have hsc : |-sin u * cos u| ≤ 1 := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)
  have hcc : |cos u ^ 2| ≤ 1 := by
    rw [sq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_cos_le_one _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (cos u ^ 2)]
  linarith [mul_le_of_le_one_left (abs_nonneg x) hsc,
    mul_le_of_le_one_left (abs_nonneg y) hcc]

lemma L_bound (k : ℕ) (u : ℝ) (i j : Ix) : |(oscillation k).L u i j| ≤ 4 := by
  have hp : |(oscillation k).Lp u| ≤ 4 := by
    rw [Wave.Lp,rate_one]
    exact half_bound (abs_three (P_bound k u)) (by simpa using abs_sin_le_one _)
  have hq : |(oscillation k).Lq u| ≤ 4 := by
    rw [Wave.Lq,rate_one]
    exact half_bound (by linarith [Q_bound k u,b_le k]) (by simpa using abs_cos_le_one _)
  have hr : |(oscillation k).Lr u| ≤ 4 := by
    rw [Wave.Lr,rate_one]
    exact half_bound (abs_three (R_bound k u)) (by simpa using abs_sin_le_one _)
  fin_cases i <;> fin_cases j <;> norm_num [Wave.L,transverse] <;> assumption

lemma gradient_bound (k : ℕ) {x : Pt} (hx : 0 < cos (phase x)) :
    arrAbs (dgF (chart (oscillation k).metric) x) ≤ 512 := by
  have he (a i j : Ix) : |dgF (chart (oscillation k).metric) x a i j| ≤ 8 := by
    rw [(oscillation k).gradient hx,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hn : |n a| ≤ 1 := by fin_cases a <;> norm_num [n]
    exact (mul_le_of_le_one_right (by positivity) hn).trans (by linarith [L_bound k (phase x) i j])
  calc
    _ ≤ ∑ _a : Ix, ∑ _i : Ix, ∑ _j : Ix, (8 : ℝ) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => he a i j
    _ = _ := by norm_num [Ix]

open scoped ENNReal

theorem gradient_power {p : ℝ} (hp : 0 ≤ p)
    {K : Set E} (hK : IsCompact K) (hs : K ⊆ dom) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
      (∫⁻ x in K, ENNReal.ofReal (arrAbs (dgF (chart (oscillation k).metric)
        (coord 4 x))) ^ p) ≤ L := by
  refine ⟨∫⁻ _x in K, ENNReal.ofReal 512 ^ p, ?_, fun k => ?_⟩
  · rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)
      hK.measure_lt_top.ne
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (gradient_bound k (hs hx))) hp

def sequence {p : ℝ} (hp : 3 < p) : OpenChart 4 p where
  dom := dom
  isOpen_dom := open_dom
  dim := le_rfl
  g := background.metric
  G k := (oscillation k).metric
  reg := background.regular
  regG k := (oscillation k).regular
  vacuum k _ hx := vacuum k hx
  local_uniform i j K _ _ := uniform i j K
  gradient _ hK hs := gradient_power (by linarith) hK hs

end VacuumTransport.Microlocal.VacuumSequence.Rosen
