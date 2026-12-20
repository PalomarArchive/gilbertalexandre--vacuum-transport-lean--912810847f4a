module

public import VacuumTransport.VacuumSequence.ChartUniform
public import VacuumTransport.VacuumSequence.GlobalChart

/-!
# Local gradient bounds for the compressed vacuum sequence

On each compact set the new derivative is bounded by a constant
plus a constant times the old derivative at the image point.
The Jacobian inequality transfers the full exponent, with no loss.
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


variable [NeZero m] {p : ℝ}

namespace Axes

variable (A : Axes m) (S : OpenChart m p) (hA : ∀ x, A.point x ∈ S.dom)


omit [NeZero m] in
private lemma coeff_bound {K : Set E} (hK : IsCompact K) {f : Fin m → V → ℝ}
    (hf : ∀ i, Smooth (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, |f i (coord m x)| ≤ C := by
  choose B hB using fun i => hK.exists_bound_of_continuousOn
    ((hf i).continuous.comp (coord m).continuous).continuousOn
  obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun x hx i => ?_⟩
  have h := hB i x hx
  rw [Function.comp_apply, Real.norm_eq_abs] at h
  exact h.trans ((hC ⟨i,rfl⟩).trans (le_max_right _ _))

omit [NeZero m] in
lemma pull_dg_bound {g : Field m} {x : V} (hg : RegAt g (A.map x))
    {J U B : ℝ} (hJ : 0 ≤ J) (hU : 0 ≤ U)
    (hj : ∀ i, |A.slope i x| ≤ J) (hu : ∀ i, |A.tilt i x| ≤ U)
    (hb : ∀ i j, |g (A.map x) i j| ≤ B) (a i j : Fin m) :
    |dgF (A.pull g) x a i j| ≤ J ^ 2 * ((U + U) * B) +
      J ^ 3 * |dgF g (A.map x) a i j| := by
  have ht (v : Fin m) : |if a = v then A.tilt v x else 0| ≤ U := by
    split
    · exact hu v
    · simpa using hU
  have hp : |A.pair i j x| ≤ J ^ 2 := by
    rw [pair, abs_mul, sq]
    exact mul_le_mul (hj i) (hj j) (abs_nonneg _) hJ
  rw [A.pull_dg hg, abs_mul]
  calc
    _ ≤ J ^ 2 * (J * |dgF g (A.map x) a i j| + (U + U) * B) := by
      apply mul_le_mul hp _ (abs_nonneg _) (sq_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hj a) (abs_nonneg _))
        (mul_le_mul ((abs_add_le _ _).trans (add_le_add (ht i) (ht j))) (hb i j)
          (abs_nonneg _) (add_nonneg hU hU))
    _ = _ := by ring

include hA

lemma metric_derivative_bound {K : Set E} (hK : IsCompact K) :
    ∃ C D : ℝ, 0 ≤ D ∧ ∀ k x, x ∈ K →
      arrAbs (dgF (chart (A.metric (S.G k))) (coord m x)) ≤ C +
        D * arrAbs (dgF (chart (S.G k)) (coord m (A.point x))) := by
  obtain ⟨B,_,hb⟩ := S.uniform_bound (hK.image A.point_smooth.continuous) (A.image_subset S hA K)
  obtain ⟨J,hJ,hj⟩ := coeff_bound hK A.slope_smooth
  obtain ⟨U,hU,hu⟩ := coeff_bound hK A.tilt_smooth
  refine ⟨∑ _a : Fin m, ∑ _i : Fin m, ∑ _j : Fin m, J ^ 2 * ((U + U) * B),
    J ^ 3, by positivity, fun k x hx => ?_⟩
  have hb' (i j : Fin m) : |chart (S.G k) (A.map (coord m x)) i j| ≤ B := by
    rw [← A.point_coord, chart_pull]
    exact hb k _ ⟨x,hx,rfl⟩ i j
  rw [A.chart_metric, A.point_coord]
  simp only [arrAbs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    A.pull_dg_bound (A.reg_image S hA (S.regG k) (coord m x)) hJ hU (hj x hx) (hu x hx) hb' a i j

/-- Transfer the metric gradient estimate at the original exponent. -/
theorem metric_gradient (hp : 1 ≤ p) {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k, (∫⁻ x in K, ENNReal.ofReal
      (arrAbs (dgF (chart (A.metric (S.G k))) (coord m x))) ^ p) ≤ L := by
  have h0 := zero_le_one.trans hp
  obtain ⟨B,hB,hb⟩ := S.gradient _ (hK.image A.point_smooth.continuous) (A.image_subset S hA K)
  obtain ⟨J,hJ,hj⟩ := A.lintegral_point hK
  obtain ⟨C,D,hD,hd⟩ := A.metric_derivative_bound S hA hK
  let X := ENNReal.ofReal C ^ p
  let Y := ENNReal.ofReal D ^ p
  let T : ℝ≥0∞ := 2 ^ (p - 1)
  have hX : X ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h0 ENNReal.ofReal_ne_top
  have hY : Y ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h0 ENNReal.ofReal_ne_top
  have hT : T ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by finiteness)
  refine ⟨T * (X * volume K + Y * (J * B)), ENNReal.mul_ne_top hT
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hX hK.measure_lt_top.ne,
      ENNReal.mul_ne_top hY (ENNReal.mul_ne_top hJ hB)⟩), fun k => ?_⟩
  let w := fun z => ENNReal.ofReal (arrAbs (dgF (chart (S.G k)) (coord m z))) ^ p
  calc
    _ ≤ ∫⁻ x in K, T * (X + Y * w (A.point x)) := by
      refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
      have h := (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal (hd k x hx)).trans
        ENNReal.ofReal_add_le) h0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
      rw [ENNReal.ofReal_mul hD, ENNReal.mul_rpow_of_nonneg _ _ h0] at h
      exact h
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ hT, lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ hY]
      have h := (hj w).trans (mul_le_mul_right (hb k) J)
      exact mul_le_mul_right (add_le_add_right (mul_le_mul_right h Y) _) T

/-- The open-chart hypotheses transported to all of Euclidean space. -/
def rechart (hp : 1 ≤ p) : OpenChart m p where
  dom := univ
  isOpen_dom := isOpen_univ
  dim := S.dim
  g := A.metric S.g
  G k := A.metric (S.G k)
  reg i j := (A.metric_regular S hA S.reg i j).contDiffOn
  regG k i j := (A.metric_regular S hA (S.regG k) i j).contDiffOn
  vacuum k x _ := A.metric_vacuum S hA k x
  local_uniform i j _ hK _ := A.metric_uniform S hA i j hK
  gradient _ hK _ := A.metric_gradient S hA hp hK

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
