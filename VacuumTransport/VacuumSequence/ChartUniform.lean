module

public import VacuumTransport.VacuumSequence.ChartRicci

/-!
# Transport of a smooth vacuum sequence through an open chart

A fixed smooth coordinate change maps compact sets to compact sets
in the original chart. The transformed fields are smooth and vacuum,
and their coefficients converge uniformly on each compact set.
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

include hA

lemma image_subset (K : Set E) : A.point '' K ⊆ S.dom :=
  Set.image_subset_iff.mpr (fun x _ => hA x)

lemma reg_image {g : E → LorentzMetric m}
    (hr : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).mat i j) S.dom) (x : V) :
    RegAt (chart g) (A.map x) := by
  have hx : (coord m).symm (A.map x) ∈ S.dom := by
    simpa only [point, ContinuousLinearEquiv.apply_symm_apply] using hA ((coord m).symm x)
  intro i j
  exact ((hr i j).contDiffAt (S.isOpen_dom.mem_nhds hx)).comp _
    (coord m).symm.contDiff.contDiffAt

lemma metric_regular {g : E → LorentzMetric m}
    (hr : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).mat i j) S.dom) (i j : Fin m) :
    Smooth (fun x => (A.metric g x).mat i j) := by
  have h : Reg (chart (A.metric g)) := by
    rw [A.chart_metric]
    exact A.pull_reg (A.reg_image S hA hr)
  simpa only [chart_pull] using h.pull i j

theorem metric_vacuum (k : ℕ) (x : E) (i j : Fin m) :
    RicF (chart (A.metric (S.G k))) (coord m x) i j = 0 := by
  rw [A.chart_metric, A.pull_ricci (A.reg_image S hA (S.regG k)) (chart_symm _) (chart_det _),
    ← A.point_coord, S.vacuum k _ (hA x), mul_zero]

theorem metric_uniform (i j : Fin m) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k x => (A.metric (S.G k) x).mat i j)
      (fun x => (A.metric S.g x).mat i j) atTop K := by
  have hU := S.local_uniform i j _ (hK.image A.point_smooth.continuous) (A.image_subset S hA K)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((A.pair_smooth i j).continuous.comp (coord m).continuous).continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let C := |B| + 1
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε/C) (div_pos hε hC)] with k hk x hx
  have hb : |A.pair i j (coord m x)| ≤ C := by
    have h := hB x hx
    rw [Function.comp_apply, Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have h := hk (A.point x) ⟨x,hx,rfl⟩
  rw [Real.dist_eq] at h
  rw [A.metric_mat, A.metric_mat, Real.dist_eq, ← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt ((lt_div_iff₀' hC).mp h)

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
