module

public import VacuumTransport.VacuumSequence.ChartDilation
public import VacuumTransport.VacuumSequence.ChartEnergy

/-!
# Global vacuum families agreeing locally on any open chart

Coordinatewise compression into a box inside the chart is the identity
on an inner box. Pullback preserves the full Lorentz frames there,
for both the limiting field and the whole sequence. This constructs
the global family used by the Fourier analysis.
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


lemma squeeze_deriv_one {R c t : ℝ} (hR : 0 < R) (h : |t - c| < step R) :
    deriv (squeeze R c) t = 1 := by
  have hn : squeeze R c =ᶠ[𝓝 t] id := by
    have hf : Continuous (fun z : ℝ => |z - c|) := (continuous_id.sub continuous_const).abs
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h] with z hz
    exact squeeze_eq hR hz
  rw [hn.deriv_eq, deriv_id]

/-- Compress each coordinate around the corresponding coordinate of the centre. -/
def boxAxes (x : E) {R : ℝ} (hR : 0 < R) : Axes m where
  fn i := squeeze R (coord m x i)
  smooth i := squeeze_smooth hR (coord m x i)
  positive i := squeeze_deriv_pos hR (coord m x i)

lemma boxAxes_mem (x y : E) {R : ℝ} (hR : 0 < R) :
    coord m ((boxAxes x hR).point y) ∈ ball (coord m x) R := by
  rw [Axes.point_coord, mem_ball, dist_pi_lt_iff hR]
  intro i
  rw [Real.dist_eq]
  exact squeeze_lt hR _ _

lemma boxAxes_metric [NeZero m] (x : E) {R : ℝ} (hR : 0 < R) (g : E → LorentzMetric m) :
    EqOn ((boxAxes x hR).metric g) g ((coord m) ⁻¹' ball (coord m x) (step R)) := by
  intro y hy
  have h : ∀ i, |coord m y i - coord m x i| < step R := by
    simpa only [mem_preimage, mem_ball, dist_pi_lt_iff (step_pos hR), Real.dist_eq] using hy
  refine (boxAxes x hR).metric_eq g y ?_ (fun i => squeeze_deriv_one hR (h i))
  apply (coord m).injective
  rw [Axes.point_coord]
  exact funext fun i => squeeze_eq hR (h i)

end Compression

open Compression

variable {m : ℕ} [NeZero m] {p : ℝ}

/-- Any point of an arbitrary open vacuum chart has a neighbourhood on which
the given metrics and limit agree with a single global family satisfying the
same gradient exponent. No regularity outside the chart is used. -/
theorem OpenChart.local_family (S : OpenChart m p) (hp : 3 < p)
    {x : Rm m} (hx : x ∈ S.dom) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ U ⊆ S.dom ∧
      ∃ F : Family m, F.EnergyBound p ∧ EqOn F.g S.g U ∧ ∀ k, EqOn (F.G k) (S.G k) U := by
  have hnb : (coord m).symm ⁻¹' S.dom ∈ 𝓝 (coord m x) :=
    (S.isOpen_dom.preimage (coord m).symm.continuous).mem_nhds (by simpa using hx)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hnb
  let A := boxAxes x hR
  have hA : ∀ y, A.point y ∈ S.dom := by
    intro y
    have h := hsub (boxAxes_mem x y hR)
    simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using h
  let U := S.dom ∩ (coord m) ⁻¹' ball (coord m x) (step R)
  have hU : IsOpen U := S.isOpen_dom.inter (isOpen_ball.preimage (coord m).continuous)
  have hxU : x ∈ U := ⟨hx, mem_ball_self (step_pos hR)⟩
  obtain ⟨F,hF,hg,hG⟩ :=
    (A.rechart S hA (show 1 ≤ p by linarith)).global_family hp rfl
  refine ⟨U, hU.mem_nhds hxU, hU, inter_subset_left, F, hF, ?_, fun k => ?_⟩
  · rw [hg]
    exact (boxAxes_metric x hR S.g).mono inter_subset_right
  · rw [hG]
    exact (boxAxes_metric x hR (S.G k)).mono inter_subset_right

end VacuumTransport.Microlocal.VacuumSequence
