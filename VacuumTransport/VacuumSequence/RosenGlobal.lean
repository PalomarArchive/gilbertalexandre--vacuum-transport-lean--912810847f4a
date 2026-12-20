module

public import VacuumTransport.VacuumSequence.RosenTransition
public import VacuumTransport.Atlas.MeasureCocycle

/-!
# The rotating vacuum sequence on all of Euclidean space

Pulling the sequence back by the nonlinear transition removes the
chart boundary. The common selection and the covariance of the
defect identify the actual global physical measure.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


open Compression Atlas Gluing

variable {p : ℝ}

def fullSequence (hp : 3 < p) : OpenChart 4 p :=
  axes.rechart (sequence hp) axes_dom (by linarith)

theorem compatible (hp : 3 < p) (r : Selection) :
    change.Compatible (sequence hp) (fullSequence hp) r := by
  refine ⟨cube_subset.trans closedCube_subset,subset_rfl,Eventually.of_forall fun k => ?_⟩
  intro y _
  rw [change_J]
  exact LorentzMetric.pullback_mat _ _ (axes.jac_det_ne (coord 4 y))

theorem full_ricci (hp : 3 < p) (x : Pt) (i j : Ix) :
    RicF (chart (fullSequence hp).g) x i j =
      axes.pair i j x * (2 * n i * n j) := by
  change RicF (chart (axes.metric (sequence hp).g)) x i j = _
  rw [axes.chart_metric, axes.pull_ricci (axes.reg_image (sequence hp) axes_dom (sequence hp).reg)
    (chart_symm _) (chart_det _)]
  have hx : 0 < cos (phase (axes.map x)) := by
    have h := axes_dom ((coord 4).symm x)
    change 0 < cos (phase (coord 4 (axes.point ((coord 4).symm x)))) at h
    simpa only [axes.point_coord, ContinuousLinearEquiv.apply_symm_apply] using h
  exact congrArg (_ * ·) (background_ricci hx i j)

theorem full_ricci_origin (hp : 3 < p) :
    RicF (chart (fullSequence hp).g) 0 0 0 = 2 := by
  rw [full_ricci hp,Axes.pair]
  have he : axes.slope 0 0 = 1 := by
    change deriv axis 0 = 1
    rw [axis_deriv]
    norm_num
  rw [he]
  norm_num [n]

def fullMeasure := change.transported explicitMeasure

theorem full_solution (hp : 3 < p) :
    ∃ r : Selection, (sequence hp).EinsteinVlasov r explicitMeasure ∧
      (fullSequence hp).EinsteinVlasov r fullMeasure := by
  let A : ℕ → OpenChart 4 p := fun j => if j = 0 then sequence hp else fullSequence hp
  obtain ⟨r,μ,hμ⟩ := OpenChart.vacuum_transport_countable A hp
  have h₀ : (sequence hp).EinsteinVlasov r (μ 0) := hμ 0
  have h₁ : (fullSequence hp).EinsteinVlasov r (μ 1) := hμ 1
  have he := (compatible hp r).measure_eq h₀.associated h₁.associated
  have hu : above change.e.source = (univ : Set (Xs 4)) := by
    change Prod.fst ⁻¹' (univ : Set E) = univ
    exact preimage_univ
  rw [hu,Measure.restrict_univ,measure_eq h₀] at he
  exact ⟨r,measure_eq h₀ ▸ h₀,show (fullSequence hp).EinsteinVlasov r
    (change.transported explicitMeasure) from he ▸ h₁⟩

end VacuumTransport.Microlocal.VacuumSequence.Rosen
