module

public import VacuumTransport.VacuumSequence.RosenGlobal

/-!
# Finite positive mass on the full chart

The derivative of the chart compression has operator norm at most one.
The original measures on both null directions charge every open set
on the corresponding ray in the cube. The transported measure has
finite total mass and charges every neighborhood of either image.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


open Compression Atlas Gluing
open scoped ENNReal

lemma slope_le (x : E) (i : Ix) : axes.slope i (coord 4 x) ≤ 1 := by
  rw [slope,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (4*x i)]

lemma change_A (z : Xs 4) (i : Ix) :
    change.A z i = axes.slope i (coord 4 (change.e.symm z.1)) * (z.2 : E) i := by
  rw [change.A_apply]
  simp [change_J,Axes.jac,Matrix.diagonal_apply,ite_mul]

lemma change_r_le (z : Xs 4) : change.r z ≤ 1 := by
  have hn : ∑ i, (z.2 : E) i * (z.2 : E) i = 1 := by
    have h := real_inner_self_eq_norm_sq (z.2 : E)
    rw [PiLp.inner_apply,mem_sphere_zero_iff_norm.mp z.2.property,one_pow] at h
    simpa only [RCLike.inner_apply,conj_trivial] using h
  rw [change.r_eq,← hn]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [change_A]
  have h := axes.slope_pos i (coord 4 (change.e.symm z.1))
  have hu := slope_le (change.e.symm z.1) i
  rw [← sq,← sq,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

theorem full_finite : fullMeasure univ < ⊤ := by
  rw [fullMeasure,Transition.transported,Measure.map_apply change.measurable_move
    MeasurableSet.univ,preimage_univ,Transition.weighted,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (change_r_le z)) ?_
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_one,one_mul]
  exact lt_of_le_of_lt (Measure.restrict_le_self (μ := pairedMeasure) (s := above dom) _) <|
    lt_of_le_of_lt (measure_mono (preimage_mono cube_subset)) (paired_finite closedCube_compact)

lemma beam_support {x : E} (hx : x ∈ dom) (w : Sph 4) :
    (x,w) ∈ (beam w).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hu ho
  have hs := (continuous_ray w).measurable ho.measurableSet
  have hm : Measurable (fun y : Pt => ENNReal.ofReal (density y)) :=
    ENNReal.measurable_ofReal.comp continuous_density.measurable
  rw [beam,Measure.map_apply (continuous_ray w).measurable ho.measurableSet,
    withDensity_apply _ hs,
    lintegral_pos_iff_support hm,Measure.restrict_apply' hs]
  let V := {y : Pt | 0 < density y} ∩ ray w ⁻¹' U
  have hv : IsOpen V := (isOpen_lt continuous_const continuous_density).inter
    (ho.preimage (continuous_ray w))
  have hy : coord 4 x ∈ V := by
    constructor
    · change 0 < cos (phase (coord 4 x)) at hx
      exact mul_pos (by norm_num : 0 < (2:ℝ)) (sq_pos_of_pos hx)
    simpa [ray] using hu
  refine lt_of_lt_of_le (hv.measure_pos volume ⟨_,hy⟩) ?_
  exact measure_mono fun y h => ⟨(ENNReal.ofReal_pos.mpr h.1).ne', h.2⟩

lemma pairedMeasure_support {x : E} (hx : x ∈ dom) {w : Sph 4} (hw : w = pole ∨ w = opposite) :
    (x,w) ∈ pairedMeasure.support := by
  rw [pairedMeasure,Measure.support_add]
  rcases hw with rfl | rfl
  · exact Or.inl (beam_support hx _)
  exact Or.inr (beam_support hx _)

lemma weighted_support {x : E} (hx : x ∈ cube) {w : Sph 4} (hw : w = pole ∨ w = opposite) :
    (x,w) ∈ (change.weighted explicitMeasure).support := by
  refine (withDensity_absolutelyContinuous' (change.r_measurable explicitMeasure)
    ?_).support_mono ?_
  · filter_upwards [ae_restrict_mem (measurable_above change.e.open_target.measurableSet)]
      with z hz
    exact (ENNReal.ofReal_pos.mpr (change.r_pos hz)).ne'
  have hx' := closedCube_subset (cube_subset hx)
  refine Measure.interior_inter_support ⟨?_,Measure.interior_inter_support
    ⟨?_,pairedMeasure_support hx' hw⟩⟩
  · rw [mem_interior_iff_mem_nhds]
    exact (change.e.open_target.preimage continuous_fst).mem_nhds
      (show (x,w) ∈ above change.e.target from hx)
  rw [mem_interior_iff_mem_nhds]
  exact (open_dom.preimage continuous_fst).mem_nhds (show (x,w) ∈ above dom from hx')

lemma full_support {x : E} (hx : x ∈ cube) {w : Sph 4} (hw : w = pole ∨ w = opposite) :
    change.move (x,w) ∈ fullMeasure.support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hu ho
  rw [fullMeasure,Transition.transported,Measure.map_apply change.measurable_move
    ho.measurableSet]
  have hc : ContinuousAt change.move (x,w) :=
    change.move_continuous.continuousAt
      ((change.e.open_target.preimage continuous_fst).mem_nhds hx)
  exact (Measure.mem_support_iff_forall _).mp (weighted_support hx hw) _
    (hc.preimage_mem_nhds (ho.mem_nhds hu))

theorem full_open_positive {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < fullMeasure (Prod.fst ⁻¹' U) := by
  obtain ⟨y,hy⟩ := hne
  have hs := full_support (axes_cube y) (Or.inl rfl)
  rw [Measure.support_eq_forall_isOpen] at hs
  refine hs _ ?_ (hU.preimage continuous_fst)
  rw [change.move_eq (show (axes.point y,pole).1 ∈ change.e.target from axes_cube y)]
  change expand (axes.point y) ∈ U
  rwa [expand_axes]

theorem full_positive : 0 < fullMeasure univ :=
  Measure.measure_univ_pos.mpr (Measure.nonempty_support_iff.mp
    ⟨_,full_support cube_zero (Or.inl rfl)⟩)

theorem global_backreaction {p : ℝ} (hp : 3 < p) :
    ∃ (S : OpenChart 4 p) (r : Selection) (μ : Measure (Xs 4)),
      S.dom = Set.univ ∧ S.EinsteinVlasov r μ ∧ 0 < μ Set.univ ∧
      μ Set.univ < ⊤ ∧ RicF (chart S.g) 0 0 0 = 2 := by
  obtain ⟨r,_,h⟩ := full_solution hp
  exact ⟨fullSequence hp,r,fullMeasure,rfl,h,full_positive,full_finite,full_ricci_origin hp⟩

end VacuumTransport.Microlocal.VacuumSequence.Rosen
