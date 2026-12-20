module

public import VacuumTransport.VacuumSequence.RosenGlobalMass

/-!
# Direction support and uniqueness of the global Rosen defect

Every choice of a subsequence realizing a local matrix-defect trace yields
the same physical measure. The support in each fiber is the pair obtained
by normalized cotangent transport. These directions depend on position.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


open Compression Atlas Gluing
open scoped ENNReal

theorem full_measure_eq {p : ℝ} {hp : 3 < p} {r : Selection} {μ : Measure (Xs 4)}
    (h : (fullSequence hp).Associated r μ) : μ = fullMeasure := by
  obtain ⟨s,ν,hν⟩ := (sequence hp).extract (fun _ hx => (sequence hp).local_family hp hx) r
  have he := (compatible hp (r.after s)).measure_eq hν.associated
    (h.refine (r.after_refines s))
  have hu : above change.e.source = (univ : Set (Xs 4)) := by
    change Prod.fst ⁻¹' (univ : Set E) = univ
    exact preimage_univ
  rw [hu,Measure.restrict_univ,measure_eq (hν.einsteinVlasov hp)] at he
  exact he

def direction (w : Sph 4) (y : E) : Sph 4 :=
  (change.move (axes.point y,w)).2

lemma moved (w : Sph 4) (y : E) :
    change.move (axes.point y,w) = (y,direction w y) := by
  refine Prod.ext ?_ rfl
  rw [change.move_eq (show (axes.point y,w).1 ∈ change.e.target from axes_cube y)]
  exact expand_axes y

lemma continuous_direction (w : Sph 4) : Continuous (direction w) := by
  exact continuous_snd.comp (change.move_continuous.comp_continuous
    (axes.point_smooth.continuous.prodMk continuous_const) (fun y => axes_cube y))

def directions : Set (Xs 4) :=
  {z | z.2 = direction pole z.1 ∨ z.2 = direction opposite z.1}

lemma closed_directions : IsClosed directions :=
  (isClosed_eq continuous_snd ((continuous_direction pole).comp continuous_fst)).union
    (isClosed_eq continuous_snd ((continuous_direction opposite).comp continuous_fst))

lemma ae_directions : ∀ᵐ z ∂fullMeasure, z ∈ directions := by
  obtain ⟨_,_,h⟩ := explicit_solution (by norm_num : (3:ℝ) < 4)
  refine (ae_map_iff (change.move_measurable explicitMeasure) closed_directions.measurableSet).mpr ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (measurable_above change.e.open_target.measurableSet),
    ae_restrict_of_ae (ae_direction h)] with z hz hw
  have hu : axes.point (expand z.1) = z.1 := axes_expand hz
  have he : change.move z = (expand z.1, direction z.2 (expand z.1)) := by
    rw [← moved,hu]
  rw [he]
  change direction z.2 _ = _ ∨ direction z.2 _ = _
  rcases hw.2 with h | h
  · exact Or.inl (by rw [h])
  exact Or.inr (by rw [h])

theorem full_support_eq : fullMeasure.support = directions := by
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed closed_directions
    ae_directions) ?_
  rintro ⟨x,w⟩ (h | h)
  · change w = direction pole x at h
    rw [h,← moved]
    exact full_support (axes_cube x) (Or.inl rfl)
  change w = direction opposite x at h
  rw [h,← moved]
  exact full_support (axes_cube x) (Or.inr rfl)

lemma direction_apply (y : E) (w : Sph 4) (i : Ix) :
    (direction w y : E) i = ‖change.A (axes.point y,w)‖⁻¹ *
      (axes.slope i (coord 4 y) * (w : E) i) := by
  rw [direction,change.move_eq (show (axes.point y,w).1 ∈ change.e.target from axes_cube y)]
  change change.n (axes.point y,w) i = _
  rw [Transition.n,PiLp.smul_apply,smul_eq_mul,change_A]
  change _ * (axes.slope i (coord 4 (expand (axes.point y))) * _) = _
  rw [expand_axes]

lemma direction_factor_pos (y : E) (w : Sph 4) :
    0 < ‖change.A (axes.point y,w)‖⁻¹ :=
  inv_pos.mpr (norm_pos_iff.mpr (change.A_ne (z := (axes.point y,w)) (axes_cube y)))

lemma direction_time_pos (y : E) : 0 < (direction pole y : E) 0 := by
  rw [direction_apply]
  refine mul_pos (direction_factor_pos _ _) (mul_pos (axes.slope_pos _ _) ?_)
  change 0 < normal 0
  rw [normal_apply]
  norm_num [n]

lemma direction_opposite (y : E) :
    (direction opposite y : E) = -(direction pole y : E) := by
  have h : change.A (axes.point y,opposite) = -change.A (axes.point y,pole) := by
    ext i
    rw [PiLp.neg_apply,change_A,change_A]
    simp [opposite,pole]
  ext i
  rw [direction_apply,PiLp.neg_apply,direction_apply,h,norm_neg]
  simp [opposite,pole]

lemma direction_ratio (y : E) :
    (direction pole y : E) 1 / (direction pole y : E) 0 =
      -(1 + (4*y 0)^2) / (1 + (4*y 1)^2) := by
  rw [direction_apply,direction_apply,mul_div_mul_left _ _ (direction_factor_pos _ _).ne',
    slope,slope]
  change _ * normal 1 / (_ * normal 0) = _
  norm_num [normal_apply,n]
  field_simp
  ring

end VacuumTransport.Microlocal.VacuumSequence.Rosen
