module

public import VacuumTransport.VacuumSequence.RosenAngular

/-!
# Explicit physical measure of the exact rotating vacuum sequence

Each of the two poles carries spatial density `2 cos²(t-z)`.
Equality holds as measures, so the formula determines every
extracted physical limit of this sequence.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


open Atlas.Transition Gluing

def ray (w : Sph 4) (x : Pt) : Xs 4 := ((coord 4).symm x,w)

def density (x : Pt) : ℝ := 2 * cos (phase x) ^ 2

def beam (w : Sph 4) : Measure (Xs 4) :=
  ((volume : Measure Pt).withDensity (fun x => ENNReal.ofReal (density x))).map (ray w)

def pairedMeasure : Measure (Xs 4) := beam pole + beam opposite

def explicitMeasure : Measure (Xs 4) := pairedMeasure.restrict (above dom)

lemma continuous_ray (w : Sph 4) : Continuous (ray w) :=
  (coord 4).symm.continuous.prodMk continuous_const

lemma continuous_density : Continuous density := by unfold density phase; fun_prop

lemma density_nonneg (x : Pt) : 0 ≤ density x := by unfold density; positivity

lemma density_le (x : Pt) : density x ≤ 2 := by
  unfold density
  nlinarith [Real.sin_sq_add_cos_sq (phase x),sq_nonneg (sin (phase x))]

lemma ray_preimage (w : Sph 4) (K : Set E) :
    ray w ⁻¹' (above K) = coord 4 '' K := by
  ext x
  constructor
  · intro hx
    exact ⟨_,show (coord 4).symm x ∈ K from hx,(coord 4).apply_symm_apply x⟩
  rintro ⟨y,hy,rfl⟩
  change (coord 4).symm (coord 4 y) ∈ K
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hy

lemma beam_finite (w : Sph 4) {K : Set E} (hK : IsCompact K) :
    beam w (above K) < ⊤ := by
  have hc := hK.image (coord 4).continuous
  rw [beam,Measure.map_apply (continuous_ray w).measurable (above_compact hK).measurableSet,
    ray_preimage,withDensity_apply _ hc.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (density_le x)) ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

lemma paired_finite {K : Set E} (hK : IsCompact K) : pairedMeasure (above K) < ⊤ := by
  rw [pairedMeasure,add_apply]
  exact ENNReal.add_lt_top.mpr ⟨beam_finite _ hK, beam_finite _ hK⟩

lemma beam_integral (w : Sph 4) {F : Xs 4 → ℝ} {K : Set E} (hK : IsCompact K)
    (hf : Continuous F) (hc : ∀ z : Xs 4, z.1 ∉ K → F z = 0) :
    Integrable F (beam w) ∧
    Integrable (fun x : Pt => density x * F (ray w x)) ∧
    (∫ z, F z ∂beam w) = ∫ x : Pt, density x * F (ray w x) := by
  refine ⟨integrable_of_position hK (beam_finite _ hK) hf hc, ?_, ?_⟩
  · have ht := hK.image (coord 4).continuous
    have hi : IntegrableOn (fun x : Pt => density x * F (ray w x)) (coord 4 '' K) :=
      (continuous_density.mul (hf.comp (continuous_ray w))).continuousOn.integrableOn_compact ht
    refine hi.integrable_of_forall_notMem_eq_zero fun x hx => ?_
    rw [← ray_preimage w] at hx
    rw [hc (ray w x) hx,mul_zero]
  · rw [beam,integral_map (continuous_ray w).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (density x))
        (ENNReal.measurable_ofReal.comp continuous_density.measurable)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (density_nonneg _),smul_eq_mul]

lemma paired_integral {F : Xs 4 → ℝ} {K : Set E} (hK : IsCompact K)
    (hf : Continuous F) (hc : ∀ z : Xs 4, z.1 ∉ K → F z = 0) :
    Integrable F pairedMeasure ∧
    (∫ z, F z ∂pairedMeasure) = ∫ x : Pt, 2 * paired F ((coord 4).symm x) * cos (phase x) ^ 2 := by
  obtain ⟨hi,hj,he⟩ := beam_integral pole hK hf hc
  obtain ⟨hi',hj',he'⟩ := beam_integral opposite hK hf hc
  refine ⟨integrable_add_measure.mpr ⟨hi,hi'⟩,?_⟩
  rw [pairedMeasure,integral_add_measure hi hi',he,he',← integral_add hj hj']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ray,density,paired]
  ring

variable {p : ℝ} {hp : 3 < p} {r : Selection} {μ : Measure (Xs 4)}

theorem measure_eq (h : (sequence hp).EinsteinVlasov r μ) : μ = explicitMeasure := by
  have he : μ.restrict (above dom) = μ :=
    Measure.restrict_eq_self_of_ae_mem (h.null.mono fun _ hz => hz.1)
  refine he.symm.trans (restrict_eq_of_positions open_dom h.finiteOn
    (fun _ hK _ => paired_finite hK) ?_)
  intro ψ σ ht hs
  have hf : Continuous (fun z : Xs 4 => ψ z.1 * σ z.2) :=
    (ht.1.comp continuous_fst).mul
      (ht.2.2.1.comp (continuous_subtype_val.comp continuous_snd))
  have hc (z : Xs 4) (hz : z.1 ∉ tsupport ψ) : ψ z.1 * σ z.2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  exact (angular_integral h ht.2.1.isCompact hs hf hc).2.2.trans
    (paired_integral ht.2.1.isCompact hf hc).2.symm

theorem explicit_solution (hp : 3 < p) :
    explicitMeasure ≠ 0 ∧ ∃ r : Selection, (sequence hp).EinsteinVlasov r explicitMeasure := by
  obtain ⟨r,μ,h⟩ := (sequence hp).vacuum_transport hp
  rw [← measure_eq h]
  exact ⟨physical_nonzero h,r,h⟩

end VacuumTransport.Microlocal.VacuumSequence.Rosen
