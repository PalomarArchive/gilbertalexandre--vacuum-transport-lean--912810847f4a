module

public import VacuumTransport.Atlas.ChartTransfer

/-!
# The weighted pushforward on the normalized cosphere

The Jacobian of the change of coordinates has already canceled.
Here we identify the measure itself and can consequently test it
against measurable observables as well as continuous ones.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

open Gluing

variable (T : Transition m) (μ : Measure (Xs m))

def weighted : Measure (Xs m) :=
  (μ.restrict (above T.e.target)).withDensity fun z => ENNReal.ofReal (T.r z)

def transported : Measure (Xs m) := (T.weighted μ).map T.move

lemma r_measurable :
    AEMeasurable (fun z => ENNReal.ofReal (T.r z)) (μ.restrict (above T.e.target)) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (T.r_continuous.aemeasurable (measurable_above T.e.open_target.measurableSet))

lemma move_measurable : AEMeasurable T.move (T.weighted μ) :=
  (T.move_continuous.aemeasurable (measurable_above T.e.open_target.measurableSet)).mono_ac
    (withDensity_absolutelyContinuous _ _)

lemma r_nonneg (z : Xs m) : 0 ≤ T.r z := sq_nonneg _

theorem integral_transported {F : Xs m → ℝ} (hF : Measurable F) :
    (∫ z, F z ∂T.transported μ) = ∫ z, T.pull2 F z ∂μ := by
  rw [transported, integral_map (T.move_measurable μ) hF.aestronglyMeasurable,
    weighted, integral_withDensity_eq_integral_toReal_smul₀ (T.r_measurable μ)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), pull2,
    integral_indicator (T.e.open_target.measurableSet.preimage measurable_fst)]
  simp only [above, ENNReal.toReal_ofReal (T.r_nonneg _), smul_eq_mul]

theorem integrable_transported {F : Xs m → ℝ} (hF : Measurable F) :
    Integrable F (T.transported μ) ↔ Integrable (T.pull2 F) μ := by
  rw [transported, integrable_map_measure hF.aestronglyMeasurable (T.move_measurable μ),
    weighted, integrable_withDensity_iff_integrable_smul₀' (T.r_measurable μ)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), pull2,
    integrable_indicator_iff (T.e.open_target.measurableSet.preimage measurable_fst)]
  simp only [above, ENNReal.toReal_ofReal (T.r_nonneg _), smul_eq_mul, IntegrableOn, Function.comp_apply]

lemma transported_restrict :
    (T.transported μ).restrict (above T.e.source) = T.transported μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  refine (ae_map_iff (T.move_measurable μ) (measurable_above T.e.open_source.measurableSet)).mpr ?_
  have he : ∀ᵐ z ∂T.weighted μ, z ∈ above T.e.target :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem
      (measurable_above T.e.open_target.measurableSet))
  filter_upwards [he] with z hz
  rw [T.move_eq hz]
  exact T.e.map_target hz

lemma transported_finite {K : Set (Rm m)} (hK : IsCompact K) (hk : K ⊆ T.e.source)
    (hf : ∀ L : Set (Rm m), IsCompact L → L ⊆ T.e.target → μ (above L) < ⊤) :
    T.transported μ (above K) < ⊤ := by
  obtain ⟨χ,hχ,h1,_⟩ := plateau_in hK T.e.open_source hk
  let F (z : Xs m) := χ z.1
  have hF : Continuous F := χ.smooth.continuous.comp continuous_fst
  have hz (z : Xs m) (hz : z.1 ∉ tsupport χ.fn) : F z = 0 := Cut.zero hz
  have hL := χ.compact.isCompact.image_of_continuousOn (T.e.continuousOn.mono hχ)
  have hsub : T.e '' tsupport χ.fn ⊆ T.e.target := image_subset_iff.mpr fun _ h => T.e.map_source (hχ h)
  have hi : Integrable F (T.transported μ) := (T.integrable_transported μ hF.measurable).mpr
    (integrable_of_position hL (hf _ hL hsub) (T.pull2_continuous χ.compact.isCompact hχ hF hz)
      (pull2_support hz))
  have hc : IntegrableOn (fun _ => (1 : ℝ)) (above K) (T.transported μ) :=
    hi.integrableOn.congr_fun (fun _ h => interior_subset (h1 h)) (above_compact hK).measurableSet
  simpa using ((integrableOn_const_iff (by finiteness)).mp hc)

variable [NeZero m]

/-- Localized uniqueness also applies when the measures need only be
finite above compact subsets of the given open domain. -/
lemma restrict_eq_of_positions {μ ν : Measure (Xs m)} {U : Set (Rm m)}
    (ho : IsOpen U)
    (hμ : ∀ K : Set (Rm m), IsCompact K → K ⊆ U → μ (above K) < ⊤)
    (hν : ∀ K : Set (Rm m), IsCompact K → K ⊆ U → ν (above K) < ⊤)
    (h : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ → tsupport ψ ⊆ U →
      ∫ z, ψ z.1 * σ z.2 ∂μ = ∫ z, ψ z.1 * σ z.2 ∂ν) :
    μ.restrict (above U) = ν.restrict (above U) := by
  let V n := {x | 1 / 2 < openApprox U n x}
  have hV (n) : IsOpen (V n) := isOpen_lt continuous_const (continuous_openApprox U n)
  let K n := tsupport (insideApprox U n)
  have hK (n) : IsCompact (K n) := by
    refine (hasCompactSupport_openApprox U n).isCompact.of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
    intro x hx
    exact subset_tsupport _ (fun h => hx (by simp [insideApprox,h]))
  have hs (n) : V n ⊆ K n := by
    intro x hx
    apply subset_tsupport
    exact ne_of_gt ((show 0 < 2 * openApprox U n x - 1 by
      change 1 / 2 < openApprox U n x at hx
      linarith).trans_le (le_max_right _ _))
  have hv (n) : V n ⊆ U := (hs n).trans (insideApprox_support _ _)
  have hfin (ρ : Measure (Xs m))
      (hρ : ∀ K : Set (Rm m), IsCompact K → K ⊆ U → ρ (above K) < ⊤) (n : ℕ) :
      IsFiniteMeasure (ρ.restrict (above (V n))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (above_subset (hs n))).trans_lt
      (hρ _ (hK n) (insideApprox_support _ _))
  have he (n : ℕ) : μ.restrict (above (V n)) = ν.restrict (above (V n)) := by
    have : IsFiniteMeasure (μ.restrict (Prod.fst ⁻¹' V n)) := hfin μ hμ n
    have : IsFiniteMeasure (ν.restrict (Prod.fst ⁻¹' V n)) := hfin ν hν n
    change μ.restrict (Prod.fst ⁻¹' V n) = ν.restrict (Prod.fst ⁻¹' V n)
    apply measure_eq_of_boxTest
    intro ψ σ hψ
    refine tendsto_nhds_unique
      ((tendsto_inside_box (μ := μ) (hV n) hψ).congr fun k => ?_)
      (tendsto_inside_box (μ := ν) (hV n) hψ)
    exact h _ _ (insideApprox_box hψ (V n) k) (tsupport_mul_subset_left.trans
      ((insideApprox_support _ _).trans (hv n)))
  ext s hs'
  let B (n : ℕ) := s ∩ above (V n)
  have monoB : Monotone B := by
    intro i j hij z hz
    exact ⟨hz.1, lt_of_lt_of_le hz.2 (monotone_openApprox U z.1 hij)⟩
  have hB : ⋃ n, B n = s ∩ above U := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨hn.1, hv n hn.2⟩
    rintro ⟨hz,hu⟩
    have hl := tendsto_openApprox ho z.1
    rw [indicator_of_mem (show z.1 ∈ U from hu), Pi.one_apply] at hl
    obtain ⟨n,hn⟩ := (hl.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).exists
    exact mem_iUnion.mpr ⟨n,hz,hn⟩
  rw [Measure.restrict_apply hs', Measure.restrict_apply hs', ← hB]
  refine tendsto_nhds_unique ((tendsto_measure_iUnion_atTop (μ := μ) monoB).congr fun n => ?_)
    (tendsto_measure_iUnion_atTop (μ := ν) monoB)
  exact (Measure.restrict_apply hs').symm.trans
    ((congrArg (fun ρ : Measure (Xs m) => ρ s) (he n)).trans (Measure.restrict_apply hs'))

variable {T μ} {ν : Measure (Xs m)} {p : ℝ} {X Y : OpenChart m p} {r : Selection}

theorem Compatible.measure_eq (h : T.Compatible X Y r)
    (hX : X.Associated r μ) (hY : Y.Associated r ν) :
    ν.restrict (above T.e.source) = T.transported μ := by
  refine Eq.trans ?_ (T.transported_restrict μ)
  refine restrict_eq_of_positions T.e.open_source
    (fun K hK hk => hY.locallyPhysical.finiteOn K hK (hk.trans h.source))
    (fun K hK hk => T.transported_finite μ hK hk (fun L hL hl =>
      hX.locallyPhysical.finiteOn L hL (hl.trans h.target))) ?_
  intro ψ σ hψ hc
  have hf : Continuous (fun z : Xs m => ψ z.1 * σ z.2) :=
    (hψ.1.comp continuous_fst).mul
      (hψ.2.2.1.comp (continuous_subtype_val.comp continuous_snd))
  rw [T.integral_transported μ hf.measurable]
  exact h.transfer hX hY hψ.2.1.isCompact hc hf
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])

theorem Compatible.integral_measurable (h : T.Compatible X Y r)
    (hX : X.Associated r μ) (hY : Y.Associated r ν)
    {F : Xs m → ℝ} (hF : Measurable F) (hi : IntegrableOn F (above T.e.source) ν) :
    Integrable (T.pull2 F) μ ∧
      (∫ z in above T.e.source, F z ∂ν) = ∫ z, T.pull2 F z ∂μ := by
  rw [IntegrableOn, h.measure_eq hX hY] at hi
  rw [h.measure_eq hX hY]
  exact ⟨(T.integrable_transported μ hF).mp hi, T.integral_transported μ hF⟩

end Transition

end VacuumTransport.Atlas
