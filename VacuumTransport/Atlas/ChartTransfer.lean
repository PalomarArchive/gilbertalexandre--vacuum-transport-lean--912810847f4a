module

public import VacuumTransport.Atlas.Compatible

/-!
# Change of chart for the associated physical measures

The proof uses a finite partition on the position support. All local
realizations use the prescribed common subsequence of the original
vacuum metrics.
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

variable {T : Transition m} {K : Set (Rm m)} {μ ν : Measure (Xs m)}
  {F : Xs m → ℝ}

lemma pull2_sum (T : Transition m) {ι : Type*} (I : Finset ι)
    (G : ι → Xs m → ℝ) :
    T.pull2 (fun z => ∑ i ∈ I, G i z) = fun z => ∑ i ∈ I, T.pull2 (G i) z := by
  funext z
  by_cases hx : z.1 ∈ T.e.target
  · simp only [pull2_of_mem hx, Finset.mul_sum]
  · simp only [pull2_zero hx, Finset.sum_const_zero]

lemma above_compact (hK : IsCompact K) : IsCompact (above K) := by
  rw [show above K = K ×ˢ (univ : Set (Sph m)) by ext z; simp [above]]
  exact hK.prod isCompact_univ

lemma integrable_of_position (hK : IsCompact K) (hm : μ (above K) < ⊤)
    (hF : Continuous F) (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0) :
    Integrable F μ := by
  have h := above_compact hK
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn hF.continuousOn
  have hi : IntegrableOn F (above K) μ :=
    IntegrableOn.of_bound hm hF.aestronglyMeasurable C
      ((ae_restrict_iff' h.measurableSet).mpr (Eventually.of_forall hC))
  exact hi.integrable_of_forall_notMem_eq_zero hc

variable [NeZero m] {p : ℝ} {X Y : OpenChart m p} {r : Selection}

lemma associated_integrable (hX : X.Associated r μ)
    (hK : IsCompact K) (hk : K ⊆ X.dom) (hF : Continuous F)
    (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0) : Integrable F μ :=
  integrable_of_position hK (hX.locallyPhysical.finiteOn K hK hk) hF hc

lemma Compatible.pull2_integrable (h : T.Compatible X Y r) (hX : X.Associated r μ)
    (hK : IsCompact K) (hk : K ⊆ T.e.source) (hF : Continuous F)
    (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0) : Integrable (T.pull2 F) μ :=
  associated_integrable hX (hK.image_of_continuousOn (T.e.continuousOn.mono hk))
    ((image_subset_iff.mpr (fun _ hy => T.e.map_source (hk hy))).trans h.target)
    (T.pull2_continuous hK hk hF hc) (pull2_support hc)

/-- Nonlinear coordinate invariance of the physical defect, with the
degree-two weight on the normalized cotangent map. -/
theorem Compatible.transfer (h : T.Compatible X Y r)
    (hX : X.Associated r μ) (hY : Y.Associated r ν)
    (hK : IsCompact K) (hk : K ⊆ T.e.source) (hF : Continuous F)
    (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0) :
    (∫ z, F z ∂ν) = ∫ z, T.pull2 F z ∂μ := by
  classical
  choose W ho hw hs he using fun y : T.e.source =>
    h.neighborhood hX hY y.property
  have hcov : K ⊆ ⋃ y, W y :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hk hy⟩, hw _⟩
  obtain ⟨I,χ,hχ,h1⟩ := cut_partition hK W ho hcov
  let G (i : T.e.source) (z : Xs m) := χ i z.1 * F z
  have hG (i) : Continuous (G i) := ((χ i).smooth.continuous.comp continuous_fst).mul hF
  have hz (i) (z : Xs m) (hz : z.1 ∉ K) : G i z = 0 := by simp [G,hc z hz]
  have hsum : F = fun z => ∑ i ∈ I, G i z := by
    funext z
    by_cases hx : z.1 ∈ K
    · simp only [G, ← Finset.sum_mul, h1 z.1 hx, one_mul]
    simp [G, hc z hx]
  have hint (i) (_ : i ∈ I) := associated_integrable hY hK (hk.trans h.source) (hG i) (hz i)
  have hp (i) (_ : i ∈ I) := h.pull2_integrable hX hK hk (hG i) (hz i)
  rw [hsum, pull2_sum, integral_finsetSum _ hint, integral_finsetSum _ hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact he i _ (χ i).compact.isCompact (hχ i hi) _ (hG i)
    (fun z h => by simp [G, Cut.zero h])

end Transition

end VacuumTransport.Atlas
