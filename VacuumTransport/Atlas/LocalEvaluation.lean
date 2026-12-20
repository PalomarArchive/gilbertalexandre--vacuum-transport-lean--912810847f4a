module

public import VacuumTransport.Atlas.Observables
public import VacuumTransport.Atlas.CoverPlateau
public import VacuumTransport.Atlas.ChartTransfer
public import VacuumTransport.VacuumSequence.OpenBurnett

/-!
# Local evaluation of a global observable

A spatial weight supported inside a chart produces a continuous,
integrable test of its normalized measure. When the weight is
supported in two charts, the integrals there coincide.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Cover

variable {M : Type*} [TopologicalSpace M] (A : Cover M m)


open Gluing Transition

def localize (i : ℕ) (f : M → ℝ) (F : Formula m) : Xs m → ℝ :=
  (above (A.e i).target).indicator fun z => f ((A.e i).symm z.1) * F i z.1 z.2

variable {A} {i j : ℕ} {f g : M → ℝ} {F : Formula m} {z : Xs m}

lemma localize_mem (hz : z.1 ∈ (A.e i).target) :
    A.localize i f F z = f ((A.e i).symm z.1) * F i z.1 z.2 :=
  indicator_of_mem (show z ∈ above (A.e i).target from hz) _

lemma localize_zero (hz : z.1 ∉ (A.e i).target) : A.localize i f F z = 0 :=
  indicator_of_notMem (show z ∉ above (A.e i).target from hz) _

lemma localize_support (z : Xs m) (hz : z.1 ∉ A.e i '' tsupport f) :
    A.localize i f F z = 0 := by
  by_cases hx : z.1 ∈ (A.e i).target
  · rw [localize_mem hx, image_eq_zero_of_notMem_tsupport
      (fun h => hz (A.unchart_image hx h)), zero_mul]
  exact localize_zero hx

lemma localize_continuous (hF : A.Observable F) (hf : A.Weight i f) :
    Continuous (A.localize i f F) := by
  let e := A.e i
  have hK := hf.compact.isCompact.image_of_continuousOn (e.continuousOn.mono hf.support)
  have hk : e '' tsupport f ⊆ e.target :=
    image_subset_iff.mpr fun _ h => e.map_source (hf.support h)
  refine supported_continuous (above_compact hK).isClosed
    (e.open_target.preimage continuous_fst) (above_subset hk) ?_
    (fun z h => by_contra fun hn => h (localize_support z hn))
  let u := fun z : Xs m => (z.1, (z.2 : Rm m))
  have hu : Continuous u := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hm : MapsTo u (above e.target) (e.target ×ˢ ({0} : Set (Rm m))ᶜ) :=
    fun z h => ⟨h, ne_of_mem_sphere z.2.property one_ne_zero⟩
  have hc : ContinuousOn (f ∘ e.symm ∘ Prod.fst) (above e.target) :=
    hf.smooth.continuous.comp_continuousOn
      (e.continuousOn_symm.comp continuous_fst.continuousOn (mapsTo_preimage _ _))
  exact (hc.mul ((hF.continuous i).comp hu.continuousOn hm)).congr fun _ h => localize_mem h

lemma localize_overlap (hF : A.Observable F) (hg : A.Weight j f) :
    A.localize i f F = (A.change i j).pull2 (A.localize j f F) := by
  let T := A.change i j
  funext z
  by_cases hx : z.1 ∈ T.e.target
  · have hi := A.target_subset i j hx
    have hy := T.e.map_target hx
    have hj := A.source_subset i j hy
    have hn := norm_pos_iff.mpr (T.A_ne hx)
    have he : F i z.1 z.2 = F j (T.e.symm z.1) (T.A z) :=
      hF.overlap i j z.1 hx _ (ne_of_mem_sphere z.2.property one_ne_zero)
    rw [localize_mem hi, pull2_of_mem hx, T.move_eq hx,
      localize_mem (z := (T.e.symm z.1, ⟨T.n z,T.n_mem hx⟩)) hj]
    change f _ * F i z.1 z.2 = T.r z * (f ((A.e j).symm (T.e.symm z.1)) *
      F j (T.e.symm z.1) (T.n z))
    rw [A.position hx, he, Transition.n, hF.homogeneous j _ hj _ (T.A_ne hx) _ (inv_pos.mpr hn),
      Transition.r]
    field_simp
  rw [pull2_zero hx]
  by_cases hi : z.1 ∈ (A.e i).target
  · rw [localize_mem hi, hg.zero (fun h => hx ⟨hi,h⟩), zero_mul]
  exact localize_zero hi

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {r : Selection}
  {μ : ℕ → Measure (Xs m)}

/-- The local measures are actual selected physical defects of a
single metric sequence in a fixed atlas. -/
structure Realized (A : Cover M m) (X : ℕ → OpenChart m p) (r : Selection)
    (μ : ℕ → Measure (Xs m)) : Prop where
  fixed : A.Fixed X
  solution : ∀ i, (X i).EinsteinVlasov r (μ i)

lemma Realized.localize_integrable (h : A.Realized X r μ)
    (hF : A.Observable F) (hf : A.Weight i f) :
    Integrable (A.localize i f F) (μ i) := by
  have hK := hf.compact.isCompact.image_of_continuousOn ((A.e i).continuousOn.mono hf.support)
  have hs : A.e i '' tsupport f ⊆ (X i).dom := by
    rw [← h.fixed.domains]
    exact image_subset_iff.mpr fun _ hu => (A.e i).map_source (hf.support hu)
  exact associated_integrable (h.solution i).associated hK hs
    (localize_continuous hF hf) localize_support

theorem Realized.localize_eq (h : A.Realized X r μ) (hF : A.Observable F)
    (hi : A.Weight i f) (hj : A.Weight j f) :
    (∫ z, A.localize i f F z ∂μ i) = ∫ z, A.localize j f F z ∂μ j := by
  rw [localize_overlap hF hj]
  have hK := hj.compact.isCompact.image_of_continuousOn ((A.e j).continuousOn.mono hj.support)
  exact ((h.fixed.compatible r i j).transfer (h.solution i).associated (h.solution j).associated
    hK (A.image_source hi.support hj.support) (localize_continuous hF hj) localize_support).symm

end Cover

end VacuumTransport.Atlas
