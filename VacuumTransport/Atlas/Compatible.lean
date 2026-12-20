module

public import VacuumTransport.Atlas.PatchTransfer

/-!
# Chart changes on the selected vacuum metrics

Compatibility refers only to the coordinate rule for the actual
metrics along the chosen selection. Local uniform convergence supplies
the corresponding background identity. Euclidean defect realizations
come from the patch extractions, up to further cofinal reindexing.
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

variable {T : Transition m} {U K : Set (Rm m)}

/-- Restrict the transition to an open subset of the new chart. -/
def restrict (T : Transition m) (hU : IsOpen U) : Transition m where
  e := T.e.restrOpen U hU
  smooth := T.smooth.mono inter_subset_left
  smoothInv := T.smoothInv.mono inter_subset_left

lemma restrict_pull2 (hU : IsOpen U) {F : Xs m → ℝ}
    (hc : ∀ z : Xs m, z.1 ∉ U → F z = 0) : (T.restrict hU).pull2 F = T.pull2 F := by
  funext z
  by_cases hz : z.1 ∈ (T.restrict hU).e.target
  · have hx : z.1 ∈ T.e.target := hz.1
    rw [pull2_of_mem hz, pull2_of_mem hx, move_eq _ hz, move_eq _ hx]
    rfl
  rw [pull2_zero hz]
  by_cases hx : z.1 ∈ T.e.target
  · have hn : T.e.symm z.1 ∉ U := fun h => hz ⟨hx,h⟩
    rw [pull2_of_mem hx, T.move_eq hx, hc _ hn, mul_zero]
  rw [pull2_zero hx]

variable [NeZero m] {p : ℝ} {X Y : OpenChart m p} {r : Selection}

/-- A fixed coordinate transition on the overlap, for one common
selection of the two metric sequences. -/
structure Compatible (T : Transition m) (X Y : OpenChart m p) (r : Selection) : Prop where
  target : T.e.target ⊆ X.dom
  source : T.e.source ⊆ Y.dom
  sequence : ∀ᶠ k in atTop, ∀ y ∈ T.e.source,
    (Y.G (r.seq k) y).mat = (T.J y)ᵀ * (X.G (r.seq k) (T.e y)).mat * T.J y

lemma Compatible.restrict (h : T.Compatible X Y r) (hU : IsOpen U) :
    (T.restrict hU).Compatible X Y r :=
  ⟨inter_subset_left.trans h.target, inter_subset_left.trans h.source,
    h.sequence.mono fun _ hk y hy => hk y hy.1⟩

lemma Compatible.refine {q : Selection} (h : T.Compatible X Y r) (hq : q.Refines r) :
    T.Compatible X Y q := by
  obtain ⟨f,hf,he⟩ := hq
  refine ⟨h.target, h.source, ?_⟩
  filter_upwards [he, hf.eventually h.sequence] with k hk hs
  rw [← hk]
  exact hs

lemma chart_tendsto (X : OpenChart m p) (r : Selection) {x : Rm m} (hx : x ∈ X.dom)
    (i j : Fin m) :
    Tendsto (fun k => (X.G (r.seq k) x).mat i j) atTop (𝓝 ((X.g x).mat i j)) :=
  ((X.local_uniform i j {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
    (mem_singleton x)).comp r.mono.tendsto_atTop

theorem Compatible.metric (h : T.Compatible X Y r) {y : Rm m} (hy : y ∈ T.e.source) :
    (Y.g y).mat = (T.J y)ᵀ * (X.g (T.e y)).mat * T.J y := by
  ext i j
  have hx := h.target (T.e.map_source hy)
  have hl : Tendsto (fun k => ∑ B, entry (T.J y) (i,j) B *
      (X.G (r.seq k) (T.e y)).mat B.1 B.2) atTop
      (𝓝 (∑ B, entry (T.J y) (i,j) B * (X.g (T.e y)).mat B.1 B.2)) :=
    tendsto_finsetSum _ fun B _ => (chart_tendsto X r hx B.1 B.2).const_mul _
  rw [← congr_entry _ _ (i,j)] at hl
  refine tendsto_nhds_unique (chart_tendsto Y r (h.source hy) i j) (hl.congr' ?_)
  filter_upwards [h.sequence] with k hk
  rw [hk y hy, ← congr_entry _ _ (i,j)]

open Gluing

/-- One patch in a chart measure, with the indices that realize it. -/
structure Observation (X : OpenChart m p) (r : Selection) (μ : Measure (Xs m)) where
  patch : Patch X
  a : Selection
  refinement : r.Refines (patch.selected a)
  agrees : μ.restrict (above patch.U) = (patch.data a).muPhys.restrict (above patch.U)

variable {μ ν : Measure (Xs m)}

lemma observation_at (h : X.Associated r μ) {x : Rm m} (hx : x ∈ X.dom) :
    ∃ O : Observation X r μ, x ∈ O.patch.U := by
  obtain ⟨W,a,hx,hr,he⟩ := h x hx
  exact ⟨⟨W,a,hr,he⟩,hx⟩

namespace Observation
variable (O : Observation X r μ)

def observed : Source m :=
  ⟨O.patch.data O.a, O.refinement.choose, O.refinement.choose_spec.1⟩

lemma observed_g {x : Rm m} (hx : x ∈ O.patch.U) : O.observed.H.g x = X.g x :=
  O.patch.eq hx

lemma observed_even : O.observed.H.muPhys.map reverseDirection = O.observed.H.muPhys :=
  O.patch.even O.a

lemma observed_field : ∀ᶠ k in atTop, ∀ x ∈ O.patch.U, ∀ P : FI m,
    O.observed.field P k x = (((X.G (r.seq k) x).mat P.1 P.2 - (X.g x).mat P.1 P.2 : ℝ) : ℂ) := by
  filter_upwards [O.refinement.choose_spec.2] with k hk
  intro x hx P
  change ((O.patch.wave O.a P (O.refinement.choose k) x : ℝ) : ℂ) = _
  rw [O.patch.wave_eq O.a P _ hx, hk]

lemma integral {F : Xs m → ℝ} (hc : ∀ z : Xs m, z.1 ∉ O.patch.U → F z = 0) :
    (∫ z, F z ∂μ) = ∫ z, F z ∂O.observed.H.muPhys := by
  have hs : ∀ z ∉ above O.patch.U, F z = 0 := hc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := O.observed.H.muPhys) hs]
  exact congrArg (fun m => ∫ z, F z ∂m) O.agrees

end Observation

lemma Compatible.related (h : T.Compatible X Y r)
    (O : Observation X r μ) (V : Observation Y r ν)
    (ho : T.e.target ⊆ O.patch.U) (hv : T.e.source ⊆ V.patch.U) :
    T.Related O.observed V.observed := by
  constructor
  · intro y hy
    rw [V.observed_g (hv hy), O.observed_g (ho (T.e.map_source hy)), h.metric hy]
  filter_upwards [O.observed_field, V.observed_field, h.sequence] with k hk hk' hg
  intro y hy P
  rw [hk' y (hv hy) P, hg y hy, h.metric hy, congr_entry _ _ P, congr_entry _ _ P,
    ← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [hk _ (ho (T.e.map_source hy)) Q, ← mul_sub, Complex.ofReal_mul]

lemma Compatible.patch_integral (h : T.Compatible X Y r)
    (O : Observation X r μ) (V : Observation Y r ν)
    (ho : T.e.target ⊆ O.patch.U) (hv : T.e.source ⊆ V.patch.U)
    (hK : IsCompact K) (hk : K ⊆ T.e.source) {F : Xs m → ℝ} (hF : Continuous F)
    (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0) :
    (∫ z, F z ∂ν) = ∫ z, T.pull2 F z ∂μ := by
  rw [V.integral (F := F) (fun z hz => hc z (fun h => hz (hv (hk h)))),
    O.integral (F := T.pull2 F) (fun _ hz => pull2_zero (fun h => hz (ho h)))]
  exact (h.related O V ho hv).transfer O.observed_even V.observed_even hK hk hF hc

/-- Each point admits a whole neighborhood on which the comparison
comes from a single pair of actual patch realizations. -/
theorem Compatible.neighborhood (h : T.Compatible X Y r)
    (hX : X.Associated r μ) (hY : Y.Associated r ν) {y : Rm m} (hy : y ∈ T.e.source) :
    ∃ W : Set (Rm m), IsOpen W ∧ y ∈ W ∧ W ⊆ T.e.source ∧
      ∀ K : Set (Rm m), IsCompact K → K ⊆ W →
        ∀ F : Xs m → ℝ, Continuous F → (∀ z, z.1 ∉ K → F z = 0) →
          (∫ z, F z ∂ν) = ∫ z, T.pull2 F z ∂μ := by
  obtain ⟨O,ho⟩ := observation_at hX (h.target (T.e.map_source hy))
  obtain ⟨V,hv⟩ := observation_at hY (h.source hy)
  let W := (T.e.source ∩ T.e ⁻¹' O.patch.U) ∩ V.patch.U
  have hw : IsOpen W := (T.e.isOpen_inter_preimage O.patch.isOpen).inter V.patch.isOpen
  have hs : W ⊆ T.e.source := fun _ hx => hx.1.1
  have ht : (T.restrict hw).e.target ⊆ O.patch.U := by
    intro x hx
    have h' : T.e (T.e.symm x) ∈ O.patch.U := hx.2.1.2
    rwa [T.e.right_inv hx.1] at h'
  refine ⟨W, hw, ⟨⟨hy,ho⟩,hv⟩, hs, ?_⟩
  intro K hK hk F hF hc
  have he := (h.restrict hw).patch_integral O V ht (fun _ hx => hx.2.2) hK
    (fun _ h => ⟨hs (hk h), hk h⟩) hF hc
  rw [restrict_pull2 hw (fun z hz => hc z (fun h => hz (hk h)))] at he
  exact he

end Transition

end VacuumTransport.Atlas
