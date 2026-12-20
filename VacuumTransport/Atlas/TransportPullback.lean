module

public import VacuumTransport.Atlas.CotangentComposition
public import VacuumTransport.HarmonicAnalysis.TransportSymbol

/-!
# Pulling a smooth homogeneous transport symbol through a chart

The pulled symbol is extended by zero outside the overlap. Compact
containment of its support gives full smoothness across the edge
of the transition domain.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

local notation "E" => Rm m

variable (T : Transition m)

lemma lift_smooth : ContDiffOn ℝ ∞ T.lift (Prod.fst ⁻¹' T.e.target) := by
  have hx : ContDiffOn ℝ ∞ (fun z : E × E => T.e.symm z.1) (Prod.fst ⁻¹' T.e.target) :=
    T.smoothInv.comp contDiffOn_fst (mapsTo_preimage _ _)
  refine hx.prodMk ((coord m).symm.contDiff.comp_contDiffOn ?_)
  refine contDiffOn_pi.mpr fun j => ?_
  change ContDiffOn ℝ ∞ (fun z : E × E => ∑ i, T.J (T.e.symm z.1) i j * z.2 i) _
  refine ContDiffOn.sum fun i _ => ?_
  exact ((T.J_smooth i j).comp hx fun _ h => T.e.map_target h).mul
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn)

def pull1 (a : E × E → ℝ) : E × E → ℝ :=
  (Prod.fst ⁻¹' T.e.target).indicator (a ∘ T.lift)

variable {T} {a : Rm m × Rm m → ℝ}

lemma pull1_of_mem {z : E × E} (hz : z.1 ∈ T.e.target) :
    T.pull1 a z = a (T.lift z) :=
  indicator_of_mem (show z ∈ Prod.fst ⁻¹' T.e.target from hz) _

lemma pull1_eq {z : E × E} (hz : z.1 ∈ T.e.target) :
    T.pull1 a =ᶠ[𝓝 z] a ∘ T.lift := by
  filter_upwards [continuousAt_fst.eventually (T.e.open_target.eventually_mem hz)] with w hw
  exact pull1_of_mem hw

lemma pull1_support {K : Set E}
    (hc : ∀ y ∉ K, ∀ ξ, a (y,ξ) = 0)
    (x : E) (hx : x ∉ T.e '' K) (ξ : E) : T.pull1 a (x,ξ) = 0 := by
  by_cases h : x ∈ T.e.target
  · rw [pull1_of_mem (z := (x,ξ)) h]
    exact hc _ (fun hy => hx ⟨_,hy,T.e.right_inv h⟩) _
  exact indicator_of_notMem (show (x,ξ) ∉ Prod.fst ⁻¹' T.e.target from h) _

theorem pull1_symbol (ha : TransportSymbolOn T.e.source a) :
    TransportSymbolOn T.e.target (T.pull1 a) := by
  obtain ⟨K,hK,hU,hc⟩ := ha.compact_x
  have hi := hK.image_of_continuousOn (T.e.continuousOn.mono hU)
  have hs : T.e '' K ⊆ T.e.target := image_subset_iff.mpr fun _ h => T.e.map_source (hU h)
  refine ⟨?_, ?_, _, hi, hs, pull1_support hc⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases h : z.1 ∈ T.e.target
    · have hl := T.lift_smooth.contDiffAt
        ((T.e.open_target.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' T.e.target from h))
      have hl' : (T.lift z).2 ≠ 0 := T.fiber_ne h hz
      have hs' := ha.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hl')
      exact (hs'.comp z hl).congr_of_eventuallyEq (pull1_eq h)
    have he : T.pull1 a =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuousAt_fst.eventually
        (hi.isClosed.isOpen_compl.eventually_mem (show z.1 ∉ T.e '' K from fun h' => h (hs h')))] with w hw
      exact pull1_support hc _ hw _
    exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x ξ t ht
    by_cases h : x ∈ T.e.target
    · rw [pull1_of_mem (z := (x,t • ξ)) h, pull1_of_mem (z := (x,ξ)) h, lift, lift]
      simp only [fiber_smul, ha.homog _ _ t ht]
    simp [pull1,h]

lemma pull1_symm (ha : TransportSymbolOn T.e.source a) : T.symm.pull1 (T.pull1 a) = a := by
  funext z
  by_cases h : z.1 ∈ T.e.source
  · have hs : z.1 ∈ T.symm.e.target := h
    rw [pull1_of_mem hs, pull1_of_mem (show (T.symm.lift z).1 ∈ T.e.target from T.e.map_source h)]
    exact congrArg a (T.symm.symm_lift hs)
  obtain ⟨K,_,hU,hc⟩ := ha.compact_x
  rw [pull1, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' T.symm.e.target from h)]
  exact (hc _ (fun h' => h (hU h')) _).symm

end Transition

end VacuumTransport.Atlas
