module

public import VacuumTransport.VacuumSequence.Diagonal
public import VacuumTransport.VacuumSequence.LocalPhysical
public import VacuumTransport.VacuumSequence.SeparatedTransport
public import VacuumTransport.Microlocal.ReverseDirection

/-!
# Gluing the physical traces on an open chart

Countably many overlapping spatial sets cover the chart. Restricting
each trace to the part first covered there produces a measure that
restricts back to the original trace on every open patch.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff
noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Gluing

def above (U : Set (Rm m)) : Set (Xs m) := Prod.fst ⁻¹' U

lemma measurable_above {U : Set (Rm m)} (h : MeasurableSet U) : MeasurableSet (above U) :=
  measurable_fst h

lemma above_subset {U V : Set (Rm m)} (h : U ⊆ V) : above U ⊆ above V :=
  preimage_mono h

lemma above_iUnion (U : ℕ → Set (Rm m)) : above (⋃ i, U i) = ⋃ i, above (U i) :=
  preimage_iUnion

def join (U : ℕ → Set (Rm m)) (μ : ℕ → Measure (Xs m)) :=
  Measure.sum fun i => (μ i).restrict (above (disjointed U i))

variable {U : ℕ → Set (Rm m)} {μ : ℕ → Measure (Xs m)}

lemma join_restrict (ho : ∀ n, IsOpen (U n))
    (he : ∀ i j, (μ i).restrict (above (U i ∩ U j)) = (μ j).restrict (above (U i ∩ U j)))
    (j : ℕ) : (join U μ).restrict (above (U j)) = (μ j).restrict (above (U j)) := by
  have hd : Pairwise (Function.onFun Disjoint (fun i => above (disjointed U i))) := by
    intro i k h
    exact (disjoint_disjointed U h).preimage Prod.fst
  have hm := MeasurableSet.disjointed (fun i => (ho i).measurableSet)
  have hu : (μ j).restrict (above (⋃ i, U i)) =
      Measure.sum fun i => (μ j).restrict (above (disjointed U i)) := by
    rw [← Measure.restrict_iUnion hd (fun i => measurable_above (hm i)),
      ← above_iUnion, iUnion_disjointed]
  have hsub : above (U j) ⊆ above (⋃ i, U i) := above_subset (subset_iUnion U j)
  have hj := measurable_above (ho j).measurableSet
  calc
    _ = ((μ j).restrict (above (⋃ i, U i))).restrict (above (U j)) := by
      rw [join, hu, Measure.restrict_sum _ hj, Measure.restrict_sum _ hj]
      congr 1
      funext i
      rw [Measure.restrict_restrict hj, Measure.restrict_restrict hj]
      have hi : above (U j) ∩ above (disjointed U i) ⊆ above (U i ∩ U j) :=
        fun _ hx => ⟨disjointed_subset U i hx.2, hx.1⟩
      rw [← Measure.restrict_restrict_of_subset (μ := μ i) hi, he,
        Measure.restrict_restrict_of_subset hi]
    _ = _ := Measure.restrict_restrict_of_subset hsub

lemma join_even (ho : ∀ n, IsOpen (U n)) (h : ∀ n, (μ n).map reverseDirection = μ n) :
    (join U μ).map reverseDirection = join U μ := by
  rw [join, Measure.map_sum measurable_reverseDirection.aemeasurable]
  congr 1
  funext i
  have hm := MeasurableSet.disjointed (fun n => (ho n).measurableSet) i
  exact (Measure.restrict_map (μ := μ i) measurable_reverseDirection (measurable_above hm)).symm.trans
    (by rw [h i])

lemma join_ae (ho : ∀ n, IsOpen (U n)) {P : Xs m → Prop}
    (h : ∀ n, ∀ᵐ z ∂μ n, z.1 ∈ U n → P z) :
    ∀ᵐ z ∂join U μ, P z := by
  rw [join, Measure.ae_sum_iff]
  intro n
  have hm := MeasurableSet.disjointed (fun n => (ho n).measurableSet) n
  exact (ae_restrict_iff' (measurable_above hm)).mpr
    ((h n).mono fun _ hz hmem => hz (disjointed_subset U n hmem))

end Gluing

variable [NeZero m] {p : ℝ}

/-- Local finiteness is asserted on compact subsets of the chart, without
any assumption of finite mass at the boundary of the coordinate domain. -/
def OpenChart.FiniteOn (S : OpenChart m p) (μ : Measure (Xs m)) : Prop :=
  ∀ K : Set (Rm m), IsCompact K → K ⊆ S.dom → μ (Gluing.above K) < ⊤

namespace OpenChart
open Gluing
variable {S : OpenChart m p} {μ : Measure (Xs m)}

theorem LocallyPhysical.finiteOn (h : S.LocallyPhysical μ) : S.FiniteOn μ := by
  intro K hK hS
  have hx : ∀ x : K, ∃ U : Set (Rm m), (x : Rm m) ∈ U ∧ IsOpen U ∧ μ (above (K ∩ U)) < ⊤ := by
    intro x
    obtain ⟨U, hx, ho, _, F, χ, _, _, _, he⟩ := h x (hS x.property)
    let _ := F.locallyFinite χ
    refine ⟨U, mem_of_mem_nhds hx, ho, ?_⟩
    have hk : IsCompact (above K) := by
      rw [show above K = K ×ˢ (univ : Set (Sph m)) by ext z; simp [above]]
      exact hK.prod isCompact_univ
    change μ.restrict (above U) = (F.physical χ).restrict (above U) at he
    rw [show above (K ∩ U) = above K ∩ above U from rfl,
      ← Measure.restrict_apply (measurable_above hK.measurableSet), he]
    exact lt_of_le_of_lt (Measure.restrict_le_self _) (hk.measure_lt_top (μ := F.physical χ))
  choose V hv hv' hf using hx
  have hc : K ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hv _⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hv' hc
  have hl : above K ⊆ ⋃ i ∈ s, above (K ∩ V i) := by
    intro z hz
    obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion₂.mpr ⟨i, hi, hz, hm⟩
  exact lt_of_le_of_lt ((measure_mono hl).trans (measure_biUnion_finset_le _ _))
    (ENNReal.sum_lt_top.mpr fun i _ => hf i)

end OpenChart
end VacuumTransport.Microlocal.VacuumSequence
end
