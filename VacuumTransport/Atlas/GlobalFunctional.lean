module

public import VacuumTransport.Atlas.PartitionIndependence

/-!
# The positive degree-two functional on a fixed atlas

The evaluation obtained from an arbitrary finite smooth localization
is independent of all those choices and linear on compactly supported
homogeneous observables.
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


variable {A} {μ : ℕ → Measure (Xs m)}

lemma Partition.value_nonneg {F : Formula m} (P : A.Partition)
    (hF : ∀ i, ∀ x ∈ (A.e i).target, ∀ ξ : Rm m, ‖ξ‖ = 1 → 0 ≤ F i x ξ) :
    0 ≤ P.value μ F := by
  refine Finset.sum_nonneg fun i hi => integral_nonneg fun z => ?_
  by_cases hx : z.1 ∈ (A.e i).target
  · rw [localize_mem hx]
    exact mul_nonneg ((P.cut i hi).bounds _).1
      (hF _ _ hx _ (mem_sphere_zero_iff_norm.mp z.2.property))
  simp [localize_zero hx]

variable [T2Space M]

lemma exists_localization (F : A.tests) :
    ∃ P : A.Partition, ∃ K : Set M, IsCompact K ∧ A.Supported F K ∧ P.Covers K := by
  obtain ⟨K,hK,hF⟩ := (test_observable F).compact
  obtain ⟨P,hP⟩ := A.partition hK
  exact ⟨P,K,hK,hF,hP⟩

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {r : Selection}

private lemma Realized.selected (h : A.Realized X r μ) (F : A.tests)
    {K : Set M} (hK : A.Supported F K) {P : A.Partition} (hP : P.Covers K) :
    (exists_localization F).choose.value μ F = P.value μ F := by
  obtain ⟨_,_,hs,hc⟩ := (exists_localization F).choose_spec
  exact h.partition_eq (test_observable F) hs hc hK hP

/-- The global functional of the realized physical measure. -/
def Realized.integral (h : A.Realized X r μ) : A.tests →ₗ[ℝ] ℝ where
  toFun := fun F => (exists_localization F).choose.value μ F
  map_add' F G := by
    obtain ⟨K,hK,hF⟩ := (test_observable F).compact
    obtain ⟨L,hL,hG⟩ := (test_observable G).compact
    obtain ⟨P,hP⟩ := A.partition (hK.union hL)
    have hf : A.Supported F (K ∪ L) := hF.mono subset_union_left
    have hg : A.Supported G (K ∪ L) := hG.mono subset_union_right
    rw [h.selected (F + G) (hf.add hg) hP, h.selected F hf hP, h.selected G hg hP]
    exact h.value_add (test_observable F) (test_observable G) P
  map_smul' c F := by
    obtain ⟨K,hK,hF⟩ := (test_observable F).compact
    obtain ⟨P,hP⟩ := A.partition hK
    rw [h.selected (c • F) (hF.smul c) hP, h.selected F hF hP]
    exact P.value_smul c

theorem Realized.integral_eq (h : A.Realized X r μ) (F : A.tests)
    {K : Set M} (hK : A.Supported F K) {P : A.Partition} (hP : P.Covers K) :
    h.integral F = ∑ i ∈ P.s, ∫ z, A.localize i (P.χ i) F z ∂μ i :=
  h.selected F hK hP

theorem Realized.integral_nonneg (h : A.Realized X r μ) (F : A.tests)
    (hF : ∀ i, ∀ x ∈ (A.e i).target, ∀ ξ : Rm m, ‖ξ‖ = 1 → 0 ≤ F.val i x ξ) :
    0 ≤ h.integral F :=
  Partition.value_nonneg (μ := μ) (exists_localization F).choose hF

end Cover

end VacuumTransport.Atlas
