module

public import VacuumTransport.Atlas.CoverPlateau

/-!
# Finite smooth chart partitions over a compact region

The partition is one on a neighborhood, so that differentiating
a localized transport symbol preserves the sum of the brackets.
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


structure Partition where
  s : Finset ℕ
  χ : ℕ → M → ℝ
  cut : ∀ i ∈ s, A.Plateau i (χ i)

variable {A}

def Partition.Covers (P : A.Partition) (K : Set M) : Prop :=
  ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i ∈ P.s, P.χ i y = 1

lemma Partition.Covers.mono {P : A.Partition} {K L : Set M}
    (h : P.Covers L) (hs : K ⊆ L) : P.Covers K :=
  fun x hx => h x (hs hx)

lemma Partition.Covers.sum_eq {P : A.Partition} {K : Set M}
    (h : P.Covers K) {x : M} (hx : x ∈ K) : ∑ i ∈ P.s, P.χ i x = 1 :=
  (h x hx).self_of_nhds

variable (A) [T2Space M]

lemma partition_finset (s : Finset ℕ) {K : Set M} (hK : IsCompact K)
    (hcov : K ⊆ ⋃ i ∈ s, (A.e i).source) :
    ∃ χ : ℕ → M → ℝ, (∀ i ∈ s, A.Plateau i (χ i)) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i ∈ s, χ i y = 1 := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨0, by simp, ?_⟩
    intro x hx
    have := hcov hx
    simp at this
  | @insert i s hi ih =>
    let V := ⋃ j ∈ s, (A.e j).source
    have ho : IsOpen V := isOpen_biUnion fun j _ => (A.e j).open_source
    have hs : K \ V ⊆ (A.e i).source := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov hx.1)
      obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxj
      exact (hx.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,hxj⟩⟩)).elim
    obtain ⟨f,hf,h1⟩ := plateau (hK.diff ho) hs
    let B := interior {x | f x = 1}
    have hr : K \ B ⊆ V := fun x hx => by
      by_contra hn
      exact hx.2 (h1 ⟨hx.1,hn⟩)
    obtain ⟨ψ,hψ,hp⟩ := ih (hK.diff isOpen_interior) hr
    let χ j := if j = i then f else fun y => ψ j y * (1 - f y)
    have he (y : M) : (∑ j ∈ insert i s, χ j y) = f y + (∑ j ∈ s, ψ j y) * (1 - f y) := by
      rw [Finset.sum_insert hi, Finset.sum_mul]
      simp only [χ, ite_true]
      refine congrArg (f y + ·) (Finset.sum_congr rfl fun j hj => ?_)
      simp only [ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))]
    refine ⟨χ, ?_, fun x hx => ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [χ, ite_true] using hf
      simp only [χ, ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))]
      exact (hψ j hj).cut hf
    by_cases hb : x ∈ B
    · have h : ∀ᶠ y in 𝓝 x, f y = 1 := mem_interior_iff_mem_nhds.mp hb
      filter_upwards [h] with y hy
      rw [he, hy]
      ring
    filter_upwards [hp x ⟨hx,hb⟩] with y hy
    rw [he, hy]
    ring

theorem partition {K : Set M} (hK : IsCompact K) : ∃ P : A.Partition, P.Covers K := by
  have hs : K ⊆ ⋃ i, (A.e i).source := fun x _ => mem_iUnion.mpr (A.covers x)
  obtain ⟨s,hcov⟩ := hK.elim_finite_subcover _ (fun i => (A.e i).open_source) hs
  obtain ⟨χ,hχ,h1⟩ := A.partition_finset s hK hcov
  exact ⟨⟨s,χ,hχ⟩,h1⟩

end Cover

end VacuumTransport.Atlas
