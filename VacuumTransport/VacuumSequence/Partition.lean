module

public import VacuumTransport.VacuumSequence.CubeDifference

/-!
# Compact partitions on a chart

Finite induction peels off the part of a compact set missed by the
remaining open sets. The new cutoff is one on a neighborhood of that
part. Consequently the partition identity holds in a neighborhood of
each point, as needed when differentiating the test.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Set

variable {ι : Type*}

lemma cut_partition_finset (U : ι → Set (Rm m)) (ho : ∀ i, IsOpen (U i)) (t : Finset ι)
    {K : Set (Rm m)} (hK : IsCompact K) (hc : K ⊆ ⋃ i ∈ t, U i) :
    ∃ ψ : ι → Cut m, (∀ i ∈ t, tsupport (ψ i).fn ⊆ U i) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i ∈ t, ψ i y = 1 := by
  classical
  induction t using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨fun _ => ⟨0,contDiff_const,HasCompactSupport.zero⟩, by simp, ?_⟩
    intro x hx
    have := hc hx
    simp at this
  | @insert i s hi ih =>
    let A := ⋃ j ∈ s, U j
    have hA : IsOpen A := isOpen_biUnion (fun j _ => ho j)
    have hsub : K \ A ⊆ U i := by
      intro x hx
      have hm := hc hx.1
      obtain ⟨j,hj⟩ := mem_iUnion.mp hm
      obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxj
      · exact False.elim (hx.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,hxj⟩⟩))
    obtain ⟨χ,hχ,h1,_⟩ := plateau_in (hK.diff hA) (ho i) hsub
    let B := interior {y | χ y = 1}
    have hrest : K \ B ⊆ A := fun x hx => by
      by_contra hn
      exact hx.2 (h1 ⟨hx.1,hn⟩)
    obtain ⟨φ,hφ,hp⟩ := ih (hK.diff isOpen_interior) hrest
    have hd : Smooth (fun x => 1 - χ x) := contDiff_const.sub χ.smooth
    let ψ : ι → Cut m := fun j => if j = i then χ else (φ j).mul hd
    refine ⟨ψ, ?_, fun x hx => ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        simpa only [ψ, ite_true] using hχ
      · have hn : j ≠ i := fun h => hi (h ▸ hj)
        simp only [ψ, ite_eq_right hn]
        exact tsupport_mul_subset_left.trans (hφ j hj)
    have he : ∀ y, (∑ j ∈ insert i s, ψ j y) =
        χ y + (∑ j ∈ s, φ j y) * (1 - χ y) := by
      intro y
      rw [Finset.sum_insert hi, Finset.sum_mul]
      change (if i = i then χ else (φ i).mul hd).fn y + _ = _
      rw [ite_eq_left rfl]
      refine congrArg (χ y + ·) (Finset.sum_congr rfl fun j hj => ?_)
      have hn : j ≠ i := fun h => hi (h ▸ hj)
      simp only [ψ, ite_eq_right hn, Cut.mul]
    by_cases hb : x ∈ B
    · have h : ∀ᶠ y in 𝓝 x, χ y = 1 := mem_interior_iff_mem_nhds.mp hb
      filter_upwards [h] with y hy
      rw [he, hy]
      ring
    · filter_upwards [hp x ⟨hx,hb⟩] with y hy
      rw [he, hy]
      ring

theorem cut_partition_nhds {K : Set (Rm m)} (hK : IsCompact K)
    (U : ι → Set (Rm m)) (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, ∃ ψ : ι → Cut m, (∀ i ∈ t, tsupport (ψ i).fn ⊆ U i) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i ∈ t, ψ i y = 1 := by
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U ho hc
  exact ⟨t, cut_partition_finset U ho t hK ht⟩

theorem cut_partition {K : Set (Rm m)} (hK : IsCompact K)
    (U : ι → Set (Rm m)) (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, ∃ ψ : ι → Cut m, (∀ i ∈ t, tsupport (ψ i).fn ⊆ U i) ∧
      ∀ x ∈ K, ∑ i ∈ t, ψ i x = 1 := by
  obtain ⟨t,ψ,hψ,h1⟩ := cut_partition_nhds hK U ho hc
  exact ⟨t,ψ,hψ,fun x hx => (h1 x hx).self_of_nhds⟩

end VacuumTransport.Microlocal.VacuumSequence
