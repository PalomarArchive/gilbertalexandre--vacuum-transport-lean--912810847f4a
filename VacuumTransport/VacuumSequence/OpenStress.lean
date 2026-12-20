module

public import VacuumTransport.VacuumSequence.LocalEinstein
public import VacuumTransport.VacuumSequence.LocalPhysical
public import VacuumTransport.VacuumSequence.Partition

/-!
# Gluing the Einstein stress identity

Both densities are local in their arguments. A finite partition on the
test support therefore reconstructs the full stress identity from the
restrictions of the physical measures on the patches.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Set Finset

namespace OpenChart

variable [NeZero m] {p : ℝ} (S : OpenChart m p) {μ : Measure (Xs m)}

lemma stress_patch {U : Set (Rm m)} (ho : IsOpen U) (F : Family m) (χ : Cut m)
    (hg : EqOn F.g S.g U) (hχ : U ⊆ interior {y | χ y = 1})
    (hm : μ.restrict (Prod.fst ⁻¹' U) = (F.physical χ).restrict (Prod.fst ⁻¹' U))
    {v : Rm m → Mat m} (hv : Continuous v) (hc : HasCompactSupport v)
    (hs : ∀ x, IsSymmM (v x)) (hi : tsupport v ⊆ U) :
    Integrable (einDensity S.g v) ∧ Integrable (stressDensity S.g v) μ ∧
      (∫ y, einDensity S.g v y) = ∫ z, stressDensity S.g v z ∂μ := by
  rw [← einDensity_eq ho hg hi, ← stressDensity_eq hg hi]
  obtain ⟨h₁,h₂,he⟩ := F.interior_stress χ hv hc hs (fun _ hx => interior_subset (hχ (hi hx)))
  have hu := stressDensity_support F.g hi
  exact ⟨h₁, integrable_congr_on hm hu h₂, he.trans (integral_congr_on hm hu).symm⟩


/-- The Einstein stress identity for tests compactly supported inside
the original open domain, with both integrability assertions. -/
theorem stress (h : S.LocallyPhysical μ)
    {v : Rm m → Mat m} (hv : Continuous v) (hc : HasCompactSupport v)
    (hs : ∀ x, IsSymmM (v x)) (hi : tsupport v ⊆ S.dom) :
    Integrable (fun y => (∑ a, ∑ b, EinUpF (chart S.g) y a b * v ((coord m).symm y) a b) *
      jF (chart S.g) y) ∧
    Integrable (fun z => -dqMetric_g (S.g z.1) (v z.1) (cv (z.2 : Rm m))) μ ∧
    coordEinsteinFunc (chart S.g) (fun y => v ((coord m).symm y)) =
      ∫ z, -dqMetric_g (S.g z.1) (v z.1) (cv (z.2 : Rm m)) ∂μ := by
  classical
  choose U hU ho _ hF using fun x : S.dom => h x x.property
  have hsub : tsupport v ⊆ ⋃ i, U i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hi hx⟩, mem_of_mem_nhds (hU ⟨x,hi hx⟩)⟩
  obtain ⟨t,ψ,hψ,h1⟩ := cut_partition hc U ho hsub
  let w := fun i => (ψ i).fn • v
  have ht : ∀ i ∈ t, Integrable (einDensity S.g (w i)) ∧
      Integrable (stressDensity S.g (w i)) μ ∧
      (∫ y, einDensity S.g (w i) y) = ∫ z, stressDensity S.g (w i) z ∂μ := by
    intro i hi'
    obtain ⟨F,χ,_,hg,hχ,hm⟩ := hF i
    refine S.stress_patch (ho i) F χ hg hχ hm ((ψ i).smooth.continuous.smul hv)
      ((ψ i).compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left (ψ i).fn v))
      (fun x a b => ?_) ((tsupport_smul_subset_left (ψ i).fn v).trans (hψ i hi'))
    exact congrArg ((ψ i x) * ·) (hs x a b)
  have he : einDensity S.g v = fun y => ∑ i ∈ t, einDensity S.g (w i) y := by
    funext y
    simp only [w, einDensity_smul, ← sum_mul]
    by_cases hy : (coord m).symm y ∈ tsupport v
    · rw [h1 _ hy, one_mul]
    · rw [einDensity_zero _ (image_eq_zero_of_notMem_tsupport hy), mul_zero]
  have hd : stressDensity S.g v = fun z => ∑ i ∈ t, stressDensity S.g (w i) z := by
    funext z
    simp only [w, stressDensity_smul, ← sum_mul]
    by_cases hz : z.1 ∈ tsupport v
    · rw [h1 _ hz, one_mul]
    · rw [stressDensity_zero _ (image_eq_zero_of_notMem_tsupport hz), mul_zero]
  change Integrable (einDensity S.g v) ∧ Integrable (stressDensity S.g v) μ ∧
    (∫ y, einDensity S.g v y) = ∫ z, stressDensity S.g v z ∂μ
  rw [he, hd]
  refine ⟨integrable_finsetSum _ fun i hi' => (ht i hi').1,
    integrable_finsetSum _ fun i hi' => (ht i hi').2.1, ?_⟩
  rw [integral_finsetSum _ (fun i hi' => (ht i hi').1),
    integral_finsetSum _ (fun i hi' => (ht i hi').2.1)]
  exact sum_congr rfl fun i hi' => (ht i hi').2.2

end OpenChart

end VacuumTransport.Microlocal.VacuumSequence
