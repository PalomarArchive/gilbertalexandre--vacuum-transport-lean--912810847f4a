module

public import VacuumTransport.VacuumSequence.Gluing
public import VacuumTransport.VacuumSequence.Partition
public import VacuumTransport.VacuumSequence.LocalEinstein
public import VacuumTransport.HarmonicAnalysis.TransportDensity
public import VacuumTransport.Microlocal.PhysicalMeasureExt

/-!
# Locality of Hamiltonian transport

For tests supported in an open patch, the metric and the physical
measure need only be known on that patch. A compact spatial partition
then gives the transport equation on the original chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace VacuumTransport.Microlocal
open VacuumSequence
variable {m : ℕ}

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

lemma TransportSymbolOn.localize (ha : TransportSymbolOn U a) (χ : Cut m)
    {V : Set (Rm m)} (hχ : tsupport χ.fn ⊆ V) :
    TransportSymbolOn V (fun z => χ z.1 * a z) := by
  refine ⟨(χ.smooth.comp contDiff_fst).contDiffOn.mul ha.smooth, ?_,
    tsupport χ.fn, χ.compact, hχ, ?_⟩
  · intro x ξ t ht
    rw [ha.homog x ξ t ht, mul_left_comm]
  · intro x hx ξ
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

variable [NeZero m] {g g' : Rm m → LorentzMetric m}

lemma TransportSymbolOn.bracket_support (ha : TransportSymbolOn U a)
    (g : Rm m → LorentzMetric m) : Function.support (exactBracket g a) ⊆ Gluing.above U := by
  obtain ⟨K,hK,hi,hz⟩ := ha.compact_x
  intro z hz'
  by_contra hh
  have h : a =ᶠ[𝓝 (z.1, (z.2 : Rm m))] fun _ => 0 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds (show z.1 ∉ K from fun h => hh (hi h)))] with y hy
    exact hz _ hy _
  apply hz'
  rw [exactBracket_apply, h.fderiv_eq, fderiv_const_apply, zero_apply]

lemma hamiltonDirection_eq (ho : IsOpen U) (he : EqOn g g' U) {z : Xs m} (hz : z.1 ∈ U) :
    hamiltonDirection g z = hamiltonDirection g' z := by
  have hd : metricDeriv g z.1 = metricDeriv g' z.1 := by
    funext k
    ext i j
    have h : (fun x => (g x).mat i j) =ᶠ[𝓝 z.1] fun x => (g' x).mat i j := by
      filter_upwards [ho.mem_nhds hz] with x hx
      rw [he hx]
    simp only [metricDeriv, Matrix.of_apply, h.fderiv_eq]
  rw [hamiltonDirection, hamiltonDirection, he hz, hd]

lemma TransportSymbolOn.bracket_eq (ha : TransportSymbolOn U a)
    (ho : IsOpen U) (he : EqOn g g' U) : exactBracket g a = exactBracket g' a := by
  funext z
  by_cases hz : z.1 ∈ U
  · rw [exactBracket_apply, exactBracket_apply, hamiltonDirection_eq ho he hz]
  have hz₀ (G : Rm m → LorentzMetric m) : exactBracket G a z = 0 :=
    not_not.mp fun h => hz (ha.bracket_support G h)
  exact (hz₀ g).trans (hz₀ g').symm

/-- Spatial partition at the level of the test symbol. Differentiating
the finite sum also handles the derivatives of the individual cutoffs. -/
theorem TransportSymbolOn.split (ha : TransportSymbolOn U a)
    (g : Rm m → LorentzMetric m) {ι : Type*}
    (V : ι → Set (Rm m)) (ho : ∀ i, IsOpen (V i)) (hcov : U ⊆ ⋃ i, V i) :
    ∃ t : Finset ι, ∃ b : ι → Rm m × Rm m → ℝ, (∀ i ∈ t, TransportSymbolOn (V i) (b i)) ∧
      exactBracket g a = fun z => ∑ i ∈ t, exactBracket g (b i) z := by
  obtain ⟨K,hK,hi,hz⟩ := ha.compact_x
  obtain ⟨t,ψ,hψ,h1⟩ := cut_partition hK V ho (hi.trans hcov)
  let b i := fun z : Rm m × Rm m => ψ i z.1 * a z
  have hb : ∀ i ∈ t, TransportSymbolOn (V i) (b i) := fun i hi => ha.localize (ψ i) (hψ i hi)
  have hsum : a = (fun w => ∑ i ∈ t, b i w) := by
    funext w
    simp only [b, ← Finset.sum_mul]
    by_cases hw : w.1 ∈ K
    · rw [h1 w.1 hw, one_mul]
    · rw [← Prod.mk.eta (p := w), hz _ hw, mul_zero]
  refine ⟨t,b,hb,?_⟩
  funext z
  have hd : ∀ i ∈ t, DifferentiableAt ℝ (b i) (z.1, (z.2 : Rm m)) := fun i hi =>
    ((hb i hi).smooth.differentiableOn (by simp)).differentiableAt
      (isOpen_cot.mem_nhds (cotPt_mem z))
  simp only [exactBracket_apply]
  rw [hsum, fderiv_fun_sum hd, sum_apply]

namespace VacuumSequence
variable {p : ℝ} {S : OpenChart m p} {μ : Measure (Xs m)}

lemma Family.interior_transport (F : Family m) (hp : 3 < p) (hen : F.EnergyBound p)
    {χ : Cut m} (ha : TransportSymbolOn (interior {x | χ x = 1}) a) :
    Integrable (exactBracket F.g a) (F.physical χ) ∧
      (∫ z, exactBracket F.g a z ∂F.physical χ) = 0 := by
  let _ := F.locallyFinite χ
  exact transport_of_separated F.continuous_g_inv
    (fun i j => (F.smooth_g i j).of_le (by simp)) isOpen_interior
    ((F.toSym χ).muPhys_reverseDirection (F.h_real χ)) (F.separated χ hp hen) ha

theorem OpenChart.LocallyPhysical.transport (h : S.LocallyPhysical μ) (hp : 3 < p)
    (ha : TransportSymbolOn S.dom a) :
    Integrable (exactBracket S.g a) μ ∧ (∫ z, exactBracket S.g a z ∂μ) = 0 := by
  choose V hv ho _ F χ hen hg hsub he using fun x : S.dom => h x x.property
  have hcov : S.dom ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_of_mem_nhds (hv ⟨x,hx⟩)⟩
  obtain ⟨t,b,hb,hs⟩ := ha.split S.g V ho hcov
  have hlocal : ∀ i ∈ t, Integrable (exactBracket S.g (b i)) μ ∧
      (∫ z, exactBracket S.g (b i) z ∂μ) = 0 := by
    intro i hi
    have hl := (F i).interior_transport hp (hen i) (χ := χ i) ((hb i hi).mono (hsub i))
    rw [← (hb i hi).bracket_eq (ho i) (hg i)]
    have hx := (hb i hi).bracket_support (F i).g
    exact ⟨integrable_congr_on (he i) hx hl.1, (integral_congr_on (he i) hx).trans hl.2⟩
  rw [hs]
  have hi := fun i hi => (hlocal i hi).1
  exact ⟨integrable_finsetSum t hi, (integral_finsetSum t hi).trans
    (Finset.sum_eq_zero fun i hj => (hlocal i hj).2)⟩

end VacuumSequence
end VacuumTransport.Microlocal
end
