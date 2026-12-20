module

public import VacuumTransport.Atlas.CoverPlateau
public import VacuumTransport.Atlas.BracketTransfer

/-!
# Smooth global degree-one symbols

Compact support is measured on the base. The tests need only be
smooth on the actual coordinate ranges and off the zero section.
Extending a piece supported in one chart gives a genuine transport
test on the entire ambient cotangent space.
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


local notation "E" => Rm m

abbrev Symbol (m : ℕ) := ℕ → Rm m × Rm m → ℝ

def SymbolSupported (a : Symbol m) (K : Set M) : Prop :=
  ∀ i, ∀ x ∈ (A.e i).target, (A.e i).symm x ∉ K → ∀ ξ, a i (x,ξ) = 0

structure TestSymbol (a : Symbol m) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (a i) ((A.e i).target ×ˢ ({0} : Set E)ᶜ)
  homogeneous : ∀ i, ∀ x ∈ (A.e i).target, ∀ ξ, ∀ t : ℝ, 0 < t →
    a i (x,t • ξ) = t * a i (x,ξ)
  overlap : ∀ i j, ∀ z : E × E, z.1 ∈ (A.change i j).e.target → z.2 ≠ 0 →
    a i z = a j ((A.change i j).lift z)
  compact : ∃ K, IsCompact K ∧ A.SymbolSupported a K

def multiply (f : M → ℝ) (a : Symbol m) : Symbol m :=
  fun i z => f ((A.e i).symm z.1) * a i z

def prolong (i : ℕ) (a : Symbol m) : E × E → ℝ :=
  (Prod.fst ⁻¹' (A.e i).target).indicator (a i)

variable {A} {a : Symbol m} {i : ℕ} {f : M → ℝ} {K : Set M}

lemma TestSymbol.smoothAt (ha : A.TestSymbol a) {z : E × E} (hx : z.1 ∈ (A.e i).target)
    (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ (a i) z :=
  (ha.smooth i).contDiffAt (((A.e i).open_target.prod isClosed_singleton.isOpen_compl).mem_nhds
    ⟨hx,hz⟩)

lemma multiply_supported (A : Cover M m) (f : M → ℝ) (a : Symbol m) :
    A.SymbolSupported (A.multiply f a) (tsupport f) := by
  intro i x hx hk ξ
  simp only [multiply, image_eq_zero_of_notMem_tsupport hk, zero_mul]

lemma TestSymbol.multiply (ha : A.TestSymbol a) (hf : A.Weight i f) :
    A.TestSymbol (A.multiply f a) := by
  refine ⟨?_, ?_, ?_, _, hf.compact, A.multiply_supported f a⟩
  · intro j
    have hm : MapsTo Prod.fst ((A.e j).target ×ˢ ({0} : Set E)ᶜ) (A.e j).target :=
      fun _ h => h.1
    exact ((hf.smooth j).comp contDiffOn_fst hm).mul (ha.smooth j)
  · intro j x hx ξ t ht
    simp only [Cover.multiply, ha.homogeneous j _ hx ξ _ ht]
    ring
  intro j k z hx hz
  simp only [Cover.multiply, Transition.lift, A.position hx]
  exact congrArg (_ * ·) (ha.overlap j k z hx hz)

lemma prolong_eq {z : E × E} (h : z.1 ∈ (A.e i).target) :
    A.prolong i a =ᶠ[𝓝 z] a i := by
  filter_upwards [continuousAt_fst.eventually ((A.e i).open_target.eventually_mem h)] with w hw
  exact indicator_of_mem (show w ∈ Prod.fst ⁻¹' (A.e i).target from hw) _

lemma TestSymbol.prolong (ha : A.TestSymbol a) (hK : IsCompact K)
    (hk : A.SymbolSupported a K) (hi : K ⊆ (A.e i).source) :
    TransportSymbolOn (A.e i).target (A.prolong i a) := by
  have hc := hK.image_of_continuousOn ((A.e i).continuousOn.mono hi)
  have hs : A.e i '' K ⊆ (A.e i).target :=
    image_subset_iff.mpr fun _ h => (A.e i).map_source (hi h)
  have hz (x : E) (hx : x ∉ A.e i '' K) (ξ : E) : A.prolong i a (x,ξ) = 0 := by
    by_cases h : x ∈ (A.e i).target
    · rw [(prolong_eq (z := (x,ξ)) h).self_of_nhds]
      exact hk i x h (fun u => hx (A.unchart_image h u)) ξ
    exact indicator_of_notMem (show (x,ξ) ∉ Prod.fst ⁻¹' (A.e i).target from h) _
  refine ⟨?_, ?_, _, hc, hs, hz⟩
  · intro z hξ
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : z.1 ∈ (A.e i).target
    · exact (ha.smoothAt hx hξ).congr_of_eventuallyEq (prolong_eq hx)
    have he : A.prolong i a =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuousAt_fst.eventually (hc.isClosed.isOpen_compl.eventually_mem
        (show z.1 ∉ A.e i '' K from fun h => hx (hs h)))] with w hw
      exact hz w.1 hw w.2
    exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x ξ t ht
    by_cases hx : x ∈ (A.e i).target
    · simp only [Cover.prolong, mem_preimage, hx, indicator_of_mem, ha.homogeneous i _ hx ξ _ ht]
    simp [Cover.prolong,hx]

variable [T2Space M]

lemma TestSymbol.near (ha : A.TestSymbol a) {x : E} (hx : x ∈ (A.e i).target) :
    ∃ b : E × E → ℝ, TransportSymbolOn (A.e i).target b ∧
      ∀ ξ : E, b =ᶠ[𝓝 (x,ξ)] a i := by
  have hu := (A.e i).map_target hx
  obtain ⟨f,hf,h1⟩ := plateau (isCompact_singleton (x := (A.e i).symm x))
    (singleton_subset_iff.mpr hu)
  have hb := (ha.multiply hf.toWeight).prolong hf.compact (A.multiply_supported f a) hf.support
  refine ⟨_,hb,fun ξ => (prolong_eq hx).trans ?_⟩
  have he : ∀ᶠ u in 𝓝 ((A.e i).symm x), f u = 1 :=
    mem_interior_iff_mem_nhds.mp (h1 (mem_singleton _))
  filter_upwards [continuousAt_fst.eventually (((A.e i).continuousAt_symm hx).eventually he)]
    with w hw
  exact show f _ * _ = _ by rw [hw, one_mul]

end Cover

end VacuumTransport.Atlas
