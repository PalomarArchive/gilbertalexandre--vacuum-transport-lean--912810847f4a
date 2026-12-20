module

public import VacuumTransport.Atlas.ChartTransfer

/-!
# Chart invariance of homogeneous degree-two observables

The observable need only be continuous away from the zero covector
on the open overlap. Its compact position support ensures integrability
on both sides, even when the chart measures have infinite total mass.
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

open Gluing

variable {T : Transition m} {K : Set (Rm m)} {f : Rm m → Rm m → ℝ}

/-- Restrict a cotangent test to the unit sphere above the overlap. -/
def sphereTest (T : Transition m) (f : Rm m → Rm m → ℝ) : Xs m → ℝ :=
  (above T.e.source).indicator fun z => f z.1 z.2

lemma sphereTest_of_mem {z : Xs m} (hz : z.1 ∈ T.e.source) :
    T.sphereTest f z = f z.1 z.2 :=
  indicator_of_mem (show z ∈ above T.e.source from hz) _

lemma sphereTest_support
    (hc : ∀ y ∈ T.e.source, y ∉ K → ∀ w : Rm m, ‖w‖ = 1 → f y w = 0)
    (z : Xs m) (hz : z.1 ∉ K) : T.sphereTest f z = 0 := by
  by_cases hy : z.1 ∈ T.e.source
  · rw [sphereTest_of_mem hy]
    exact hc _ hy hz _ (mem_sphere_zero_iff_norm.mp z.2.property)
  exact indicator_of_notMem (show z ∉ above T.e.source from hy) _

lemma sphereTest_continuous (hK : IsCompact K) (hk : K ⊆ T.e.source)
    (hf : ContinuousOn (Function.uncurry f) (T.e.source ×ˢ ({0} : Set (Rm m))ᶜ))
    (hc : ∀ y ∈ T.e.source, y ∉ K → ∀ w : Rm m, ‖w‖ = 1 → f y w = 0) :
    Continuous (T.sphereTest f) := by
  have hu : IsOpen (above T.e.source) := T.e.open_source.preimage continuous_fst
  refine supported_continuous (above_compact hK).isClosed hu (above_subset hk) ?_ ?_
  · let g := fun z : Xs m => (z.1, (z.2 : Rm m))
    have hg : Continuous g := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hm : MapsTo g (above T.e.source) (T.e.source ×ˢ ({0} : Set (Rm m))ᶜ) :=
      fun z h => ⟨h, ne_of_mem_sphere z.2.property one_ne_zero⟩
    exact (hf.comp hg.continuousOn hm).congr fun _ h => sphereTest_of_mem h
  · exact fun z hz => by_contra fun hn => hz (sphereTest_support hc z hn)

lemma pull2_sphereTest
    (hh : ∀ y ∈ T.e.source, ∀ w : Rm m, w ≠ 0 → ∀ t : ℝ, 0 < t →
      f y (t • w) = t ^ 2 * f y w) :
    T.pull2 (T.sphereTest f) =
      (above T.e.target).indicator (fun z : Xs m => f (T.e.symm z.1) (T.A z)) := by
  funext z
  by_cases hx : z.1 ∈ T.e.target
  · have hy := T.e.map_target hx
    have hn := norm_pos_iff.mpr (T.A_ne hx)
    rw [pull2_of_mem hx, T.move_eq hx,
      indicator_of_mem (show z ∈ above T.e.target from hx)]
    simp only [sphereTest, above, mem_preimage, hy, indicator_of_mem,
      n, hh _ hy _ (T.A_ne hx) _ (inv_pos.mpr hn), r]
    field_simp
  rw [pull2_zero hx, indicator_of_notMem (show z ∉ above T.e.target from hx)]

variable [NeZero m] {p : ℝ} {X Y : OpenChart m p} {r : Selection} {μ ν : Measure (Xs m)}

/-- For a fixed smooth nonlinear transition, the two coordinate
descriptions of every homogeneous degree-two observable give the same
finite integral along a common metric subsequence. -/
theorem Compatible.degree_two (h : T.Compatible X Y r)
    (hX : X.Associated r μ) (hY : Y.Associated r ν)
    (hK : IsCompact K) (hk : K ⊆ T.e.source)
    (hf : ContinuousOn (Function.uncurry f) (T.e.source ×ˢ ({0} : Set (Rm m))ᶜ))
    (hc : ∀ y ∈ T.e.source, y ∉ K → ∀ w : Rm m, ‖w‖ = 1 → f y w = 0)
    (hh : ∀ y ∈ T.e.source, ∀ w : Rm m, w ≠ 0 → ∀ t : ℝ, 0 < t →
      f y (t • w) = t ^ 2 * f y w) :
    IntegrableOn (fun z : Xs m => f z.1 z.2) (above T.e.source) ν ∧
      IntegrableOn (fun z : Xs m => f (T.e.symm z.1) (T.A z)) (above T.e.target) μ ∧
      (∫ z in above T.e.source, f z.1 z.2 ∂ν) =
        ∫ z in above T.e.target, f (T.e.symm z.1) (T.A z) ∂μ := by
  have hs := sphereTest_continuous hK hk hf hc
  have hz := sphereTest_support hc
  have hi := associated_integrable hY hK (hk.trans h.source) hs hz
  have hj := h.pull2_integrable hX hK hk hs hz
  have he := h.transfer hX hY hK hk hs hz
  have hy := measurable_above T.e.open_source.measurableSet
  have hx := measurable_above T.e.open_target.measurableSet
  rw [pull2_sphereTest hh, integrable_indicator_iff hx] at hj
  rw [pull2_sphereTest hh, sphereTest, integral_indicator hy, integral_indicator hx] at he
  exact ⟨(integrable_indicator_iff hy).mp hi, hj, he⟩

end Transition

end VacuumTransport.Atlas
