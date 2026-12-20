module

public import VacuumTransport.Atlas.BracketHomogeneity
public import VacuumTransport.Atlas.TransportPullback
public import VacuumTransport.Atlas.DegreeTwo
public import VacuumTransport.VacuumSequence.OpenTransport

/-!
# Canonical transport on overlapping charts

The exact bracket in the stress construction transforms with the
same square-length factor as the physical measure. Its integral
therefore agrees in both charts before applying the transport equation.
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

open Gluing
local notation "E" => Rm m

variable [NeZero m] {T : Transition m} {p : ℝ} {X Y : OpenChart m p} {r : Selection}
  {a : Rm m × Rm m → ℝ} {μ ν : Measure (Xs m)}

lemma exactBracket_sphereTest (hs : T.e.source ⊆ Y.dom)
    (ha : TransportSymbolOn T.e.source a) :
    exactBracket Y.g a =
      T.sphereTest (fun x ξ => canonical (hamiltonian Y.g) a (x,ξ)) := by
  funext z
  by_cases hz : z.1 ∈ T.e.source
  · rw [sphereTest_of_mem hz]
    exact (canonical_exact (smoothMetricAt_chart Y (hs hz)) a).symm
  rw [sphereTest, indicator_of_notMem (show z ∉ above T.e.source from hz)]
  exact not_not.mp fun hn => hz (ha.bracket_support Y.g hn)

theorem Compatible.exactBracket_pull1 (h : T.Compatible X Y r)
    (ha : TransportSymbolOn T.e.source a) :
    exactBracket X.g (T.pull1 a) = T.pull2 (exactBracket Y.g a) := by
  rw [exactBracket_sphereTest h.source ha]
  have hh : ∀ y ∈ T.e.source, ∀ w : E, w ≠ 0 → ∀ t : ℝ, 0 < t →
      Transition.canonical (hamiltonian Y.g) a (y,t • w) =
        t ^ 2 * Transition.canonical (hamiltonian Y.g) a (y,w) :=
    fun _ hy _ hw _ ht => canonical_homogeneous (smoothMetricAt_chart Y (h.source hy)) ha hw ht
  rw [pull2_sphereTest (f := fun y w => Transition.canonical (hamiltonian Y.g) a (y,w)) hh]
  funext z
  by_cases hz : z.1 ∈ T.e.target
  · rw [indicator_of_mem (show z ∈ above T.e.target from hz),
      ← canonical_exact (smoothMetricAt_chart X (h.target hz)) (T.pull1 a)]
    let w : E × E := (z.1,z.2)
    have he : T.pull1 a =ᶠ[𝓝 w] a ∘ T.lift := pull1_eq hz
    refine (canonical_congr EventuallyEq.rfl he).trans ?_
    exact h.canonical (z := w) hz (symbol_diff ha (T.A_ne hz))
  rw [indicator_of_notMem (show z ∉ above T.e.target from hz)]
  exact not_not.mp fun hn => hz ((pull1_symbol ha).bracket_support X.g hn)

/-- Chart compatibility gives integral covariance of the exact
degree-two bracket for every smooth degree-one symbol. No oddness
or transport-vanishing hypothesis is used. -/
theorem Compatible.integral_exactBracket (h : T.Compatible X Y r)
    (hX : X.Associated r μ) (hY : Y.Associated r ν)
    (ha : TransportSymbolOn T.e.source a) :
    Integrable (exactBracket Y.g a) ν ∧ Integrable (exactBracket X.g (T.pull1 a)) μ ∧
      (∫ z, exactBracket Y.g a z ∂ν) = ∫ z, exactBracket X.g (T.pull1 a) z ∂μ := by
  rw [h.exactBracket_pull1 ha, exactBracket_sphereTest h.source ha]
  obtain ⟨K,hK,hs,hc⟩ := ha.compact_x
  let f (x ξ : E) := Transition.canonical (hamiltonian Y.g) a (x,ξ)
  have hf : ContinuousOn (Function.uncurry f) (T.e.source ×ˢ ({0} : Set E)ᶜ) :=
    fun z hz => (canonical_continuous (z := z)
      (smoothMetricAt_chart Y (h.source hz.1)) ha hz.2).continuousWithinAt
  have hc' : ∀ y ∈ T.e.source, y ∉ K → ∀ w : E, ‖w‖ = 1 → f y w = 0 :=
    fun y _ hy w _ => canonical_support (z := (y,w)) hK.isClosed hc Y.g hy
  have hF := sphereTest_continuous hK hs hf hc'
  have hz := sphereTest_support hc'
  exact ⟨associated_integrable hY hK (hs.trans h.source) hF hz,
    h.pull2_integrable hX hK hs hF hz, h.transfer hX hY hK hs hF hz⟩

end Transition

end VacuumTransport.Atlas
