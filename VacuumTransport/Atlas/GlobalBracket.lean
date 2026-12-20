module

public import VacuumTransport.Atlas.GlobalSymbol
public import VacuumTransport.Atlas.GlobalSupport

/-!
# The Poisson bracket as a global observable

Differentiation precedes restriction to unit covectors. The true
Hamiltonians transform by the cotangent lift, so the local formulas
for the bracket agree throughout the overlaps.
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


open Transition
local notation "E" => Rm m

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {A} {a : Symbol m}

/-- Local formulas for the global transport test. -/
def bracket (X : ℕ → OpenChart m p) (a : Symbol m) : Formula m :=
  fun i x ξ => canonical (hamiltonian (X i).g) (a i) (x,ξ)

lemma Fixed.bracket_unit (h : A.Fixed X) {i : ℕ} {z : Xs m}
    (hx : z.1 ∈ (A.e i).target) :
    bracket X a i z.1 z.2 = exactBracket (X i).g (a i) z := by
  rw [h.domains] at hx
  exact canonical_exact (smoothMetricAt_chart _ hx) _

lemma Fixed.bracket_overlap (h : A.Fixed X) (ha : A.TestSymbol a) (i j : ℕ)
    (x : E) (hx : x ∈ (A.change i j).e.target) (ξ : E) (hξ : ξ ≠ 0) :
    bracket X a i x ξ = bracket X a j ((A.change i j).e.symm x) ((A.change i j).fiber x ξ) := by
  let T := A.change i j
  let z := (x,ξ)
  have he : a i =ᶠ[𝓝 z] a j ∘ T.lift := by
    filter_upwards [continuousAt_fst.eventually (T.e.open_target.eventually_mem hx),
      continuousAt_snd.eventually_ne hξ] with w hw hn
    exact ha.overlap i j w hw hn
  have hd := ha.smoothAt (i := j) (z := T.lift z)
    (A.source_subset i j (T.e.map_target hx)) (T.fiber_ne hx hξ)
  exact (canonical_congr EventuallyEq.rfl he).trans
    ((h.compatible Selection.start i j).canonical (z := z) hx (hd.differentiableAt (by simp)))

variable [T2Space M]

omit [T2Space M] in
lemma SymbolSupported.bracket {K : Set M} (ha : A.SymbolSupported a K)
    (hK : IsClosed K) (X : ℕ → OpenChart m p) : A.Supported (Cover.bracket X a) K := by
  intro i x hx hu ξ _
  have he : a i =ᶠ[𝓝 (x,ξ)] fun _ => 0 := by
    filter_upwards [continuousAt_fst.eventually ((A.e i).open_target.eventually_mem hx),
      continuousAt_fst.eventually (((A.e i).continuousAt_symm hx).eventually
        (hK.isOpen_compl.eventually_mem hu))] with w hw hk
    exact ha i _ hw hk _
  simp only [Cover.bracket, canonical, he.fderiv_eq, fderiv_const_apply, zero_apply,
    mul_zero, sub_zero, Finset.sum_const_zero]

theorem Fixed.observable_bracket (h : A.Fixed X) (ha : A.TestSymbol a) :
    A.Observable (bracket X a) := by
  refine ⟨?_, ?_, h.bracket_overlap ha, ?_⟩
  · intro i z hz
    obtain ⟨b,hb,he⟩ := ha.near hz.1
    have hg := smoothMetricAt_chart (X i) ((h.domains i).subset hz.1)
    have hc := canonical_continuous (z := z) hg hb hz.2
    apply ContinuousAt.continuousWithinAt
    refine hc.congr ?_
    filter_upwards [(he z.2).eventuallyEq_nhds] with w hw
    exact canonical_congr EventuallyEq.rfl hw
  · intro i x hx ξ hξ t ht
    obtain ⟨b,hb,he⟩ := ha.near hx
    have hg := smoothMetricAt_chart (X i) ((h.domains i).subset hx)
    unfold bracket
    rw [← canonical_congr (F := hamiltonian (X i).g) EventuallyEq.rfl (he (t • ξ)),
      ← canonical_congr (F := hamiltonian (X i).g) EventuallyEq.rfl (he ξ)]
    exact canonical_homogeneous hg hb hξ ht
  obtain ⟨K,hK,hc⟩ := ha.compact
  exact ⟨K,hK,hc.bracket hK.isClosed X⟩

def Fixed.bracketTest (h : A.Fixed X) (ha : A.TestSymbol a) : A.tests :=
  ⟨bracket X a,h.observable_bracket ha⟩

end Cover

end VacuumTransport.Atlas
