module

public import VacuumTransport.Atlas.GlobalBracket

/-!
# The global homogeneous transport equation

The partition is applied to the symbol before taking its bracket.
Differentiating the finite sum includes all derivatives of the
partition functions and proves their cancellation.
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

variable {A} {a : Symbol m} {K : Set M} {P : A.Partition}

lemma Partition.Covers.symbol_split (hP : P.Covers K)
    (hK : A.SymbolSupported a K) {i : ℕ} {z : E × E} (hx : z.1 ∈ (A.e i).target) :
    a i =ᶠ[𝓝 z] fun w => ∑ j ∈ P.s, A.multiply (P.χ j) a i w := by
  filter_upwards [continuousAt_fst.eventually ((A.e i).open_target.eventually_mem hx)] with w hw
  simp only [multiply, ← Finset.sum_mul]
  by_cases hu : (A.e i).symm w.1 ∈ K
  · rw [hP.sum_eq hu, one_mul]
  rw [← Prod.mk.eta (p := w), hK i _ hw hu, mul_zero]

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {r : Selection}
  {μ : ℕ → Measure (Xs m)}

lemma Fixed.bracket_split (h : A.Fixed X) (ha : A.TestSymbol a)
    (hK : A.SymbolSupported a K) (hP : P.Covers K) {i : ℕ} {z : Xs m}
    (hx : z.1 ∈ (A.e i).target) :
    bracket X a i z.1 z.2 =
      ∑ j ∈ P.s, bracket X (A.multiply (P.χ j) a) i z.1 z.2 := by
  let w := (z.1,(z.2 : E))
  have he := hP.symbol_split (z := w) hK hx
  have hd : ∀ j ∈ P.s, DifferentiableAt ℝ (A.multiply (P.χ j) a i) w := by
    intro j hj
    have hξ : w.2 ≠ 0 := ne_of_mem_sphere z.2.property one_ne_zero
    exact ((ha.multiply (P.cut j hj).toWeight).smoothAt (z := w) hx hξ).differentiableAt (by simp)
  simp only [h.bracket_unit hx, exactBracket_apply]
  rw [he.fderiv_eq, fderiv_fun_sum hd, sum_apply]

variable [T2Space M]

lemma Realized.transport_on_chart (h : A.Realized X r μ) (ha : A.TestSymbol a)
    (hK : IsCompact K) (hk : A.SymbolSupported a K) {i : ℕ} (hi : K ⊆ (A.e i).source) :
    h.integral (h.fixed.bracketTest ha) = 0 := by
  have he := h.integral_on_chart (h.fixed.bracketTest ha) hK (hk.bracket hK.isClosed X) hi
  have hb := ha.prolong hK hk hi
  have ht := ((h.solution i).transport _ (hb.mono (h.fixed.domains i).subset)).2
  refine he.2.trans (Eq.trans (integral_congr_ae ?_) ht)
  filter_upwards [h.ae_target i] with z hz
  change bracket X a i z.1 z.2 = exactBracket (X i).g (A.prolong i a) z
  rw [h.fixed.bracket_unit hz, exactBracket_apply, exactBracket_apply,
    (prolong_eq (a := a) (z := (z.1,(z.2 : E))) hz).fderiv_eq]

theorem Realized.transport (h : A.Realized X r μ) (ha : A.TestSymbol a) :
    h.integral (h.fixed.bracketTest ha) = 0 := by
  classical
  obtain ⟨K,hK,hk⟩ := ha.compact
  obtain ⟨P,hP⟩ := A.partition hK
  let B : ℕ → A.tests := fun j => if hj : j ∈ P.s then
    h.fixed.bracketTest (ha.multiply (P.cut j hj).toWeight) else 0
  have hz : h.integral (∑ j ∈ P.s, B j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [show B j = h.fixed.bracketTest (ha.multiply (P.cut j hj).toWeight) by simp [B,hj]]
    exact h.transport_on_chart _ (P.cut j hj).compact (A.multiply_supported (P.χ j) a)
      (P.cut j hj).support
  refine Eq.trans (h.integral_of_eq_on_null _ _ ?_) hz
  intro i x hx ξ hξ _
  let z : Xs m := (x, ⟨ξ,mem_sphere_zero_iff_norm.mpr hξ⟩)
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine (h.fixed.bracket_split (z := z) ha hk hP hx).trans (Finset.sum_congr rfl ?_)
  intro j hj
  simp only [B,dite_eq_left hj]
  rfl

end Cover

end VacuumTransport.Atlas
