module

public import VacuumTransport.Atlas.GlobalTransport
public import VacuumTransport.Atlas.GlobalStress
public import VacuumTransport.Atlas.GlobalUniqueness
public import VacuumTransport.Atlas.MeasureCocycle
public import VacuumTransport.VacuumSequence.TheoremOne

/-!
# Vacuum transport on a countable smooth atlas

The common subsequence supplies the chart measures. Their
single-chart formulas determine one positive linear functional on
compactly supported degree-two observables. Both global equations
hold for this same functional.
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


variable [T2Space M] [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {A}

/-- Intrinsic assertions on the base. The Einstein pairing can be
computed with any smooth partition covering the tensor support. -/
structure Fixed.Equations (h : A.Fixed X) (L : A.tests →ₗ[ℝ] ℝ) : Prop where
  positive : ∀ F : A.tests, (∀ i, ∀ x ∈ (A.e i).target, ∀ ξ : Rm m,
    ‖ξ‖ = 1 → 0 ≤ F.val i x ξ) → 0 ≤ L F
  even : ∀ F : A.tests, L (reversed F) = L F
  null : ∀ F G : A.tests, (∀ i, ∀ x ∈ (A.e i).target, ∀ ξ : Rm m,
    ‖ξ‖ = 1 → qb_g ((X i).g x) (cv ξ) = 0 → F.val i x ξ = G.val i x ξ) → L F = L G
  stress : ∀ {v : Tensor m} (hv : A.TestTensor v) {K : Set M}, A.TensorSupported v K →
    ∀ {P : A.Partition}, P.Covers K →
      (∀ i ∈ P.s, Integrable (einDensity (X i).g (A.tensorPiece i (P.χ i) v))) ∧
      (∑ i ∈ P.s, ∫ y, einDensity (X i).g (A.tensorPiece i (P.χ i) v) y) = L (h.stressTest hv)
  transport : ∀ {a : Symbol m} (ha : A.TestSymbol a), L (h.bracketTest ha) = 0

lemma Realized.equations {r : Selection} {μ : ℕ → Measure (Xs m)}
    (h : A.Realized X r μ) : h.fixed.Equations h.integral :=
  ⟨h.integral_nonneg, h.integral_reversed, h.integral_of_eq_on_null,
    fun {_} hv {_} hk {_} hP => h.stress hv hk hP, fun {_} ha => h.transport ha⟩

/-- Global form of Theorem 1. Uniqueness refers to the
functional determined by the selected chart measures. -/
theorem Fixed.global_vacuum_transport (h : A.Fixed X) (hp : 3 < p) :
    ∃ (r : Selection) (μ : ℕ → Measure (Xs m)),
      (∀ i, (X i).EinsteinVlasov r (μ i)) ∧
      (∀ i j, (μ j).restrict (Gluing.above (A.change i j).e.source) =
        (A.change i j).transported (μ i)) ∧
      (∃! L : A.tests →ₗ[ℝ] ℝ, A.Represents μ L) ∧
      ∀ L : A.tests →ₗ[ℝ] ℝ, A.Represents μ L → h.Equations L := by
  obtain ⟨r,μ,hs⟩ := OpenChart.vacuum_transport_countable X hp
  have H : A.Realized X r μ := ⟨h,hs⟩
  refine ⟨r,μ,hs,fun i j => (h.compatible r i j).measure_eq (hs i).associated
    (hs j).associated, ⟨H.integral,H.represents,fun _ hL => hL.unique H.represents⟩,?_⟩
  intro L hL
  rw [hL.unique H.represents]
  exact H.equations

end Cover

end VacuumTransport.Atlas
