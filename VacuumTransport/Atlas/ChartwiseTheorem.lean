module

public import VacuumTransport.Atlas.GlobalTheorem
public import VacuumTransport.VacuumSequence.ChartwiseExponent

/-!
# Vacuum transport with an independent local exponent in every chart

Each Einstein–Vlasov solution is obtained at its own exponent. Recording
the cubic bounds afterwards puts the same solutions in the common type
used for the overlap and partition arguments.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace VacuumTransport.Atlas.Cover

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ} [NeZero m] {P : ℕ → ℝ}

/-- A common chart type for coordinate comparisons. All domains, metrics
and metric sequences are unchanged. -/
def cubicCharts (X : ∀ i, OpenChart m (P i)) (hp : ∀ i, 3 < P i) :
    ℕ → OpenChart m 3 :=
  fun i => (X i).lowerExponent (by norm_num) (hp i).le

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Cover M m}

/-- Global Theorem 1 with no common exponent greater than three. The
fixed-atlas condition tests only domains and changes of coordinates. -/
theorem global_vacuum_transport_chartwise (X : ∀ i, OpenChart m (P i)) (hp : ∀ i, 3 < P i)
    (h : A.Fixed (cubicCharts X hp)) :
    ∃ (r : Selection) (μ : ℕ → Measure (Xs m)),
      (∀ i, (X i).EinsteinVlasov r (μ i)) ∧
      (∀ i j, (μ j).restrict (Gluing.above (A.change i j).e.source) =
        (A.change i j).transported (μ i)) ∧
      (∃! L : A.tests →ₗ[ℝ] ℝ, A.Represents μ L) ∧
      ∀ L : A.tests →ₗ[ℝ] ℝ, A.Represents μ L → h.Equations L := by
  obtain ⟨r,μ,hs⟩ := OpenChart.vacuum_transport_chartwise X hp
  have H : A.Realized (cubicCharts X hp) r μ :=
    ⟨h,fun i => (hs i).lowerExponent (q := 3) (by norm_num) (hp i).le⟩
  refine ⟨r,μ,hs,fun i j => (h.compatible r i j).measure_eq (H.solution i).associated
    (H.solution j).associated, ⟨H.integral,H.represents,fun _ hL => hL.unique H.represents⟩,?_⟩
  intro L hL
  rw [hL.unique H.represents]
  exact H.equations

end VacuumTransport.Atlas.Cover
end
