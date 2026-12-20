module

public import VacuumTransport.VacuumSequence.Defect
public import VacuumTransport.VacuumSequence.OpenChart
public import VacuumTransport.VacuumSequence.TileEnergy

/-!
# Physical measures on an open chart

The local equality of measures is used as an intermediate property in the
gluing proof. The sequences on different patches may be different global
extensions. Their metric and defect agree on the patch.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff
noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

variable [NeZero m] {p : ℝ}

/-- Each point has a neighborhood on which the restriction is the actual
physical trace of a global vacuum sequence for the indicated metric. -/
def OpenChart.LocallyPhysical (S : OpenChart m p) (μ : Measure (Xs m)) : Prop :=
  ∀ x ∈ S.dom, ∃ U ∈ 𝓝 x, IsOpen U ∧ U ⊆ S.dom ∧
    ∃ (F : Family m) (χ : Cut m), F.EnergyBound p ∧ EqOn F.g S.g U ∧
      U ⊆ interior {y | χ y = 1} ∧
      μ.restrict (Prod.fst ⁻¹' U) = (F.physical χ).restrict (Prod.fst ⁻¹' U)

end VacuumTransport.Microlocal.VacuumSequence
end
