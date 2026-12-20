module

public import VacuumTransport.HarmonicAnalysis.SepCapTest

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Degree-zero extension of the angular test, zero on either frequency axis. -/
def angularTest (Ψ : E → E → ℝ) (ξ η : E) : ℂ :=
  if ξ ≠ 0 ∧ η ≠ 0 then (Ψ (dirN ξ) (dirN η) : ℂ) else 0

end VacuumTransport
end
