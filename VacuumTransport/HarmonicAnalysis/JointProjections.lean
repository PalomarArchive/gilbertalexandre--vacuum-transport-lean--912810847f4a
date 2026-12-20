module

public import VacuumTransport.HarmonicAnalysis.JointTranslation

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Coordinate projections of the two-frequency Euclidean space. -/
def jointFst : E2 →L[ℝ] E where
  toFun := pr₁
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_pr₁

def jointSnd : E2 →L[ℝ] E where
  toFun := pr₂
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_pr₂

lemma pr₁_contDiff : ContDiff ℝ ∞ (pr₁ (m := m)) := jointFst.contDiff
lemma pr₂_contDiff : ContDiff ℝ ∞ (pr₂ (m := m)) := jointSnd.contDiff

end VacuumTransport
end
