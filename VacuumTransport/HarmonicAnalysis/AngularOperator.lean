module

public import VacuumTransport.HarmonicAnalysis.AngularOrder

/-!
# Uniform angular bounds for the completed separated operators
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


local notation "E" => EuclideanSpace ℝ (Fin m)
open Transfer

lemma angular_pull_test (Ψ : E → E → ℝ) :
    angularTest (pull Ψ) = angularTest Ψ := by
  funext ξ η
  simp only [angularTest,pull,dirN_idem]

theorem SepBands.finite_bound (D : SepBands m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) (angularDomain m) →
      0 ≤ B → AngularBound Ψ B → ∀ K : ℤ, ∃ T : L3Tri m,
        RealizesTri (sepSym D.low D.band K (angularTest Ψ)) T ∧ ‖T‖ ≤ R * B := by
  obtain ⟨R,hR,h⟩ := sepAngular_joint D.dim D.lowCS D.bandCS D.lowSupport D.bandSupport
  obtain ⟨C,hC,hc⟩ := pull_bound (m := m)
  refine ⟨R*C,by positivity,fun Ψ B hΨ hB hb K => ?_⟩
  have hp := h K _ _ (hc Ψ B hΨ hB hb)
  simp only [angularExtension_apply,angular_pull_test] at hp
  obtain ⟨⟨_,hσ⟩,hb'⟩ := hp
  rw [mul_assoc]
  exact hσ.complete (by positivity) hb'

end VacuumTransport
