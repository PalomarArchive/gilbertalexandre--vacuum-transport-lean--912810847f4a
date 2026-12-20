module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13
public import VacuumTransport.HarmonicAnalysis.SquareVecComplete

/-!
# Joint angular tests in the separated sector

The chart radius is fixed after rescaling by `8δ`. The profile extends to the ambient
space, so the number of derivatives is the manuscript's `N₀` in dimension `2m`.
The multiplier on the third input will be centred at the antipode of the second centre.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Low-pass / annulus / annulus symbol of Lemma 17(3). The input `Φ` is evaluated
on the actual frequencies and is homogeneous in both slots in applications. -/
def sepSym (χ d : E → ℂ) (K : ℤ) (Φ : E → E → ℂ) (ξ η : E) : ℂ :=
  ∑' k : ℤ, χ ((2 : ℝ) ^ (K - k) • ξ) * Φ ξ η *
    d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ + η)))

/-- Cutoff hypotheses used for inserting an enlarged cap in a slot.
No derivative bound in this record is charged to the estimate. -/
structure IsEnlargedCap (δ : ℝ) (ν : E) (χ : E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ χ {0}ᶜ
  bdd : ∃ A : ℝ, ∀ ξ, ‖χ ξ‖ ≤ A
  mem : ∀ f : 𝓢(E, ℂ), MemLp (symbolOp χ f) 3 volume
  one : ∀ ξ, ξ ≠ 0 → ‖dirN ξ - ν‖ ≤ 7 * δ → χ ξ = 1

/-- Angular localization and the rescaled seminorm in Lemma 20(2). Values outside
the two positive chart hemispheres, including zero frequencies, are set to zero. -/
structure SepCapTest (δ : ℝ) (ν ω₁ : E) (Φ : E → E → ℂ) (B : ℝ) : Prop where
  support : ∀ ξ η, Φ ξ η ≠ 0 → ‖dirN ξ - ν‖ ≤ 2 * δ ∧ ‖dirN η - ω₁‖ ≤ 2 * δ
  chart : ∃ Ψ : E2 → ℂ, ContDiff ℝ (m + m + 2 * (m / 2 + 1) + 1 : ℕ) Ψ ∧
    Function.support Ψ ⊆ closedBall 0 2 ∧
    (∀ i ≤ m + m + 2 * (m / 2 + 1) + 1, ∀ z, ‖iteratedFDeriv ℝ i Ψ z‖ ≤ B) ∧
    ∀ ξ η, Φ ξ η = if 0 < ⟪ξ, ν⟫ ∧ 0 < ⟪η, ω₁⟫ then
      Ψ (jn ((8 : ℝ)⁻¹ • (δ⁻¹ • capChart ν ξ)) ((8 : ℝ)⁻¹ • (δ⁻¹ • capChart ω₁ η))) else 0

end VacuumTransport
end
