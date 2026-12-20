module

public import VacuumTransport.HarmonicAnalysis.M10Bands
public import VacuumTransport.HarmonicAnalysis.AngularPrincipal

public import VacuumTransport.VacuumSequence.Angular

/-!
# Normalized cubic density on the conservation plane

Each field supplies a factor of `2π‖ξ‖`. The two derivatives of the
vertex and the degree-one test account for all three such factors.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

/-- The trilinear form on the three normalized Fourier densities.
The conservation law fixes the third argument. -/
def act (σ : E → E → ℂ) (f g h : S) : ℂ :=
  ∫ p : E × E, σ p.1 p.2 * lamDensity f p.1 * lamDensity g p.2 * lamDensity h (third p)

variable [NeZero m]

def vertex (b : LorentzMetric m) (A B C : FI m) (ξ η ζ : E) : ℝ :=
  Vhat_g b (toCov ξ) (toCov η) (toCov ζ) (Principal.unit A) (Principal.unit B) (Principal.unit C)

def m14 (b : LorentzMetric m) (a : Angular m) (A B C : FI m) (ξ η : E) : ℂ :=
  (((a ξ + a η + a (third (ξ,η))) * vertex b A B C ξ η (third (ξ,η)) /
    (‖ξ‖ * ‖η‖ * ‖third (ξ,η)‖) : ℝ) : ℂ)

def bands (hm : 3 ≤ m) : SepBands m where
  dim := hm
  low := bumpC
  band := band
  lowCS := isCS_bumpC
  bandCS := band_cs
  lowSupport := fun _ h => (bumpC_ne_zero_bound h).le
  bandSupport := band_core


end FlatCubic

end VacuumTransport
end
