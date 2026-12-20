module

public import VacuumTransport.VacuumSequence.CubicConvergence
public import VacuumTransport.VacuumSequence.M8Remainders
public import VacuumTransport.HarmonicAnalysis.M10Assembly

/-!
# From the angular estimates to the vacuum first variation

The physical waves on shrinking tiles satisfy the rescaled equation. Their
constant-coefficient limit comes from the cap and shell estimates. Summing the
tiles and undoing the localization proves vanishing of the cubic for the metric
sequence, including the skew probe on the two nested cutoffs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
namespace VacuumTransport.Microlocal

open VacuumSequence
variable {m : ℕ} [NeZero m] {p : ℝ}

/-- The rescaled constant-coefficient conclusion has no symbol estimates as hypotheses. -/
theorem VacuumSequence.flatLimit (hm : 4 ≤ m) (hp : 3 < p) (a : Angular m) :
    FlatLimit m p a := FlatCubic.cubic_tendsto hm hp a

namespace GaugeFreeTransportExact
variable (V : GaugeFreeTransportExact m)

/-- Vanishing of the actual variable-coefficient cubic in the vacuum expansion. -/
theorem cubic_zero (hp : 3 < p) (hen : V.seq.EnergyBound p) :
    Tendsto V.cubic atTop (𝓝 0) :=
  V.seq.tested_small V.angular hp hen (flatLimit V.seq.dim hp V.angular) V.nested V.inside

/-- (M8) on a vacuum metric sequence, after removing the full cubic. -/
theorem m8_zero (hp : 3 < p) (hen : V.seq.EnergyBound p) :
    Tendsto (fun k => ∫ x, V.principal k x) atTop (𝓝 0) :=
  V.principal_zero (V.cubic_zero hp hen)

end GaugeFreeTransportExact
end VacuumTransport.Microlocal
end
