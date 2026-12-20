module

public import VacuumTransport.VacuumSequence.OpenBurnett
public import VacuumTransport.VacuumSequence.ChartCompression

/-!
# Vacuum transport without a prescribed wavelength

The input is a smooth vacuum metric sequence on an open domain, with
local uniform convergence to a smooth limit and the derivative bound
(M1). Both parts of (M2) hold for the same physical measure. In the
countable statement the selected indices are common to all the charts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace VacuumTransport.Microlocal.VacuumSequence.OpenChart

variable {m : ℕ} [NeZero m] {p : ℝ}

/-- Theorem 1 in an arbitrary coordinate domain. -/
theorem vacuum_transport (S : OpenChart m p) (hp : 3 < p) :
    ∃ (r : Selection) (μ : Measure (Xs m)), S.EinsteinVlasov r μ :=
  S.of_extensions hp (fun _ hx => S.local_family hp hx)

/-- Simultaneous extraction for countably many domains. -/
theorem vacuum_transport_countable (A : ℕ → OpenChart m p) (hp : 3 < p) :
    ∃ (r : Selection) (μ : ℕ → Measure (Xs m)), ∀ i, (A i).EinsteinVlasov r (μ i) :=
  countable_of_extensions A hp fun i _ hx => (A i).local_family hp hx

end VacuumTransport.Microlocal.VacuumSequence.OpenChart
end
