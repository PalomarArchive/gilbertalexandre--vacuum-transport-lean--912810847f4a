module

public import VacuumTransport.VacuumSequence.VacuumCubic
public import VacuumTransport.VacuumSequence.PrincipalTransport
public import VacuumTransport.HarmonicAnalysis.TransportSymbol

/-!
# Transport for all separated probes inside a single cutoff

A single defect extraction works for every compact subregion and every
odd, degree-one angular probe. The intermediate cutoff is chosen after
the probe, with no effect on the measure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VacuumTransport.Microlocal.VacuumSequence
variable {m : ℕ} [NeZero m] {p : ℝ}

namespace Family
variable (S : Family m) (χ : Cut m)

theorem separated (hp : 3 < p) (hen : S.EnergyBound p) :
    SeparatedTransport S.g (S.physical χ) (interior {x | χ x = 1}) := by
  intro φ hφ a
  obtain ⟨η, hout, hin, -⟩ := plateau_in φ.compact isOpen_interior hφ
  let V : GaugeFreeTransportExact m := ⟨S, χ, η, φ, a, hin, hout⟩
  exact V.transport (V.cubic_zero hp hen)

lemma locallyFinite : IsLocallyFiniteMeasure (S.physical χ) := by
  refine ⟨fun z => ⟨{w | ‖w.1‖ ≤ ‖z.1‖ + 1}, ?_, (S.toSym χ).muPhys_lt_top _⟩⟩
  exact ((continuous_fst.norm.continuousAt (x := z)).eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le

end Family
end VacuumTransport.Microlocal.VacuumSequence
end
