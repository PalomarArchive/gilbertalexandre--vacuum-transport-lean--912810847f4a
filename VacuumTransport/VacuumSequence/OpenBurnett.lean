module

public import VacuumTransport.VacuumSequence.OpenStress
public import VacuumTransport.VacuumSequence.OpenTransport
public import VacuumTransport.VacuumSequence.ChartDefect

/-!
# The Einstein and Liouville equations on an open chart

Both equations use the same nonnegative measure extracted from the
metric differences. The physical-trace property records the selected
indices, so that all the conclusions survive a further subsequence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace VacuumTransport.Microlocal.VacuumSequence
variable {m : ℕ} [NeZero m] {p : ℝ}

namespace OpenChart

/-- Both assertions of (M2), the physical defect, parity, null support,
and all finiteness and integrability statements. -/
structure EinsteinVlasov (S : OpenChart m p) (r : Selection) (μ : Measure (Xs m)) : Prop
    extends S.Physical r μ where
  stress : ∀ v : Rm m → Mat m, Continuous v → HasCompactSupport v →
    (∀ x, IsSymmM (v x)) → tsupport v ⊆ S.dom →
    Integrable (einDensity S.g v) ∧ Integrable (stressDensity S.g v) μ ∧
      (∫ y, einDensity S.g v y) = ∫ z, stressDensity S.g v z ∂μ
  transport : ∀ a : Rm m × Rm m → ℝ, TransportSymbolOn S.dom a →
    Integrable (exactBracket S.g a) μ ∧ (∫ z, exactBracket S.g a z ∂μ) = 0

theorem Physical.einsteinVlasov {S : OpenChart m p} {μ : Measure (Xs m)} {r : Selection}
    (h : S.Physical r μ) (hp : 3 < p) : S.EinsteinVlasov r μ :=
  ⟨h, fun _ hv hc hs hi => S.stress h.associated.locallyPhysical hv hc hs hi,
    fun _ ha => h.associated.locallyPhysical.transport hp ha⟩

lemma EinsteinVlasov.refine {S : OpenChart m p} {r s : Selection} {μ : Measure (Xs m)}
    (h : S.EinsteinVlasov s μ) (hr : r.Refines s) : S.EinsteinVlasov r μ :=
  ⟨h.toPhysical.refine hr, h.stress, h.transport⟩

theorem of_extensions (S : OpenChart m p) (hp : 3 < p) (h : S.HasLocalExtensions) :
    ∃ (r : Selection) (μ : Measure (Xs m)), S.EinsteinVlasov r μ := by
  obtain ⟨r,μ,hμ⟩ := S.extract h Selection.start
  exact ⟨_,μ,hμ.einsteinVlasov hp⟩

theorem countable_of_extensions (A : ℕ → OpenChart m p) (hp : 3 < p)
    (h : ∀ i, (A i).HasLocalExtensions) :
    ∃ (r : Selection) (μ : ℕ → Measure (Xs m)), ∀ i, (A i).EinsteinVlasov r (μ i) := by
  obtain ⟨r,μ,hμ⟩ := extract_countable A h
  exact ⟨r,μ,fun i => (hμ i).einsteinVlasov hp⟩

end OpenChart
end VacuumTransport.Microlocal.VacuumSequence
end
