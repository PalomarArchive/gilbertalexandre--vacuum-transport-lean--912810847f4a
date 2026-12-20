module

public import VacuumTransport.VacuumSequence.TheoremOne

/-!
# Simultaneous vacuum transport with chart-dependent exponents

The transport proof on chart `i` uses its own `p i > 3`. For the later
comparison of measures one can forget part of an energy bound without
changing the family, the selected indices or the matrix defect.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ} [NeZero m] {p q : ℝ}

lemma Family.EnergyBound.lowerExponent {F : Family m} (h : F.EnergyBound p) (hle : q ≤ p) :
    F.EnergyBound q := by
  intro K hK
  obtain ⟨B,hB,hb⟩ := h K hK
  refine ⟨B,hB,fun k => (lintegral_mono fun x => ?_).trans (hb k)⟩
  exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr (F.weight_ge k x)) hle

namespace OpenChart

/-- Keep all chart fields and record a weaker local derivative bound. -/
def lowerExponent (S : OpenChart m p) (hq : 0 ≤ q) (hle : q ≤ p) : OpenChart m q where
  dom := S.dom
  isOpen_dom := S.isOpen_dom
  dim := S.dim
  g := S.g
  G := S.G
  reg := S.reg
  regG := S.regG
  vacuum := S.vacuum
  local_uniform := S.local_uniform
  gradient := by
    intro K hK hk
    obtain ⟨B,hB,hb⟩ := S.gradient K hK hk
    refine ⟨volume K + B,ENNReal.add_ne_top.mpr ⟨hK.measure_lt_top.ne,hB⟩,fun k => ?_⟩
    let v x := ENNReal.ofReal (arrAbs (dgF (chart (S.G k)) (coord m x)))
    calc
      _ ≤ ∫⁻ x in K, 1 + v x ^ p := by
        refine lintegral_mono fun x => ?_
        rcases le_total (v x) 1 with hx|hx
        · exact (ENNReal.rpow_le_one hx hq).trans le_self_add
        exact (ENNReal.rpow_le_rpow_of_exponent_le hx hle).trans le_add_self
      _ ≤ volume K + B := by
        rw [lintegral_add_left measurable_const,setLIntegral_const,one_mul]
        exact add_le_add le_rfl (hb k)

variable {S : OpenChart m p} {r : Selection} {μ : Measure (Xs m)}

lemma Associated.lowerExponent (h : S.Associated r μ) (hq : 0 ≤ q) (hle : q ≤ p) :
    (S.lowerExponent hq hle).Associated r μ := by
  intro x hx
  obtain ⟨W,a,hw,hr,he⟩ := h x hx
  let V : Patch (S.lowerExponent hq hle) :=
    ⟨W.U,W.isOpen,W.sub,W.full,W.en.lowerExponent hle,W.eq,W.eqG,W.χ,W.inside⟩
  exact ⟨V,a,hw,hr,he⟩

/-- Reinterpret a previously established solution. The equations and
their realizing defects do not depend on the exponent in the bound. -/
lemma EinsteinVlasov.lowerExponent (h : S.EinsteinVlasov r μ) (hq : 0 ≤ q) (hle : q ≤ p) :
    (S.lowerExponent hq hle).EinsteinVlasov r μ :=
  ⟨⟨h.associated.lowerExponent hq hle,h.finiteOn,h.even,h.null⟩,h.stress,h.transport⟩

/-- Countable simultaneous extraction. No uniform gap above three is required. -/
theorem vacuum_transport_chartwise {P : ℕ → ℝ} (A : ∀ i, OpenChart m (P i))
    (hp : ∀ i, 3 < P i) :
    ∃ (r : Selection) (μ : ℕ → Measure (Xs m)), ∀ i, (A i).EinsteinVlasov r (μ i) := by
  choose step ν hν using fun i =>
    (A i).extract (fun _ hx => (A i).local_family (hp i) hx)
  exact ⟨Selection.diagonal step,fun i => ν i (Selection.chain step i),
    fun i => ((hν i _).refine (Selection.diagonal_refines step i)).einsteinVlasov (hp i)⟩

end OpenChart
end VacuumTransport.Microlocal.VacuumSequence
end
