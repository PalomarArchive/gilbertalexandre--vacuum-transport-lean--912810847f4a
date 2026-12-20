module

public import VacuumTransport.Atlas.CotangentComposition

/-!
# Preservation of the canonical bracket by a smooth chart change

This identifies the local cotangent lift with the coordinate lift,
including its derivatives, on the open overlap.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable (T : Transition m)

local notation "V" => (Fin m → ℝ)
local notation "E" => Rm m


def canonical (F H : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ i, (fderiv ℝ F z (0, ev i) * fderiv ℝ H z (ev i, 0) -
    fderiv ℝ F z (ev i, 0) * fderiv ℝ H z (0, ev i))

lemma canonical_congr {F F' H H' : E × E → ℝ} {z : E × E}
    (hF : F =ᶠ[𝓝 z] F') (hH : H =ᶠ[𝓝 z] H') :
    canonical F H z = canonical F' H' z := by
  simp only [canonical, hF.fderiv_eq, hH.fderiv_eq]

private abbrev unchart (m : ℕ) :=
  (coord m).symm.prodCongr (coord m).symm

private lemma unchart_ebasis (i : Fin m) :
    (coord m).symm (ebasis i) = ev i := by
  ext j
  simp [ev, ebasis, coord, PiLp.single_apply]

private lemma canonical_unchart (F H : E × E → ℝ) (z : V × V) :
    canonical F H (unchart m z) =
      poissonBracket (F ∘ unchart m) (H ∘ unchart m) z := by
  unfold poissonBracket dxP dξP canonical
  simp only [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, unchart, ContinuousLinearEquiv.prodCongr_apply,
    unchart_ebasis, map_zero]

private def asCoord (T : Transition m) : V → V :=
  coord m ∘ T.e ∘ (coord m).symm

private lemma asCoord_contDiff {x : V} (h : (coord m).symm x ∈ T.e.source) :
    ContDiffAt ℝ ∞ (asCoord T) x :=
  (coord m).contDiff.contDiffAt.comp x
    ((T.smooth.contDiffAt (T.e.open_source.mem_nhds h)).comp x
      (coord m).symm.contDiff.contDiffAt)

private lemma asCoord_inv {x : V} (h : (coord m).symm x ∈ T.e.target) :
    asCoord T (asCoord T.symm x) = x := by
  simp only [asCoord, Function.comp_apply, symm, ContinuousLinearEquiv.symm_apply_apply,
    T.e.right_inv h, ContinuousLinearEquiv.apply_symm_apply]

private lemma lift_unchart :
    T.lift ∘ unchart m = unchart m ∘ cotangentLift (asCoord T.symm) (asCoord T) := by
  funext z
  simp only [Function.comp_apply, unchart, ContinuousLinearEquiv.prodCongr_apply, lift,
    cotangentLift, asCoord, symm, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, unchart_ebasis, fiber]
  rfl

theorem canonical_lift {F H : E × E → ℝ} {z : E × E} (h : z.1 ∈ T.e.target)
    (hF : DifferentiableAt ℝ F (T.lift z)) (hH : DifferentiableAt ℝ H (T.lift z)) :
    canonical (F ∘ T.lift) (H ∘ T.lift) z = canonical F H (T.lift z) := by
  obtain ⟨⟨x,ξ⟩,rfl⟩ := (unchart m).surjective z
  change (coord m).symm x ∈ T.e.target at h
  have hm : (coord m).symm (asCoord T.symm x) ∈ T.e.source := by
    rw [asCoord, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact T.e.map_target h
  have hφ := (T.symm.asCoord_contDiff h).differentiableAt (by simp)
  have hψ := (T.asCoord_contDiff hm).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hφψ : ∀ᶠ y in 𝓝 (asCoord T.symm x), asCoord T.symm (asCoord T y) = y := by
    filter_upwards [((coord m).symm.continuousAt.eventually
      (T.e.open_source.eventually_mem hm))] with y hy
    exact T.symm.asCoord_inv hy
  have hz := congrFun T.lift_unchart (x,ξ)
  simp only [Function.comp_apply] at hz
  rw [hz] at hF hH
  rw [canonical_unchart, hz, canonical_unchart, Function.comp_assoc, Function.comp_assoc,
    T.lift_unchart, ← Function.comp_assoc, ← Function.comp_assoc]
  exact poissonBracket_cotangentLift hφ hψ (T.asCoord_inv h) hφψ
    (hF.comp _ (unchart m).differentiableAt) (hH.comp _ (unchart m).differentiableAt)

end Transition

end VacuumTransport.Atlas
