module

public import VacuumTransport.Controls.WaveModes

/-!
# Separation for ordered triples of the six real modes
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)


open FlatCubic
namespace Mode

variable (i j k : Mode)
variable {e n : EuclideanSpace ℝ (Fin m)}
variable (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
variable (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (hm : 3 ≤ m)
  {K : ℤ} (hK : 8 ≤ K) (Ψ : AngularFn m)

lemma ratio_lt (hK : 8 ≤ K) : (2:ℝ) ^ (3-K) * 1 < 2 := by
  rw [mul_one]
  exact lt_of_le_of_lt (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) one_lt_two

include he hn hK

lemma ordered (h : ¬ (i.h = 0 ∧ j.h ≠ 0)) (x y : E) :
    Tendsto (fun r => (bands hm).symbol K Ψ (x + (i.tone e n).p r)
      (y + (j.tone e n).p r)) atTop (𝓝 0) := by
  by_cases hc : i.h = 0 ↔ j.h = 0
  · have hr : (i.tone e n).r = (j.tone e n).r := by
      by_cases hi : i.h = 0
      · simp [tone,hi,hc.mp hi,slow]
      · simp [tone,hi,mt hc.mpr hi,rapid]
    refine sep_zero _ _ hm K Ψ (unit i he hn) (z := (j.tone e n).v) ?_ ?_ x y
    · rw [hr]
      exact (j.tone e n).along
    · rw [unit j he hn]
      exact ratio_lt hK
  have hi : i.h ≠ 0 := by
    intro h0
    exact h ⟨h0,fun h1 => hc (iff_of_true h0 h1)⟩
  have hj : j.h = 0 := by
    by_contra h'
    exact hc (iff_of_false hi h')
  refine sep_zero _ _ hm K Ψ (unit i he hn) (z := 0) ?_ (by simp) x y
  simpa only [tone,ite_eq_right hi,ite_eq_left hj,rapid] using slow_ratio ((j.l:ℝ) • e)

omit hK in
lemma resonant_modes [NeZero m] (h : hit i j k) (K : ℤ) :
    Tendsto (fun r => act ((bands hm).symbol K Ψ)
      ((i.tone e n).wave χ r) ((j.tone e n).wave χ r) ((k.tone e n).wave χ r)) atTop
      (𝓝 (angularTest Ψ.val (i.tone e n).v (j.tone e n).v * ∫ x, χ x ^ 3)) := by
  obtain ⟨hi,hj,h₁,h₂⟩ := h
  have hb (r : ℕ) :
      (i.tone e n).p r + (j.tone e n).p r + (k.tone e n).p r = 0 := by
    simpa [waveNumber,h₁,h₂] using congrFun (total i j k e n) r
  have hscale (r : ℕ) : (j.tone e n).r r = 2 ^ ((r:ℤ)+r) := by
    simpa [tone,hj,rapid] using high_dyadic r
  have hu := norm_ne_zero_iff.mp (show ‖(i.tone e n).v‖ ≠ 0 by rw [unit i he hn]; norm_num)
  have hs : Tendsto (fun r => ((j.tone e n).r r)⁻¹ • (i.tone e n).p r) atTop (𝓝 0) := by
    simpa only [tone,ite_eq_left hi,ite_eq_right hj,rapid] using slow_ratio ((i.l:ℝ) • e)
  simpa only [unit i he hn,unit j he hn,unit k he hn,Complex.ofReal_one,mul_one] using
    separated _ _ _ χ hm K Ψ hu (unit j he hn) hscale hs hb

theorem ordered_limit [NeZero m] :
    Tendsto (fun r => act ((bands hm).symbol K Ψ)
      ((i.tone e n).wave χ r) ((j.tone e n).wave χ r) ((k.tone e n).wave χ r)) atTop
      (𝓝 (if hit i j k then angularTest Ψ.val (i.tone e n).v (j.tone e n).v * ∫ x, χ x ^ 3
        else 0)) := by
  split
  · exact resonant_modes i j k he hn χ hm Ψ ‹_› K
  · rename_i hh
    by_cases h : i.h = 0 ∧ j.h ≠ 0
    · exact escaping _ _ _ _ ((bands hm).triSymbol K Ψ)
        (escape i j k he hn fun h' => hh ⟨h.1,h.2,h'⟩)
    exact symbol_zero _ _ _ _ ((bands hm).triSymbol K Ψ)
      (ordered i j he hn hm hK Ψ h)

end Mode

end Beats

end VacuumTransport
