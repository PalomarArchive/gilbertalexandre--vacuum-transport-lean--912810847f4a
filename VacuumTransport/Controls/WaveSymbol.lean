module

public import VacuumTransport.Controls.WaveResonance
public import VacuumTransport.HarmonicAnalysis.SeparatedDetection

/-!
# Dyadic dilation and the separated symbol on two carrier scales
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

variable (U V W : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
  {σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ}


lemma separator_dilate (K j : ℤ) (ξ η : E) :
    separator K ((2 : ℝ) ^ j • ξ) ((2 : ℝ) ^ j • η) = separator K ξ η := by
  simp only [separator,sepSym]
  rw [← (Equiv.addLeft j).tsum_eq (fun k : ℤ =>
    bumpC ((2 : ℝ) ^ (K-k) • ((2 : ℝ) ^ j • ξ)) * (1 : ℂ) *
      band ((2 : ℝ) ^ (-k) • ((2 : ℝ) ^ j • η)) *
      band ((2 : ℝ) ^ (-k) • (-((2 : ℝ) ^ j • ξ + (2 : ℝ) ^ j • η))))]
  refine tsum_congr fun k => ?_
  simp only [show Equiv.addLeft j k = j + k from rfl, ← smul_add,← smul_neg,smul_smul,
    ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    show K - (j+k) + j = K-k by ring, show -(j+k) + j = -k by ring]

lemma angular_limit (Ψ : AngularFn m) (hu : U.v ≠ 0) (hv : V.v ≠ 0) (x y : E) :
    Tendsto (fun i => angularTest Ψ.val (x+U.p i) (y+V.p i)) atTop
      (𝓝 (angularTest Ψ.val U.v V.v)) := by
  have hdir {v : E} (hv : v ≠ 0) : ContinuousAt dirN v :=
    contDiffOn_phaseDirection.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hv)
  have hd := ((hdir hu).tendsto.comp (U.shifted x)).prodMk_nhds
    ((hdir hv).tendsto.comp (V.shifted y))
  have hj := (angularExtension_smooth Ψ.smooth).continuous.comp continuous_jn
  have hh := hj.continuousAt.tendsto.comp hd
  simp only [Function.comp_def,dirN_smul (inv_pos.mpr (U.positive _)),
    dirN_smul (inv_pos.mpr (V.positive _)), angularExtension_apply] at hh
  exact hh

lemma symbol_limit (hm : 3 ≤ m) (K : ℤ) (Ψ : AngularFn m)
    (hu : U.v ≠ 0) (hv : ‖V.v‖ = 1) {j : ℕ → ℤ} (hj : ∀ i, V.r i = 2 ^ j i)
    {z : E} (hz : Tendsto (fun i => (V.r i)⁻¹ • U.p i) atTop (𝓝 z))
    (x y : E) : Tendsto (fun i => (bands hm).symbol K Ψ (x+U.p i) (y+V.p i)) atTop
      (𝓝 (separator K z V.v * angularTest Ψ.val U.v V.v)) := by
  have hl : Tendsto (fun i => (V.r i)⁻¹ • (x+U.p i)) atTop (𝓝 z) := by
    simp_rw [smul_add]
    simpa only [Pi.inv_apply,zero_smul,zero_add] using
      (V.large.inv_tendsto_atTop.smul_const x).add hz
  have hc := (separator_continuous_high K (p := (z,V.v)) hv).tendsto.comp
    (hl.prodMk_nhds (V.shifted y))
  simp only [Function.comp_def,Function.uncurry_def,hj,← zpow_neg,separator_dilate] at hc
  simp only [SepBands.symbol,sepSym_eq_mul (bands hm).low (bands hm).band K (angularTest Ψ.val)]
  exact hc.mul (angular_limit U V Ψ hu (norm_ne_zero_iff.mp (by rw [hv]; norm_num)) x y)

end Beats

end VacuumTransport
