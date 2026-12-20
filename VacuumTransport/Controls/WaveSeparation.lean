module

public import VacuumTransport.Controls.WaveSymbol
public import VacuumTransport.Controls.WaveEscape
public import VacuumTransport.HarmonicAnalysis.SummedCaploc

/-!
# Spectral exclusion and the separated packet coefficient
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

variable (hm : 3 ≤ m) (K : ℤ) (Ψ : AngularFn m)

lemma sep_zero (hu : ‖U.v‖ = 1) {z : E}
    (hz : Tendsto (fun i => (U.r i)⁻¹ • V.p i) atTop (𝓝 z))
    (hs : 2 ^ (3-K) * ‖z‖ < (2:ℝ)) (x y : E) :
    Tendsto (fun i => (bands hm).symbol K Ψ (x + U.p i) (y + V.p i)) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => (U.r i)⁻¹ • (y+V.p i)) atTop (𝓝 z) := by
    simp_rw [smul_add]
    simpa only [Pi.inv_apply,zero_smul,zero_add] using
      (U.large.inv_tendsto_atTop.smul_const y).add hz
  refine tendsto_const_nhds.congr' ?_
  have ht : 2 ^ (3-K) * ‖z‖ < (2 : ℝ)*‖U.v‖ := by rwa [hu,mul_one]
  filter_upwards [(hl.norm.const_mul _).eventually_lt ((U.shifted x).norm.const_mul _) ht] with i h
  by_contra hc
  have hb := (sepSym_geometry (bands hm).lowSupport (bands hm).bandSupport
    (Ne.symm hc)).2.2.2.1
  simp only [norm_smul] at h
  apply (not_lt_of_ge (mul_le_mul_of_nonneg_left hb (norm_nonneg ((U.r i)⁻¹))))
  linarith only [h]

variable [NeZero m]

theorem separated (hu : U.v ≠ 0) (hv : ‖V.v‖ = 1)
    {j : ℕ → ℤ} (hj : ∀ i, V.r i = 2 ^ j i)
    (hz : Tendsto (fun i => (V.r i)⁻¹ • U.p i) atTop (𝓝 0))
    (hr : ∀ i, U.p i + V.p i + W.p i = 0) :
    Tendsto (fun i => act ((bands hm).symbol K Ψ)
      (U.wave χ i) (V.wave χ i) (W.wave χ i)) atTop
      (𝓝 (angularTest Ψ.val U.v V.v * (‖U.v‖ : ℂ) * ‖V.v‖ * ‖W.v‖ * ∫ x, χ x ^ 3)) := by
  refine resonant U V W χ ((bands hm).triSymbol K Ψ) (fun x y => ?_) hr
  have hv' : V.v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  simpa only [separator_zero_low K hv',one_mul] using symbol_limit U V hm K Ψ hu hv hj hz x y

end Beats

end VacuumTransport
