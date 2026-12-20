module

public import VacuumTransport.Microlocal.Modulation
public import VacuumTransport.Microlocal.FourierNormalization

/-!
# Modulated compact waves and their normalized Fourier densities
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

/-- A frequency sequence with a specified limiting direction at scale r.
The limiting vector need not have length one. -/
structure Carrier (m : ℕ) where
  r : ℕ → ℝ
  p : ℕ → EuclideanSpace ℝ (Fin m)
  v : EuclideanSpace ℝ (Fin m)
  lower : ∀ i, 1 ≤ r i
  large : Tendsto r atTop atTop
  along : Tendsto (fun i => (r i)⁻¹ • p i) atTop (𝓝 v)

namespace Carrier

variable (T : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))

theorem positive (i : ℕ) : 0 < T.r i := lt_of_lt_of_le zero_lt_one (T.lower i)

theorem shifted (x : E) :
    Tendsto (fun i => (T.r i)⁻¹ • (x + T.p i)) atTop (𝓝 T.v) := by
  simp_rw [smul_add]
  simpa only [Pi.inv_apply,zero_smul,zero_add] using
    ((T.large.inv_tendsto_atTop.smul_const x).add T.along)

def wave (i : ℕ) : 𝓢(E, ℂ) :=
  ((2 * Real.pi * T.r i : ℂ)⁻¹) • SchwartzMap.smulLeftCLM ℂ (ewave (T.p i)) χ

theorem wave_apply (i : ℕ) (x : E) :
    T.wave χ i x = (2 * Real.pi * T.r i : ℂ)⁻¹ * (ewave (T.p i) x * χ x) := by
  simp [wave,SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ewave _)]

theorem fourier_wave (i : ℕ) (x : E) :
    𝓕 (T.wave χ i) (x + T.p i) = (2 * Real.pi * T.r i : ℂ)⁻¹ * 𝓕 χ x := by
  rw [wave,FourierSMul.fourier_smul,smul_apply,fourier_smulLeft_ewave,
    add_sub_cancel_right,smul_eq_mul]

theorem shifted_lam (i : ℕ) (x : E) :
    lamDensity (T.wave χ i) (x + T.p i) =
      (‖(T.r i)⁻¹ • (x + T.p i)‖ : ℂ) * 𝓕 χ x := by
  rw [lamDensity,← SchwartzMap.fourier_coe,T.fourier_wave,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (T.positive i))]
  push_cast
  have hr := T.positive i
  field_simp

theorem shifted_limit (x : E) :
    Tendsto (fun i => lamDensity (T.wave χ i) (x + T.p i)) atTop
      (𝓝 ((‖T.v‖ : ℂ) * 𝓕 χ x)) := by
  simp_rw [T.shifted_lam]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (T.shifted x).norm).mul_const _

end Carrier

end Beats

end VacuumTransport
