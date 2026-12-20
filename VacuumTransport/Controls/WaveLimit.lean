module

public import VacuumTransport.Controls.WaveEntries

/-!
# A physical beat surviving (M12) with no (M9) bound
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

open Principal FlatCubic Microlocal.VacuumSequence
open Control1 (s H e n)
namespace First

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "H₁" => Control1.H
local notation "H₂" => Control1.E

variable (χ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))

theorem separated_limit (K : ℤ) (hK : 8 ≤ K) :
    Tendsto (fun r => finSum (leadingFamily minkowskiMetric test (by decide) K) (waves χ r))
      atTop (𝓝 ((s:ℂ)^3 / (4*Complex.I) * ∫ x, χ x ^ 3)) := by
  rw [← four_entries]
  exact Mode.trilinear_limit norm_light norm_fast χ (by decide) hK (components H₁)
    (components H₂) (leadingTest minkowskiMetric test)

theorem cubic_limit :
    Tendsto (fun r => Complex.I / 3 * finSum (m14 minkowskiMetric test) (waves χ r))
      atTop (𝓝 ((s:ℂ)^3 / 4 * ∫ x, χ x ^ 3)) := by
  convert transfer_limit minkowskiMetric test (le_refl _) (m12 χ) (separated_limit χ) using 2
  field_simp

theorem no_forcing (hχ : (∫ x, χ x ^ 3) ≠ 0) {p : ℝ} (hp : 3 < p) :
    ∀ D, IsEmpty (Mixed.M9Sequence p (frozen minkowskiMetric) D (waves χ)) := by
  refine incompatible_forcing minkowskiMetric test (le_refl _) hp (m12 χ) ?_ (separated_limit χ)
  have hs : s ≠ 0 := by intro h; have := Control1.s_sq; rw [h] at this; norm_num at this
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs))
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)) hχ

end First

end Beats

end VacuumTransport
