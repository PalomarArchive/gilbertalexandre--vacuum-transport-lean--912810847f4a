module

public import VacuumTransport.Controls.WaveSeparation

/-!
# Two distinct dyadic scales and arbitrary translated tones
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


def low (i : ℕ) : ℝ := 2 ^ i

def high (i : ℕ) : ℝ := low i * low i

lemma low_one (i : ℕ) : 1 ≤ low i := one_le_pow₀ (by norm_num)

lemma low_pos (i : ℕ) : 0 < low i := one_pos.trans_le (low_one i)

lemma high_one (i : ℕ) : 1 ≤ high i := one_le_mul_of_one_le_of_one_le (low_one i) (low_one i)

lemma high_pos (i : ℕ) : 0 < high i := one_pos.trans_le (high_one i)

lemma high_dyadic (i : ℕ) : high i = 2 ^ ((i:ℤ) + i) := by
  rw [high,low,zpow_add₀ (by norm_num),zpow_natCast]

lemma low_large : Tendsto low atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

lemma high_large : Tendsto high atTop atTop :=
  low_large.atTop_mul_atTop₀ low_large

def slow (x : E) : Carrier m where
  r := low
  p i := low i • x
  v := x
  lower := low_one
  large := low_large
  along := by simp only [inv_smul_smul₀ (low_pos _).ne']; exact tendsto_const_nhds

def rapid (x y : E) : Carrier m where
  r := high
  p i := low i • x + high i • y
  v := y
  lower := high_one
  large := high_large
  along := by
    have h (i : ℕ) : (high i)⁻¹ * low i = (low i)⁻¹ := by
      unfold high
      have := low_pos i
      field_simp
    simp only [smul_add, inv_smul_smul₀ (high_pos _).ne',smul_smul, h]
    simpa only [Pi.inv_apply,zero_smul,zero_add] using
      (low_large.inv_tendsto_atTop.smul_const x).add_const y

lemma slow_ratio (x : E) :
    Tendsto (fun i => (high i)⁻¹ • (slow x).p i) atTop (𝓝 0) := by
  simpa only [rapid,slow,smul_zero,add_zero] using (rapid x 0).along

def waveNumber (x y : E) (i : ℕ) := low i • x + high i • y

lemma fast_escape {z : ℕ → E} {r : ℕ → ℝ} {v : E}
    (hr : Tendsto r atTop atTop) (ht : Tendsto (fun i => (r i)⁻¹ • z i) atTop (𝓝 v))
    (hv : v ≠ 0) : Tendsto z atTop (cocompact E) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  have h := hr.atTop_mul_pos (norm_pos_iff.mpr hv) ht.norm
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  simp [norm_smul,abs_of_pos hi, mul_inv_cancel_left₀ hi.ne']

lemma waveNumber_escape {x y : E} (h : ¬ (x = 0 ∧ y = 0)) :
    Tendsto (waveNumber x y) atTop (cocompact E) := by
  by_cases hy : y = 0
  · subst y
    unfold waveNumber
    simpa only [smul_zero,add_zero,slow] using
      fast_escape low_large (slow x).along (fun hx => h ⟨hx,rfl⟩)
  · exact fast_escape high_large (rapid x y).along hy

end Beats

end VacuumTransport
