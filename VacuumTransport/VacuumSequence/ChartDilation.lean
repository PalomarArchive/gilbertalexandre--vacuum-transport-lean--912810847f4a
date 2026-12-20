module

public import VacuumTransport.VacuumSequence.OpenChart

/-!
# Compressing a coordinate interval without changing its centre

A positive smooth integrable speed equal to one near zero gives
a bounded strictly increasing smooth map by taking its primitive.
Rescaling and translating gives a map into any prescribed interval
which agrees with the identity on a smaller interval.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence
namespace Compression

def core : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,one_lt_two⟩

def speed (t : ℝ) : ℝ := core t + (1 - core t) * (1 + t ^ 2)⁻¹

private lemma speed_smooth : Smooth speed := by
  have h : Smooth (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun x => by positivity)
  exact core.contDiff.add ((contDiff_const.sub core.contDiff).mul h)

private lemma speed_pos (t : ℝ) : 0 < speed t := by
  rcases core.nonneg (x := t) |>.eq_or_lt with ht | ht
  · rw [speed, ← ht, zero_add, sub_zero, one_mul]
    positivity
  exact add_pos_of_pos_of_nonneg ht (mul_nonneg (sub_nonneg.mpr core.le_one) (by positivity))

private lemma speed_integrable : Integrable speed := by
  refine (core.integrable.add integrable_inv_one_add_sq).mono'
    speed_smooth.continuous.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (speed_pos t).le, Pi.add_apply, speed]
  exact add_le_add_right (mul_le_of_le_one_left (by positivity) (sub_le_self _ core.nonneg)) _

def profile (t : ℝ) := ∫ s in (0 : ℝ)..t, speed s

private lemma profile_deriv (t : ℝ) : HasDerivAt profile (speed t) t :=
  intervalIntegral.integral_hasDerivAt_right speed_integrable.intervalIntegrable
    speed_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    speed_smooth.continuous.continuousAt

private lemma profile_smooth : Smooth profile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (profile_deriv x).differentiableAt, ?_⟩
  rw [show deriv profile = speed from funext fun x => (profile_deriv x).deriv]
  exact speed_smooth

private lemma profile_eq {t : ℝ} (ht : |t| ≤ 1) : profile t = t := by
  have he : EqOn speed (fun _ => 1) (uIcc 0 t) := by
    intro s hs
    have hu : |s| ≤ 1 := by
      rw [abs_le] at ht ⊢
      rcases mem_uIcc.mp hs with h|h <;> constructor <;> linarith
    have h : core s = 1 := core.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      (show ‖s‖ ≤ 1 from (Real.norm_eq_abs s).trans_le hu))
    simp [speed, h]
  rw [profile, intervalIntegral.integral_congr he, intervalIntegral.integral_const]
  simp

def budget := (∫ x, ‖speed x‖) + 1

private lemma budget_pos : 0 < budget :=
  add_pos_of_nonneg_of_pos (integral_nonneg fun _ => norm_nonneg _) one_pos

private lemma profile_lt (s : ℝ) : |profile s| < budget := by
  rw [← Real.norm_eq_abs, profile]
  refine lt_of_le_of_lt intervalIntegral.norm_integral_le_integral_norm_uIoc ?_
  exact lt_of_le_of_lt (setIntegral_le_integral speed_integrable.norm
    (Eventually.of_forall fun _ => norm_nonneg _)) (lt_add_one _)

/-- Positive scale chosen once for all coordinates of the target box. -/
def step (R : ℝ) := R / budget

lemma step_pos {R : ℝ} (hR : 0 < R) : 0 < step R := div_pos hR budget_pos

/-- A smooth coordinate compression centred at `c` into the open interval of radius `R`. -/
def squeeze (R c t : ℝ) : ℝ :=
  if 0 < R then c + step R * profile ((t - c) / step R) else t

lemma squeeze_smooth {R : ℝ} (hR : 0 < R) (c : ℝ) : Smooth (squeeze R c) := by
  rw [show squeeze R c = fun t => c + step R * profile ((t-c) / step R) from
    funext fun t => ite_eq_left hR]
  exact contDiff_const.add (contDiff_const.mul (profile_smooth.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

lemma squeeze_deriv_pos {R : ℝ} (hR : 0 < R) (c t : ℝ) : 0 < deriv (squeeze R c) t := by
  have hs := step_pos hR
  have hd : HasDerivAt (fun x => (x-c) / step R) (1 / step R) t :=
    ((hasDerivAt_id' t).sub_const c).div_const _
  have hf : HasDerivAt (squeeze R c)
      (step R * (speed ((t-c) / step R) * (1 / step R))) t := by
    rw [show squeeze R c = fun t => c + step R * profile ((t-c) / step R) from
    funext fun t => ite_eq_left hR]
    exact (((profile_deriv _).comp t hd).const_mul _).const_add _
  rw [hf.deriv]
  exact mul_pos hs (mul_pos (speed_pos _) (by positivity))

lemma squeeze_lt {R : ℝ} (hR : 0 < R) (c t : ℝ) : |squeeze R c t - c| < R := by
  have hs := step_pos hR
  rw [squeeze, ite_eq_left hR, add_sub_cancel_left, abs_mul, abs_of_pos hs]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (profile_lt _) hs) ?_
  exact div_mul_cancel₀ R budget_pos.ne'

lemma squeeze_eq {R c t : ℝ} (hR : 0 < R) (ht : |t - c| < step R) : squeeze R c t = t := by
  have hs := step_pos hR
  have h : |(t-c) / step R| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact ht.le
  rw [squeeze, ite_eq_left hR, profile_eq h, mul_div_cancel₀ _ hs.ne', add_sub_cancel]

end Compression
end VacuumTransport.Microlocal.VacuumSequence
