module

public import VacuumTransport.Controls.WaveCubic
public import VacuumTransport.HarmonicAnalysis.AngularPrincipal

/-!
# Residual multiplier for one polarized wave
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


open Principal

variable [NeZero m]
variable (b : LorentzMetric m) (T : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
  (A : FI m → ℂ) (P : FI m)

omit [NeZero m] in
lemma Envelope.scale {G : E → ℝ} (h : Envelope G) {b : ℝ} (hb : 0 ≤ b) :
    Envelope (fun x => b * G x) := by
  obtain ⟨B,hB⟩ := h.bdd
  exact ⟨fun x => mul_nonneg hb (h.nonneg x),
    ⟨b*B, fun x => mul_le_mul_of_nonneg_left (hB x) hb⟩,
    h.measurable.const_mul b, h.integrable.const_mul b, by simpa using h.decay.const_mul b⟩

def projection (v : E) : ℂ := ∑ Q : FI m, (coefficient b P Q v : ℂ) * A Q

lemma projection_cont : Continuous (projection b A P) := by
  exact continuous_finsetSum _ fun Q _ =>
    (Complex.continuous_ofReal.comp (coefficient_smooth b P Q).continuous).mul continuous_const

lemma projection_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖projection b A P (dirN x)‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (projection_cont b A P).continuousOn
  refine ⟨M,(norm_nonneg _).trans (hM 0 (by simp)),fun x => hM _ ?_⟩
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [dirN]
  exact (norm_dirN hx).le

def packet (i : ℕ) (Q : FI m) : S := A Q • T.wave χ i

lemma packet_density (ha : ∀ i j, A (i,j) = A (j,i)) (i : ℕ) (x : E) :
    density b (packet T χ A i) P x = projection b A P (dirN x) * lamDensity (T.wave χ i) x := by
  have h (i₁ i₂ : Fin m) : packet T χ A i (i₁,i₂) = packet T χ A i (i₂,i₁) := by
    simp only [packet,ha i₁ i₂]
  rw [density_angular b h, projection, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [packet,lamDensity,lamDensity,← SchwartzMap.fourier_coe,← SchwartzMap.fourier_coe,
    FourierSMul.fourier_smul,smul_apply,smul_eq_mul]
  ring

lemma shifted_projection (hv : T.v ≠ 0) (x : E) :
    Tendsto (fun i => projection b A P (dirN (x+T.p i))) atTop (𝓝 (projection b A P (dirN T.v))) := by
  have hd : ContinuousAt dirN T.v :=
    contDiffOn_phaseDirection.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hv)
  simpa only [Function.comp_def,dirN_smul (inv_pos.mpr (T.positive _))] using
    ((projection_cont b A P).continuousAt.tendsto.comp (hd.tendsto.comp (T.shifted x)))

/-- A polarization in the kernel at the limiting direction suffices,
even when the actual carrier is shifted off the characteristic set. -/
theorem packet_small (ha : ∀ i j, A (i,j) = A (j,i)) (hv : T.v ≠ 0)
    (hp : projection b A P (dirN T.v) = 0) :
    Tendsto (fun i => eLpNorm (residual b (packet T χ A i) P) 3 volume) atTop (𝓝 0) := by
  simp_rw [residual_eq_inverse]
  obtain ⟨G,hg,hb⟩ := T.envelope χ
  obtain ⟨M,hm,hM⟩ := projection_bound b A P
  refine three_limit (p := T.p) (fun i => density_fourierData b (packet T χ A i) P)
    (hg.scale hm) (fun i x => ?_) (fun x => ?_)
  · rw [packet_density b T χ A P ha, norm_mul]
    exact mul_le_mul (hM _) (hb i x) (norm_nonneg _) hm
  · simp_rw [packet_density b T χ A P ha]
    simpa only [hp,zero_mul] using
      (shifted_projection b T A P hv x).mul (T.shifted_limit χ x)

theorem wave_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ‖LambdaL3 (T.wave χ i)‖ ≤ M := by
  obtain ⟨G,hg,hb⟩ := T.envelope χ
  exact field_bounded (fun i => lamDensity_fourierData (T.wave χ i)) hg hb

end Beats

end VacuumTransport
