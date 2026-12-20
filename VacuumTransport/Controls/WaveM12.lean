module

public import VacuumTransport.Controls.WaveProjection
public import VacuumTransport.Controls.WaveLinearity
public import VacuumTransport.HarmonicAnalysis.M10Residual

/-!
# Normalized principal equation for finite families of modulated waves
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


open Principal FlatCubic

variable [NeZero m]
variable (b : LorentzMetric m) (T : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
  (A : FI m → ℂ) (P : FI m)

variable {ι : Type*} [Fintype ι]

omit [NeZero m] in
lemma lam_sum (f : ι → S) (x : E) :
    lamDensity (∑ t, f t) x = ∑ t, lamDensity (f t) x := by
  simp only [lamDensity,← SchwartzMap.fourier_coe,FourierTransform.fourier_sum,
    sum_apply,Finset.mul_sum]

lemma residual_sum (f : ι → FI m → S) :
    residual b (fun Q => ∑ t, f t Q) P = ∑ t, residual b (f t) P := by
  simp_rw [residual_eq_inverse]
  rw [← inverse_sum (fun t => density b (f t) P)
    (fun t => (density_fourierData b (f t) P).integrable)]
  congr 1
  funext x
  simp only [density,lam_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem packet_m12 (ha : ∀ i j, A (i,j) = A (j,i)) (hv : T.v ≠ 0)
    (hp : ∀ P, projection b A P (dirN T.v) = 0) :
    M12Sequence b (packet T χ A) := by
  refine ⟨fun i a c => by simp only [packet,ha a c],?_,fun P => packet_small b T χ A P ha hv (hp P)⟩
  obtain ⟨M,hM,hw⟩ := wave_bound T χ
  obtain ⟨B,hB⟩ := (Set.finite_range (fun Q => ‖A Q‖)).bddAbove
  have hB' (Q) : ‖A Q‖ ≤ B := hB (mem_range_self Q)
  have hB0 := (norm_nonneg _).trans (hB' (0,0))
  refine ⟨B*M,mul_nonneg hB0 hM,fun i Q => ?_⟩
  change ‖lambdaOp (A Q • T.wave χ i)‖ ≤ _
  rw [map_smul,norm_smul]
  exact mul_le_mul (hB' Q) (hw i) (norm_nonneg _) hB0

theorem sum_m12 {w : ι → ℕ → FI m → S} (h : ∀ t, M12Sequence b (w t)) :
    M12Sequence b (fun i P => ∑ t, w t i P) := by
  refine ⟨fun i a c => Finset.sum_congr rfl fun t _ => (h t).symm i a c,?_,fun P => ?_⟩
  · choose M hM hw using fun t => (h t).bound
    refine ⟨∑ t, M t,Finset.sum_nonneg (fun t _ => hM t),fun i Q => ?_⟩
    change ‖lambdaOp (∑ t, w t i Q)‖ ≤ _
    rw [map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => hw t i Q)
  · have ht := tendsto_finsetSum Finset.univ fun t _ => (h t).small P
    simp only [Finset.sum_const_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun i => ?_
    rw [residual_sum b P (fun t => w t i)]
    exact eLpNorm_sum_le (by norm_num)

end Beats

end VacuumTransport
