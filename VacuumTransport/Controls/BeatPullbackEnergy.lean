module

public import VacuumTransport.Controls.BeatPullbackDefect

/-!
# Positive derivative energy despite zero physical measure

The `(1,2)` metric entry sees both high packets. Its first coordinate
derivative has square converging weakly to the square of the cutoff.
Consequently a nonzero cutoff produces a nonzero matrix defect, even
though the physical scalar measure vanishes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open scoped ComplexConjugate
open SquareModes

variable {χ : Cut 4} {t : ℝ}

lemma unit_multiplier : fmult (homExt (fun _ : E => (1:ℂ))) =
    ContinuousLinearMap.id ℂ (L2 4) := by
  have h : homExt (fun _ : E => (1:ℂ)) =ᵐ[volume] (fun _ => 1) := by
    have h0 : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton _
    filter_upwards [h0] with ξ hξ
    rw [homExt_of_ne hξ]
  exact (fmult_congr_ae (bdd_homExt continuous_const).memLp h).trans fmult_one

lemma sf_gradient (u : Cut 4) {φ : E → ℝ} (hφ : Bdd fun x => (φ x : ℂ)) (a : Fin 4) :
    sf ((dS u.sch a).toLp 2 volume) ((dS u.sch a).toLp 2 volume)
      (fun x => (φ x : ℂ)) (fun _ => 1) = ((∫ x, φ x * D a u x ^ 2 : ℝ) : ℂ) := by
  rw [sf,unit_multiplier,ContinuousLinearMap.id_apply,inner_mulOp_right hφ.memLp,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(dS u.sch a).coeFn_toLp 2 volume] with x hx
  rw [hx,u.dS_apply,Complex.conj_ofReal]
  push_cast
  ring

lemma mass_eq (χ : Cut 4) (φ : E → ℝ) :
    bumpMass χ.sch (fun x => (φ x : ℂ)) = ((∫ x, φ x * χ x ^ 2 : ℝ) : ℂ) := by
  rw [bumpMass,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Cut.sch_apply,Complex.norm_real,Real.norm_eq_abs]

lemma signed_weight (t : ℝ) (z : ℂ) : (∑ i,
    conj (weightsD t (1,2) 1 i) * weightsD t (1,2) 1 i * (1 * z)) = z := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_three,weightsD,coeffD,
    polar,Endpoint.axis,base,A,B,C,ev]
  ring_nf
  rw [Complex.I_sq, map_ofNat]
  ring

lemma actual_derivative_energy (χ : Cut 4) (ht : t ≠ 0) {φ : E → ℝ}
    (hφ : Bdd fun x => (φ x : ℂ)) :
    Tendsto (fun j => ∫ x, φ x * D 1 (difference (displacement χ t j) (1,2)) x ^ 2)
      atTop (𝓝 (∫ x, φ x * χ x ^ 2)) := by
  have h := derivative_defect χ ht (1,2) (1,2) 1 1 hφ (σ := fun _=> (1:ℂ)) continuous_const
  simp only [wave,sf_gradient _ hφ,signed_weight,mass_eq] at h
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

/-- Local derivative energy on the actual pullbacks, including both high packets. -/
theorem Tail.derivative_energy (T : Tail χ t) (ht : t ≠ 0) {φ : E → ℝ}
    (hφ : Bdd fun x => (φ x : ℂ)) :
    Tendsto (fun j => ∫ x, φ x * dgF (chart (T.pullback j)) (coord 4 x) 1 1 2 ^ 2)
      atTop (𝓝 (∫ x, φ x * χ x ^ 2)) := by
  simp only [T.derivative_eq]
  exact (actual_derivative_energy χ ht hφ).comp T.large

theorem Tail.nontrivial (T : Tail χ t) (ht : t ≠ 0) (hχ : ∃ x, χ x ≠ 0) :
    0 < (∫ x, χ x ^ 2) ∧
    Tendsto (fun j => ∫ x, dgF (chart (T.pullback j)) (coord 4 x) 1 1 2 ^ 2)
      atTop (𝓝 (∫ x, χ x ^ 2)) := by
  obtain ⟨x,hx⟩ := hχ
  constructor
  · apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    · exact χ.smooth.continuous.pow 2
    · simp only [sq]
      exact HasCompactSupport.mul_right (f := χ.fn) (f' := χ.fn) χ.compact
    · exact fun _ => sq_nonneg _
    · exact pow_ne_zero _ hx
  have h : Bdd (fun _ : E => ((1:ℝ) : ℂ)) := ⟨aestronglyMeasurable_const,1,by simp⟩
  simpa only [one_mul] using T.derivative_energy ht (φ:=fun _=>1) h

end VacuumTransport.Beats.Exchange
