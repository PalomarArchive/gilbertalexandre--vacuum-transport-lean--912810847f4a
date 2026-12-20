module

public import VacuumTransport.Atlas.CotangentComposition
public import VacuumTransport.Atlas.Compatible

/-!
# Cocycle and inversion laws on the normalized cosphere

Both the coordinate transformation and the square of the length
factor compose on triple overlaps. The metric subsequence relations
are stable under these same operations.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

open Gluing

variable (T U : Transition m)

lemma move_target {z : Xs m} (h : z.1 ∈ T.e.target) :
    (T.move z).1 ∈ T.e.source := by
  rw [T.move_eq h]
  exact T.e.map_target h

lemma comp_target_move {z : Xs m} (h : z.1 ∈ T.e.target) :
    z.1 ∈ (T.comp U).e.target ↔ (T.move z).1 ∈ U.e.target := by
  rw [T.comp_target U, T.move_eq h]
  exact and_iff_right h

lemma comp_A {z : Xs m} (h : z.1 ∈ (T.comp U).e.target) :
    (T.comp U).A z = ‖T.A z‖ • U.A (T.move z) := by
  have hp := norm_ne_zero_iff.mpr (T.A_ne h.1)
  rw [A_eq_fiber, T.comp_fiber U h, T.move_eq h.1, U.A_eq_fiber]
  change U.fiber _ (T.A z) = ‖T.A z‖ • U.fiber _ (‖T.A z‖⁻¹ • T.A z)
  rw [fiber_smul, smul_inv_smul₀ hp]

theorem comp_r {z : Xs m} (h : z.1 ∈ (T.comp U).e.target) :
    (T.comp U).r z = T.r z * U.r (T.move z) := by
  simp only [r, T.comp_A U h, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]

theorem comp_move {z : Xs m} (h : z.1 ∈ (T.comp U).e.target) :
    (T.comp U).move z = U.move (T.move z) := by
  have hp := norm_ne_zero_iff.mpr (T.A_ne h.1)
  have ht := (T.comp_target_move U h.1).mp h
  rw [(T.comp U).move_eq h, U.move_eq ht]
  apply Prod.ext
  · simp only [T.move_eq h.1]
    rfl
  · apply Subtype.ext
    change (T.comp U).n z = U.n (T.move z)
    rw [n, T.comp_A U h, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    rfl

lemma A_symm_move {z : Xs m} (h : z.1 ∈ T.e.target) :
    T.symm.A (T.move z) = ‖T.A z‖⁻¹ • (z.2 : Rm m) := by
  rw [T.move_eq h, A_eq_fiber]
  change T.symm.fiber (T.e.symm z.1) (‖T.A z‖⁻¹ • T.A z) = _
  rw [fiber_smul, A_eq_fiber, T.fiber_symm h]

theorem r_mul_symm {z : Xs m} (h : z.1 ∈ T.e.target) :
    T.r z * T.symm.r (T.move z) = 1 := by
  have hp := norm_ne_zero_iff.mpr (T.A_ne h)
  rw [r, r, T.A_symm_move h, norm_smul, norm_inv,
    Real.norm_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp z.2.property,
    mul_one, ← mul_pow, mul_inv_cancel₀ hp, one_pow]

theorem symm_move {z : Xs m} (h : z.1 ∈ T.e.target) :
    T.symm.move (T.move z) = z := by
  rw [T.symm.move_eq (T.move_target h)]
  apply Prod.ext
  · simp only [T.move_eq h]
    exact T.e.right_inv h
  · apply Subtype.ext
    change T.symm.n (T.move z) = z.2
    rw [n, T.A_symm_move h, norm_smul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp z.2.property,
      mul_one, inv_inv, smul_inv_smul₀ (norm_ne_zero_iff.mpr (T.A_ne h))]

theorem comp_pull2 (F : Xs m → ℝ) :
    (T.comp U).pull2 F = T.pull2 (U.pull2 F) := by
  funext z
  by_cases h : z.1 ∈ T.e.target
  · rw [pull2_of_mem h]
    by_cases hu : z.1 ∈ (T.comp U).e.target
    · rw [pull2_of_mem hu, pull2_of_mem ((T.comp_target_move U h).mp hu),
        T.comp_r U hu, T.comp_move U hu, mul_assoc]
    rw [pull2_zero hu, pull2_zero (mt (T.comp_target_move U h).mpr hu), mul_zero]
  rw [pull2_zero h, pull2_zero (show z.1 ∉ (T.comp U).e.target from fun hz => h hz.1)]

theorem pull2_symm (F : Xs m → ℝ) :
    T.pull2 (T.symm.pull2 F) = (above T.e.target).indicator F := by
  funext z
  by_cases h : z.1 ∈ T.e.target
  · rw [pull2_of_mem h, pull2_of_mem (show (T.move z).1 ∈ T.symm.e.target from T.move_target h),
      ← mul_assoc, T.r_mul_symm h, one_mul, T.symm_move h,
      indicator_of_mem (show z ∈ above T.e.target from h)]
  rw [pull2_zero h, indicator_of_notMem (show z ∉ above T.e.target from h)]

variable [NeZero m] {T U} {p : ℝ} {X Y Z : OpenChart m p} {r : Selection}

theorem Compatible.comp (hT : T.Compatible X Y r) (hU : U.Compatible Y Z r) :
    (T.comp U).Compatible X Z r := by
  refine ⟨fun _ h => hT.target h.1, fun _ h => hU.source h.1, ?_⟩
  filter_upwards [hT.sequence, hU.sequence] with k hk hl
  intro w hw
  rw [hl _ hw.1, hk (U.e w) hw.2, T.comp_J U hw, Matrix.transpose_mul]
  simp only [mul_assoc]
  rfl

theorem Compatible.symm (hT : T.Compatible X Y r) : T.symm.Compatible Y X r := by
  refine ⟨hT.source, hT.target, ?_⟩
  filter_upwards [hT.sequence] with k hk
  intro x hx
  change (X.G _ _).mat = _ * (Y.G _ (T.e.symm x)).mat * _
  rw [hk _ (T.e.map_target hx), T.e.right_inv hx, ← mul_assoc, ← mul_assoc,
    ← Matrix.transpose_mul, T.J_mul_symm hx, Matrix.transpose_one, one_mul,
    mul_assoc, T.J_mul_symm hx, mul_one]

end Transition

end VacuumTransport.Atlas
