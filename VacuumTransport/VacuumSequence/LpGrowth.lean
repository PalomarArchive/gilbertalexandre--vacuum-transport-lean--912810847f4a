module

public import VacuumTransport.VacuumSequence.Holders

/-!
# Strong and weak field sizes after localization

The local pointwise estimates convert to global Lᵖ bounds on fields
supported in a common compact. The same argument applies to coefficient
errors and their first derivatives.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

lemma norm_three (u : Cut m) :
    eLpNorm u.fn p3 volume = ENNReal.ofReal ((∫ x, |u x| ^ 3) ^ (1 / 3 : ℝ)) := by
  have hf : MemLp u.fn p3 volume := u.smooth.continuous.memLp_of_hasCompactSupport u.compact
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num [p3]) (by simp [p3])]
  norm_num [p3, Real.norm_eq_abs, one_div]

lemma enclosing_cut {K : Set (Rm m)} (hK : IsCompact K) :
    ∃ χ : Cut m, ∀ x ∈ K, χ x = 1 := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : Rm m)
  let θ : ContDiffBump (0 : Rm m) := ⟨|R|+1, |R|+2, by positivity, by linarith⟩
  refine ⟨⟨θ,θ.contDiff,θ.hasCompactSupport⟩,fun x hx => θ.one_of_mem_closedBall ?_⟩
  exact closedBall_subset_closedBall (show R ≤ |R| + 1 by linarith [le_abs_self R]) (hR hx)

variable [NeZero m]

namespace Family

variable {S : Family m} {K : Set (Rm m)} {u : ℕ → Rm m → ℝ} {f : ℕ → Cut m}

lemma Bound.L3 (h : S.Bound K 1 fun k => (f k).fn) (hK : IsCompact K)
    (hs : ∀ k, ∀ x ∉ K, f k x = 0) : LBound p3 fun k => (f k).fn := by
  have h1 : S.Bound K 3 (fun k x => |f k x| ^ 3) := by
    simp only [pow_succ, pow_zero, one_mul]
    exact (h.abs.mul h.abs).mul h.abs
  obtain ⟨M,hM⟩ := h1.integral_bound le_rfl hK
    (fun k => (f k).smooth.continuous.abs.pow 3)
    (fun k x hx => by simp [hs k x hx])
  refine ⟨ENNReal.ofReal (|M| ^ (1/3 : ℝ)), ENNReal.ofReal_ne_top, fun k => ?_⟩
  rw [norm_three]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
    ((hM k).trans (le_abs_self M)) (by norm_num))

lemma Small.L3 (h : S.Small K 1 fun k => (f k).fn) (hK : IsCompact K)
    (hs : ∀ k, ∀ x ∉ K, f k x = 0) : LNull p3 fun k => (f k).fn := by
  have h1 : S.Small K 3 (fun k x => |f k x| ^ 3) := by
    simp only [pow_succ, pow_zero, one_mul]
    exact (h.abs.mul h.bound.abs).mul h.bound.abs
  have h0 := h1.integral_zero le_rfl hK (fun k => (f k).smooth.continuous.abs.pow 3)
    (fun k x hx => by simp [hs k x hx])
  refine ⟨h.bound.L3 hK hs, ?_⟩
  have ht := ENNReal.tendsto_ofReal (h0.rpow_const (p := (1/3 : ℝ)) (Or.inr (by norm_num)))
  simpa only [norm_three, Real.zero_rpow (by norm_num : (1/3 : ℝ) ≠ 0),
    ENNReal.ofReal_zero] using ht

lemma Bound.linfty (h : S.Bound K 0 u) (hc : ∀ k, Continuous (u k))
    (hs : ∀ k, ∀ x ∉ K, u k x = 0) : LBound ∞ u := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun k => ?_⟩
  rw [eLpNorm_exponent_top (hc k).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simpa only [Real.norm_eq_abs, pow_zero, mul_one] using h k x hx
  · rwa [hs k x hx, norm_zero]

lemma Small.linfty (h : S.Small K 0 u) (hc : ∀ k, Continuous (u k))
    (hs : ∀ k, ∀ x ∉ K, u k x = 0) : LNull ∞ u := by
  refine ⟨h.bound.linfty hc hs, ?_⟩
  obtain ⟨δ,hδ,h0,h⟩ := h
  have ht := ENNReal.tendsto_ofReal hδ
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) fun k => ?_
  rw [eLpNorm_exponent_top (hc k).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simpa only [Real.norm_eq_abs, pow_zero, mul_one] using h k x hx
  · rw [hs k x hx, norm_zero]
    exact h0 k

lemma Small.lp (h : S.Small K 0 u) (hK : IsCompact K) (hc : ∀ k, Continuous (u k))
    (hs : ∀ k, ∀ x ∉ K, u k x = 0) {p : ℝ≥0∞} (hp : 0 < p) : LNull p u := by
  obtain ⟨χ,hχ⟩ := enclosing_cut hK
  refine ((h.linfty hc hs).mul (LBound.cut χ p) hp).congr fun k x => ?_
  by_cases hx : x ∈ K
  · rw [hχ x hx, mul_one]
  · rw [hs k x hx, zero_mul]

variable (S)

lemma comp_lp (χ : Cut m) (P : FI m) {p : ℝ≥0∞} (hp : 0 < p) :
    LNull p fun k => (S.comp χ k P).fn :=
  (S.small_comp χ χ.compact P).lp χ.compact
    (fun k => (S.comp χ k P).smooth.continuous) (fun k _ => S.comp_zero χ k P) hp

lemma comp_gradient (χ : Cut m) (P : FI m) (a : Fin m) :
    LBound p3 fun k => ((S.comp χ k P).diff a).fn :=
  (S.bound_diff χ χ.compact P a).L3 (f := fun k => (S.comp χ k P).diff a)
    χ.compact (fun k _ => S.diff_zero χ k P a)

end Family
end VacuumTransport.Microlocal.VacuumSequence
