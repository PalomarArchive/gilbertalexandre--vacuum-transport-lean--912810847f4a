module

public import VacuumTransport.VacuumSequence.Angular

/-!
# Taylor estimate for the homogeneous probe

One derivative of the degree-one symbol is an angular multiplier. A
uniform quadratic remainder on a fixed annulus, rescaled by homogeneity,
gives a two-derivative estimate for its finite difference. The statement
also covers a zero frequency.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

namespace Angular

variable (a : Angular m)

lemma diff {ξ : Rm m} (hξ : ξ ≠ 0) : DifferentiableAt ℝ a.fn ξ :=
  (a.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)

lemma d_hom {t : ℝ} (ht : 0 < t) (ξ : Rm m) :
    fderiv ℝ a.fn (t • ξ) = fderiv ℝ a.fn ξ := by
  by_cases hξ : ξ = 0
  · rw [hξ, smul_zero]
  have h₁ := (a.diff (smul_ne_zero ht.ne' hξ)).hasFDerivAt.comp ξ
    ((hasFDerivAt_id (𝕜 := ℝ) (x := ξ)).const_smul t)
  have h₂ := (a.diff hξ).hasFDerivAt.const_mul t
  have he : (a.fn ∘ (fun x : Rm m => t • x)) = fun x => t * a.fn x :=
    funext (a.hom t ht)
  rw [he] at h₁
  ext v
  have h := DFunLike.congr_fun (h₁.unique h₂) v
  simpa only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, mul_right_inj' ht.ne'] using h


lemma smooth_d : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ a.fn) {0}ᶜ :=
  a.smooth.fderiv_of_isOpen isOpen_compl_singleton (by simp)

lemma euler (ξ : Rm m) : fderiv ℝ a.fn ξ ξ = a ξ := by
  by_cases hξ : ξ = 0
  · have h := a.odd 0
    rw [neg_zero] at h
    rw [hξ, map_zero]
    linarith
  have hd : HasDerivAt (fun t : ℝ => t • ξ) ξ 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const ξ
  have hd' := (a.diff (show (1 : ℝ) • ξ ≠ 0 by simpa using hξ)).hasFDerivAt.comp_hasDerivAt 1 hd
  have he : (a.fn ∘ (fun t : ℝ => t • ξ)) =ᶠ[𝓝 (1 : ℝ)] fun t => t * a ξ :=
    (lt_mem_nhds zero_lt_one).mono fun t ht => a.hom t ht ξ
  simpa only [one_smul, one_mul] using hd'.unique
    (((hasDerivAt_id' (1 : ℝ)).mul_const (a ξ)).congr_of_eventuallyEq he)

lemma d_coord (ξ η : Rm m) :
    fderiv ℝ a.fn ξ η = ∑ r, η r * D r a.fn ξ := by
  have he : η = ∑ r, η r • ev r := by
    ext i
    simp [ev, Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [he, map_sum]
  simp only [D, map_smul, smul_eq_mul]

def omega (r : Fin m) (ξ : Rm m) : ℂ := ↑(‖ξ‖ * D r a.fn ξ)

lemma omega_cont (r : Fin m) : Continuous (a.omega r) := by
  refine Complex.continuous_ofReal.comp (continuous_homogeneous_one
    (a₁ := fun ξ => ‖ξ‖ * D r a.fn ξ) ?_ ?_)
  · refine (contDiffOn_id.norm ℝ (fun _ h => h)).mul ?_
    exact a.smooth_d.clm_apply contDiffOn_const
  · intro t ht ξ
    rw [D, D, norm_smul, a.d_hom ht, Real.norm_of_nonneg ht.le, mul_assoc]

lemma omega_eq (r : Fin m) {ξ : Rm m} (hξ : ξ ≠ 0) :
    homExt (a.omega r) ξ = (D r a.fn ξ : ℂ) := by
  rw [homExt_of_ne hξ, omega, norm_normalize hξ, one_mul, D, D,
    a.d_hom (inv_pos.mpr (norm_pos_iff.mpr hξ))]


/-- Uniform control of the quadratic remainder on a normalized shell. -/
lemma shell_small :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ η : Rm m, ‖ξ‖ = 1 → ‖η‖ ≤ 1/2 →
      ‖a (ξ + η) - a ξ - fderiv ℝ a.fn ξ η‖ ≤ B * ‖η‖ ^ 2 := by
  let K : Set (Rm m) := closedBall 0 2 ∩ {z | (1 : ℝ)/2 ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hK0 : K ⊆ {0}ᶜ := fun z hz => show z ≠ 0 from norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hz.2)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((a.smooth_d.fderiv_of_isOpen isOpen_compl_singleton
      (m := 0) (by simp)).continuousOn.mono hK0)
  refine ⟨max B 0, le_max_right _ _, fun ξ η hξ hη => ?_⟩
  have hsub : closedBall ξ ‖η‖ ⊆ K := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      linarith [norm_sub_norm_le z ξ]
    · change 1/2 ≤ ‖z‖
      rw [← norm_neg, neg_sub] at hz
      linarith [norm_sub_norm_le ξ z]
  have hi : ξ ∈ closedBall ξ ‖η‖ := mem_closedBall_self (norm_nonneg _)
  have he : ξ + η ∈ closedBall ξ ‖η‖ := by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hD : ∀ z ∈ closedBall ξ ‖η‖,
      ‖fderiv ℝ a.fn z - fderiv ℝ a.fn ξ‖ ≤ max B 0 * ‖η‖ := by
    intro z hz
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ a.fn)
      (fun w hw => (a.smooth_d.contDiffAt
        (isOpen_compl_singleton.mem_nhds (hK0 (hsub hw)))).differentiableAt (by simp))
      (fun w hw => (hB w (hsub hw)).trans (le_max_left _ 0)) (convex_closedBall _ _) hi hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact h.trans (mul_le_mul_of_nonneg_left hz (le_max_right _ _))
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := a.fn)
    (fun _ hz => a.diff (hK0 (hsub hz))) hD (convex_closedBall _ _) hi he
  simpa only [add_sub_cancel_left, sq, mul_assoc] using h


lemma shell :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ η : Rm m, ‖ξ‖ = 1 →
      ‖a (ξ + η) - a ξ - fderiv ℝ a.fn ξ η‖ ≤ B * ‖η‖ ^ 2 := by
  obtain ⟨M,hM,hm⟩ := a.shell_small
  obtain ⟨C,hC,hc⟩ := exists_bound_a₁ a.smooth a.hom
  obtain ⟨B,hb⟩ := (isCompact_sphere (0 : Rm m) 1).exists_bound_of_continuousOn
    (a.smooth_d.continuousOn.mono (fun z hz => show z ≠ 0 from norm_ne_zero_iff.mp
      (ne_zero_of_eq_one (mem_sphere_zero_iff_norm.mp hz))))
  refine ⟨max M (2*(5*C+B)), hM.trans (le_max_left _ _), fun ξ η hξ => ?_⟩
  by_cases hη : ‖η‖ ≤ 1/2
  · exact (hm ξ η hξ hη).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hB := hb ξ (mem_sphere_zero_iff_norm.mpr hξ)
  have hB0 := (norm_nonneg _).trans hB
  have hξ' : ‖a ξ‖ ≤ C := by simpa only [Real.norm_eq_abs, hξ, mul_one] using hc ξ
  have hξη : ‖a (ξ + η)‖ ≤ C * (1 + ‖η‖) := by
    rw [Real.norm_eq_abs]
    refine (hc _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    simpa only [hξ] using norm_add_le ξ η
  calc
    _ ≤ (‖a (ξ + η)‖ + ‖a ξ‖) + ‖fderiv ℝ a.fn ξ η‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (C * (1 + ‖η‖) + C) + B * ‖η‖ :=
      add_le_add (add_le_add hξη hξ') (((fderiv ℝ a.fn ξ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    _ ≤ (5*C+B) * ‖η‖ := by nlinarith
    _ ≤ 2 * (5*C+B) * ‖η‖ ^ 2 := by
      rw [mul_assoc, mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The factor on the left accounts for one differentiated input. -/
theorem quadratic :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ η : Rm m,
      ‖a (ξ + η) - a ξ - fderiv ℝ a.fn ξ η‖ * ‖ξ‖ ≤ B * ‖η‖ ^ 2 := by
  obtain ⟨B,hB,h⟩ := a.shell
  refine ⟨B,hB,fun ξ η => ?_⟩
  by_cases hξ : ξ = 0
  · rw [hξ, norm_zero, mul_zero]
    positivity
  have h0 := norm_pos_iff.mpr hξ
  have h1 := inv_pos.mpr h0
  have ht := h (‖ξ‖⁻¹ • ξ) (‖ξ‖⁻¹ • η) (norm_normalize hξ)
  rw [← smul_add, a.hom _ h1, a.hom _ h1, a.d_hom h1, map_smul, smul_eq_mul,
    ← mul_sub, ← mul_sub, norm_mul, norm_smul, Real.norm_of_nonneg h1.le] at ht
  field_simp at ht
  linarith

end Angular
end VacuumTransport.Microlocal.VacuumSequence
