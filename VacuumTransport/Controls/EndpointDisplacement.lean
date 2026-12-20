module

public import VacuumTransport.Controls.EndpointRadius

/-!
# Uniform displacement bounds

Uniform first derivatives imply a global inverse. The weighted Hessian
bound is independent of the regularization parameter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

structure Bounds (m : ℕ) (B : ℝ) : Prop where
  one_le : 1 ≤ B
  first : ∀ x : EuclideanSpace ℝ (Fin m), ‖fderiv ℝ cutoff x‖ ≤ B
  second : ∀ x : EuclideanSpace ℝ (Fin m), ‖fderiv ℝ (fderiv ℝ cutoff) x‖ ≤ B

private lemma compact_smooth_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ B :=
  (hc.fderiv ℝ).exists_bound_of_continuous (hf.fderiv_right (m := ∞) (by simp)).continuous

theorem bounds_exists (m : ℕ) : ∃ B : ℝ, Bounds m B := by
  have h := cutoff_smooth (m := m)
  have hc := cutoff_compact (m := m)
  obtain ⟨B,hB⟩ := compact_smooth_bound h hc
  obtain ⟨C,hC⟩ := compact_smooth_bound (h.fderiv_right (m := ∞) (by simp)) (hc.fderiv ℝ)
  refine ⟨max 1 (max B C),le_max_left _ _,fun x => ?_,fun x => ?_⟩
  · exact (hB x).trans (le_max_of_le_right (le_max_left _ _))
  · exact (hC x).trans (le_max_of_le_right (le_max_right _ _))

variable {B ε : ℝ}

lemma Bounds.pos (h : Bounds m B) : 0 < B := zero_lt_one.trans_le h.one_le

lemma cutoff_le (x : E) : |cutoff x| ≤ 1 := by
  have h := cutoffR_bound ‖x‖
  exact (abs_of_nonneg h.1).trans_le h.2

lemma Bounds.first_le (h : Bounds m B) (x : E) (i : Fin m) :
    |D i cutoff x| ≤ B := by
  rw [D,← Real.norm_eq_abs]
  exact ((fderiv ℝ cutoff x).le_opNorm (ev i)).trans (by rw [unit_ev,mul_one]; exact h.first x)

lemma Bounds.second_le (h : Bounds m B) (x : E) (i j : Fin m) :
    |D i (D j cutoff) x| ≤ B := by
  rw [D2_fderiv cutoff_smooth,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [unit_ev,mul_one]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [unit_ev,mul_one]; exact h.second x)

lemma support_displacement (m : ℕ) (ε : ℝ) :
    tsupport (displacement m ε).fn ⊆ closedBall 0 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hh
  rw [mem_closedBall,dist_zero_right,not_le] at hh
  exact hx (by simp [displacement_apply,profile,cutoffR_zero hh.le])

lemma displacement_grad_zero {x : E} (ε : ℝ) (hx : 2 < ‖x‖) :
    fderiv ℝ (displacement m ε).fn x = 0 :=
  fderiv_of_notMem_tsupport _ fun h => hx.not_ge (by
    simpa using (support_displacement m ε h))

lemma displacement_hess_zero {x : E} (ε : ℝ) (hx : 2 < ‖x‖) (i j : Fin m) :
    D i (D j (displacement m ε)) x = 0 := by
  have h : x ∉ tsupport (displacement m ε).fn := fun hx' => hx.not_ge
    (by simpa using (support_displacement m ε hx'))
  rw [D, fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport (D j (displacement m ε))
    from fun h' => h (tsupport_fderiv_apply_subset ℝ (ev j) h'))]
  rfl

lemma displacement_formula (m : ℕ) (ε : ℝ) :
    (displacement m ε).fn = fun x => ε * (cutoff x * core ε x) :=
  funext fun x => mul_assoc ε (cutoff x) (core ε x)

lemma Bounds.grad (h : Bounds m B) (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (displacement m ε).fn x‖ ≤ 4 * B * ε := by
  have hB := h.pos
  rcases le_or_gt ‖x‖ 2 with hx|hx
  case inr =>
    rw [displacement_grad_zero ε hx,norm_zero]
    positivity
  have hc := cutoff_smooth.differentiable (by simp) x
  have hd := (core_smooth ε).differentiable (by simp) x
  rw [displacement_formula,fderiv_const_mul (hc.fun_mul hd),
    fderiv_fun_mul hc hd,norm_smul,Real.norm_of_nonneg hε.le,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hε.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (core_pos ε x).le]
  exact (add_le_add (mul_le_mul (cutoff_le x) (core_grad_le ε x) (norm_nonneg _) zero_le_one)
    (mul_le_mul (core_le_three hε hx) (h.first x) (norm_nonneg _)
      (by norm_num : (0:ℝ) ≤ 3))).trans (by linarith [h.one_le])

lemma Bounds.slope (h : Bounds m B) (hε : 0 < ε) (x : E) (i : Fin m) :
    |D i (displacement m ε) x| ≤ 4 * B * ε := by
  rw [D,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [unit_ev,mul_one]; exact h.grad hε x)

lemma displacement_second (ε : ℝ) (x : E) (i j : Fin m) :
    D i (D j (displacement m ε)) x =
      ε * ((D i (D j cutoff) x * core ε x + D j cutoff x * D i (core ε) x) +
        (D i cutoff x * D j (core ε) x + cutoff x * D i (D j (core ε)) x)) := by
  have h₁ := cutoff_smooth (m := m)
  have h₂ := core_smooth (m := m) ε
  rw [displacement_formula]
  simp_rw [show D j (fun y : E => ε * (cutoff y * core ε y)) =
      fun y => ε * (D j cutoff y * core ε y + cutoff y * D j (core ε) y) by
    funext y
    rw [D_const_mul (h₁.mul h₂),D_mul h₁ h₂]]
  rw [D_const_mul (((smooth_D h₁ j).mul h₂).add (h₁.mul (smooth_D h₂ j))),
    D_add ((smooth_D h₁ j).mul h₂) (h₁.mul (smooth_D h₂ j)),
    D_mul (smooth_D h₁ j) h₂,D_mul h₁ (smooth_D h₂ j)]

lemma Bounds.hessian_core (h : Bounds m B) (hε : 0 < ε) (x : E) (i j : Fin m) :
    core ε x * |D i (D j (displacement m ε)) x| ≤ 17 * B * ε := by
  rcases le_or_gt ‖x‖ 2 with hx|hx
  case inr =>
    rw [displacement_hess_zero _ hx,abs_zero,mul_zero]
    have := h.pos
    positivity
  have h₀ := core_pos ε x
  have h₁ := core_le_three hε hx
  have hB := h.pos
  rw [displacement_second,abs_mul,abs_of_pos hε]
  refine le_trans (b := core ε x * (ε *
    ((B * 3 + B * 1) + (B * 1 + 1 * |D i (D j (core ε)) x|)))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ h₀.le
    apply mul_le_mul_of_nonneg_left _ hε.le
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul,abs_of_pos h₀]
      exact mul_le_mul (h.second_le _ _ _) h₁ h₀.le hB.le
    · rw [abs_mul]
      exact mul_le_mul (h.first_le _ _) (core_partial_le _ _ _) (abs_nonneg _) hB.le
    · rw [abs_mul]
      exact mul_le_mul (h.first_le _ _) (core_partial_le _ _ _) (abs_nonneg _) hB.le
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (cutoff_le _) (abs_nonneg _)
  · have he : core ε x * B ≤ 3 * B := mul_le_mul_of_nonneg_right h₁ hB.le
    nlinarith [mul_le_mul_of_nonneg_right he hε.le,
      mul_le_mul_of_nonneg_right (core_hessian_le ε x i j) hε.le,
      mul_le_mul_of_nonneg_right h.one_le hε.le]

lemma Bounds.hessian (h : Bounds m B) (hε : 0 < ε) (x : E) (i j : Fin m) :
    (‖x‖ + δ ε) * |D i (D j (displacement m ε)) x| ≤ 34 * B * ε := by
  have he : ‖x‖ + δ ε ≤ 2 * core ε x := by linarith [norm_le_core ε x,δ_le_core ε x]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  linarith [h.hessian_core hε x i j]

def threshold (B : ℝ) := 1/(8*B)

lemma Bounds.threshold_pos (h : Bounds m B) : 0 < threshold B := by
  have := h.pos
  unfold threshold
  positivity

lemma Bounds.threshold_le (h : Bounds m B) : threshold B ≤ 1/3 := by
  have := h.pos
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.one_le])

lemma Bounds.small (h : Bounds m B) (hε : 0 < ε) (hs : ε ≤ threshold B) :
    Small (displacement m ε) := by
  have := h.pos
  intro x
  refine (h.grad hε x).trans ?_
  rw [threshold,le_div_iff₀ (by positivity)] at hs
  linarith

end VacuumTransport.Endpoint
