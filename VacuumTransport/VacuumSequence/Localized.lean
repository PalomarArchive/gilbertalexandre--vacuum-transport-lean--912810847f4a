module

public import VacuumTransport.VacuumSequence.Bounds

/-!
# The real Schwartz perturbation and its L² bounds

The derivative of a localized difference consists of the principal term and a strongly
convergent error. The error remains small with locally bounded variable coefficients.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

lemma Cut.zero {χ : Cut m} {x : Rm m} (hx : x ∉ tsupport χ.fn) : χ x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

lemma Cut.D_zero {χ : Cut m} {x : Rm m} (hx : x ∉ tsupport χ.fn) (a : Fin m) : D a χ x = 0 := by
  rw [D, fderiv_of_notMem_tsupport ℝ hx]; rfl

lemma Cut.integrable (χ : Cut m) : Integrable χ.fn := χ.smooth.continuous.integrable_of_hasCompactSupport χ.compact

lemma Cut.left (χ : Cut m) {f : Rm m → ℝ} (hf : Continuous f) :
    Integrable fun x => χ x * f x :=
  (χ.smooth.continuous.mul hf).integrable_of_hasCompactSupport χ.compact.mul_right

lemma Cut.right (χ : Cut m) {f : Rm m → ℝ} (hf : Continuous f) :
    Integrable fun x => f x * χ x :=
  (hf.mul χ.smooth.continuous).integrable_of_hasCompactSupport χ.compact.mul_left

lemma Cut.ibp (χ : Cut m) {f : Rm m → ℝ} (hf : Smooth f) (a : Fin m) :
    ∫ x, χ x * D a f x = -∫ x, D a χ x * f x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := χ.fn) (g := f) (v := ev a) ((χ.diff a).left hf.continuous)
    (χ.left (smooth_D hf a).continuous) (χ.left hf.continuous)
    (fun x _ => χ.smooth.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)

lemma Cut.norm_sch_sq (χ : Cut m) :
    ‖(χ.sch.toLp 2 : L2 m)‖ ^ 2 = ∫ x, χ x ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [χ.sch.coeFn_toLp 2 (volume : Measure (Rm m))] with x hx
  rw [hx, χ.sch_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma Cut.norm_deriv_sq (χ : Cut m) (a : Fin m) :
    ‖((dS χ.sch a).toLp 2 : L2 m)‖ ^ 2 = ∫ x, D a χ x ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(dS χ.sch a).coeFn_toLp 2 (volume : Measure (Rm m))] with x hx
  rw [hx, χ.dS_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

variable [NeZero m]

namespace Family

variable (S : Family m)

lemma bound_comp (χ : Cut m) {K : Set (Rm m)} (hK : IsCompact K) (P : FI m) :
    S.Bound K 0 (fun k x => S.comp χ k P x) :=
  (S.bound_fixed hK χ.smooth.continuous).mul (S.bound_H hK _ _)

lemma small_comp (χ : Cut m) {K : Set (Rm m)} (hK : IsCompact K) (P : FI m) :
    S.Small K 0 (fun k x => S.comp χ k P x) :=
  (S.bound_fixed hK χ.smooth.continuous).mul_small (S.small_H hK _ _)

lemma bound_diff (χ : Cut m) {K : Set (Rm m)} (hK : IsCompact K) (P : FI m) (a : Fin m) :
    S.Bound K 1 (fun k x => D a (S.comp χ k P) x) := by
  simp_rw [S.comp_diff]
  exact (((S.bound_fixed hK (smooth_D χ.smooth a).continuous).mul
    (S.bound_H hK P.1 P.2)).up zero_le_one).add
      ((S.bound_fixed hK χ.smooth.continuous).mul (S.bound_Y K a P.1 P.2))

lemma comp_zero (χ : Cut m) (k : ℕ) (P : FI m) {x : Rm m} (hx : x ∉ tsupport χ.fn) :
    S.comp χ k P x = 0 := by
  change χ x * _ = _
  rw [Cut.zero hx, zero_mul]

lemma diff_zero (χ : Cut m) (k : ℕ) (P : FI m) (a : Fin m)
    {x : Rm m} (hx : x ∉ tsupport χ.fn) : D a (S.comp χ k P) x = 0 := by
  rw [S.comp_diff, Cut.zero hx, Cut.D_zero hx]
  ring

/-- Strong L² convergence of the cut-off differences. -/
theorem h_L2 (χ : Cut m) (P : FI m) :
    Tendsto (fun k => ‖((S.h χ k P).toLp 2 : L2 m)‖) atTop (𝓝 0) := by
  have hh := (S.small_comp χ χ.compact P).mul (S.bound_comp χ χ.compact P)
  have hsq := hh.integral_zero (by decide) χ.compact
    (fun k => (S.comp χ k P).smooth.continuous.mul (S.comp χ k P).smooth.continuous)
    (fun k x hx => by rw [S.comp_zero χ k P hx,zero_mul])
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h
  refine h.congr fun k => ?_
  simp only [Function.comp_apply, ← sq, ← Cut.norm_sch_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- Uniform L² bounds on all derivatives, including the derivative hitting the cutoff. -/
theorem dh_bdd (χ : Cut m) (P : FI m) (a : Fin m) :
    ∃ C, ∀ k, ‖((dS (S.h χ k P) a).toLp 2 : L2 m)‖ ≤ C := by
  obtain ⟨M,hM⟩ := (S.bound_diff χ χ.compact P a).sq.integral_bound (by decide) χ.compact
    (fun k => (smooth_D (S.comp χ k P).smooth a).continuous.pow 2)
    (fun k x hx => by rw [S.diff_zero χ k P a hx]; norm_num)
  refine ⟨Real.sqrt M,fun k => ?_⟩
  exact Real.le_sqrt_of_sq_le (by rw [h, Cut.norm_deriv_sq]; exact hM k)

theorem weaklyNull (χ : Cut m) (P : FI m) : WeaklyNull (fun k => lam (S.h χ k P)) :=
  weaklyNull_lam (S.h_L2 χ P) (S.dh_bdd χ P)

lemma linear_limit (χ : Cut m) (a : Fin m) (P : FI m) :
    Tendsto (fun k => ∫ x, χ x * S.Y k x a P.1 P.2) atTop (𝓝 0) := by
  have h := S.small_comp (χ.diff a) (χ.diff a).compact P
  have h0 := h.integral_zero (by decide) (χ.diff a).compact
    (fun k => (S.comp (χ.diff a) k P).smooth.continuous)
    (fun k _ hx => S.comp_zero _ _ _ hx)
  have hn := h0.neg
  rw [neg_zero] at hn
  refine hn.congr fun k => ?_
  have e := χ.ibp ((S.regH k).pull P.1 P.2) a
  simp_rw [D_coord ((S.regH k) P.1 P.2)] at e
  exact e.symm

end Family

end VacuumTransport.Microlocal.VacuumSequence
