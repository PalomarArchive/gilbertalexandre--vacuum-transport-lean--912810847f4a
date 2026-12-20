module

public import VacuumTransport.HarmonicAnalysis.SharpTails
public import VacuumTransport.HarmonicAnalysis.AngularPhases
public import VacuumTransport.HarmonicAnalysis.SquareVecComplete

/-!
# A Lipschitz translation estimate for Fourier kernels of finite regularity
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {N : ℕ} {R B : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

lemma Profile.product (hf : Profile f N R B) {g : E → ℂ} (hg : ContDiff ℝ N g)
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k ≤ N, ∀ x ∈ closedBall (0 : E) R, ‖iteratedFDeriv ℝ k g x‖ ≤ A) :
    Profile (fun x => f x * g x) N R (2 ^ N * B * A) := by
  have hB := hf.nonneg
  have hs : Function.support (fun x => f x * g x) ⊆ closedBall (0 : E) R :=
    fun _ hx => hf.supp (left_ne_zero_of_mul hx)
  refine ⟨hf.smooth.mul hg,hs,fun k hk x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : E) R
  · refine (norm_iteratedFDeriv_mul_le hf.smooth hg x (n := k)
      (by exact_mod_cast hk)).trans ?_
    refine (Finset.sum_le_sum (g := fun i => (k.choose i : ℝ) * B * A)
      (fun i hi => ?_)).trans ?_
    · have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      gcongr
      · exact hf.bound i (hi'.trans hk) x
      · exact hb _ ((Nat.sub_le k i).trans hk) x hx
    · rw [← Finset.sum_mul, ← Finset.sum_mul,
        show ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) = 2^k by
          exact_mod_cast Nat.sum_range_choose k]
      gcongr
      norm_num
  · have hz : iteratedFDeriv ℝ k (fun y => f y * g y) x = 0 :=
      Function.notMem_support.mp fun h => hx
        ((support_iteratedFDeriv_subset k).trans (closure_minimal hs isClosed_closedBall) h)
    rw [hz,norm_zero]
    positivity

def phase (u x : E) : ℂ := 𝐞 (-⟪u,x⟫)

def phaseConst (N : ℕ) := ∑ k ∈ Finset.range (N + 2),
  ‖iteratedFDeriv ℝ k (fun t : ℝ => (𝐞 t : ℂ)) 0‖

lemma phaseConst_nonneg (N : ℕ) : 0 ≤ phaseConst N :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma phase_bound {k : ℕ} (hk : k ≤ N + 1) (u x : E) :
    ‖iteratedFDeriv ℝ k (phase u) x‖ ≤ phaseConst N * ‖u‖ ^ k := by
  have h := norm_iteratedFDeriv_comp_clm_le smooth_fourierChar (-(innerSL ℝ u)) x k
  rw [norm_iteratedFDeriv_fourierChar, norm_neg, innerSL_apply_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun i => ‖iteratedFDeriv ℝ i (fun t : ℝ => (𝐞 t : ℂ)) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (by positivity))

lemma phase_lipschitz (N : ℕ) (u x : E) :
    ‖phase u x - 1‖ ≤ phaseConst N * ‖u‖ * ‖x‖ := by
  have hD (y : E) : ‖fderiv ℝ (phase u) y‖ ≤ phaseConst N * ‖u‖ := by
    simpa only [norm_iteratedFDeriv_one, pow_one] using
      phase_bound (N := N) (k := 1) (by omega) u y
  have hd : Differentiable ℝ (phase u) := (smooth_linearPhase u).differentiable (by simp)
  have h₀ : phase u 0 = 1 := by simp [phase]
  simpa only [h₀, sub_zero] using
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun y _ => hD y) (mem_univ 0) (mem_univ x)

lemma Profile.mod_phase (hf : Profile f N R B) (u : E) :
    Profile (fun x => f x * phase u x) N R (2 ^ N * B * (phaseConst N * (1 + ‖u‖) ^ N)) := by
  have hC := phaseConst_nonneg N
  refine hf.product ((smooth_linearPhase u).of_le (by exact_mod_cast le_top))
    (by positivity) (fun k hk x _ => ?_)
  refine (phase_bound (N := N) (hk.trans (Nat.le_succ _)) u x).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hk)

lemma Profile.mod_diff (hf : Profile f N R B) {u : E} (hu : ‖u‖ ≤ 1) :
    Profile (fun x => f x * (phase u x - 1)) N R
      (2 ^ N * B * (phaseConst N * ‖u‖ * max 1 R)) := by
  have hC := phaseConst_nonneg N
  have hs : ContDiff ℝ ∞ (phase u) := smooth_linearPhase u
  refine hf.product (g := phase u - (fun _ => (1 : ℂ)))
    (A := phaseConst N * ‖u‖ * max 1 R)
    ((hs.sub contDiff_const).of_le (by exact_mod_cast le_top))
    (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (zero_le_one.trans (le_max_left _ _)))
    (fun k hk x hx => ?_)
  rcases eq_or_ne k 0 with rfl | h
  · rw [norm_iteratedFDeriv_zero, Pi.sub_apply]
    exact (phase_lipschitz N u x).trans (mul_le_mul_of_nonneg_left
      ((show ‖x‖ ≤ R by simpa using hx).trans (le_max_right _ _)) (by positivity))
  · rw [iteratedFDeriv_sub_apply ((hs.of_le (by exact_mod_cast le_top)).contDiffAt)
      contDiffAt_const, iteratedFDeriv_const_of_ne h, Pi.zero_apply, sub_zero]
    exact (phase_bound (N := N) (hk.trans (Nat.le_succ _)) u x).trans
      ((mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hu h) hC).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left _ _)))

lemma inverse_phase (f : E → ℂ) (u x : E) :
    𝓕⁻ (fun ξ => f ξ * phase u ξ) x = 𝓕⁻ f (x-u) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [phase, Circle.smul_def, smul_eq_mul, inner_sub_right]
  simp only [sub_eq_add_neg,
    real_inner_comm u ξ, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

lemma inverse_phase_diff (hf : Profile f N R B) (u x : E) :
    𝓕⁻ (fun ξ => f ξ * (phase u ξ - 1)) x = 𝓕⁻ f (x-u) - 𝓕⁻ f x := by
  rw [← inverse_phase, Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq,
    ← integral_sub (integrable_exp_smul ((hf.mod_phase u).integrable) _)
      (integrable_exp_smul hf.integrable _)]
  simp only [mul_sub, mul_one, smul_sub]

def translationConst (m N : ℕ) (R : ℝ) : ℝ :=
  kernelConst m N R * 2 ^ N * phaseConst N * max 1 R

lemma translationConst_nonneg (m N : ℕ) (R : ℝ) : 0 ≤ translationConst m N R :=
  mul_nonneg (mul_nonneg (mul_nonneg (kernelConst_nonneg _ _ _) (by positivity))
    (phaseConst_nonneg N)) (zero_le_one.trans (le_max_left _ _))

/-- At spatial displacements below the natural scale the inverse kernel
difference costs only the first power of the displacement. -/
theorem Profile.kernel_translation (hf : Profile f N R B) (hm : 1 ≤ m) (hN : m < 2 * N)
    {u : E} (hu : ‖u‖ ≤ 1) :
    (∫⁻ x, ‖𝓕⁻ f (x-u) - 𝓕⁻ f x‖ₑ) ≤ ENNReal.ofReal (translationConst m N R * B * ‖u‖) := by
  simp_rw [← inverse_phase_diff hf]
  refine ((hf.mod_diff hu).kernel_l1 hm hN).trans_eq ?_
  congr 1
  unfold translationConst
  ring

end VacuumTransport.Sharp
