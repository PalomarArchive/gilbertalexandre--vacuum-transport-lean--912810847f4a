module

public import VacuumTransport.HarmonicAnalysis.MikhlinLittlewoodPaley
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Mikhlin's multiplier theorem from symbol estimates

For a symbol `σ` smooth on `ℝ^m \ {0}` with `‖ξ‖^k ‖D^k σ(ξ)‖ ≤ A` for `k ≤ N` (`MikhlinSymbol`):

* `pow_mul_norm_iteratedFDeriv_fourierInv_le`: Fourier integration by parts for a bump supported in
  `B(0, R)` (`Real.pow_mul_norm_iteratedFDeriv_fourier_le`).
* `norm_iteratedFDeriv_dyPiece_le`: the rescaled pieces `μ_j(η) = ψ(η) σ(2^j η)` obey
  `‖D^k μ_j‖ ≤ 3^k C_ψ A` uniformly in `j` (Leibniz and the scaling of `D^k σ`).
* `norm_dyKernel_le`, `norm_dyKernel_sub_le`: the dyadic kernels `K_j = 𝓕⁻¹(ψ(2^{-j}·) σ)` satisfy
  `|K_j(x)| ≤ C A 2^{jm} (1 + 2^j|x|)^{-N}` and, for `2|y| ≤ |x|`,
  `|K_j(x − y) − K_j(x)| ≤ C A 2^{j(m+1)} |y| (1 + 2^{j-1}|x|)^{-N}` (rescaling
  `K_j(x) = 2^{jm} (𝓕⁻¹μ_j)(2^j x)` and the mean value theorem).
* `czSmooth_dyKernelSum`: for `N = m + 2`, every weighted finite sum `Σ_{j ∈ F} c_j K_j`
  (`|c_j| ≤ 1`) satisfies `CZSmooth` with constant `C(m) A`, uniformly in `F` and `c`
  (`sum_dyadic_decay_le`).
* `eLpNorm_kconv_le_of_fourier_bound`: a Schwartz kernel with `|𝓕K| ≤ B` has `L²` norm at most `B`
  on all of `L²` (Plancherel on Schwartz functions, density and Young); `norm_dySum_le` gives
  `|Σ c_j ψ(2^{-j}ξ) σ(ξ)| ≤ 2A`.
* `mikhlin_dyKernelSum_Lp`: the partial sums are bounded on `L^p`, `1 < p < ∞`, by `C(m, p) A`
  (`mikhlin_kernel_Lp`, with the homogeneity `czLpConst_mul`).
* `mikhlin_multiplier_Lp`: **Mikhlin's theorem** `‖σ(D) f‖_p ≤ C(m, p) A ‖f‖_p` for Schwartz `f`,
  `σ(D) f = 𝓕⁻¹(σ 𝓕f)` (`symbolOp`), from pointwise convergence of the partial sums
  (`tendsto_kconv_dyKernelSum`) and Fatou.

The symbol is assumed `C^∞` on `ℝ^m \ {0}` (so that the dyadic pieces are Schwartz functions);
only the first `m + 2` derivatives enter the constants.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

section FourierDecay

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The integral bound `∫ ‖v‖^a ‖D^b f(v)‖ ≤ R^a B |B(0,R)|` for a function supported in the
closed ball of radius `R` with `‖D^b f‖ ≤ B`. -/
lemma integral_pow_mul_norm_iteratedFDeriv_le {f : E → ℂ} {R B : ℝ} (hR : 0 ≤ R)
    (hsupp : Function.support f ⊆ closedBall 0 R) (a b : ℕ)
    (hB : ∀ v, ‖iteratedFDeriv ℝ b f v‖ ≤ B) :
    ∫ v, ‖v‖ ^ a * ‖iteratedFDeriv ℝ b f v‖ ≤ R ^ a * B * volume.real (closedBall (0 : E) R) := by
  have hsupp' : Function.support (iteratedFDeriv ℝ b f) ⊆ closedBall 0 R :=
    (support_iteratedFDeriv_subset b).trans (closure_minimal hsupp isClosed_closedBall)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  calc ∫ v, ‖v‖ ^ a * ‖iteratedFDeriv ℝ b f v‖
      ≤ ∫ v, (closedBall (0 : E) R).indicator (fun _ => R ^ a * B) v := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun v => by positivity)
          ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
            measurableSet_closedBall) ?_
        refine Eventually.of_forall fun v => ?_
        by_cases hv : v ∈ closedBall (0 : E) R
        · rw [indicator_of_mem hv]
          have hv' : ‖v‖ ≤ R := by simpa using hv
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv' a) (hB v) (norm_nonneg _)
            (by positivity)
        · rw [indicator_of_notMem hv]
          change ‖v‖ ^ a * ‖iteratedFDeriv ℝ b f v‖ ≤ 0
          rw [Function.notMem_support.1 (fun h => hv (hsupp' h)), norm_zero, mul_zero]
    _ = R ^ a * B * volume.real (closedBall (0 : E) R) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]

lemma hasCompactSupport_of_support_subset_closedBall {F : Type*} [Zero F] {f : E → F} {R : ℝ}
    (hsupp : Function.support f ⊆ closedBall 0 R) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun _ hv =>
    Function.notMem_support.1 fun h => hv (hsupp h)

lemma integrable_pow_mul_norm_iteratedFDeriv {f : E → ℂ} {R : ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : Function.support f ⊆ closedBall 0 R) (a b : ℕ) :
    Integrable (fun v => ‖v‖ ^ a * ‖iteratedFDeriv ℝ b f v‖) volume := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_norm.pow a).mul
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  · exact ((hasCompactSupport_of_support_subset_closedBall hsupp).iteratedFDeriv b).norm.mul_left

/-- **Fourier decay of a compactly supported smooth bump**: if `f` is supported in `B(0, R)` and
`‖D^b f‖ ≤ B` for `b ≤ n`, then `‖x‖^n ‖D^k 𝓕⁻¹f(x)‖ ≤ (2π)^k (2k+2)^n (k+1)(n+1)(1+R)^k B |B(0,R)|`
(Fourier integration by parts, `Real.pow_mul_norm_iteratedFDeriv_fourier_le`). -/
theorem pow_mul_norm_iteratedFDeriv_fourierInv_le {f : E → ℂ} {R B : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hsupp : Function.support f ⊆ closedBall 0 R) {n : ℕ}
    (hB : ∀ b ≤ n, ∀ v, ‖iteratedFDeriv ℝ b f v‖ ≤ B) (k : ℕ) (x : E) :
    ‖x‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕⁻ f) x‖
      ≤ (2 * Real.pi) ^ k * (2 * k + 2) ^ n * ((k + 1) * (n + 1) * ((1 + R) ^ k * B
          * volume.real (closedBall (0 : E) R))) := by
  set g : E → ℂ := fun v => f (-v) with hg
  have hgf : g = f ∘ (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) := rfl
  have hgc : ContDiff ℝ ∞ g := hf.comp contDiff_neg
  have hgsupp : Function.support g ⊆ closedBall 0 R := by
    intro v hv
    have := hsupp hv
    simpa using this
  have hgB : ∀ b ≤ n, ∀ v, ‖iteratedFDeriv ℝ b g v‖ ≤ B := by
    intro b hb v
    rw [hgf, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    exact hB b hb _
  have hinv : 𝓕⁻ f = 𝓕 g := Real.fourierInv_eq_fourier_comp_neg f
  rw [hinv]
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (f := g) hgc
    (fun a b _ _ => integrable_pow_mul_norm_iteratedFDeriv hgc hgsupp a b) le_top le_top x
    (k := k) (n := n)
  refine h.trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hvol : 0 ≤ volume.real (closedBall (0 : E) R) := measureReal_nonneg
  gcongr
  calc ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖
      ≤ ∑ _p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
          (1 + R) ^ k * B * volume.real (closedBall (0 : E) R) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_product, Finset.mem_range] at hp
        refine (integral_pow_mul_norm_iteratedFDeriv_le hR hgsupp p.1 p.2
          (hgB p.2 (by omega))).trans ?_
        gcongr
        calc R ^ p.1 ≤ (1 + R) ^ p.1 := pow_le_pow_left₀ hR (by linarith) _
          _ ≤ (1 + R) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    _ = (k + 1) * (n + 1) * ((1 + R) ^ k * B * volume.real (closedBall (0 : E) R)) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
          nsmul_eq_mul]
        push_cast
        ring

end FourierDecay

/-! ### Mikhlin symbols and their rescaled dyadic pieces -/

section DyadicPieces

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The Mikhlin symbol class**: `σ` is smooth on `ℝ^m \ {0}` and
`‖ξ‖^k ‖D^k σ(ξ)‖ ≤ A` for `ξ ≠ 0` and `k ≤ N`. -/
structure MikhlinSymbol (σ : E → ℂ) (N : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiffOn ℝ ∞ σ {0}ᶜ
  bound : ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 → ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A

/-- The complex-valued Littlewood–Paley profile `ψ`. -/
def lpPsiC (ξ : E) : ℂ := (lpPsi ξ : ℂ)

lemma contDiff_lpPsiC : ContDiff ℝ ∞ (lpPsiC (m := m)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_lpPsi

lemma lpPsiC_eq_zero_of_le {ξ : E} (h : ‖ξ‖ ≤ 1 / 2) : lpPsiC ξ = 0 := by
  simp [lpPsiC, lpPsi_eq_zero_of_le h]

lemma lpPsiC_eq_zero_of_ge {ξ : E} (h : 2 ≤ ‖ξ‖) : lpPsiC ξ = 0 := by
  simp [lpPsiC, lpPsi_eq_zero_of_ge h]

lemma norm_lpPsiC_le_one (ξ : E) : ‖lpPsiC ξ‖ ≤ 1 := by
  rw [lpPsiC, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact lpPsi_mem_Icc ξ

lemma exists_lpPsiC_deriv_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N, ∀ η : E, ‖iteratedFDeriv ℝ i (lpPsiC (m := m)) η‖ ≤ C := by
  have hcs : HasCompactSupport (lpPsiC (m := m)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun η hη => ?_
    exact lpPsiC_eq_zero_of_ge (by simp only [mem_closedBall, dist_zero_right, not_le] at hη; linarith)
  have hb : ∀ i : ℕ, ∃ C, ∀ η : E, ‖iteratedFDeriv ℝ i (lpPsiC (m := m)) η‖ ≤ C := fun i =>
    (contDiff_lpPsiC.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv i)
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (N + 1), |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i hi η => (hC i η).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- A bound `C_ψ(N)` for the first `N` derivatives of `ψ`. -/
def psiBound (m N : ℕ) : ℝ := (exists_lpPsiC_deriv_bound (m := m) N).choose

lemma psiBound_nonneg (N : ℕ) : 0 ≤ psiBound m N := (exists_lpPsiC_deriv_bound N).choose_spec.1

lemma norm_iteratedFDeriv_lpPsiC_le {N i : ℕ} (hi : i ≤ N) (η : E) :
    ‖iteratedFDeriv ℝ i (lpPsiC (m := m)) η‖ ≤ psiBound m N :=
  (exists_lpPsiC_deriv_bound N).choose_spec.2 i hi η

/-- The rescaled dyadic piece `μ_j(η) = ψ(η) σ(2^j η)`, supported in `1/2 ≤ |η| ≤ 2`. -/
def dyPiece (σ : E → ℂ) (j : ℤ) (η : E) : ℂ := lpPsiC η * σ ((2 : ℝ) ^ j • η)

lemma dyPiece_eq_zero_of_le (σ : E → ℂ) (j : ℤ) {η : E} (h : ‖η‖ ≤ 1 / 2) : dyPiece σ j η = 0 := by
  rw [dyPiece, lpPsiC_eq_zero_of_le h, zero_mul]

lemma support_dyPiece (σ : E → ℂ) (j : ℤ) : Function.support (dyPiece σ j) ⊆ closedBall 0 2 := by
  intro η hη
  by_contra h
  simp only [mem_closedBall, dist_zero_right, not_le] at h
  exact hη (by rw [dyPiece, lpPsiC_eq_zero_of_ge h.le, zero_mul])

lemma dyPiece_eventuallyEq_zero (σ : E → ℂ) (j : ℤ) {η : E} (h : ‖η‖ < 1 / 2) :
    dyPiece σ j =ᶠ[𝓝 η] fun _ => 0 := by
  have ho : IsOpen {ξ : E | ‖ξ‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds h] with ξ hξ
  exact dyPiece_eq_zero_of_le σ j (le_of_lt hξ)

lemma contDiffOn_comp_smul {σ : E → ℂ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) {c : ℝ} (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (fun η : E => σ (c • η)) {0}ᶜ :=
  hσ.comp (contDiff_const_smul c).contDiffOn fun η hη => by
    simp only [mem_compl_iff, mem_singleton_iff] at hη ⊢
    exact smul_ne_zero hc hη

lemma contDiff_dyPiece {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ) :
    ContDiff ℝ ∞ (dyPiece σ j) := by
  refine contDiff_iff_contDiffAt.2 fun η => ?_
  by_cases hη : ‖η‖ < 1 / 2
  · exact contDiffAt_const.congr_of_eventuallyEq (dyPiece_eventuallyEq_zero σ j hη)
  · have hη0 : η ≠ 0 := by
      intro h; rw [h, norm_zero] at hη; norm_num at hη
    exact contDiff_lpPsiC.contDiffAt.mul ((contDiffOn_comp_smul hσ.smooth
      (zpow_ne_zero j two_ne_zero)).contDiffAt (isOpen_compl_singleton.mem_nhds hη0))

/-- Derivatives of the rescaled symbol: `‖D^l (σ(c ·))(η)‖ ≤ A / ‖η‖^l` for `c > 0`. -/
lemma norm_iteratedFDeriv_comp_smul_le {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A)
    {c : ℝ} (hc : 0 < c) {l : ℕ} (hl : l ≤ N) {η : E} (hη : η ≠ 0) :
    ‖iteratedFDeriv ℝ l (fun η : E => σ (c • η)) η‖ ≤ A / ‖η‖ ^ l := by
  set U : Set E := {0}ᶜ with hU
  have hUo : IsOpen U := isOpen_compl_singleton
  have hUu : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  set L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E with hL
  have hLU : L ⁻¹' U = U := by
    ext ξ
    simp [hL, U, hc.ne']
  have hηU : η ∈ U := hη
  have hLη : L η = c • η := rfl
  have hcomp : (fun η : E => σ (c • η)) = σ ∘ L := rfl
  have key : iteratedFDeriv ℝ l (fun η : E => σ (c • η)) η
      = (iteratedFDeriv ℝ l σ (c • η)).compContinuousLinearMap fun _ => L := by
    rw [← iteratedFDerivWithin_of_isOpen l hUo hηU, hcomp]
    have h := L.iteratedFDerivWithin_comp_right hσ.smooth hUu (by rw [hLU]; exact hUu)
      (by rw [hLη]; exact smul_ne_zero hc.ne' hη) (i := l) (by exact_mod_cast le_top)
    rw [hLU] at h
    rw [h, hLη, iteratedFDerivWithin_of_isOpen l hUo (smul_ne_zero hc.ne' hη : c • η ∈ U)]
  have hLn : ‖L‖ ≤ c := by
    rw [hL, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_right hc.le (ContinuousLinearMap.norm_id_le)
  have hη0 : 0 < ‖η‖ := norm_pos_iff.2 hη
  have hb := hσ.bound l hl (c • η) (smul_ne_zero hc.ne' hη)
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow] at hb
  rw [key]
  calc ‖(iteratedFDeriv ℝ l σ (c • η)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ l σ (c • η)‖ * ∏ _i : Fin l, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ l σ (c • η)‖ * c ^ l := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
    _ = (c ^ l * ‖η‖ ^ l * ‖iteratedFDeriv ℝ l σ (c • η)‖) / ‖η‖ ^ l := by
        field_simp
    _ ≤ A / ‖η‖ ^ l := by gcongr

/-- **Uniform derivative bounds for the rescaled pieces**:
`‖D^k μ_j‖ ≤ 3^k C_ψ(N) A` for `k ≤ N`, uniformly in `j ∈ ℤ`. -/
theorem norm_iteratedFDeriv_dyPiece_le {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A)
    (j : ℤ) {k : ℕ} (hk : k ≤ N) (η : E) :
    ‖iteratedFDeriv ℝ k (dyPiece σ j) η‖ ≤ 3 ^ k * psiBound m N * A := by
  have hA := hσ.nonneg
  have hC := psiBound_nonneg (m := m) N
  by_cases hη : ‖η‖ < 1 / 2
  · rw [((dyPiece_eventuallyEq_zero σ j hη).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero,
      Pi.zero_apply, norm_zero]
    positivity
  push Not at hη
  have hη0 : η ≠ 0 := by
    intro h; rw [h, norm_zero] at hη; norm_num at hη
  set U : Set E := {0}ᶜ with hU
  have hUo : IsOpen U := isOpen_compl_singleton
  have hηU : η ∈ U := hη0
  have hc : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (f := lpPsiC (m := m))
    (g := fun η : E => σ ((2 : ℝ) ^ j • η)) (N := ∞) contDiff_lpPsiC.contDiffOn
    (contDiffOn_comp_smul hσ.smooth hc.ne') hUo.uniqueDiffOn hηU (n := k)
    (by exact_mod_cast le_top)
  have hD : dyPiece σ j = fun η : E => lpPsiC η * σ ((2 : ℝ) ^ j • η) := rfl
  rw [hD, ← iteratedFDerivWithin_of_isOpen k hUo hηU]
  refine hmul.trans ?_
  have hηinv : ∀ l : ℕ, A / ‖η‖ ^ l ≤ A * 2 ^ l := by
    intro l
    have h1 : (1 : ℝ) ≤ (2 * ‖η‖) ^ l := one_le_pow₀ (by linarith)
    rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    nlinarith
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i lpPsiC U η‖
          * ‖iteratedFDerivWithin ℝ (k - i) (fun η : E => σ ((2 : ℝ) ^ j • η)) U η‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * psiBound m N * (A * 2 ^ (k - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hUo hηU, iteratedFDerivWithin_of_isOpen (k - i) hUo hηU]
        gcongr
        · exact norm_iteratedFDeriv_lpPsiC_le (hi'.trans hk) η
        · exact (norm_iteratedFDeriv_comp_smul_le hσ hc (by omega) hη0).trans (hηinv _)
    _ = psiBound m N * A * ∑ i ∈ Finset.range (k + 1), (1 : ℝ) ^ i * 2 ^ (k - i) * k.choose i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = 3 ^ k * psiBound m N * A := by
        rw [← add_pow]; norm_num; ring

end DyadicPieces

/-! ### The dyadic kernels `K_j = 𝓕⁻¹(ψ(2^{-j}·) σ)` and their decay -/

section DyadicKernels

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The dyadic symbol `σ_j(ξ) = ψ(2^{-j} ξ) σ(ξ)`. -/
def dySymbol (σ : E → ℂ) (j : ℤ) (ξ : E) : ℂ := lpPsiC ((2 : ℝ) ^ (-j) • ξ) * σ ξ

lemma dySymbol_eq_dyPiece (σ : E → ℂ) (j : ℤ) (ξ : E) :
    dySymbol σ j ξ = dyPiece σ j ((2 : ℝ) ^ (-j) • ξ) := by
  rw [dySymbol, dyPiece, smul_smul, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- The dyadic kernel `K_j = 𝓕⁻¹ σ_j`. -/
def dyKernel (σ : E → ℂ) (j : ℤ) : E → ℂ := 𝓕⁻ (dySymbol σ j)

/-- **Rescaling** `𝓕⁻¹(f(c ·))(x) = |c|^{-m} 𝓕⁻¹f(c⁻¹ x)`. -/
lemma fourierInv_comp_smul (f : E → ℂ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    𝓕⁻ (fun ξ => f (c • ξ)) x = ((|c| ^ m)⁻¹ : ℝ) • 𝓕⁻ f (c⁻¹ • x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  have h2 := Measure.integral_comp_smul (volume : Measure E)
    (fun u : E => Real.fourierChar ⟪u, c⁻¹ • x⟫ • f u) c
  have hin : ∀ v : E, ⟪c • v, c⁻¹ • x⟫ = ⟪v, x⟫ := fun v => by
    rw [real_inner_smul_left, real_inner_smul_right]; field_simp
  simp only [hin] at h2
  rw [h2, finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow]

/-- `K_j(x) = 2^{jm} (𝓕⁻¹ μ_j)(2^j x)`. -/
lemma dyKernel_eq (σ : E → ℂ) (j : ℤ) (x : E) :
    dyKernel σ j x = (((2 : ℝ) ^ j) ^ m : ℝ) • 𝓕⁻ (dyPiece σ j) ((2 : ℝ) ^ j • x) := by
  have hfun : dySymbol σ j = fun ξ => dyPiece σ j ((2 : ℝ) ^ (-j) • ξ) :=
    funext fun ξ => dySymbol_eq_dyPiece σ j ξ
  rw [dyKernel, hfun, fourierInv_comp_smul _ (zpow_ne_zero _ two_ne_zero)]
  congr 1
  · rw [abs_of_pos (zpow_pos two_pos _), zpow_neg, inv_pow, inv_inv]
  · rw [zpow_neg, inv_inv]

/-- The Fourier-decay constant for bumps in `B(0, 2)` with unit derivative bounds. -/
def fdConst (m k n : ℕ) : ℝ :=
  (2 * Real.pi) ^ k * (2 * k + 2) ^ n
    * ((k + 1) * (n + 1) * ((1 + 2) ^ k * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 2)))

lemma fdConst_nonneg (k n : ℕ) : 0 ≤ fdConst m k n := by
  unfold fdConst
  have : 0 ≤ volume.real (closedBall (0 : E) 2) := measureReal_nonneg
  have := Real.pi_pos
  positivity

lemma one_add_pow_le_two_pow_mul {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + t ^ n) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + t) ^ n ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * t ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + t ^ n) := by gcongr; linarith

/-- **Decay of the Fourier transform of a bump** in the form `(1 + ‖y‖)^n ‖D^k 𝓕⁻¹f(y)‖ ≤ C B`. -/
theorem one_add_pow_mul_norm_iteratedFDeriv_fourierInv_le {f : E → ℂ} {B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : Function.support f ⊆ closedBall 0 2) {n : ℕ}
    (hB : ∀ b ≤ n, ∀ v, ‖iteratedFDeriv ℝ b f v‖ ≤ B) (k : ℕ) (y : E) :
    (1 + ‖y‖) ^ n * ‖iteratedFDeriv ℝ k (𝓕⁻ f) y‖
      ≤ 2 ^ n * (fdConst m k 0 + fdConst m k n) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have h0 := pow_mul_norm_iteratedFDeriv_fourierInv_le (by norm_num : (0 : ℝ) ≤ 2) hf hsupp
    (n := 0) (fun b hb v => hB b (by omega) v) k y
  have hn := pow_mul_norm_iteratedFDeriv_fourierInv_le (by norm_num : (0 : ℝ) ≤ 2) hf hsupp
    hB k y
  rw [pow_zero, one_mul, Nat.cast_zero] at h0
  have e0 : (2 * Real.pi) ^ k * (2 * k + 2) ^ 0 * ((k + 1) * (0 + 1) * ((1 + 2) ^ k * B
      * volume.real (closedBall (0 : E) 2))) = fdConst m k 0 * B := by
    unfold fdConst; push_cast; ring
  have en : (2 * Real.pi) ^ k * (2 * k + 2) ^ n * ((k + 1) * (n + 1) * ((1 + 2) ^ k * B
      * volume.real (closedBall (0 : E) 2))) = fdConst m k n * B := by
    unfold fdConst; ring
  rw [e0] at h0
  rw [en] at hn
  calc (1 + ‖y‖) ^ n * ‖iteratedFDeriv ℝ k (𝓕⁻ f) y‖
      ≤ 2 ^ n * (1 + ‖y‖ ^ n) * ‖iteratedFDeriv ℝ k (𝓕⁻ f) y‖ :=
        mul_le_mul_of_nonneg_right (one_add_pow_le_two_pow_mul (norm_nonneg _) n) (norm_nonneg _)
    _ = 2 ^ n * (‖iteratedFDeriv ℝ k (𝓕⁻ f) y‖ + ‖y‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕⁻ f) y‖) := by
        ring
    _ ≤ 2 ^ n * (fdConst m k 0 * B + fdConst m k n * B) := by gcongr
    _ = 2 ^ n * (fdConst m k 0 + fdConst m k n) * B := by ring

/-- The kernel constant `C_k(m, N)` of the dyadic pieces. -/
def dyKernelConst (m N k : ℕ) : ℝ := 2 ^ N * (fdConst m k 0 + fdConst m k N) * (3 ^ N * psiBound m N)

lemma dyKernelConst_nonneg (N k : ℕ) : 0 ≤ dyKernelConst m N k := by
  unfold dyKernelConst
  have := fdConst_nonneg (m := m) k 0
  have := fdConst_nonneg (m := m) k N
  have := psiBound_nonneg (m := m) N
  positivity

lemma one_add_pow_mul_norm_iteratedFDeriv_dyPiece_le {σ : E → ℂ} {N : ℕ} {A : ℝ}
    (hσ : MikhlinSymbol σ N A) (j : ℤ) (k : ℕ) (y : E) :
    (1 + ‖y‖) ^ N * ‖iteratedFDeriv ℝ k (𝓕⁻ (dyPiece σ j)) y‖ ≤ dyKernelConst m N k * A := by
  have h := one_add_pow_mul_norm_iteratedFDeriv_fourierInv_le (contDiff_dyPiece hσ j)
    (support_dyPiece σ j) (B := 3 ^ N * psiBound m N * A) (n := N) (fun b hb v =>
      (norm_iteratedFDeriv_dyPiece_le hσ j hb v).trans (by
        have := psiBound_nonneg (m := m) N
        have := hσ.nonneg
        gcongr
        norm_num)) k y
  refine h.trans (le_of_eq ?_)
  unfold dyKernelConst; ring

/-- The rescaled pieces are Schwartz functions. -/
def dyPieceS {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ) : 𝓢(E, ℂ) :=
  (hasCompactSupport_of_support_subset_closedBall (support_dyPiece σ j)).toSchwartzMap
    (contDiff_dyPiece hσ j)

lemma differentiable_fourierInv_dyPiece {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A)
    (j : ℤ) : Differentiable ℝ (𝓕⁻ (dyPiece σ j)) := by
  have h := (𝓕⁻ (dyPieceS hσ j)).differentiable
  rwa [SchwartzMap.fourierInv_coe] at h

/-- **Pointwise dyadic kernel bound** `|K_j(x)| ≤ C A 2^{jm} (1 + 2^j|x|)^{-N}`. -/
theorem norm_dyKernel_le {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ) (x : E) :
    ‖dyKernel σ j x‖ ≤ dyKernelConst m N 0 * A * ((2 : ℝ) ^ j) ^ m / (1 + 2 ^ j * ‖x‖) ^ N := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have h := one_add_pow_mul_norm_iteratedFDeriv_dyPiece_le hσ j 0 ((2 : ℝ) ^ j • x)
  rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg h2.le] at h
  rw [dyKernel_eq, norm_smul, Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  calc ((2 : ℝ) ^ j) ^ m * ‖𝓕⁻ (dyPiece σ j) ((2 : ℝ) ^ j • x)‖ * (1 + 2 ^ j * ‖x‖) ^ N
      = ((2 : ℝ) ^ j) ^ m * ((1 + 2 ^ j * ‖x‖) ^ N * ‖𝓕⁻ (dyPiece σ j) ((2 : ℝ) ^ j • x)‖) := by
        ring
    _ ≤ ((2 : ℝ) ^ j) ^ m * (dyKernelConst m N 0 * A) := by gcongr
    _ = dyKernelConst m N 0 * A * ((2 : ℝ) ^ j) ^ m := by ring

lemma norm_ge_of_mem_segment {a b z : E} (hz : z ∈ segment ℝ a b) : ‖a‖ - ‖b - a‖ ≤ ‖z‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
  have h1 : ‖θ • (b - a)‖ ≤ ‖b - a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hθ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ1
  have h2 := norm_sub_norm_le a (-(θ • (b - a)))
  rw [sub_neg_eq_add, norm_neg] at h2
  linarith

/-- **Dyadic kernel smoothness** (Fourier integration by parts on the gradient): for
`2|y| ≤ |x|`, `|K_j(x − y) − K_j(x)| ≤ C A 2^{j(m+1)} |y| (1 + 2^j|x|/2)^{-N}`. -/
theorem norm_dyKernel_sub_le {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ)
    {x y : E} (hxy : 2 * ‖y‖ ≤ ‖x‖) :
    ‖dyKernel σ j (x - y) - dyKernel σ j x‖
      ≤ dyKernelConst m N 1 * A * ((2 : ℝ) ^ j) ^ (m + 1) * ‖y‖ / (1 + 2 ^ j * ‖x‖ / 2) ^ N := by
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  set c : ℝ := 2 ^ j with hc
  set k := 𝓕⁻ (dyPiece σ j) with hk
  set C1 := dyKernelConst m N 1 * A with hC1
  have hC1n : 0 ≤ C1 := mul_nonneg (dyKernelConst_nonneg N 1) hσ.nonneg
  set D := (1 + c * ‖x‖ / 2) ^ N with hD
  have hD0 : 0 < D := by positivity
  have hbound : ∀ z ∈ segment ℝ (c • x) (c • (x - y)), ‖fderiv ℝ k z‖ ≤ C1 / D := by
    intro z hz
    have hz' := norm_ge_of_mem_segment hz
    rw [smul_sub, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg h2.le] at hz'
    have hzx : c * ‖x‖ / 2 ≤ ‖z‖ := by nlinarith
    have h := one_add_pow_mul_norm_iteratedFDeriv_dyPiece_le hσ j 1 z
    rw [norm_iteratedFDeriv_one] at h
    rw [le_div_iff₀ hD0]
    calc ‖fderiv ℝ k z‖ * D ≤ ‖fderiv ℝ k z‖ * (1 + ‖z‖) ^ N := by
          gcongr
          exact pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ C1 := by rw [mul_comm]; exact h
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := k)
    (fun z _ => (differentiable_fourierInv_dyPiece hσ j) z) hbound (convex_segment _ _)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [smul_sub, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h2.le] at hmv
  rw [dyKernel_eq, dyKernel_eq, ← hc, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    smul_sub]
  calc c ^ m * ‖k (c • x - c • y) - k (c • x)‖
      ≤ c ^ m * (C1 / D * (c * ‖y‖)) := by
        gcongr
    _ = C1 * c ^ (m + 1) * ‖y‖ / D := by
        rw [pow_succ]; field_simp

end DyadicKernels

/-! ### Dyadic summation and the uniform Calderón–Zygmund smoothness -/

section DyadicSums

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A geometric sum over an injective image in `ℕ`: `Σ_{j ∈ S} 2^{-φ(j)} ≤ 2`. -/
lemma sum_half_pow_le_two (S : Finset ℤ) (φ : ℤ → ℤ) (hinj : Set.InjOn φ S)
    (hpos : ∀ j ∈ S, 0 ≤ φ j) : ∑ j ∈ S, (1 / 2 : ℝ) ^ (φ j).toNat ≤ 2 := by
  have hinj' : Set.InjOn (fun j => (φ j).toNat) S := by
    intro a ha b hb hab
    apply hinj ha hb
    have := hpos a ha
    have := hpos b hb
    simp only at hab
    omega
  rw [← Finset.sum_image (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) hinj']
  calc ∑ n ∈ S.image (fun j => (φ j).toNat), (1 / 2 : ℝ) ^ n
      ≤ ∑ n ∈ Finset.range ((S.image fun j => (φ j).toNat).sup id).succ, (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_range_sup_succ _)
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

lemma frac_le_self_and_inv {t : ℝ} (ht : 0 < t) (a : ℕ) :
    t ^ (a + 1) / (1 + t) ^ (a + 2) ≤ t ∧ t ^ (a + 1) / (1 + t) ^ (a + 2) ≤ 1 / t := by
  have h1 : (1 : ℝ) ≤ 1 + t := by linarith
  have hp : 0 < (1 + t) ^ (a + 2) := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    calc t ^ (a + 1) = t * t ^ a := by ring
      _ ≤ t * (1 + t) ^ a := by gcongr; linarith
      _ ≤ t * (1 + t) ^ (a + 2) := by gcongr; omega
  · rw [div_le_div_iff₀ hp ht, one_mul]
    calc t ^ (a + 1) * t = t ^ (a + 2) := by ring
      _ ≤ (1 + t) ^ (a + 2) := by gcongr; linarith

/-- **The dyadic summation** `Σ_{j ∈ F} 2^{j(a+1)} (1 + 2^j r)^{-(a+2)} ≤ 4 r^{-(a+1)}` for every
finite `F ⊆ ℤ`. -/
theorem sum_dyadic_decay_le (F : Finset ℤ) {r : ℝ} (hr : 0 < r) (a : ℕ) :
    ∑ j ∈ F, ((2 : ℝ) ^ j) ^ (a + 1) / (1 + 2 ^ j * r) ^ (a + 2) ≤ 4 / r ^ (a + 1) := by
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (inv_pos.2 hr) one_lt_two
  have hra : 0 < r ^ (a + 1) := by positivity
  set g : ℤ → ℝ := fun j => if j ≤ k then (1 / 2 : ℝ) ^ (k - j).toNat
    else (1 / 2 : ℝ) ^ (j - k - 1).toNat with hg
  have hterm : ∀ j : ℤ, ((2 : ℝ) ^ j) ^ (a + 1) / (1 + 2 ^ j * r) ^ (a + 2)
      ≤ g j / r ^ (a + 1) := by
    intro j
    have h2j : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
    set t := (2 : ℝ) ^ j * r with ht
    have htp : 0 < t := mul_pos h2j hr
    have heq : ((2 : ℝ) ^ j) ^ (a + 1) / (1 + t) ^ (a + 2)
        = (t ^ (a + 1) / (1 + t) ^ (a + 2)) / r ^ (a + 1) := by
      rw [ht, mul_pow]; field_simp
    rw [heq]
    gcongr
    obtain ⟨hA, hB⟩ := frac_le_self_and_inv htp a
    simp only [hg]
    split_ifs with hjk
    · refine hA.trans ?_
      have e : (1 / 2 : ℝ) ^ (k - j).toNat = (2 : ℝ) ^ (j - k) := by
        rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_sub]
      rw [e, ht, show j - k = j + -k by ring, zpow_add₀ two_ne_zero, zpow_neg]
      have : r ≤ ((2 : ℝ) ^ k)⁻¹ := by
        rw [le_inv_comm₀ hr (zpow_pos two_pos k)]; exact hk1
      gcongr
    · refine hB.trans ?_
      have e : (1 / 2 : ℝ) ^ (j - k - 1).toNat = (2 : ℝ) ^ (k + 1 - j) := by
        rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg]
        congr 1; ring
      rw [e, ht, one_div, show k + 1 - j = (k + 1) + -j by ring, zpow_add₀ two_ne_zero, zpow_neg,
        mul_inv]
      rw [mul_comm]
      gcongr
  calc ∑ j ∈ F, ((2 : ℝ) ^ j) ^ (a + 1) / (1 + 2 ^ j * r) ^ (a + 2)
      ≤ ∑ j ∈ F, g j / r ^ (a + 1) := Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ F.filter (· ≤ k), (1 / 2 : ℝ) ^ (k - j).toNat
          + ∑ j ∈ F.filter (fun j => ¬ j ≤ k), (1 / 2 : ℝ) ^ (j - k - 1).toNat) / r ^ (a + 1) := by
        rw [← Finset.sum_div, hg, Finset.sum_ite]
    _ ≤ (2 + 2) / r ^ (a + 1) := by
        gcongr
        · exact sum_half_pow_le_two _ (fun j => k - j) (fun x _ y _ h => by simpa using h)
            (fun j hj => by simp only [Finset.mem_filter] at hj; omega)
        · exact sum_half_pow_le_two _ (fun j => j - k - 1) (fun x _ y _ h => by simpa using h)
            (fun j hj => by simp only [Finset.mem_filter] at hj; omega)
    _ = 4 / r ^ (a + 1) := by norm_num

/-- The weighted finite dyadic kernel `Σ_{j ∈ F} c_j K_j`. -/
def dyKernelSum (σ : E → ℂ) (F : Finset ℤ) (c : ℤ → ℂ) : E → ℂ :=
  fun x => ∑ j ∈ F, c j * dyKernel σ j x

/-- The Mikhlin smoothness constant `2^{m+3} C_1(m, m+2)`. -/
def mikhlinSmoothConst (m : ℕ) : ℝ := 2 ^ (m + 3) * dyKernelConst m (m + 2) 1

lemma mikhlinSmoothConst_nonneg : 0 ≤ mikhlinSmoothConst m := by
  unfold mikhlinSmoothConst; have := dyKernelConst_nonneg (m := m) (m + 2) 1; positivity

/-- **Uniform Calderón–Zygmund smoothness of the Mikhlin kernels**: for `σ` in the Mikhlin class
with `N = m + 2`, every finite weighted sum `Σ_{j ∈ F} c_j K_j` with `|c_j| ≤ 1` satisfies
`|K(x − y) − K(x)| ≤ C(m) A |y| / |x|^{m+1}` for `|x| ≥ 2|y|`, uniformly in `F` and `c`. -/
theorem czSmooth_dyKernelSum {σ : E → ℂ} {A : ℝ} (hσ : MikhlinSymbol σ (m + 2) A)
    (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) :
    CZSmooth (dyKernelSum σ F c) (mikhlinSmoothConst m * A) := by
  intro x y hxy
  rcases eq_or_ne x 0 with rfl | hx
  · have hy : y = 0 := norm_le_zero_iff.1 (by rw [norm_zero] at hxy; linarith [norm_nonneg y])
    subst hy
    simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set C1 := dyKernelConst m (m + 2) 1 with hC1
  have hC1n : 0 ≤ C1 := dyKernelConst_nonneg _ _
  have hA := hσ.nonneg
  set r := ‖x‖ / 2 with hr
  have hr0 : 0 < r := by positivity
  calc ‖dyKernelSum σ F c (x - y) - dyKernelSum σ F c x‖
      = ‖∑ j ∈ F, c j * (dyKernel σ j (x - y) - dyKernel σ j x)‖ := by
        simp only [dyKernelSum, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j ∈ F, ‖c j * (dyKernel σ j (x - y) - dyKernel σ j x)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ F, C1 * A * ‖y‖ * (((2 : ℝ) ^ j) ^ (m + 1) / (1 + 2 ^ j * r) ^ (m + 2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans ?_
        refine (norm_dyKernel_sub_le hσ j hxy).trans (le_of_eq ?_)
        rw [hr, mul_div_assoc]
        ring
    _ = C1 * A * ‖y‖ * ∑ j ∈ F, ((2 : ℝ) ^ j) ^ (m + 1) / (1 + 2 ^ j * r) ^ (m + 2) := by
        rw [Finset.mul_sum]
    _ ≤ C1 * A * ‖y‖ * (4 / r ^ (m + 1)) := by
        gcongr
        exact sum_dyadic_decay_le F hr0 m
    _ = mikhlinSmoothConst m * A * ‖y‖ / ‖x‖ ^ (m + 1) := by
        rw [mikhlinSmoothConst, hr, div_pow, ← hC1]
        field_simp
        ring

end DyadicSums

/-! ### The `L²` bound: Plancherel and density -/

section L2Bound

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **Plancherel for Schwartz functions** in `eLpNorm` form. -/
theorem eLpNorm_fourier_two (f : 𝓢(E, ℂ)) :
    eLpNorm (⇑(𝓕 f : 𝓢(E, ℂ))) 2 volume = eLpNorm (⇑f) 2 volume := by
  have h := SchwartzMap.norm_fourier_toL2_eq f
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h
  exact (ENNReal.toReal_eq_toReal_iff' ((𝓕 f : 𝓢(E, ℂ)).memLp 2 volume).eLpNorm_ne_top
    (f.memLp 2 volume).eLpNorm_ne_top).1 h

/-- Schwartz convolution in `kconv` form. -/
lemma kconv_schwartz_eq (K g : 𝓢(E, ℂ)) :
    kconv (⇑K) (⇑g) = ⇑(SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g K) := by
  funext x
  rw [SchwartzMap.convolution_apply]
  rfl

/-- The Fourier transform of a Schwartz convolution. -/
lemma fourier_kconv_schwartz (K g : 𝓢(E, ℂ)) (ξ : E) :
    (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g K) : 𝓢(E, ℂ)) ξ
      = 𝓕 (⇑g) ξ * 𝓕 (⇑K) ξ := by
  rw [SchwartzMap.fourier_convolution_apply,
    Real.fourier_mul_convolution_eq g.integrable K.integrable]

/-- The `L²` bound for Schwartz inputs: `‖K ∗ g‖₂ ≤ sup |𝓕K| ‖g‖₂`. -/
theorem eLpNorm_kconv_schwartz_le (K : 𝓢(E, ℂ)) {B : ℝ} (hB : ∀ ξ, ‖𝓕 (⇑K) ξ‖ ≤ B)
    (g : 𝓢(E, ℂ)) :
    eLpNorm (kconv K g) 2 volume ≤ ENNReal.ofReal B * eLpNorm g 2 volume := by
  set c := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g K with hc
  rw [kconv_schwartz_eq, ← eLpNorm_fourier_two c, ← eLpNorm_fourier_two g]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (𝓕 c : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_) 2
  rw [fourier_kconv_schwartz, norm_mul, mul_comm, SchwartzMap.fourier_coe]
  gcongr
  exact hB ξ

/-- **The `L²` bound of a Schwartz kernel from its multiplier**: if `|𝓕K| ≤ B`, then
`‖K ∗ h‖₂ ≤ B ‖h‖₂` for every `h ∈ L²` (Plancherel on Schwartz functions, extended by density of
smooth compactly supported functions and Young's inequality). -/
theorem eLpNorm_kconv_le_of_fourier_bound (K : 𝓢(E, ℂ)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ξ, ‖𝓕 (⇑K) ξ‖ ≤ B) {h : E → ℂ} (hh : MemLp h 2 volume) :
    eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal B * eLpNorm h 2 volume := by
  have hKi := K.integrable (μ := volume)
  have hK1 : eLpNorm (⇑K) 1 volume ≠ ⊤ := (K.memLp 1 volume).eLpNorm_ne_top
  set k1 := (eLpNorm (⇑K) 1 volume).toReal with hk1
  have hk1n : 0 ≤ k1 := ENNReal.toReal_nonneg
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ := ε / (B + k1 + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g₀, hg1, hg2, hg3⟩ := hh.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two hδ0
  set g : 𝓢(E, ℂ) := hg1.toSchwartzMap hg2 with hgdef
  have hgc : (⇑g : E → ℂ) = g₀ := rfl
  have hhg : MemLp (h - ⇑g) 2 volume := hh.sub (g.memLp 2 volume)
  have hcg1 : ConvGood (⇑K) (⇑g) := convGood_of_memLp hKi one_le_two
    (by rw [ENNReal.ofReal_ofNat]; exact g.memLp 2 volume)
  have hcg2 : ConvGood (⇑K) (h - ⇑g) := convGood_of_memLp hKi one_le_two
    (by rw [ENNReal.ofReal_ofNat]; exact hhg)
  have hsplit : kconv K h =ᵐ[volume] kconv K g + kconv K (h - ⇑g) := by
    filter_upwards [hcg1, hcg2] with x h1 h2
    have := h1.add_distrib h2
    rw [add_sub_cancel] at this
    simpa [kconv] using this
  have hgh : eLpNorm (⇑g) 2 volume ≤ eLpNorm h 2 volume + ENNReal.ofReal δ := by
    have : (⇑g : E → ℂ) = h - (h - ⇑g) := by abel
    rw [this]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [← hgc] at hg3
    gcongr
  calc eLpNorm (kconv K h) 2 volume
      = eLpNorm (kconv K g + kconv K (h - ⇑g)) 2 volume := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm (kconv K g) 2 volume + eLpNorm (kconv K (h - ⇑g)) 2 volume :=
        eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal B * eLpNorm (⇑g) 2 volume
          + eLpNorm (⇑K) 1 volume * eLpNorm (h - ⇑g) 2 volume := by
        gcongr
        · exact eLpNorm_kconv_schwartz_le K hB g
        · exact eLpNorm_kconv_le hKi hhg.aestronglyMeasurable one_le_two
    _ ≤ ENNReal.ofReal B * (eLpNorm h 2 volume + ENNReal.ofReal δ)
          + ENNReal.ofReal k1 * ENNReal.ofReal δ := by
        gcongr
        · rw [hk1, ENNReal.ofReal_toReal hK1]
        · rw [← hgc] at hg3; exact hg3
    _ = ENNReal.ofReal B * eLpNorm h 2 volume + ENNReal.ofReal ((B + k1) * δ) := by
        rw [mul_add, add_assoc, ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul hk1n,
          ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal B * eLpNorm h 2 volume + ε := by
        gcongr
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal, hδ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hε]

end L2Bound

/-! ### Mikhlin's theorem -/

section MikhlinTheorem

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma contDiff_dySymbol {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ) :
    ContDiff ℝ ∞ (dySymbol σ j) := by
  have h : dySymbol σ j = dyPiece σ j ∘ fun ξ : E => (2 : ℝ) ^ (-j) • ξ :=
    funext fun ξ => dySymbol_eq_dyPiece σ j ξ
  rw [h]
  exact (contDiff_dyPiece hσ j).comp (contDiff_const_smul _)

lemma support_dySymbol (σ : E → ℂ) (j : ℤ) :
    Function.support (dySymbol σ j) ⊆ closedBall 0 (2 * 2 ^ j) := by
  intro ξ hξ
  rw [Function.mem_support, dySymbol_eq_dyPiece] at hξ
  have h := support_dyPiece σ j hξ
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  simp only [mem_closedBall, dist_zero_right, norm_smul, zpow_neg] at h ⊢
  rw [norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2] at h
  linarith

/-- The dyadic symbols are Schwartz functions. -/
def dySymbolS {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (j : ℤ) : 𝓢(E, ℂ) :=
  (hasCompactSupport_of_support_subset_closedBall (support_dySymbol σ j)).toSchwartzMap
    (contDiff_dySymbol hσ j)

lemma schwartz_sum_apply {ι : Type*} (F : Finset ι) (g : ι → 𝓢(E, ℂ)) (ξ : E) :
    (∑ j ∈ F, g j) ξ = ∑ j ∈ F, g j ξ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- The weighted symbol `Σ_{j ∈ F} c_j σ_j` as a Schwartz function. -/
def dySumS {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (F : Finset ℤ) (c : ℤ → ℂ) :
    𝓢(E, ℂ) :=
  ∑ j ∈ F, c j • dySymbolS hσ j

lemma dySumS_apply {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (F : Finset ℤ)
    (c : ℤ → ℂ) (ξ : E) : dySumS hσ F c ξ = ∑ j ∈ F, c j * dySymbol σ j ξ := by
  rw [dySumS, schwartz_sum_apply]
  rfl

/-- The weighted kernel sum is the inverse Fourier transform of the weighted symbol. -/
lemma dyKernelSum_eq {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (F : Finset ℤ)
    (c : ℤ → ℂ) : dyKernelSum σ F c = ⇑(𝓕⁻ (dySumS hσ F c) : 𝓢(E, ℂ)) := by
  funext x
  have h1 : (𝓕⁻ (dySumS hσ F c) : 𝓢(E, ℂ))
      = ∑ j ∈ F, c j • (𝓕⁻ (dySymbolS hσ j) : 𝓢(E, ℂ)) := by
    simp [dySumS]
  rw [h1, schwartz_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change c j * dyKernel σ j x = c j * (𝓕⁻ (dySymbolS hσ j) : 𝓢(E, ℂ)) x
  rw [SchwartzMap.fourierInv_coe]
  rfl

lemma integrable_dyKernelSum {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A)
    (F : Finset ℤ) (c : ℤ → ℂ) : Integrable (dyKernelSum σ F c) volume := by
  rw [dyKernelSum_eq hσ]; exact SchwartzMap.integrable _

lemma lpPsiC_dyadic_eq_zero {ξ : E} {n : ℤ} (hn1 : (2 : ℝ) ^ n ≤ ‖ξ‖)
    (hn2 : ‖ξ‖ < 2 ^ (n + 1)) {j : ℤ} (hj : j ≠ n) (hj' : j ≠ n + 1) :
    lpPsiC ((2 : ℝ) ^ (-j) • ξ) = 0 := by
  have h2j : (0 : ℝ) < 2 ^ (-j) := zpow_pos two_pos _
  rcases lt_or_gt_of_ne hj with h | h
  · apply lpPsiC_eq_zero_of_ge
    rw [norm_smul, Real.norm_of_nonneg h2j.le]
    calc (2 : ℝ) = 2 ^ (1 : ℤ) := (zpow_one 2).symm
      _ ≤ 2 ^ (-j + n) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 2 ^ (-j) * 2 ^ n := zpow_add₀ two_ne_zero _ _
      _ ≤ 2 ^ (-j) * ‖ξ‖ := by gcongr
  · apply lpPsiC_eq_zero_of_le
    rw [norm_smul, Real.norm_of_nonneg h2j.le]
    calc (2 : ℝ) ^ (-j) * ‖ξ‖ ≤ 2 ^ (-j) * 2 ^ (n + 1) := by gcongr
      _ = 2 ^ (-j + (n + 1)) := (zpow_add₀ two_ne_zero _ _).symm
      _ ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 1 / 2 := by rw [zpow_neg_one, one_div]

/-- **The multiplier bound**: `|Σ_{j ∈ F} c_j ψ(2^{-j}ξ) σ(ξ)| ≤ 2A` for `|c_j| ≤ 1` (at most two
dyadic pieces are active at each frequency). -/
theorem norm_dySum_le {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) (F : Finset ℤ)
    (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) (ξ : E) : ‖∑ j ∈ F, c j * dySymbol σ j ξ‖ ≤ 2 * A := by
  have hA := hσ.nonneg
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have : ∀ j ∈ F, c j * dySymbol σ j 0 = 0 := fun j _ => by
      rw [dySymbol, smul_zero, lpPsiC_eq_zero_of_le (by simp), zero_mul, mul_zero]
    rw [Finset.sum_eq_zero this, norm_zero]
    positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hξ) one_lt_two
  have hσξ : ‖σ ξ‖ ≤ A := by
    have := hσ.bound 0 (Nat.zero_le _) ξ hξ
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  classical
  set S := F.filter (· ∈ ({n, n + 1} : Finset ℤ)) with hS
  have hsub : S ⊆ F := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub fun j _ hj => ?_]
  · calc ‖∑ j ∈ S, c j * dySymbol σ j ξ‖ ≤ ∑ j ∈ S, ‖c j * dySymbol σ j ξ‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, A := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, dySymbol, norm_mul]
          calc ‖c j‖ * (‖lpPsiC ((2 : ℝ) ^ (-j) • ξ)‖ * ‖σ ξ‖) ≤ 1 * (1 * A) := by
                gcongr
                · exact hc j
                · exact norm_lpPsiC_le_one _
            _ = A := by ring
      _ = S.card * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * A := by
          gcongr
          have : S.card ≤ 2 := (Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2).trans
            Finset.card_le_two
          exact_mod_cast this
  · have hj' : j ∉ ({n, n + 1} : Finset ℤ) := fun h => hj (Finset.mem_filter.2 ⟨by assumption, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
    rw [dySymbol, lpPsiC_dyadic_eq_zero hn1 hn2 hj'.1 hj'.2, zero_mul, mul_zero]

/-- **`L²` bound of the weighted kernel sums**: `‖(Σ c_j K_j) ∗ h‖₂ ≤ 2A ‖h‖₂`. -/
theorem eLpNorm_kconv_dyKernelSum_le {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A)
    (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) {h : E → ℂ} (hh : MemLp h 2 volume) :
    eLpNorm (kconv (dyKernelSum σ F c) h) 2 volume ≤ ENNReal.ofReal (2 * A) * eLpNorm h 2 volume := by
  have hA := hσ.nonneg
  rw [dyKernelSum_eq hσ]
  refine eLpNorm_kconv_le_of_fourier_bound _ (by positivity) (fun ξ => ?_) hh
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, dySumS_apply]
  exact norm_dySum_le hσ F c hc ξ

/-- **Mikhlin's theorem for the dyadic partial sums**: for `σ` in the Mikhlin class with
`N = m + 2` derivatives and `1 < p < ∞`, every weighted partial sum `Σ_{j ∈ F} c_j K_j`
(`|c_j| ≤ 1`) is bounded on `L^p` with a constant depending only on `m`, `p` and `A`. -/
theorem mikhlin_dyKernelSum_Lp (hm : 1 ≤ m) {σ : E → ℂ} {A : ℝ} (hA : 0 < A)
    (hσ : MikhlinSymbol σ (m + 2) A) (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) {p : ℝ}
    (hp : 1 < p) {f : E → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kconv (dyKernelSum σ F c) f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (czLpConst m (2 * A) (mikhlinSmoothConst m * A * czSmoothConst m) p)
        * eLpNorm f (ENNReal.ofReal p) volume :=
  mikhlin_kernel_Lp hm (integrable_dyKernelSum hσ F c) (by positivity)
    (mul_nonneg mikhlinSmoothConst_nonneg hσ.nonneg)
    (fun _ hh => eLpNorm_kconv_dyKernelSum_le hσ F c hc hh) (czSmooth_dyKernelSum hσ F c hc) hp hf

lemma czWeakConst_mul (t A B : ℝ) : czWeakConst m (t * A) (t * B) = t * czWeakConst m A B := by
  unfold czWeakConst; ring

lemma czMarcConst_mul {t A B p : ℝ} (ht : 0 < t) (hA : 0 < A) (hB : 0 ≤ B) :
    czMarcConst m (t * A) (t * B) p = t ^ p * czMarcConst m A B p := by
  unfold czMarcConst
  rw [czWeakConst_mul]
  have hW := czWeakConst_pos (m := m) hA hB
  set θ := 2 - 2 / p
  rw [Real.mul_rpow ht.le hW.le, Real.mul_rpow ht.le hA.le]
  have e : t ^ (1 - θ) * czWeakConst m A B ^ (1 - θ) * (t ^ θ * A ^ θ)
      = t * (czWeakConst m A B ^ (1 - θ) * A ^ θ) := by
    rw [show t ^ (1 - θ) * czWeakConst m A B ^ (1 - θ) * (t ^ θ * A ^ θ)
        = (t ^ (1 - θ) * t ^ θ) * (czWeakConst m A B ^ (1 - θ) * A ^ θ) by ring,
      ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
  rw [e, Real.mul_rpow ht.le (by positivity)]
  ring

lemma czLpConstLow_mul {t A B p : ℝ} (ht : 0 < t) (hA : 0 < A) (hB : 0 ≤ B) (hp1 : 1 < p)
    (hp2 : p < 2) : czLpConstLow m (t * A) (t * B) p = t * czLpConstLow m A B p := by
  unfold czLpConstLow
  have hp : 0 < p := by linarith
  rw [czMarcConst_mul ht hA hB, Real.mul_rpow (by positivity) (czMarcConst_nonneg hA hB hp1 hp2),
    ← Real.rpow_mul ht.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Homogeneity of the Calderón–Zygmund constant**: `C_p(m, tA, tB) = t C_p(m, A, B)`. -/
lemma czLpConst_mul {t A B p : ℝ} (ht : 0 < t) (hA : 0 < A) (hB : 0 ≤ B) (hp : 1 < p) :
    czLpConst m (t * A) (t * B) p = t * czLpConst m A B p := by
  unfold czLpConst
  split_ifs with h1 h2
  · exact czLpConstLow_mul ht hA hB hp h1
  · rfl
  · have h3 : 2 < p := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    have hq1 : 1 < p / (p - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact czLpConstLow_mul ht hA hB hq1 hq2

/-- The Mikhlin constant `C(m, p)`. -/
def mikhlinConst (m : ℕ) (p : ℝ) : ℝ := czLpConst m 2 (mikhlinSmoothConst m * czSmoothConst m) p

lemma czLpConst_mikhlin {A p : ℝ} (hA : 0 < A) (hp : 1 < p) :
    czLpConst m (2 * A) (mikhlinSmoothConst m * A * czSmoothConst m) p = A * mikhlinConst m p := by
  rw [mikhlinConst, ← czLpConst_mul hA two_pos
    (mul_nonneg mikhlinSmoothConst_nonneg czSmoothConst_nonneg) hp]
  congr 1 <;> ring

/-- The Fourier multiplier `σ(D) f = 𝓕⁻¹(σ 𝓕f)`. -/
def symbolOp (σ : E → ℂ) (f : E → ℂ) : E → ℂ := 𝓕⁻ (fun ξ => σ ξ * 𝓕 f ξ)

/-- On Schwartz inputs the weighted kernel sums act as the multipliers `Σ c_j σ_j`. -/
lemma kconv_dyKernelSum_schwartz {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A)
    (F : Finset ℤ) (c : ℤ → ℂ) (f : 𝓢(E, ℂ)) :
    kconv (dyKernelSum σ F c) f = 𝓕⁻ (fun ξ => (∑ j ∈ F, c j * dySymbol σ j ξ) * 𝓕 (⇑f) ξ) := by
  rw [dyKernelSum_eq hσ, kconv_schwartz_eq]
  set K : 𝓢(E, ℂ) := 𝓕⁻ (dySumS hσ F c) with hK
  set c' := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f K with hc'
  have hinv : (⇑c' : E → ℂ) = 𝓕⁻ (⇑(𝓕 c' : 𝓢(E, ℂ))) := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [hinv]
  congr 1
  funext ξ
  rw [fourier_kconv_schwartz, hK, ← SchwartzMap.fourier_coe (𝓕⁻ (dySumS hσ F c) : 𝓢(E, ℂ)),
    FourierTransform.fourier_fourierInv_eq, dySumS_apply, mul_comm]

lemma tendsto_lpPsiC_partial {ξ : E} (hξ : ξ ≠ 0) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, lpPsiC ((2 : ℝ) ^ (-j) • ξ)) atTop
      (𝓝 1) := by
  have h : Tendsto (fun s : Finset ℤ => ∑ j ∈ s, lpPsi ((2 : ℝ) ^ (-j) • ξ)) atTop (𝓝 1) :=
    lp_partition hξ
  have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h).comp Finset.tendsto_Icc_neg
  simpa [lpPsiC, Function.comp_def] using h2

/-- **The dyadic partial sums converge to the multiplier** at every point, for Schwartz `f`
(dominated convergence with the bound `2A |𝓕f|`). -/
theorem tendsto_kconv_dyKernelSum (hm : 1 ≤ m) {σ : E → ℂ} {N : ℕ} {A : ℝ}
    (hσ : MikhlinSymbol σ N A) (f : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun J : ℕ => kconv (dyKernelSum σ (Finset.Icc (-(J : ℤ)) J) 1) f x) atTop
      (𝓝 (symbolOp σ f x)) := by
  simp_rw [kconv_dyKernelSum_schwartz hσ, symbolOp, Real.fourierInv_eq]
  have hFc : Continuous (𝓕 (⇑f)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f : 𝓢(E, ℂ)).continuous
  have hFi : Integrable (𝓕 (⇑f)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f : 𝓢(E, ℂ)).integrable
  have : Nontrivial E := ⟨⟨0, EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), fun h => by
    have := congrArg (fun v : E => v ⟨0, hm⟩) h
    simp at this⟩⟩
  refine tendsto_integral_of_dominated_convergence (fun ξ => 2 * A * ‖𝓕 (⇑f) ξ‖) (fun J => ?_)
    (hFi.norm.const_mul _) (fun J => Eventually.of_forall fun ξ => ?_) ?_
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun ξ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, (1 : ℤ → ℂ) j * dySymbol σ j ξ :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (contDiff_dySymbol hσ j).continuous
    fun_prop
  · rw [Circle.norm_smul, norm_mul]
    gcongr
    exact norm_dySum_le hσ _ 1 (fun _ => by simp) ξ
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    refine Tendsto.const_smul (Tendsto.mul_const _ ?_) _
    have h := (tendsto_lpPsiC_partial hξ).mul_const (σ ξ)
    rw [one_mul] at h
    refine h.congr fun J => ?_
    simp only [Pi.one_apply, one_mul, dySymbol, Finset.sum_mul]

/-- **Mikhlin's multiplier theorem** (`mikhlin_multiplier_Lp`): if `σ` is smooth on
`ℝ^m \ {0}` with `|ξ|^k |D^k σ(ξ)| ≤ A` for `k ≤ m + 2`, then for `1 < p < ∞` and every Schwartz
`f`, `‖σ(D) f‖_p ≤ C(m, p) A ‖f‖_p`. -/
theorem mikhlin_multiplier_Lp (hm : 1 ≤ m) {σ : E → ℂ} {A : ℝ} (hA : 0 < A)
    (hσ : MikhlinSymbol σ (m + 2) A) {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp σ f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (mikhlinConst m p * A) * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  set S : ℕ → E → ℂ := fun J => kconv (dyKernelSum σ (Finset.Icc (-(J : ℤ)) J) 1) f with hS
  have hmeas : ∀ J, AEStronglyMeasurable (S J) volume := fun J =>
    aestronglyMeasurable_kconv (integrable_dyKernelSum hσ _ 1).1 f.continuous.aestronglyMeasurable
  have hlim : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun J => S J x) atTop (𝓝 (symbolOp σ f x)) :=
    Eventually.of_forall fun x => tendsto_kconv_dyKernelSum hm hσ f x
  have hlimm : AEStronglyMeasurable (symbolOp σ f) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hlimm hlim).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun J => ?_))
  have h := mikhlin_dyKernelSum_Lp hm hA hσ (Finset.Icc (-(J : ℤ)) J) 1 (fun _ => by simp) hp
    (f.memLp (ENNReal.ofReal p) volume)
  rwa [czLpConst_mikhlin hA hp, mul_comm A] at h

end MikhlinTheorem

end VacuumTransport
