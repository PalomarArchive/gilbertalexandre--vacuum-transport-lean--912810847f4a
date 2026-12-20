module

public import VacuumTransport.HarmonicAnalysis.MikhlinSymbol
public import VacuumTransport.Microlocal.FourierNormalization

/-!
# Weighted Plancherel estimate for a compact symbol of finite differentiability

Directional moments of the inverse Fourier kernel are Fourier transforms of
scalar directional derivatives. The `L²` norms on the frequency side therefore
control the spatial kernel weighted by `(1+|x|)^N`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

open Microlocal

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Only the indicated finite derivatives are assumed. -/
structure Profile (f : E → ℂ) (N : ℕ) (R B : ℝ) : Prop where
  smooth : ContDiff ℝ N f
  supp : Function.support f ⊆ closedBall 0 R
  bound : ∀ b ≤ N, ∀ x, ‖iteratedFDeriv ℝ b f x‖ ≤ B

variable {N : ℕ} {R B : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

lemma Profile.nonneg (hf : Profile f N R B) : 0 ≤ B :=
  (norm_nonneg _).trans (hf.bound 0 (Nat.zero_le _) 0)

lemma Profile.norm_le (hf : Profile f N R B) (x : E) : ‖f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using hf.bound 0 (Nat.zero_le _) x

lemma Profile.compact (hf : Profile f N R B) : HasCompactSupport f :=
  hasCompactSupport_of_support_subset_closedBall hf.supp

lemma Profile.integrable (hf : Profile f N R B) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma inverse_l2 (hi : Integrable f) (h2 : MemLp f 2 volume) :
    eLpNorm (𝓕⁻ f) 2 volume = eLpNorm f 2 volume := by
  have he := FTiL_eq_fourierInv_of_ae h2.coeFn_toLp hi
  rw [← eLpNorm_congr_ae he, ← Lp.eNorm_def, ← eLpNorm_congr_ae h2.coeFn_toLp, ← Lp.eNorm_def,
    ← ofReal_norm, ← ofReal_norm, norm_FTiL]

def ballFactor (m : ℕ) (R : ℝ) : ℝ :=
  (volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) R) ^ (1 / 2 : ℝ)).toReal

lemma ballFactor_nonneg (m : ℕ) (R : ℝ) : 0 ≤ ballFactor m R := ENNReal.toReal_nonneg

lemma inverse_l2_bound (hc : Continuous f) (hs : Function.support f ⊆ closedBall 0 R)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    eLpNorm (𝓕⁻ f) 2 volume ≤ ENNReal.ofReal (B * ballFactor m R) := by
  have hk := hasCompactSupport_of_support_subset_closedBall hs
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  rw [inverse_l2 (hc.integrable_of_hasCompactSupport hk) (hc.memLp_of_hasCompactSupport hk)]
  refine le_trans (b := eLpNorm ((closedBall (0 : E) R).indicator fun _ => B) 2 volume) ?_ ?_
  · refine eLpNorm_mono hc.aestronglyMeasurable fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E) R
    · rw [indicator_of_mem hx, Real.norm_of_nonneg hB]
      exact hb x
    · rw [Function.notMem_support.1 (fun h => hx (hs h)), norm_zero]
      exact norm_nonneg _
  · rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
      (by norm_num) (by norm_num), ENNReal.toReal_ofNat, ← ofReal_norm,
      Real.norm_of_nonneg hB, ENNReal.ofReal_mul hB, ballFactor, ENNReal.ofReal_toReal]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne

/-- Repeated directional derivative in a Cartesian basis direction. -/
def dirD (N : ℕ) (i : Fin m) (f : E → ℂ) (ξ : E) : ℂ :=
  iteratedFDeriv ℝ N f ξ (fun _ => EuclideanSpace.single i 1)

lemma Profile.derivative_integrable (hf : Profile f N R B) {k : ℕ} (hk : k ≤ N) :
    Integrable (iteratedFDeriv ℝ k f) :=
  (hf.smooth.continuous_iteratedFDeriv (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hf.compact.iteratedFDeriv _)

lemma Profile.continuous_dirD (hf : Profile f N R B) (i : Fin m) :
    Continuous (dirD N i f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => E) ℂ
    (fun _ => EuclideanSpace.single i 1)).continuous.comp
    (hf.smooth.continuous_iteratedFDeriv le_rfl)

lemma Profile.dirD_supp (hf : Profile f N R B) (i : Fin m) :
    Function.support (dirD N i f) ⊆ closedBall 0 R := by
  refine Set.Subset.trans ?_ ((support_iteratedFDeriv_subset (𝕜 := ℝ) N (f := f)).trans
    (closure_minimal hf.supp isClosed_closedBall))
  intro ξ hξ he
  exact hξ (by rw [dirD, he]; rfl)

lemma Profile.dirD_bound (hf : Profile f N R B) (i : Fin m) (ξ : E) :
    ‖dirD N i f ξ‖ ≤ B := by
  refine ((iteratedFDeriv ℝ N f ξ).le_opNorm (fun _ => EuclideanSpace.single i 1)).trans ?_
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one]
  exact hf.bound N le_rfl ξ

lemma Profile.inverse_dirD (hf : Profile f N R B) (i : Fin m) (x : E) :
    ‖𝓕⁻ (dirD N i f) x‖ = (2 * Real.pi) ^ N * |x i| ^ N * ‖𝓕⁻ f x‖ := by
  have hd : ∀ k : ℕ, (k : ℕ∞) ≤ N → Integrable (iteratedFDeriv ℝ k f) :=
    fun k hk => hf.derivative_integrable (by exact_mod_cast hk)
  have hinner : innerSL ℝ (-x) (EuclideanSpace.single i 1) = -x i := by
    change ⟪-x, EuclideanSpace.single i (1 : ℝ)⟫ = _
    simp [EuclideanSpace.inner_single_right]
  unfold dirD
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    ← Real.fourier_continuousMultilinearMap_apply (hd N le_rfl),
    Real.fourier_iteratedFDeriv (N := N) hf.smooth hd le_rfl]
  simp only [VectorFourier.fourierPowSMulRight_apply, neg_apply, hinner, neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
    norm_pow, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_assoc]

lemma norm_coordinate (hm : 1 ≤ m) (x : E) :
    ∃ i : Fin m, ‖x‖ ≤ Real.sqrt m * |x i| := by
  let i₀ : Fin m := ⟨0,hm⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖x i‖ ^ 2)
    ⟨i₀, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum hi)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

lemma Profile.coordinate_bound (hf : Profile f N R B) (x : E) (i : Fin m) :
    |x i| ^ N * ‖𝓕⁻ f x‖ ≤ ‖𝓕⁻ (dirD N i f) x‖ := by
  rw [hf.inverse_dirD, mul_assoc]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by linarith [Real.pi_gt_three]))

lemma Profile.weight_bound (hf : Profile f N R B) (hm : 1 ≤ m) (x : E) :
    (1 + ‖x‖) ^ N * ‖𝓕⁻ f x‖ ≤
      2 ^ N * (‖𝓕⁻ f x‖ + Real.sqrt m ^ N * ∑ i : Fin m, ‖𝓕⁻ (dirD N i f) x‖) := by
  obtain ⟨i,hi⟩ := norm_coordinate hm x
  refine (mul_le_mul_of_nonneg_right (one_add_pow_le_two_pow_mul (norm_nonneg x) N)
    (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi N)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hf.coordinate_bound x i).trans (Finset.single_le_sum
      (f := fun j => ‖𝓕⁻ (dirD N j f) x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    (by positivity)

lemma inverse_continuous (hi : Integrable f) : Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂.neg hi

def weighted (N : ℕ) (f : E → ℂ) (x : E) : ℝ := (1 + ‖x‖) ^ N * ‖𝓕⁻ f x‖

lemma continuous_weighted (hi : Integrable f) (N : ℕ) : Continuous (weighted N f) :=
  ((continuous_const.add continuous_norm).pow N).mul (inverse_continuous hi).norm

def weightConst (m N : ℕ) (R : ℝ) : ℝ :=
  2 ^ N * (ballFactor m R + Real.sqrt m ^ N * (m * ballFactor m R))

lemma weightConst_nonneg (m N : ℕ) (R : ℝ) : 0 ≤ weightConst m N R := by
  have := ballFactor_nonneg m R
  unfold weightConst
  positivity

private lemma inverse_norm_bound (hc : Continuous f) (hs : Function.support f ⊆ closedBall 0 R)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    eLpNorm (fun x => ‖𝓕⁻ f x‖) 2 volume ≤ ENNReal.ofReal (B * ballFactor m R) := by
  have hi : Integrable f := hc.integrable_of_hasCompactSupport (hasCompactSupport_of_support_subset_closedBall hs)
  rw [eLpNorm_norm _ (inverse_continuous hi).aestronglyMeasurable]
  exact inverse_l2_bound hc hs hb

theorem weighted_plancherel (hf : Profile f N R B) (hm : 1 ≤ m) :
    eLpNorm (weighted N f) 2 volume ≤ ENNReal.ofReal (weightConst m N R * B) := by
  let F := fun i : Fin m => fun x => ‖𝓕⁻ (dirD N i f) x‖
  let G := fun x => ‖𝓕⁻ f x‖
  have hG := inverse_norm_bound hf.smooth.continuous hf.supp hf.norm_le
  have hF : eLpNorm (∑ i, F i) 2 volume ≤ ENNReal.ofReal (m * (B * ballFactor m R)) := by
    refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum (g := fun _ =>
      ENNReal.ofReal (B * ballFactor m R)) fun i _ =>
      inverse_norm_bound (hf.continuous_dirD i) (hf.dirD_supp i) (hf.dirD_bound i)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  have hmono : eLpNorm (weighted N f) 2 volume ≤
      eLpNorm (((2 : ℝ)^N) • (G + (Real.sqrt m ^ N) • (∑ i, F i))) 2 volume := by
    refine eLpNorm_mono (continuous_weighted hf.integrable N).aestronglyMeasurable fun x => ?_
    rw [Real.norm_of_nonneg (by unfold weighted; positivity)]
    refine (hf.weight_bound hm x).trans ?_
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, F, G, smul_eq_mul]
    exact le_abs_self _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)] at hmono
  have hB := hf.nonneg
  have hR := ballFactor_nonneg m R
  refine hmono.trans ?_
  refine (mul_le_mul_right (eLpNorm_add_le one_le_two) _).trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_right (add_le_add hG (mul_le_mul_right hF _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold weightConst
  ring

end VacuumTransport.Sharp
