module

public import VacuumTransport.HarmonicAnalysis.CalderonZygmund
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Littlewood–Paley theory, Khintchine's inequality, Mikhlin kernels and cap rescaling

* `lp_partition`: the smooth dyadic partition `ψ(ξ) = φ(ξ) − φ(2ξ)` (`φ` a `ContDiffBump`,
  `φ = 1` on `|ξ| ≤ 1`, `φ = 0` on `|ξ| ≥ 2`), supported in `1/2 < |ξ| < 2`, with
  `Σ_{j ∈ ℤ} ψ(2^{-j} ξ) = 1` for `ξ ≠ 0` (finitely many nonzero terms).
* `khintchine_inequality`: `C_p⁻¹ (Σ a_i²)^{p/2} ≤ E|Σ ε_i a_i|^p ≤ C'_p (Σ a_i²)^{p/2}` for
  `p > 0` and uniform signs `ε : Fin N → Bool` (exponential moments; Jensen or Cauchy–Schwarz for
  the lower bound), and the complex lower bound `khintchine_lower_complex`.
* Lemma 20 (cap localization), kernel side: for the anisotropic rescaling
  `A_δ = diag(1, δ, …, δ)` the kernel `K_δ(x) = |det A_δ|⁻¹ K(A_δ⁻¹ x)` of the multiplier
  `m(ξ₁, δξ')` (`fourier_anisoKernel`; for Schwartz symbols `caploc_schwartz_symbol`) has
  `‖K_δ‖₁ = ‖K‖₁` (`lintegral_anisoKernel`), so
  `‖K_δ ∗ f‖_p ≤ ‖K‖₁ ‖f‖_p` for all `1 ≤ p ≤ ∞` uniformly in `δ` (`caploc_uniform_Lp`); every
  `L^p` operator bound transfers to `K_δ` with the same constant (`caploc_Lp_of_Lp`, an instance
  of `eLpNorm_kconv_kdil_le` for any linear automorphism); `norm_anisoKernel_le` records the
  anisotropic decay.
* `mikhlin_kernel_Lp`: an integrable kernel with multiplier bound `A` and pointwise smoothness
  `|K(x − y) − K(x)| ≤ M|y|/|x|^{m+1}` (`|x| ≥ 2|y|`) is bounded on `L^p`, `1 < p < ∞`, with a
  constant depending only on `m, A, M, p` (`hormanderCondition_of_czSmooth` and the
  Calderón–Zygmund theorem).
* `littlewood_paley_square_le`: `‖(Σ_i |K_i ∗ f|²)^{1/2}‖_p ≤ C ‖f‖_p` when every signed sum
  `Σ_i ε_i K_i` satisfies the hypotheses of `mikhlin_kernel_Lp`, uniformly in the number of
  pieces (Khintchine plus the uniform Mikhlin bound).

Not formalized here: the derivation of the kernel hypotheses of `mikhlin_kernel_Lp` from the
symbol estimates `|∂^α m(ξ)| ≤ M|ξ|^{-|α|}` (Fourier integration by parts on the dyadic pieces
`m ψ(2^{-j}·)`, the dyadic summation and the `L²` Plancherel bound), and the reverse
Littlewood–Paley inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap

noncomputable section

namespace VacuumTransport

/-! ### The Littlewood–Paley partition of unity -/

section Partition

variable {m : ℕ}

/-- The smooth cutoff `φ`: `φ = 1` on `|ξ| ≤ 1` and `φ = 0` on `|ξ| ≥ 2`. -/
def lpBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The Littlewood–Paley profile `ψ(ξ) = φ(ξ) − φ(2ξ)`. -/
def lpPsi (ξ : EuclideanSpace ℝ (Fin m)) : ℝ := lpBump m ξ - lpBump m ((2 : ℝ) • ξ)

lemma contDiff_lpPsi : ContDiff ℝ ∞ (lpPsi (m := m)) :=
  (lpBump m).contDiff.sub ((lpBump m).contDiff.comp (contDiff_const_smul 2))

lemma lpBump_eq_one {ξ : EuclideanSpace ℝ (Fin m)} (h : ‖ξ‖ ≤ 1) : lpBump m ξ = 1 :=
  (lpBump m).one_of_mem_closedBall (by simpa [lpBump] using h)

lemma lpBump_eq_zero {ξ : EuclideanSpace ℝ (Fin m)} (h : 2 ≤ ‖ξ‖) : lpBump m ξ = 0 :=
  (lpBump m).zero_of_le_dist (by simpa [lpBump] using h)

lemma norm_two_smul (ξ : EuclideanSpace ℝ (Fin m)) : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by
  rw [norm_smul, Real.norm_two]

lemma lpPsi_eq_zero_of_le {ξ : EuclideanSpace ℝ (Fin m)} (h : ‖ξ‖ ≤ 1 / 2) : lpPsi ξ = 0 := by
  rw [lpPsi, lpBump_eq_one (by linarith), lpBump_eq_one (by rw [norm_two_smul]; linarith), sub_self]

lemma lpPsi_eq_zero_of_ge {ξ : EuclideanSpace ℝ (Fin m)} (h : 2 ≤ ‖ξ‖) : lpPsi ξ = 0 := by
  rw [lpPsi, lpBump_eq_zero h, lpBump_eq_zero (by rw [norm_two_smul]; linarith), sub_self]

/-- `ψ` is supported in the annulus `1/2 < |ξ| < 2`. -/
lemma support_lpPsi : Function.support (lpPsi (m := m)) ⊆ {ξ | 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2} := by
  intro ξ hξ
  refine ⟨not_le.1 fun h => hξ (lpPsi_eq_zero_of_le h), not_le.1 fun h => hξ (lpPsi_eq_zero_of_ge h)⟩

lemma lpPsi_mem_Icc (ξ : EuclideanSpace ℝ (Fin m)) : lpPsi ξ ∈ Icc (-1 : ℝ) 1 := by
  have h1 := (lpBump m).nonneg' ξ
  have h2 := (lpBump m).le_one (x := ξ)
  have h3 := (lpBump m).nonneg' ((2 : ℝ) • ξ)
  have h4 := (lpBump m).le_one (x := (2 : ℝ) • ξ)
  exact ⟨by rw [lpPsi]; linarith, by rw [lpPsi]; linarith⟩

lemma norm_zpow_smul (j : ℤ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖(2 : ℝ) ^ j • ξ‖ = 2 ^ j * ‖ξ‖ := by
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _)]

lemma lpPsi_dyadic (j : ℤ) (ξ : EuclideanSpace ℝ (Fin m)) :
    lpPsi ((2 : ℝ) ^ (-j) • ξ) = lpBump m ((2 : ℝ) ^ (-j) • ξ) - lpBump m ((2 : ℝ) ^ (-(j - 1)) • ξ) := by
  rw [lpPsi, smul_smul, show (2 : ℝ) ^ (-(j - 1)) = 2 * 2 ^ (-j) by
    rw [show -(j - 1) = -j + 1 by ring, zpow_add₀ two_ne_zero, zpow_one, mul_comm]]

/-- **The Littlewood–Paley partition of unity** `Σ_{j ∈ ℤ} ψ(2^{-j} ξ) = 1` for `ξ ≠ 0`, with at
most finitely many nonzero terms. -/
theorem lp_partition {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    HasSum (fun j : ℤ => lpPsi ((2 : ℝ) ^ (-j) • ξ)) 1 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (4 * ‖ξ‖) (4 / ‖ξ‖)) one_lt_two
  have hN1 : 4 * ‖ξ‖ < 2 ^ N := (le_max_left _ _).trans_lt hN
  have hN2 : 4 / ‖ξ‖ < 2 ^ N := (le_max_right _ _).trans_lt hN
  have hN2' : 4 < 2 ^ N * ‖ξ‖ := by rwa [div_lt_iff₀ hn] at hN2
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  set S : Finset ℤ := (Finset.range (2 * N + 1)).image fun i : ℕ => (i : ℤ) - N with hS
  have hzero : ∀ j ∉ S, lpPsi ((2 : ℝ) ^ (-j) • ξ) = 0 := by
    intro j hj
    have hj' : j < -N ∨ (N : ℤ) < j := by
      by_contra hc
      push Not at hc
      refine hj (Finset.mem_image.2 ⟨(j + N).toNat, Finset.mem_range.2 ?_, ?_⟩)
      · omega
      · omega
    rcases hj' with hj' | hj'
    · refine lpPsi_eq_zero_of_ge ?_
      rw [norm_zpow_smul]
      have : (2 : ℝ) ^ (N + 1 : ℤ) ≤ 2 ^ (-j) := zpow_le_zpow_right₀ one_le_two (by omega)
      rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_one] at this
      nlinarith
    · refine lpPsi_eq_zero_of_le ?_
      rw [norm_zpow_smul]
      have h1 : (2 : ℝ) ^ (-j) * 2 ^ (N : ℤ) ≤ 2 ^ (-1 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by omega)
      rw [zpow_natCast, zpow_neg_one] at h1
      have h0 : (0 : ℝ) ≤ 2 ^ (-j) := zpow_nonneg zero_le_two _
      nlinarith
  have hsum : HasSum (fun j : ℤ => lpPsi ((2 : ℝ) ^ (-j) • ξ))
      (∑ j ∈ S, lpPsi ((2 : ℝ) ^ (-j) • ξ)) := hasSum_sum_of_ne_finset_zero hzero
  convert hsum using 1
  set b : ℕ → ℝ := fun i => lpBump m ((2 : ℝ) ^ (-((i : ℤ) - N - 1)) • ξ) with hb
  rw [hS, Finset.sum_image (fun x _ y _ h => by simpa using h)]
  have hterm : ∀ i ∈ Finset.range (2 * N + 1),
      lpPsi ((2 : ℝ) ^ (-((i : ℤ) - N)) • ξ) = b (i + 1) - b i := by
    intro i _
    have e1 : -(((i + 1 : ℕ) : ℤ) - N - 1) = -((i : ℤ) - N) := by push_cast; ring
    rw [lpPsi_dyadic, hb]
    simp only [e1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub, hb]
  simp only
  rw [lpBump_eq_one, lpBump_eq_zero, sub_zero]
  · rw [norm_zpow_smul]
    have : (-(((0 : ℕ) : ℤ) - N - 1)) = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, pow_succ]
    nlinarith
  · rw [norm_zpow_smul]
    have : (-(((2 * N + 1 : ℕ) : ℤ) - N - 1)) = -(N : ℤ) := by push_cast; ring
    rw [this, zpow_neg, zpow_natCast, inv_mul_le_iff₀ h2N]
    linarith

end Partition

/-! ### Khintchine's inequality -/

section Khintchine

variable {N : ℕ}

/-- The Rademacher sign `±1`. -/
def rad (b : Bool) : ℝ := if b then 1 else -1

lemma rad_mul_self (b : Bool) : rad b * rad b = 1 := by cases b <;> norm_num [rad]

lemma abs_rad (b : Bool) : |rad b| = 1 := by cases b <;> norm_num [rad]

/-- The uniform average over the `2^N` sign patterns `ε : Fin N → Bool`. -/
def radAvg (F : (Fin N → Bool) → ℝ) : ℝ := (2 ^ N : ℝ)⁻¹ * ∑ ε, F ε

/-- The Rademacher sum `Σ_i ε_i a_i`. -/
def radSum (a : Fin N → ℝ) (ε : Fin N → Bool) : ℝ := ∑ i, rad (ε i) * a i

lemma radAvg_mono {F G : (Fin N → Bool) → ℝ} (h : ∀ ε, F ε ≤ G ε) : radAvg F ≤ radAvg G := by
  unfold radAvg
  gcongr with ε
  exact h ε

lemma radAvg_nonneg {F : (Fin N → Bool) → ℝ} (h : ∀ ε, 0 ≤ F ε) : 0 ≤ radAvg F := by
  unfold radAvg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => h ε)

lemma radAvg_add (F G : (Fin N → Bool) → ℝ) :
    radAvg (fun ε => F ε + G ε) = radAvg F + radAvg G := by
  unfold radAvg
  rw [Finset.sum_add_distrib, mul_add]

lemma radAvg_const_mul (c : ℝ) (F : (Fin N → Bool) → ℝ) :
    radAvg (fun ε => c * F ε) = c * radAvg F := by
  unfold radAvg
  rw [← Finset.mul_sum]
  ring

lemma radAvg_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin N → Bool) → ℝ) :
    radAvg (fun ε => ∑ i ∈ s, F i ε) = ∑ i ∈ s, radAvg (F i) := by
  unfold radAvg
  rw [Finset.sum_comm, Finset.mul_sum]

lemma card_signs : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by
  simp

lemma radAvg_const (c : ℝ) : radAvg (fun _ : Fin N → Bool => c) = c := by
  unfold radAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signs, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- The product formula `E Π_i g_i(ε_i) = Π_i (g_i(+) + g_i(−))/2`. -/
lemma radAvg_prod (g : Fin N → Bool → ℝ) :
    radAvg (fun ε => ∏ i, g i (ε i)) = ∏ i, (g i true + g i false) / 2 := by
  rw [radAvg, ← Fintype.prod_sum]
  simp only [Fintype.sum_bool]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_eq_inv_mul]

lemma radAvg_rad_mul_rad (i j : Fin N) :
    radAvg (fun ε => rad (ε i) * rad (ε j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [rad_mul_self, ↓reduceIte, radAvg_const]
  · have h : (fun ε : Fin N → Bool => rad (ε i) * rad (ε j)) = fun ε => ∏ k,
        ((if k = i then rad (ε k) else 1) * (if k = j then rad (ε k) else 1)) := by
      funext ε
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    rw [h, radAvg_prod (fun k b => (if k = i then rad b else 1) * (if k = j then rad b else 1))]
    simp only [hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, rad])

/-- `E (Σ ε_i a_i)² = Σ a_i²`. -/
lemma radAvg_radSum_sq (a : Fin N → ℝ) :
    radAvg (fun ε => radSum a ε ^ 2) = ∑ i, a i ^ 2 := by
  have h : (fun ε => radSum a ε ^ 2) = fun ε => ∑ i, ∑ j, a i * a j * (rad (ε i) * rad (ε j)) := by
    funext ε
    rw [radSum, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, radAvg_sum]
  simp_rw [radAvg_sum, radAvg_const_mul, radAvg_rad_mul_rad]
  simp [sq]

/-- The exponential moment `E exp(t Σ ε_i a_i) = Π cosh(t a_i) ≤ exp(t² Σ a_i² / 2)`. -/
lemma radAvg_exp_le (a : Fin N → ℝ) (t : ℝ) :
    radAvg (fun ε => Real.exp (t * radSum a ε)) ≤ Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
  have h : (fun ε => Real.exp (t * radSum a ε)) =
      fun ε => ∏ i, Real.exp (t * (rad (ε i) * a i)) := by
    funext ε
    rw [radSum, Finset.mul_sum, Real.exp_sum]
  rw [h, radAvg_prod (fun i b => Real.exp (t * (rad b * a i)))]
  calc ∏ i, (Real.exp (t * (rad true * a i)) + Real.exp (t * (rad false * a i))) / 2
      = ∏ i, Real.cosh (t * a i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.cosh_eq]
        simp [rad]
    _ ≤ ∏ i, Real.exp ((t * a i) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _
    _ = Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- `y^p ≤ (p/e)^p e^y` for `y ≥ 0`, `p > 0`. -/
lemma rpow_le_mul_exp {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : 0 ≤ y) :
    y ^ p ≤ (p / Real.exp 1) ^ p * Real.exp y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow hp.ne']; positivity
  have hpe : 0 < p / Real.exp 1 := div_pos hp (Real.exp_pos 1)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hy,
    Real.log_mul (by positivity) (Real.exp_pos y).ne', Real.log_rpow hpe, Real.log_exp,
    Real.log_div hp.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hy.ne' hp.ne'] at h1
  have h2 : p * (Real.log y - Real.log p) ≤ p * (y / p - 1) := mul_le_mul_of_nonneg_left h1 hp.le
  have hpy : p * (y / p) = y := by field_simp
  rw [mul_sub, mul_sub, hpy, mul_one] at h2
  linarith

/-- The upper Khintchine constant `2 e^{1/2} (p/e)^p`. -/
def khinUpConst (p : ℝ) : ℝ := 2 * Real.exp (1 / 2) * (p / Real.exp 1) ^ p

lemma khinUpConst_pos {p : ℝ} (hp : 0 < p) : 0 < khinUpConst p := by
  unfold khinUpConst
  have : 0 < p / Real.exp 1 := div_pos hp (Real.exp_pos 1)
  positivity

/-- **Khintchine's inequality, upper bound**: `E |Σ ε_i a_i|^p ≤ 2 e^{1/2} (p/e)^p (Σ a_i²)^{p/2}`
for every `p > 0`. -/
theorem khintchine_upper (a : Fin N → ℝ) {p : ℝ} (hp : 0 < p) :
    radAvg (fun ε => |radSum a ε| ^ p) ≤ khinUpConst p * Real.sqrt (∑ i, a i ^ 2) ^ p := by
  set σ := Real.sqrt (∑ i, a i ^ 2) with hσdef
  have hσ2 : σ ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  rcases hσ0.eq_or_lt with hσ | hσ
  · have ha : ∀ i, a i = 0 := by
      intro i
      have h0 : ∑ i, a i ^ 2 = 0 := by rw [← hσ2, ← hσ]; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 h0 i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
    have hS : ∀ ε, radSum a ε = 0 := fun ε => by simp [radSum, ha]
    have hL : radAvg (fun ε => |radSum a ε| ^ p) = 0 := by
      simp only [hS, abs_zero, Real.zero_rpow hp.ne']; exact radAvg_const 0
    rw [hL, ← hσ, Real.zero_rpow hp.ne', mul_zero]
  set t := σ⁻¹ with ht
  have htσ : t ^ 2 * (∑ i, a i ^ 2) / 2 = 1 / 2 := by
    rw [← hσ2, ht]; field_simp
  have hpt : ∀ ε, |radSum a ε| ^ p ≤ σ ^ p * (p / Real.exp 1) ^ p
      * (Real.exp (t * radSum a ε) + Real.exp ((-t) * radSum a ε)) := by
    intro ε
    have h1 := rpow_le_mul_exp hp (abs_nonneg (t * radSum a ε))
    have h2 : Real.exp |t * radSum a ε|
        ≤ Real.exp (t * radSum a ε) + Real.exp ((-t) * radSum a ε) := by
      rcases le_total 0 (t * radSum a ε) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-t) * radSum a ε)]
      · rw [abs_of_nonpos h, neg_mul]; linarith [Real.exp_pos (t * radSum a ε)]
    have h3 : |radSum a ε| ^ p = σ ^ p * |t * radSum a ε| ^ p := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (inv_pos.2 hσ),
        ← mul_assoc, ← Real.mul_rpow hσ.le (inv_nonneg.2 hσ.le), mul_inv_cancel₀ hσ.ne',
        Real.one_rpow, one_mul]
    rw [h3, mul_assoc]
    gcongr
    exact h1.trans (by gcongr)
  calc radAvg (fun ε => |radSum a ε| ^ p)
      ≤ radAvg (fun ε => σ ^ p * (p / Real.exp 1) ^ p
          * (Real.exp (t * radSum a ε) + Real.exp ((-t) * radSum a ε))) := radAvg_mono hpt
    _ = σ ^ p * (p / Real.exp 1) ^ p * (radAvg (fun ε => Real.exp (t * radSum a ε))
          + radAvg (fun ε => Real.exp ((-t) * radSum a ε))) := by
        rw [radAvg_const_mul, radAvg_add]
    _ ≤ σ ^ p * (p / Real.exp 1) ^ p * (Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2)
          + Real.exp ((-t) ^ 2 * (∑ i, a i ^ 2) / 2)) := by
        have := div_pos hp (Real.exp_pos 1)
        gcongr
        · exact radAvg_exp_le a t
        · exact radAvg_exp_le a (-t)
    _ = khinUpConst p * σ ^ p := by
        rw [neg_sq, htσ, khinUpConst]
        ring

/-- The lower Khintchine constant: `1` for `p ≥ 2`, `khinUpConst (4 − p)` for `0 < p < 2`. -/
def khinLowConst (p : ℝ) : ℝ := if 2 ≤ p then 1 else khinUpConst (4 - p)

/-- **Khintchine's inequality, lower bound**: `(Σ a_i²)^{p/2} ≤ C_p E |Σ ε_i a_i|^p` for `p > 0`
(Jensen for `p ≥ 2`, Cauchy–Schwarz against the upper bound at `4 − p` for `p < 2`). -/
theorem khintchine_lower (a : Fin N → ℝ) {p : ℝ} (hp : 0 < p) :
    Real.sqrt (∑ i, a i ^ 2) ^ p ≤ khinLowConst p * radAvg (fun ε => |radSum a ε| ^ p) := by
  set σ := Real.sqrt (∑ i, a i ^ 2) with hσdef
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hE2 := radAvg_radSum_sq a
  have hsqabs : ∀ ε, |radSum a ε| ^ (2 : ℝ) = radSum a ε ^ 2 := fun ε => by
    rw [Real.rpow_two, sq_abs]
  by_cases hp2 : 2 ≤ p
  · simp only [khinLowConst, hp2, ↓reduceIte, one_mul]
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
      (fun _ : Fin N → Bool => ((2 : ℝ) ^ N)⁻¹) (fun ε => radSum a ε ^ 2)
      (fun _ _ => by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signs,
          mul_inv_cancel₀ (by positivity)])
      (fun ε _ => sq_nonneg _) (p := p / 2) (by linarith)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
    change (radAvg fun ε => radSum a ε ^ 2) ^ (p / 2)
      ≤ radAvg fun ε => (radSum a ε ^ 2) ^ (p / 2) at hJ
    rw [hE2, ← hσ2] at hJ
    have e1 : (σ ^ 2) ^ (p / 2) = σ ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hσ0]; congr 1; push_cast; ring
    have e2 : ∀ ε, (radSum a ε ^ 2) ^ (p / 2) = |radSum a ε| ^ p := fun ε => by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
    rw [e1] at hJ
    simp only [e2] at hJ
    exact hJ
  · push Not at hp2
    simp only [khinLowConst, not_le.2 hp2, ↓reduceIte]
    rcases hσ0.eq_or_lt with hσ | hσ
    · rw [← hσ, Real.zero_rpow hp.ne']
      exact mul_nonneg (khinUpConst_pos (by linarith)).le
        (radAvg_nonneg fun ε => Real.rpow_nonneg (abs_nonneg _) _)
    set X := radAvg (fun ε => |radSum a ε| ^ p) with hX
    set Y := radAvg (fun ε => |radSum a ε| ^ (4 - p)) with hY
    have hX0 : 0 ≤ X := radAvg_nonneg fun ε => Real.rpow_nonneg (abs_nonneg _) _
    -- Cauchy–Schwarz: (E S²)² ≤ E|S|^p · E|S|^{4-p}
    have hCS : (σ ^ 2) ^ 2 ≤ X * Y := by
      have hfg : ∀ ε, radSum a ε ^ 2
          = |radSum a ε| ^ (p / 2) * |radSum a ε| ^ (2 - p / 2) := fun ε => by
        rw [← Real.rpow_add' (abs_nonneg _) (by linarith), show p / 2 + (2 - p / 2) = 2 by ring,
          Real.rpow_two, sq_abs]
      have hf2 : ∀ ε, (|radSum a ε| ^ (p / 2)) ^ 2 = |radSum a ε| ^ p := fun ε => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
      have hg2 : ∀ ε, (|radSum a ε| ^ (2 - p / 2)) ^ 2 = |radSum a ε| ^ (4 - p) := fun ε => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun ε => |radSum a ε| ^ (p / 2)) (fun ε => |radSum a ε| ^ (2 - p / 2))
      simp only [← hfg, hf2, hg2] at hsum
      rw [hσ2, ← hE2, hX, hY]
      unfold radAvg
      have h2N : (0 : ℝ) < 2 ^ N := by positivity
      calc (((2 : ℝ) ^ N)⁻¹ * ∑ ε, radSum a ε ^ 2) ^ 2
          = ((2 : ℝ) ^ N)⁻¹ ^ 2 * (∑ ε, radSum a ε ^ 2) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ N)⁻¹ ^ 2 * ((∑ ε, |radSum a ε| ^ p) * ∑ ε, |radSum a ε| ^ (4 - p)) := by
            gcongr
        _ = ((2 : ℝ) ^ N)⁻¹ * (∑ ε, |radSum a ε| ^ p)
              * (((2 : ℝ) ^ N)⁻¹ * ∑ ε, |radSum a ε| ^ (4 - p)) := by ring
    have hYle : Y ≤ khinUpConst (4 - p) * σ ^ (4 - p) := khintchine_upper a (by linarith)
    have hσp : 0 < σ ^ (4 - p) := Real.rpow_pos_of_pos hσ _
    have h4 : (σ ^ 2) ^ 2 = σ ^ (4 - p) * σ ^ p := by
      rw [← Real.rpow_add hσ, show 4 - p + p = ((2 * 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul]
    have key : σ ^ (4 - p) * σ ^ p ≤ σ ^ (4 - p) * (khinUpConst (4 - p) * X) := by
      rw [← h4]
      calc (σ ^ 2) ^ 2 ≤ X * Y := hCS
        _ ≤ X * (khinUpConst (4 - p) * σ ^ (4 - p)) := by gcongr
        _ = σ ^ (4 - p) * (khinUpConst (4 - p) * X) := by ring
    exact le_of_mul_le_mul_left key hσp

/-- **Khintchine's inequality**: for `p > 0` and real `a`,
`C_p⁻¹ (Σ a_i²)^{p/2} ≤ E |Σ ε_i a_i|^p ≤ C'_p (Σ a_i²)^{p/2}` with `ε` uniform on `{±1}^N`. -/
theorem khintchine_inequality (a : Fin N → ℝ) {p : ℝ} (hp : 0 < p) :
    Real.sqrt (∑ i, a i ^ 2) ^ p ≤ khinLowConst p * radAvg (fun ε => |radSum a ε| ^ p) ∧
      radAvg (fun ε => |radSum a ε| ^ p) ≤ khinUpConst p * Real.sqrt (∑ i, a i ^ 2) ^ p :=
  ⟨khintchine_lower a hp, khintchine_upper a hp⟩

end Khintchine

/-! ### Kernels under linear changes of variables; the anisotropic cap rescaling -/

section Rescaling

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `|det L|` for a linear automorphism `L` of `ℝ^m`. -/
def ldet (L : E ≃L[ℝ] E) : ℝ := |LinearMap.det (L : E →ₗ[ℝ] E)|

lemma ldet_pos (L : E ≃L[ℝ] E) : 0 < ldet L := by
  refine abs_pos.2 ?_
  have := (L.toLinearEquiv).isUnit_det'
  exact this.ne_zero

lemma map_volume_clm (L : E ≃L[ℝ] E) :
    Measure.map L volume = ENNReal.ofReal (ldet L)⁻¹ • (volume : Measure E) := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E))
    (f := (L : E →ₗ[ℝ] E)) (abs_pos.1 (ldet_pos L))
  rw [abs_inv] at h
  exact h

/-- **Change of variables** `∫ g(L y) dy = |det L|⁻¹ ∫ g`. -/
lemma lintegral_comp_clm (L : E ≃L[ℝ] E) (g : E → ℝ≥0∞) :
    ∫⁻ y, g (L y) = ENNReal.ofReal (ldet L)⁻¹ * ∫⁻ x, g x := by
  have h := lintegral_map_equiv (μ := (volume : Measure E)) g L.toHomeomorph.toMeasurableEquiv
  rw [show (L.toHomeomorph.toMeasurableEquiv : E → E) = L from rfl, map_volume_clm,
    lintegral_smul_measure] at h
  exact h.symm

lemma integral_comp_clm (L : E ≃L[ℝ] E) (g : E → ℂ) :
    ∫ y, g (L y) = ((ldet L)⁻¹ : ℝ) • ∫ x, g x := by
  have h := integral_map_equiv (μ := (volume : Measure E)) L.toHomeomorph.toMeasurableEquiv g
  rw [show (L.toHomeomorph.toMeasurableEquiv : E → E) = L from rfl, map_volume_clm,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (ldet_pos L).le)] at h
  exact h.symm

lemma quasiMeasurePreserving_clm (L : E ≃L[ℝ] E) :
    QuasiMeasurePreserving L volume volume := by
  refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
  rw [map_volume_clm]
  exact Measure.smul_absolutelyContinuous

lemma eLpNorm_comp_clm (L : E ≃L[ℝ] E) {g : E → ℂ} (hg : AEStronglyMeasurable g volume)
    (p : ℝ≥0∞) :
    eLpNorm (g ∘ L) p volume = ENNReal.ofReal (ldet L)⁻¹ ^ (1 / p).toReal * eLpNorm g p volume := by
  have hc : ENNReal.ofReal (ldet L)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (ldet_pos L))).ne'
  rw [← eLpNorm_map_measure (by rw [map_volume_clm]; exact hg.smul_measure _)
    L.continuous.measurable.aemeasurable, map_volume_clm, eLpNorm_smul_measure_of_ne_zero hc]
  rfl

/-- The kernel of the rescaled multiplier: `K_L(x) = |det L|⁻¹ K(L⁻¹ x)`. -/
def kdil (L : E ≃L[ℝ] E) (K : E → ℂ) : E → ℂ := fun x => ((ldet L)⁻¹ : ℂ) * K (L.symm x)

/-- **Uniform `L¹` bound**: `‖K_L‖₁ = ‖K‖₁` for every linear automorphism `L`. -/
theorem lintegral_kdil (L : E ≃L[ℝ] E) (K : E → ℂ) :
    ∫⁻ x, ‖kdil L K x‖ₑ = ∫⁻ x, ‖K x‖ₑ := by
  have h0 := ldet_pos L
  have hsym : ∫⁻ x, ‖K (L.symm x)‖ₑ = ENNReal.ofReal (ldet L) * ∫⁻ x, ‖K x‖ₑ := by
    have h := lintegral_comp_clm L (fun x => ‖K (L.symm x)‖ₑ)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h
    rw [h, ← mul_assoc, ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one,
      one_mul]
  have he : ‖(((ldet L)⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (ldet L)⁻¹ :=
    enorm_ofReal_complex (inv_nonneg.2 h0.le)
  simp only [kdil, eNorm_mul]
  rw [show (((ldet L)⁻¹ : ℂ)) = (((ldet L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, he,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsym, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]

lemma integrable_kdil (L : E ≃L[ℝ] E) {K : E → ℂ} (hK : Integrable K volume) :
    Integrable (kdil L K) volume := by
  refine ⟨?_, ?_⟩
  · exact aestronglyMeasurable_const.mul
      (hK.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_clm L.symm))
  · change ∫⁻ x, ‖kdil L K x‖ₑ < ⊤
    rw [lintegral_kdil]; exact hK.2

/-- `K_L ∗ f = (K ∗ (f ∘ L)) ∘ L⁻¹`. -/
lemma kconv_kdil (L : E ≃L[ℝ] E) (K f : E → ℂ) (x : E) :
    kconv (kdil L K) f x = kconv K (f ∘ L) (L.symm x) := by
  have h0 := ldet_pos L
  have hne : (((ldet L)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 h0).ne'
  rw [kconv_apply, kconv_apply]
  have h := integral_comp_clm L (fun y => kdil L K (x - y) * f y)
  have hL : (fun y => kdil L K (x - L y) * f (L y))
      = fun y => (((ldet L)⁻¹ : ℝ) : ℂ) * (K (L.symm x - y) * (f ∘ L) y) := by
    funext y
    simp only [kdil, map_sub, ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
    push_cast
    ring
  rw [hL, integral_const_mul, Complex.real_smul] at h
  exact (mul_left_cancel₀ hne h).symm

/-- **Invariance of `L^p` operator norms under linear changes of the frequency variable**: if
`‖K ∗ g‖_p ≤ C ‖g‖_p` on `L^p`, then the same bound holds for the rescaled kernel `K_L`. -/
theorem eLpNorm_kconv_kdil_le (L : E ≃L[ℝ] E) {K : E → ℂ} (hKm : AEStronglyMeasurable K volume)
    {p : ℝ≥0∞} {C : ℝ≥0∞}
    (hT : ∀ g, MemLp g p volume → eLpNorm (kconv K g) p volume ≤ C * eLpNorm g p volume)
    {f : E → ℂ} (hf : MemLp f p volume) :
    eLpNorm (kconv (kdil L K) f) p volume ≤ C * eLpNorm f p volume := by
  have h0 := ldet_pos L
  set c := ENNReal.ofReal (ldet L)⁻¹ ^ (1 / p).toReal with hc
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (inv_pos.2 h0))
    ENNReal.ofReal_ne_top).ne'
  have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hfm := hf.aestronglyMeasurable
  have hfL : AEStronglyMeasurable (f ∘ L) volume :=
    hfm.comp_quasiMeasurePreserving (quasiMeasurePreserving_clm L)
  have hfLp : MemLp (f ∘ L) p volume := by
    change eLpNorm (f ∘ L) p volume < ⊤
    rw [eLpNorm_comp_clm L hfm]
    exact ENNReal.mul_lt_top hctop.lt_top hf
  set h := kconv K (f ∘ L) with hh
  have hhm : AEStronglyMeasurable h volume := aestronglyMeasurable_kconv hKm hfL
  have hfun : kconv (kdil L K) f = h ∘ L.symm := funext fun x => kconv_kdil L K f x
  have hback : eLpNorm h p volume = c * eLpNorm (h ∘ L.symm) p volume := by
    have := eLpNorm_comp_clm L (hhm.comp_quasiMeasurePreserving (quasiMeasurePreserving_clm L.symm)) p
    rw [show (h ∘ L.symm) ∘ L = h from funext fun x => by simp] at this
    exact this
  rw [hfun]
  have hT' := hT _ hfLp
  rw [hback, eLpNorm_comp_clm L hfm] at hT'
  calc eLpNorm (h ∘ L.symm) p volume
      = c⁻¹ * (c * eLpNorm (h ∘ L.symm) p volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (C * (c * eLpNorm f p volume)) := by gcongr
    _ = C * (c⁻¹ * c) * eLpNorm f p volume := by ring
    _ = C * eLpNorm f p volume := by rw [ENNReal.inv_mul_cancel hc0 hctop, mul_one]

/-- The anisotropic weights `(1, δ, …, δ)`. -/
def anisoD (δ : ℝ) (i : Fin m) : ℝ := if (i : ℕ) = 0 then 1 else δ

lemma anisoD_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (i : Fin m) : anisoD δ i ≠ 0 := by
  unfold anisoD; split_ifs <;> simp [hδ]

/-- The anisotropic rescaling `A_δ = diag(1, δ, …, δ)` of the frequency variable (`δ ≠ 0`). -/
def anisoLE {δ : ℝ} (hδ : δ ≠ 0) : E ≃ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 fun i => anisoD δ i * x i
  invFun x := WithLp.toLp 2 fun i => (anisoD δ i)⁻¹ * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by ext i; simp [anisoD_ne_zero hδ i]
  right_inv x := by ext i; simp [anisoD_ne_zero hδ i]

/-- `A_δ` as a continuous linear equivalence. -/
def aniso {δ : ℝ} (hδ : δ ≠ 0) : E ≃L[ℝ] E := (anisoLE (m := m) hδ).toContinuousLinearEquiv

lemma aniso_apply {δ : ℝ} (hδ : δ ≠ 0) (x : E) (i : Fin m) : aniso hδ x i = anisoD δ i * x i :=
  rfl

lemma aniso_symm_apply {δ : ℝ} (hδ : δ ≠ 0) (x : E) (i : Fin m) :
    (aniso hδ).symm x i = (anisoD δ i)⁻¹ * x i := rfl

/-- `A_δ` is symmetric: `⟨A_δ x, y⟩ = ⟨x, A_δ y⟩`. -/
lemma inner_aniso_comm {δ : ℝ} (hδ : δ ≠ 0) (x y : E) :
    inner ℝ (aniso hδ x) y = inner ℝ x (aniso hδ y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ => by simp [aniso_apply]; ring

/-- **The anisotropic kernel**: `K_δ(x) = |det A_δ|⁻¹ K(A_δ⁻¹ x) = δ^{-(m−1)} K(x₁, x'/δ)`, the
kernel of the multiplier `m(ξ₁, δξ')` when `K` is the kernel of `m`. -/
def anisoKernel {δ : ℝ} (hδ : δ ≠ 0) (K : E → ℂ) : E → ℂ := kdil (aniso hδ) K

/-- **Lemma 20 (uniform-in-`δ` kernel bound)**: `‖K_δ‖₁ = ‖K‖₁` for every `δ ≠ 0`. -/
theorem lintegral_anisoKernel {δ : ℝ} (hδ : δ ≠ 0) (K : E → ℂ) :
    ∫⁻ x, ‖anisoKernel hδ K x‖ₑ = ∫⁻ x, ‖K x‖ₑ :=
  lintegral_kdil _ K

/-- **Lemma 20 (uniform `L^p` bound for all `1 ≤ p ≤ ∞`)**: the anisotropically rescaled
convolution operators obey `‖K_δ ∗ f‖_p ≤ ‖K‖₁ ‖f‖_p`, uniformly in `δ ≠ 0`. -/
theorem caploc_uniform_Lp {δ : ℝ} (hδ : δ ≠ 0) {K : E → ℂ} (hK : Integrable K volume)
    {f : E → ℂ} (hf : AEStronglyMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (kconv (anisoKernel hδ K) f) p volume ≤ eLpNorm K 1 volume * eLpNorm f p volume := by
  have hKd := integrable_kdil (aniso hδ) hK
  have h := eLpNorm_kconv_le hKd hf hp
  rw [eLpNorm_one_eq_lintegral_eNorm hKd.1, lintegral_kdil,
    ← eLpNorm_one_eq_lintegral_eNorm hK.1] at h
  exact h

/-- **Lemma 20 (uniform Calderón–Zygmund bounds)**: any `L^p` bound for `K ∗ ·` transfers with
the same constant to every anisotropic rescaling `K_δ ∗ ·`; in particular the constants of
`calderon_zygmund_Lp_bound` are uniform over the cap family. -/
theorem caploc_Lp_of_Lp {δ : ℝ} (hδ : δ ≠ 0) {K : E → ℂ} (hKm : AEStronglyMeasurable K volume)
    {p : ℝ≥0∞} {C : ℝ≥0∞}
    (hT : ∀ g, MemLp g p volume → eLpNorm (kconv K g) p volume ≤ C * eLpNorm g p volume)
    {f : E → ℂ} (hf : MemLp f p volume) :
    eLpNorm (kconv (anisoKernel hδ K) f) p volume ≤ C * eLpNorm f p volume :=
  eLpNorm_kconv_kdil_le _ hKm hT hf

/-- The rescaled inverse `A_δ⁻¹ x = (x₁, x'/δ)` dominates `x` for `0 < δ ≤ 1`. -/
lemma norm_le_norm_aniso_symm {δ : ℝ} (hδ : δ ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x : E) :
    ‖x‖ ≤ ‖(aniso hδ).symm x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [aniso_symm_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  have h1 : 1 ≤ |(anisoD δ i)⁻¹| ^ 2 := by
    unfold anisoD
    split_ifs
    · simp
    · rw [abs_inv, abs_of_pos hδ0, inv_pow]
      exact one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hδ0.le hδ1)
  nlinarith [sq_nonneg |x i|]

/-- **Lemma 20 (anisotropic kernel decay)**: if `|K(x)| ≤ C (1 + |x|)^{−r}` then
`|K_δ(x)| ≤ C δ^{−(m−1)} (1 + |A_δ⁻¹ x|)^{−r}`, where `|A_δ⁻¹ x|² = x₁² + δ^{−2}|x'|²`. -/
theorem norm_anisoKernel_le {δ : ℝ} (hδ : δ ≠ 0) {K : E → ℂ} {C r : ℝ}
    (hK : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ (-r)) (x : E) :
    ‖anisoKernel hδ K x‖
      ≤ (ldet (aniso (m := m) hδ))⁻¹ * (C * (1 + ‖(aniso hδ).symm x‖) ^ (-r)) := by
  rw [anisoKernel, kdil, norm_mul]
  have h0 := ldet_pos (aniso (m := m) hδ)
  gcongr
  · rw [show (((ldet (aniso hδ))⁻¹ : ℂ)) = (((ldet (aniso hδ))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
  · exact hK _

/-- **Lemma 20 (Fourier side)**: `𝓕(K_δ)(ξ) = 𝓕K(A_δ ξ)`, i.e. `K_δ` is the kernel of the
rescaled multiplier `m(ξ₁, δξ')`. -/
theorem fourier_anisoKernel {δ : ℝ} (hδ : δ ≠ 0) (K : E → ℂ) (ξ : E) :
    𝓕 (anisoKernel hδ K) ξ = 𝓕 K (aniso hδ ξ) := by
  have h0 := ldet_pos (aniso (m := m) hδ)
  have hne : ((ldet (aniso (m := m) hδ))⁻¹ : ℝ) ≠ 0 := (inv_pos.2 h0).ne'
  rw [Real.fourier_eq, Real.fourier_eq]
  have h := integral_comp_clm (aniso hδ)
    (fun v => Real.fourierChar (-inner ℝ v ξ) • anisoKernel hδ K v)
  have hL : (fun y => Real.fourierChar (-inner ℝ (aniso hδ y) ξ) • anisoKernel hδ K (aniso hδ y))
      = fun y => ((ldet (aniso (m := m) hδ))⁻¹ : ℝ)
          • (Real.fourierChar (-inner ℝ y (aniso hδ ξ)) • K y) := by
    funext y
    simp only [anisoKernel, kdil, ContinuousLinearEquiv.symm_apply_apply, inner_aniso_comm,
      Circle.smul_def, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [hL, integral_smul] at h
  exact (smul_right_injective ℂ hne h).symm

/-- **Lemma 20, symbol to kernel**: for a Schwartz symbol `σ`, each rescaled multiplier
`σ(A_δ ξ) = σ(ξ₁, δξ')` is the Fourier transform of the integrable kernel `K_δ` of
`K = 𝓕⁻¹σ`, whose `L¹` norm does not depend on `δ`; by `caploc_uniform_Lp` the operators
`f ↦ K_δ ∗ f` are bounded on every `L^p`, `1 ≤ p ≤ ∞`, uniformly in `δ`. -/
theorem caploc_schwartz_symbol {δ : ℝ} (hδ : δ ≠ 0) (σ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Integrable (anisoKernel hδ ⇑(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) volume ∧
      (∀ ξ, 𝓕 (anisoKernel hδ ⇑(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) ξ = σ (aniso hδ ξ)) ∧
      ∫⁻ x, ‖anisoKernel hδ ⇑(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) x‖ₑ
        = ∫⁻ x, ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) x‖ₑ := by
  refine ⟨integrable_kdil _ (𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)).integrable, fun ξ => ?_,
    lintegral_anisoKernel hδ _⟩
  rw [fourier_anisoKernel, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

end Rescaling

/-! ### Kernel smoothness and the Mikhlin–Calderón–Zygmund bound -/

section MikhlinKernel

variable {m : ℕ}

lemma lintegral_comp_smul_euclidean {r : ℝ} (hr : r ≠ 0)
    (g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ x, g (r • x) = ENNReal.ofReal (|r| ^ m)⁻¹ * ∫⁻ x, g x := by
  have h := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) g
    (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
  rw [show ((Homeomorph.smulOfNeZero r hr).toMeasurableEquiv : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m)) = (r • ·) from rfl, Measure.map_addHaar_smul volume hr,
    lintegral_smul_measure, finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_pow] at h
  exact h.symm

/-- `J_m = ∫_{ℝ^m} (1 + |w|)^{−(m+1)} dw`. -/
def czJ (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ w : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (((1 + ‖w‖) ^ (m + 1))⁻¹)

lemma czJ_lt_top : czJ m < ⊤ := by
  have h := (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin m)) (μ := volume)
    (r := (m : ℝ) + 1) (by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith)).2
  have heq : ∀ w : EuclideanSpace ℝ (Fin m),
      (1 + ‖w‖) ^ (-((m : ℝ) + 1)) = ((1 + ‖w‖) ^ (m + 1))⁻¹ := fun w => by
    rw [Real.rpow_neg (by positivity), show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  simp only [heq] at h
  unfold HasFiniteIntegral at h
  rwa [lintegral_eNorm_of_nonneg fun w => by positivity] at h

/-- The pointwise Calderón–Zygmund (Mikhlin) kernel smoothness condition
`|K(x − y) − K(x)| ≤ M |y| / |x|^{m+1}` for `|x| ≥ 2|y|`. -/
def CZSmooth (K : EuclideanSpace ℝ (Fin m) → ℂ) (M : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin m), 2 * ‖y‖ ≤ ‖x‖ → ‖K (x - y) - K x‖ ≤ M * ‖y‖ / ‖x‖ ^ (m + 1)

/-- The Hörmander constant `2^{m+1} J_m` per unit smoothness constant. -/
def czSmoothConst (m : ℕ) : ℝ := 2 ^ (m + 1) * (czJ m).toReal

lemma czSmoothConst_nonneg : 0 ≤ czSmoothConst m := by
  unfold czSmoothConst; have := (czJ m).toReal_nonneg; positivity

/-- **Pointwise smoothness implies the Hörmander condition**, with constant `M 2^{m+1} J_m`. -/
theorem hormanderCondition_of_czSmooth {K : EuclideanSpace ℝ (Fin m) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hK : CZSmooth K M) : HormanderCondition K (ENNReal.ofReal (M * czSmoothConst m)) := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hr0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set r := ‖y‖ with hr
  have hrinv : r⁻¹ ≠ 0 := inv_ne_zero hr0.ne'
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | 2 * ‖y‖ ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hr0' : r ≠ 0 := hr0.ne'
  set c := M * 2 ^ (m + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  calc ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ
      ≤ ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ENNReal.ofReal (c * (r ^ m)⁻¹ *
          ((1 + ‖r⁻¹ • x‖) ^ (m + 1))⁻¹) := by
        refine setLIntegral_mono' hmeas fun x hx => ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hK x y hx).trans ?_)
        change 2 * r ≤ ‖x‖ at hx
        have hx0 : 0 < ‖x‖ := by linarith
        have hrx : 0 < r + ‖x‖ := by linarith
        have e1 : c * (r ^ m)⁻¹ * ((1 + ‖r⁻¹ • x‖) ^ (m + 1))⁻¹
            = M * 2 ^ (m + 1) * r / (r + ‖x‖) ^ (m + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), hc,
            show 1 + r⁻¹ * ‖x‖ = (r + ‖x‖) / r by field_simp, div_pow, inv_div, pow_succ r m,
            show M * 2 ^ (m + 1) * (r ^ m)⁻¹ * (r ^ m * r / (r + ‖x‖) ^ (m + 1))
              = M * 2 ^ (m + 1) * ((r ^ m)⁻¹ * r ^ m) * r / (r + ‖x‖) ^ (m + 1) by ring,
            inv_mul_cancel₀ (pow_ne_zero _ hr0'), mul_one]
        have e2 : M * r / ‖x‖ ^ (m + 1) = M * 2 ^ (m + 1) * r / (2 * ‖x‖) ^ (m + 1) := by
          rw [mul_pow]; field_simp
        rw [e1, e2]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hrx.le (by linarith) _)
    _ ≤ ∫⁻ x, ENNReal.ofReal (c * (r ^ m)⁻¹ * ((1 + ‖r⁻¹ • x‖) ^ (m + 1))⁻¹) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (c * (r ^ m)⁻¹) * ∫⁻ x, ENNReal.ofReal (((1 + ‖r⁻¹ • x‖) ^ (m + 1))⁻¹) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (c * (r ^ m)⁻¹) * (ENNReal.ofReal (|r⁻¹| ^ m)⁻¹ * czJ m) := by
        rw [lintegral_comp_smul_euclidean hrinv
          (fun w => ENNReal.ofReal (((1 + ‖w‖) ^ (m + 1))⁻¹)), czJ]
    _ = ENNReal.ofReal (M * czSmoothConst m) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_inv,
          abs_of_pos hr0, czSmoothConst, ← ENNReal.ofReal_toReal czJ_lt_top.ne,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
        congr 1
        rw [hc, inv_pow, inv_inv]
        field_simp

/-- **The Mikhlin–Calderón–Zygmund theorem in kernel form**: an integrable kernel with
`L²` bound `A` (i.e. `|m| ≤ A` for its multiplier) and pointwise smoothness constant `M` defines
a bounded operator on every `L^p`, `1 < p < ∞`, with constant depending only on
`m`, `A`, `M`, `p`. -/
theorem mikhlin_kernel_Lp {m : ℕ} (hm : 1 ≤ m) {K : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : Integrable K volume) {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hsm : CZSmooth K M) {p : ℝ} (hp : 1 < p) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kconv K f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (czLpConst m A (M * czSmoothConst m) p)
        * eLpNorm f (ENNReal.ofReal p) volume :=
  calderon_zygmund_Lp_bound hm hK hA (mul_nonneg hM czSmoothConst_nonneg) hL2
    (hormanderCondition_of_czSmooth hM hsm) hp hf

end MikhlinKernel

/-! ### The Littlewood–Paley square function -/

section LittlewoodPaley

variable {m N : ℕ}

lemma khinLowConst_nonneg {p : ℝ} : 0 ≤ khinLowConst p := by
  unfold khinLowConst
  split_ifs with h
  · norm_num
  · exact (khinUpConst_pos (by linarith)).le

/-- **Khintchine's inequality for complex coefficients** (lower bound):
`(Σ |a_i|²)^{p/2} ≤ 2^{p+1} C_p E |Σ ε_i a_i|^p`. -/
theorem khintchine_lower_complex (a : Fin N → ℂ) {p : ℝ} (hp : 0 < p) :
    Real.sqrt (∑ i, ‖a i‖ ^ 2) ^ p
      ≤ 2 ^ (p + 1) * khinLowConst p * radAvg (fun ε => ‖∑ i, (rad (ε i) : ℂ) * a i‖ ^ p) := by
  set u : Fin N → ℝ := fun i => (a i).re with hu
  set v : Fin N → ℝ := fun i => (a i).im with hv
  set X := radAvg (fun ε => ‖∑ i, (rad (ε i) : ℂ) * a i‖ ^ p) with hX
  have hL0 : 0 ≤ khinLowConst p := khinLowConst_nonneg
  have hre : ∀ ε, |radSum u ε| ≤ ‖∑ i, (rad (ε i) : ℂ) * a i‖ := fun ε => by
    have h : radSum u ε = (∑ i, (rad (ε i) : ℂ) * a i).re := by
      simp [radSum, hu, Complex.re_sum]
    rw [h]; exact Complex.abs_re_le_norm _
  have him : ∀ ε, |radSum v ε| ≤ ‖∑ i, (rad (ε i) : ℂ) * a i‖ := fun ε => by
    have h : radSum v ε = (∑ i, (rad (ε i) : ℂ) * a i).im := by
      simp [radSum, hv, Complex.im_sum]
    rw [h]; exact Complex.abs_im_le_norm _
  have hXu : radAvg (fun ε => |radSum u ε| ^ p) ≤ X :=
    radAvg_mono fun ε => Real.rpow_le_rpow (abs_nonneg _) (hre ε) hp.le
  have hXv : radAvg (fun ε => |radSum v ε| ^ p) ≤ X :=
    radAvg_mono fun ε => Real.rpow_le_rpow (abs_nonneg _) (him ε) hp.le
  set su := Real.sqrt (∑ i, u i ^ 2)
  set sv := Real.sqrt (∑ i, v i ^ 2)
  have hsu := Real.sqrt_nonneg (∑ i, u i ^ 2)
  have hsv := Real.sqrt_nonneg (∑ i, v i ^ 2)
  have hsum : ∑ i, ‖a i‖ ^ 2 = (∑ i, u i ^ 2) + ∑ i, v i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hu, hv]; ring
  have hA : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsplit : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ su + sv := by
    rw [hsum]
    calc Real.sqrt ((∑ i, u i ^ 2) + ∑ i, v i ^ 2) ≤ Real.sqrt ((su + sv) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, mul_nonneg hsu hsv]
      _ = su + sv := Real.sqrt_sq (by positivity)
  have hpow : (su + sv) ^ p ≤ 2 ^ p * (su ^ p + sv ^ p) := by
    rcases le_total su sv with h | h
    · calc (su + sv) ^ p ≤ (2 * sv) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp.le
        _ = 2 ^ p * sv ^ p := Real.mul_rpow zero_le_two hsv
        _ ≤ 2 ^ p * (su ^ p + sv ^ p) := by
            have := Real.rpow_nonneg hsu p
            gcongr; linarith
    · calc (su + sv) ^ p ≤ (2 * su) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp.le
        _ = 2 ^ p * su ^ p := Real.mul_rpow zero_le_two hsu
        _ ≤ 2 ^ p * (su ^ p + sv ^ p) := by
            have := Real.rpow_nonneg hsv p
            gcongr; linarith
  have hku := khintchine_lower u hp
  have hkv := khintchine_lower v hp
  calc Real.sqrt (∑ i, ‖a i‖ ^ 2) ^ p ≤ (su + sv) ^ p :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsplit hp.le
    _ ≤ 2 ^ p * (su ^ p + sv ^ p) := hpow
    _ ≤ 2 ^ p * (khinLowConst p * X + khinLowConst p * X) := by
        gcongr
        · exact hku.trans (by gcongr)
        · exact hkv.trans (by gcongr)
    _ = 2 ^ (p + 1) * khinLowConst p * X := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring

/-- The signed kernel `Σ_i ε_i K_i`. -/
def signedKernel (K : Fin N → EuclideanSpace ℝ (Fin m) → ℂ) (ε : Fin N → Bool) :
    EuclideanSpace ℝ (Fin m) → ℂ :=
  fun x => ∑ i, (rad (ε i) : ℂ) * K i x

lemma integrable_signedKernel {K : Fin N → EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : ∀ i, Integrable (K i) volume) (ε : Fin N → Bool) :
    Integrable (signedKernel K ε) volume :=
  integrable_finsetSum _ fun i _ => (hK i).const_mul _

lemma kconv_signedKernel (K : Fin N → EuclideanSpace ℝ (Fin m) → ℂ) (ε : Fin N → Bool)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : ∀ i, ConvolutionExistsAt f (K i) x (ContinuousLinearMap.mul ℂ ℂ) volume) :
    kconv (signedKernel K ε) f x = ∑ i, (rad (ε i) : ℂ) * kconv (K i) f x := by
  have hint : ∀ i ∈ Finset.univ, Integrable (fun y => (rad (ε i) : ℂ) * (K i (x - y) * f y))
      volume := fun i _ =>
    ((hx i).congr (Eventually.of_forall fun y => by simp [mul_comm])).const_mul _
  rw [kconv_apply]
  calc ∫ y, signedKernel K ε (x - y) * f y
      = ∫ y, ∑ i, (rad (ε i) : ℂ) * (K i (x - y) * f y) :=
        integral_congr_ae (Eventually.of_forall fun y => by
          simp only [signedKernel, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring)
    _ = ∑ i, ∫ y, (rad (ε i) : ℂ) * (K i (x - y) * f y) := integral_finsetSum _ hint
    _ = ∑ i, (rad (ε i) : ℂ) * kconv (K i) f x :=
        Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, kconv_apply]

lemma czMarcConst_nonneg {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hp1 : 1 < p) (hp2 : p < 2) :
    0 ≤ czMarcConst m A B p :=
  mul_nonneg (mul_nonneg (by linarith) (add_nonneg (div_nonneg (by positivity) (by linarith))
    (div_nonneg (by positivity) (by linarith))))
    (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (czWeakConst_pos hA hB).le _)
      (Real.rpow_nonneg hA.le _)) _)

lemma czLpConst_nonneg {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hp : 1 < p) :
    0 ≤ czLpConst m A B p := by
  unfold czLpConst czLpConstLow
  split_ifs with h1 h2
  · exact Real.rpow_nonneg (czMarcConst_nonneg hA hB hp h1) _
  · exact hA.le
  · have h3 : 2 < p := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    have hq1 : 1 < p / (p - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact Real.rpow_nonneg (czMarcConst_nonneg hA hB hq1 hq2) _

/-- The Littlewood–Paley square-function constant `2^{p+1} C_p C_{CZ}^p`. -/
def lpSquareConst (m : ℕ) (A M p : ℝ) : ℝ :=
  2 ^ (p + 1) * khinLowConst p * czLpConst m A (M * czSmoothConst m) p ^ p

/-- **The Littlewood–Paley square-function inequality** (`1 < p < ∞`): if every signed sum
`Σ_i ε_i K_i` of the (dyadic) kernels has multiplier bound `A` and smoothness constant `M`
(as is the case for the Littlewood–Paley pieces `ψ(2^{-j}D)`), then
`‖(Σ_i |K_i ∗ f|²)^{1/2}‖_p^p ≤ C(m, A, M, p) ‖f‖_p^p`, uniformly in the number of pieces. -/
theorem littlewood_paley_square_le {m N : ℕ} (hm : 1 ≤ m)
    {K : Fin N → EuclideanSpace ℝ (Fin m) → ℂ} (hK : ∀ i, Integrable (K i) volume) {A M : ℝ}
    (hA : 0 < A) (hM : 0 ≤ M)
    (hL2 : ∀ ε h, MemLp h 2 volume →
      eLpNorm (kconv (signedKernel K ε) h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hsm : ∀ ε, CZSmooth (signedKernel K ε) M) {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ i, ‖kconv (K i) f x‖ ^ 2) ^ p)
      ≤ ENNReal.ofReal (lpSquareConst m A M p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set C := czLpConst m A (M * czSmoothConst m) p with hCdef
  have hC0 : 0 ≤ C := czLpConst_nonneg hA (mul_nonneg hM czSmoothConst_nonneg) hp
  have hX0 : 0 ≤ 2 ^ (p + 1) * khinLowConst p :=
    mul_nonneg (by positivity) khinLowConst_nonneg
  have hfm := hf.aestronglyMeasurable
  have hε : ∀ ε, ∫⁻ x, ‖kconv (signedKernel K ε) f x‖ₑ ^ p
      ≤ ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := fun ε =>
    lintegral_rpow_le_of_eLpNorm_le hp0 hC0
      (aestronglyMeasurable_kconv (integrable_signedKernel hK ε).1 hfm) hfm
      (mikhlin_kernel_Lp hm (integrable_signedKernel hK ε) hA hM (hL2 ε) (hsm ε) hp hf)
  have hconv : ∀ᵐ x, ∀ i, ConvolutionExistsAt f (K i) x (ContinuousLinearMap.mul ℂ ℂ) volume := by
    rw [ae_all_iff]; intro i; exact convGood_of_memLp (hK i) hp.le hf
  have hpt : ∀ᵐ x, ENNReal.ofReal (Real.sqrt (∑ i, ‖kconv (K i) f x‖ ^ 2) ^ p)
      ≤ ENNReal.ofReal (2 ^ (p + 1) * khinLowConst p)
        * (((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε, ‖kconv (signedKernel K ε) f x‖ₑ ^ p) := by
    filter_upwards [hconv] with x hx
    have hk := khintchine_lower_complex (fun i => kconv (K i) f x) hp0
    have hsk : ∀ ε : Fin N → Bool, ∑ i, (rad (ε i) : ℂ) * kconv (K i) f x
        = kconv (signedKernel K ε) f x := fun ε => (kconv_signedKernel K ε hx).symm
    simp only [hsk] at hk
    refine (ENNReal.ofReal_le_ofReal hk).trans (le_of_eq ?_)
    have hinv : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹ := by positivity
    rw [radAvg, ENNReal.ofReal_mul hX0, ENNReal.ofReal_mul hinv,
      ENNReal.ofReal_sum_of_nonneg (fun ε _ => by positivity)]
    congr 2
    · rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    · refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have h2N : ((2 : ℝ≥0∞) ^ N) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2N' : ((2 : ℝ≥0∞) ^ N) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ i, ‖kconv (K i) f x‖ ^ 2) ^ p)
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ (p + 1) * khinLowConst p)
          * (((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε, ‖kconv (signedKernel K ε) f x‖ₑ ^ p) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (2 ^ (p + 1) * khinLowConst p)
          * (((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ ε, ∫⁻ x, ‖kconv (signedKernel K ε) f x‖ₑ ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h2N),
          lintegral_finsetSum' _ fun ε _ =>
            ((aestronglyMeasurable_kconv (integrable_signedKernel hK ε).1 hfm).eNorm.pow_const p)]
    _ ≤ ENNReal.ofReal (2 ^ (p + 1) * khinLowConst p)
          * (((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ _ε : Fin N → Bool,
            ENNReal.ofReal (C ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p) := by
        gcongr with ε
        exact hε ε
    _ = ENNReal.ofReal (2 ^ (p + 1) * khinLowConst p) * (ENNReal.ofReal (C ^ p)
          * ∫⁻ x, ‖f x‖ₑ ^ p) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        rw [show ((Fintype.card (Fin N → Bool) : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ N by simp,
          ← mul_assoc, ENNReal.inv_mul_cancel h2N h2N', one_mul]
    _ = ENNReal.ofReal (lpSquareConst m A M p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hX0, lpSquareConst]

end LittlewoodPaley

end VacuumTransport
