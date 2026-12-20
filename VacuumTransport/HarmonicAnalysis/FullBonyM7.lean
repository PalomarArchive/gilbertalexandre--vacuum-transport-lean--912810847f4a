module

public import VacuumTransport.HarmonicAnalysis.M7Paraproduct
public import VacuumTransport.HarmonicAnalysis.Commutators
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Lemma `lem:maj`(2)–(4), and `(M7)` for linear symbols with a nonvanishing odd witness

* `maj2_kernel_bound` (**Lemma `lem:maj`(2)**): for smooth `σ` supported in `B̄(0, R)` with
  `‖D^b σ‖ ≤ B` for `b ≤ N`, the kernel of `σ(2^{-k}D)` is at most `C_{m,N} R^m B Φ_{k,N}`
  (`phiMaj`), from the Fourier-decay bound `pow_mul_norm_iteratedFDeriv_fourierInv_le` and dilation.
* `maj3_pointwise`, `maj3_lowpass` (**Lemma `lem:maj`(3)**): if `|K| ≤ C₀ Φ_{j,m+1}` and `j ≤ k`,
  then `|K * f(z)| ≤ C₀ ‖Φ‖₁ (1 + 2^k |z - x|)^{m+1} M f(x)`; with `lem:maj`(2) this covers `S_j`
  and `2^{-j}∂S_j`. The constant `‖Φ_{k,m+1}‖₁ = phiL1 m` is independent of `k` (`lintegral_phiMaj`).
* `maj4_kernel_bound` (**Lemma `lem:maj`(4)**, kernel claim): the kernel of `𝒜₁ d̃(2^{-k}D)` is at
  most `C_N 2^{k(m+1)} (1 + 2^k |z|)^{-N}`, using homogeneity and no smoothness of `a₁` at `0`.
* `m7_coord_symbol`, `m7_coord_symbol_sandwich`: `(M7)` and its localized form `[χ𝒜₁χ, c]` on all
  real test functions (`ccClass`) for the odd linear symbols `a₁(ξ) = ξ_j`, where
  `[𝒜₁, c] v = (2π)⁻¹ (∂_j c) v` (`commut_realA_coord`).
* `nonzero_odd_m7_commutator_witness`: for `a₁(ξ) = ξ₀` and an explicit bump `c = v`,
  `‖[𝒜₁, c] v‖_p > 0` for every `p ≠ 0`.

## Scope

`(M7)` for a general `a₁` homogeneous of degree one on all of `C_c^∞` (the three-term Bony
decomposition), the translated square-function Lemma `lem:sq` and its converse, Lemma `lem:vec` for
`1 < s < 2`, and the maximal bound `|𝒜₁ S_j v| ≤ C 2^j M v` of `lem:maj`(4) are not formalized
here; they are proved in `SquareVecComplete`, and general `(M7)` on `C_c^∞` is
`bony_commutator_M7_cc` in `BonyCommutatorComplete`. This file proves `(M7)` for linear symbols.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

/-! ### Lemma `lem:maj`(2)–(4): dyadic kernel majorants -/

section Majorants

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The majorant `Φ_{k,N}(x) = 2^{km} (1 + 2^k |x|)^{-N}`. -/
def phiMaj (m : ℕ) (k : ℤ) (N : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((2 : ℝ) ^ k) ^ m / (1 + 2 ^ k * ‖x‖) ^ N

lemma phiMaj_nonneg (k : ℤ) (N : ℕ) (x : E) : 0 ≤ phiMaj m k N x := by
  unfold phiMaj; have := zpow_pos (two_pos : (0 : ℝ) < 2) k; positivity

/-- The constant `C_{m,N}` of Lemma `lem:maj`(2) (the factor `R^m ‖σ‖_{C^N}` is separate). -/
def maj2Const (m N : ℕ) : ℝ :=
  2 ^ N * (1 + 2 ^ N * (N + 1)) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1)

lemma maj2Const_nonneg (N : ℕ) : 0 ≤ maj2Const m N := by
  unfold maj2Const; positivity

/-- **Lemma `lem:maj`(2)**: if `σ` is smooth, supported in `B̄(0, R)`, with `‖D^b σ‖ ≤ B` for
`b ≤ N`, then the kernel of `σ(2^{-k}D)` is bounded by `C_{m,N} R^m B Φ_{k,N}`. -/
theorem maj2_kernel_bound {σ : E → ℂ} {R B : ℝ} (hR : 0 ≤ R) (hσ : ContDiff ℝ ∞ σ)
    (hsupp : Function.support σ ⊆ closedBall 0 R) {N : ℕ}
    (hB : ∀ b ≤ N, ∀ v, ‖iteratedFDeriv ℝ b σ v‖ ≤ B) (k : ℤ) (x : E) :
    ‖𝓕⁻ (fun ξ => σ ((2 : ℝ) ^ (-k) • ξ)) x‖ ≤ maj2Const m N * R ^ m * B * phiMaj m k N x := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  rw [fourierInv_comp_smul σ (zpow_ne_zero _ two_ne_zero) x,
    abs_of_pos (zpow_pos two_pos _), zpow_neg, inv_pow, inv_inv, inv_inv, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  set y : E := (2 : ℝ) ^ k • x with hydef
  have hy : ‖y‖ = 2 ^ k * ‖x‖ := by rw [hydef, norm_smul, Real.norm_of_nonneg h2.le]
  have hV : volume.real (closedBall (0 : E) R) = R ^ m * volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume _ hR,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR _)]
  have h0 : ‖𝓕⁻ σ y‖ ≤ B * volume.real (closedBall (0 : E) R) := by
    have := pow_mul_norm_iteratedFDeriv_fourierInv_le hR hσ hsupp (n := 0)
      (fun b hb v => hB b (by omega) v) 0 y
    rw [norm_iteratedFDeriv_zero] at this
    convert this using 1 <;> simp
  have hN : ‖y‖ ^ N * ‖𝓕⁻ σ y‖
      ≤ 2 ^ N * (N + 1) * (B * volume.real (closedBall (0 : E) R)) := by
    have := pow_mul_norm_iteratedFDeriv_fourierInv_le hR hσ hsupp (n := N) hB 0 y
    rw [norm_iteratedFDeriv_zero] at this
    convert this using 1
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
    ring
  have hdec : (1 + ‖y‖) ^ N * ‖𝓕⁻ σ y‖ ≤ maj2Const m N * R ^ m * B := by
    calc (1 + ‖y‖) ^ N * ‖𝓕⁻ σ y‖ ≤ 2 ^ N * (1 + ‖y‖ ^ N) * ‖𝓕⁻ σ y‖ := by
          gcongr; exact one_add_pow_le_two_pow_mul (norm_nonneg y) N
      _ = 2 ^ N * (‖𝓕⁻ σ y‖ + ‖y‖ ^ N * ‖𝓕⁻ σ y‖) := by ring
      _ ≤ 2 ^ N * (B * volume.real (closedBall (0 : E) R)
            + 2 ^ N * (N + 1) * (B * volume.real (closedBall (0 : E) R))) := by gcongr
      _ = maj2Const m N * R ^ m * B := by rw [maj2Const, hV]; ring
  rw [phiMaj, ← hy, mul_div_assoc', le_div_iff₀ (by positivity)]
  calc ((2 : ℝ) ^ k) ^ m * ‖𝓕⁻ σ y‖ * (1 + ‖y‖) ^ N
      = ((2 : ℝ) ^ k) ^ m * ((1 + ‖y‖) ^ N * ‖𝓕⁻ σ y‖) := by ring
    _ ≤ ((2 : ℝ) ^ k) ^ m * (maj2Const m N * R ^ m * B) := by gcongr
    _ = maj2Const m N * R ^ m * B * ((2 : ℝ) ^ k) ^ m := by ring

/-- The scale-invariant constant `‖Φ_{k,m+1}‖_{L¹} = ∫ (1 + |w|)^{-(m+1)} dw`. -/
def phiL1 (m : ℕ) : ℝ := ∫ w : EuclideanSpace ℝ (Fin m), (1 + ‖w‖) ^ (-((m : ℝ) + 1))

lemma phiL1_nonneg : 0 ≤ phiL1 m :=
  integral_nonneg fun w => Real.rpow_nonneg (by positivity) _

lemma phiMaj_eq_rpow (k : ℤ) (x : E) :
    phiMaj m k (m + 1) x
      = ((2 : ℝ) ^ k) ^ m * (1 + ‖(2 : ℝ) ^ k • x‖) ^ (-((m : ℝ) + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  rw [phiMaj, norm_smul, Real.norm_of_nonneg h2.le, Real.rpow_neg (by positivity),
    div_eq_mul_inv, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- `∫ Φ_{k,m+1} = phiL1 m` for every `k`. -/
lemma lintegral_phiMaj (k : ℤ) :
    ∫⁻ y : E, ENNReal.ofReal (phiMaj m k (m + 1) y) = ENNReal.ofReal (phiL1 m) := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hg : Integrable (fun w : E => (1 + ‖w‖) ^ (-((m : ℝ) + 1))) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
  have hint : Integrable (fun y : E => phiMaj m k (m + 1) y) volume := by
    simp_rw [phiMaj_eq_rpow]
    exact (hg.comp_smul h2.ne').const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => phiMaj_nonneg k _ y)]
  congr 1
  simp_rw [phiMaj_eq_rpow]
  rw [integral_const_mul, Measure.integral_comp_smul volume
      (fun w : E => (1 + ‖w‖) ^ (-((m : ℝ) + 1))) ((2 : ℝ) ^ k), finrank_euclideanSpace_fin,
    smul_eq_mul, abs_of_pos (by positivity), phiL1]
  field_simp

/-- **Lemma `lem:maj`(3)** (kernel form): if `|K| ≤ C₀ Φ_{j,m+1}` and `j ≤ k`, then for all `x, z`
`|(K * f)(z)| ≤ C₀ ‖Φ‖₁ (1 + 2^k |z - x|)^{m+1} M f(x)`. -/
theorem maj3_pointwise (hm : 1 ≤ m) {K : E → ℂ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {j k : ℤ} (hjk : j ≤ k)
    (hK : ∀ y, ‖K y‖ ≤ C₀ * phiMaj m j (m + 1) y) {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (x z : E) :
    ‖kconv K f z‖ₑ ≤ ENNReal.ofReal (C₀ * (1 + 2 ^ k * ‖z - x‖) ^ (m + 1) * phiL1 m)
      * hlMaximal volume f x := by
  have : NeZero m := ⟨by omega⟩
  have h2j : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hjk' : (2 : ℝ) ^ j ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hjk
  set T : ℝ := (1 + 2 ^ k * ‖z - x‖) ^ (m + 1) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hcmp : ∀ w : E, phiMaj m j (m + 1) (z - w) ≤ T * phiMaj m j (m + 1) (x - w) := by
    intro w
    have htri : ‖x - w‖ ≤ ‖z - x‖ + ‖z - w‖ := by
      calc ‖x - w‖ = ‖(x - z) + (z - w)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖z - w‖ := norm_add_le _ _
        _ = ‖z - x‖ + ‖z - w‖ := by rw [norm_sub_rev x z]
    have hb : 1 + 2 ^ j * ‖x - w‖ ≤ (1 + 2 ^ k * ‖z - x‖) * (1 + 2 ^ j * ‖z - w‖) := by
      have h1 : 2 ^ j * ‖z - x‖ ≤ 2 ^ k * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right hjk' (norm_nonneg _)
      nlinarith [mul_nonneg h2j.le (norm_nonneg (z - w)), mul_nonneg h2k.le (norm_nonneg (z - x)),
        mul_nonneg (mul_nonneg h2k.le (norm_nonneg (z - x))) (mul_nonneg h2j.le
          (norm_nonneg (z - w))), mul_le_mul_of_nonneg_left htri h2j.le]
    have hbN := pow_le_pow_left₀ (by positivity) hb (m + 1)
    rw [mul_pow] at hbN
    unfold phiMaj
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((2 : ℝ) ^ j) ^ m * (1 + 2 ^ j * ‖x - w‖) ^ (m + 1)
        ≤ ((2 : ℝ) ^ j) ^ m * ((1 + 2 ^ k * ‖z - x‖) ^ (m + 1)
          * (1 + 2 ^ j * ‖z - w‖) ^ (m + 1)) := mul_le_mul_of_nonneg_left hbN (by positivity)
      _ = T * ((2 : ℝ) ^ j) ^ m * (1 + 2 ^ j * ‖z - w‖) ^ (m + 1) := by rw [hTdef]; ring
  set ψ₀ : ℝ → ℝ := fun s => ((2 : ℝ) ^ j) ^ m / (1 + 2 ^ j * s) ^ (m + 1) with hψ₀
  have hanti : AntitoneOn ψ₀ (Ici 0) := by
    intro a ha b hb hab
    simp only [hψ₀]
    rw [mem_Ici] at ha hb
    gcongr
  have hnn : ∀ s, 0 ≤ s → 0 ≤ ψ₀ s := fun s hs => by simp only [hψ₀]; positivity
  rw [kconv_apply]
  calc ‖∫ w, K (z - w) * f w‖ₑ ≤ ∫⁻ w, ‖K (z - w)‖ₑ * ‖f w‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        congr 1; funext w; rw [eNorm_mul]
    _ ≤ ∫⁻ w, ENNReal.ofReal (C₀ * T) * (ENNReal.ofReal (ψ₀ ‖x - w‖) * ‖f w‖ₑ) := by
        refine lintegral_mono fun w => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hK _).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcmp w) hC₀
    _ = ENNReal.ofReal (C₀ * T) * ∫⁻ w, ENNReal.ofReal (ψ₀ ‖x - w‖) * ‖f w‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₀ * T)
          * ((∫⁻ y : E, ENNReal.ofReal (ψ₀ ‖y‖)) * hlMaximal volume f x) := by
        gcongr
        exact lintegral_radial_mul_le_hlMaximal volume hanti hnn hf x
    _ = _ := by
        rw [show (fun y : E => ENNReal.ofReal (ψ₀ ‖y‖))
            = fun y => ENNReal.ofReal (phiMaj m j (m + 1) y) from rfl, lintegral_phiMaj,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Lemma `lem:maj`(3)** for `S_j = ς(2^{-j}D)` (and, taking `σ(η) = 2πi η_α ς(η)`, for
`2^{-j}∂_α S_j`): for any smooth `σ` supported in `B̄(0, R)` with `‖D^b σ‖ ≤ B` for
`b ≤ m + 1`, and `j ≤ k`, `|σ(2^{-j}D) f(z)| ≤ C (1 + 2^k |z - x|)^{m+1} M f(x)`. -/
theorem maj3_lowpass (hm : 1 ≤ m) {σ : E → ℂ} {R B : ℝ} (hR : 0 ≤ R) (hσ : ContDiff ℝ ∞ σ)
    (hsupp : Function.support σ ⊆ closedBall 0 R)
    (hB : ∀ b ≤ m + 1, ∀ v, ‖iteratedFDeriv ℝ b σ v‖ ≤ B) {j k : ℤ} (hjk : j ≤ k) {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (x z : E) :
    ‖kconv (𝓕⁻ (fun ξ => σ ((2 : ℝ) ^ (-j) • ξ))) f z‖ₑ
      ≤ ENNReal.ofReal (maj2Const m (m + 1) * R ^ m * B * (1 + 2 ^ k * ‖z - x‖) ^ (m + 1)
          * phiL1 m) * hlMaximal volume f x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hC : 0 ≤ maj2Const m (m + 1) * R ^ m * B := by
    have := maj2Const_nonneg (m := m) (m + 1); positivity
  exact maj3_pointwise hm hC hjk (fun y => maj2_kernel_bound hR hσ hsupp hB j y) hf x z

/-- **Lemma `lem:maj`(4)**, kernel bound: for `a₁` smooth off `0` and homogeneous of degree one,
and a smooth `d̃` vanishing near `0` and supported in `B̄(0, R)`, the kernel of `𝒜₁ d̃(2^{-k}D)`
(symbol `i a₁(ξ) d̃(2^{-k}ξ)`) satisfies `|L_k(z)| ≤ C_N 2^{k(m+1)} (1 + 2^k |z|)^{-N}`, with `C_N`
independent of `k`. No smoothness of `a₁` at `0` is used. -/
theorem maj4_kernel_bound {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {dt : E → ℝ}
    (hdt : ContDiff ℝ ∞ dt) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : 0 ≤ R)
    (hdt0 : ∀ ξ : E, ‖ξ‖ < r₀ → dt ξ = 0) (hdtR : Function.support dt ⊆ closedBall 0 R)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (z : E),
      ‖𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * (dt ((2 : ℝ) ^ (-k) • ξ) : ℂ)) z‖
        ≤ C * ((2 : ℝ) ^ k) ^ (m + 1) / (1 + 2 ^ k * ‖z‖) ^ N := by
  set σ : E → ℂ := fun η => I * (a₁ η : ℂ) * (dt η : ℂ) with hσdef
  have hσ : ContDiff ℝ ∞ σ := by
    rw [contDiff_iff_contDiffAt]
    intro η
    by_cases hη : η = 0
    · have hev : σ =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
        filter_upwards [ball_mem_nhds η hr₀] with ξ hξ
        rw [hη, mem_ball, dist_zero_right] at hξ
        simp [σ, hdt0 ξ hξ]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have haη : ContDiffAt ℝ ∞ a₁ η := ha.contDiffAt (isOpen_compl_singleton.mem_nhds hη)
      exact (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp η haη)).mul
        (ofRealCLM.contDiff.contDiffAt.comp η hdt.contDiffAt)
  have hsupp : Function.support σ ⊆ closedBall 0 R := fun η hη =>
    hdtR fun h => hη (by simp [σ, h])
  have hcs : HasCompactSupport σ := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun η hη => by_contra fun h => hη (hsupp h)
  obtain ⟨B, hB0, hB⟩ := hcs.exists_bound_iteratedFDeriv hσ N
  refine ⟨maj2Const m N * R ^ m * B, by have := maj2Const_nonneg (m := m) N; positivity,
    fun k z => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hsym : (fun ξ => I * (a₁ ξ : ℂ) * (dt ((2 : ℝ) ^ (-k) • ξ) : ℂ))
      = fun ξ => (((2 : ℝ) ^ k : ℝ) : ℂ) * σ ((2 : ℝ) ^ (-k) • ξ) := by
    funext ξ
    simp only [σ]
    have : a₁ ξ = (2 : ℝ) ^ k * a₁ ((2 : ℝ) ^ (-k) • ξ) := by
      rw [hhom _ (zpow_pos two_pos _) ξ, ← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel,
        zpow_zero, one_mul]
    rw [this]; push_cast; ring
  rw [hsym, fourierInv_const_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
  have h := maj2_kernel_bound hR hσ hsupp hB k z
  unfold phiMaj at h
  calc (2 : ℝ) ^ k * ‖𝓕⁻ (fun ξ => σ ((2 : ℝ) ^ (-k) • ξ)) z‖
      ≤ 2 ^ k * (maj2Const m N * R ^ m * B * (((2 : ℝ) ^ k) ^ m / (1 + 2 ^ k * ‖z‖) ^ N)) := by
        gcongr
    _ = _ := by rw [pow_succ]; ring

end Majorants

/-! ### Linear symbols: `(M7)` with its localized form, and a nonvanishing odd commutator -/

section LinearSymbol

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Real smooth compactly supported test functions. -/
def ccClass : Set (E → ℝ) := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}

/-- The complexification of a real test function, as a Schwartz function. -/
def ccSchwartz {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) : 𝓢(E, ℂ) :=
  (hfc.comp_left (g := ⇑ofRealCLM) (map_zero _)).toSchwartzMap (ofRealCLM.contDiff.comp hf)

lemma ccSchwartz_apply {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : E) :
    ccSchwartz hf hfc x = (f x : ℂ) := rfl

/-- For the coordinate symbol `a₁(ξ) = ξ_j`, `𝒜₁ = i a₁(D) = (2π)⁻¹ ∂_j` on test functions. -/
lemma realA_coord {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : Fin m)
    (x : E) : realA (fun ξ : E => ξ j) f x = (2 * Real.pi)⁻¹ * fderiv ℝ f x (coordDir j) := by
  have hfun : (fun y => (f y : ℂ)) = ⇑(ccSchwartz hf hfc) := rfl
  have hsym : (fun ξ : E => I * ((ξ j : ℝ) : ℂ))
      = fun ξ => ((2 * Real.pi)⁻¹ : ℂ) * (2 * Real.pi * I * (ξ j : ℂ)) := by
    funext ξ
    have : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
    field_simp
  have hd : fderiv ℝ (⇑(ccSchwartz hf hfc)) x (coordDir j) = (fderiv ℝ f x (coordDir j) : ℂ) := by
    have h : HasFDerivAt (⇑(ccSchwartz hf hfc)) (ofRealCLM.comp (fderiv ℝ f x)) x :=
      ofRealCLM.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt
    rw [h.fderiv]; rfl
  simp only [realA, opA]
  rw [hfun, hsym, symbolOp_const_mul, symbolOp_lineDeriv]
  show ((2 * (Real.pi : ℂ))⁻¹ * dj j (ccSchwartz hf hfc) x).re = _
  rw [dj_apply, hd,
    show ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For `a₁(ξ) = ξ_j`, `[𝒜₁, c] v = (2π)⁻¹ (∂_j c) v`. -/
lemma commut_realA_coord {c v : E → ℝ} (hc : c ∈ ccClass) (hv : v ∈ ccClass) (j : Fin m) :
    commut (realA (fun ξ : E => ξ j)) c v
      = fun x => (2 * Real.pi)⁻¹ * (fderiv ℝ c x (coordDir j) * v x) := by
  funext x
  have hcv : ContDiff ℝ ∞ (fun y => c y * v y) := hc.1.mul hv.1
  have hcvc : HasCompactSupport (fun y => c y * v y) := hc.2.mul_right
  have hcd := (hc.1.differentiable (by simp)) x
  have hvd := (hv.1.differentiable (by simp)) x
  simp only [commut]
  rw [realA_coord hcv hcvc, realA_coord hv.1 hv.2, fderiv_fun_mul hcd hvd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma continuous_commut_realA_coord {c v : E → ℝ} (hc : c ∈ ccClass) (hv : v ∈ ccClass)
    (j : Fin m) : Continuous (commut (realA (fun ξ : E => ξ j)) c v) := by
  rw [commut_realA_coord hc hv j]
  exact continuous_const.mul
    (((hc.1.continuous_fderiv (by simp)).clm_apply continuous_const).mul hv.1.continuous)

/-- **`(M7)` for the coordinate (linear, odd) symbols** `a₁(ξ) = ξ_j` on all real test functions:
`‖[𝒜₁, c] v‖_{p₃} ≤ (2π)⁻¹ ‖∂c‖_{p₁} ‖v‖_{p₂}`, `1/p₃ = 1/p₁ + 1/p₂`. Here no paraproduct is needed:
the commutator is the multiplication operator `(2π)⁻¹ ∂_j c`. -/
theorem m7_coord_symbol {p₁ p₂ p₃ : ℝ} (h1 : 0 < p₁) (h2 : 0 < p₂) (h3 : 0 < p₃)
    (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) (j : Fin m) :
    CommutatorEstimate volume (realA (fun ξ : E => ξ j)) gradNorm (ENNReal.ofReal p₁)
      (ENNReal.ofReal p₂) (ENNReal.ofReal p₃) (ENNReal.ofReal (2 * Real.pi)⁻¹) ccClass := by
  intro c hc v hv
  rw [commut_realA_coord hc hv j]
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hdc : Continuous fun x => fderiv ℝ c x (coordDir j) :=
    (hc.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hvc : Continuous v := hv.1.continuous
  have hcomp : (fun x => (2 * Real.pi)⁻¹ * (fderiv ℝ c x (coordDir j) * v x))
      = (2 * Real.pi)⁻¹ • fun x => fderiv ℝ c x (coordDir j) * v x := rfl
  rw [hcomp, eLpNorm_const_smul, Real.eNorm_eq_ofReal hpi, mul_assoc]
  gcongr
  have hH := eLpNorm_mul_le_holder h1 h2 h3 hp (fun x => (fderiv ℝ c x (coordDir j) : ℂ))
    (fun x => (v x : ℂ))
  have hre : ∀ g : E → ℝ, Continuous g → ∀ q : ℝ≥0∞,
      eLpNorm (fun x => (g x : ℂ)) q volume = eLpNorm g q volume := fun g hg q =>
    eLpNorm_congr_norm_ae (continuous_ofReal.comp hg).aestronglyMeasurable
      hg.aestronglyMeasurable (ae_of_all _ fun x => by simp)
  have hmul : eLpNorm (fun x => fderiv ℝ c x (coordDir j) * v x) (ENNReal.ofReal p₃) volume
      = eLpNorm (fun x => (fderiv ℝ c x (coordDir j) : ℂ) * (v x : ℂ)) (ENNReal.ofReal p₃)
        volume :=
    eLpNorm_congr_norm_ae (hdc.mul hvc).aestronglyMeasurable
      ((continuous_ofReal.comp hdc).mul (continuous_ofReal.comp hvc)).aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  rw [hmul]
  refine hH.trans ?_
  rw [hre _ hdc, hre _ hvc]
  gcongr
  refine eLpNorm_mono_real hdc.aestronglyMeasurable fun x => ?_
  calc ‖fderiv ℝ c x (coordDir j)‖
    _ ≤ ‖fderiv ℝ c x‖ * ‖(coordDir j : E)‖ := (fderiv ℝ c x).le_opNorm _
    _ = ‖fderiv ℝ c x‖ := by simp [coordDir]

/-- **Localized `(M7)` for the coordinate symbols**: for real `χ` with `|χ| ≤ B`, smooth and
compactly supported, `‖[χ𝒜₁χ, c] v‖_{p₃} ≤ B² (2π)⁻¹ ‖∂c‖_{p₁} ‖v‖_{p₂}`. -/
theorem m7_coord_symbol_sandwich {p₁ p₂ p₃ : ℝ} (h1 : 0 < p₁) (h2 : 0 < p₂) (h3 : 0 < p₃)
    (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) (j : Fin m) {χ : E → ℝ} (hχ : χ ∈ ccClass) {B : ℝ≥0}
    (hB : ∀ x, ‖χ x‖₊ ≤ B) :
    CommutatorEstimate volume (sandwich χ (realA (fun ξ : E => ξ j))) gradNorm
      (ENNReal.ofReal p₁) (ENNReal.ofReal p₂) (ENNReal.ofReal p₃)
      (B * B * ENNReal.ofReal (2 * Real.pi)⁻¹) ccClass :=
  (m7_coord_symbol h1 h2 h3 hp j).sandwich volume hχ.1.continuous.aestronglyMeasurable hB
    (fun _ hv => ⟨hχ.1.mul hv.1, hχ.2.mul_right⟩)
    (fun _ hc _ hv => (continuous_commut_realA_coord hc hv j).aestronglyMeasurable)
    (fun _ hv => hv.1.continuous.aestronglyMeasurable)

/-- **A nonvanishing odd `(M7)` commutator**: for the odd, degree-one symbol `a₁(ξ) = ξ₀` and an
explicit smooth compactly supported bump `c = v`, `[𝒜₁, c] v ≠ 0` in every `L^p`, so `(M7)` is
not vacuous on odd symbols. -/
theorem nonzero_odd_m7_commutator_witness (hm : 1 ≤ m) :
    ∃ (a₁ : E → ℝ) (c : E → ℝ), ContDiff ℝ ∞ a₁ ∧ (∀ (t : ℝ) (ξ : E), a₁ (t • ξ) = t * a₁ ξ) ∧
      (∀ ξ : E, a₁ (-ξ) = -a₁ ξ) ∧ c ∈ ccClass ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → 0 < eLpNorm (commut (realA a₁) c c) p volume := by
  set j₀ : Fin m := ⟨0, hm⟩
  set e : E := coordDir j₀ with hedef
  have he : ‖e‖ = 1 := by simp [hedef, coordDir]
  set β : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : (⇑β : E → ℝ) ∈ ccClass := ⟨β.contDiff, β.hasCompactSupport⟩
  have hβd : Differentiable ℝ (⇑β : E → ℝ) :=
    (β.contDiff : ContDiff ℝ ∞ (⇑β : E → ℝ)).differentiable (by simp)
  -- `g(t) = β(t e)²` drops from `1` to `0` on `[0, 2]`
  set h : ℝ → ℝ := fun t => β (t • e) with hhdef
  have hh : ∀ t, HasDerivAt h (fderiv ℝ β (t • e) e) t := fun t => by
    have := (hβd (t • e)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const e)
    simpa [hhdef, Function.comp_def] using this
  have hg : ∀ t, HasDerivAt (fun t => h t ^ 2) (2 * h t * fderiv ℝ β (t • e) e) t := fun t => by
    convert (hh t).pow 2 using 1
    norm_num
  obtain ⟨t₀, -, ht₀⟩ := exists_hasDerivAt_eq_slope (fun t => h t ^ 2)
    (fun t => 2 * h t * fderiv ℝ β (t • e) e) (by norm_num : (0 : ℝ) < 2)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have h0 : h 0 = 1 := by
    simp only [hhdef, zero_smul]
    exact β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
  have h2 : h 2 = 0 := by
    simp only [hhdef]
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, he]; norm_num
  rw [h0, h2] at ht₀
  have hval : fderiv ℝ β (t₀ • e) e * β (t₀ • e) ≠ 0 := by
    intro hz
    have : 2 * h t₀ * fderiv ℝ β (t₀ • e) e = 0 := by
      simp only [hhdef]; linear_combination 2 * hz
    rw [this] at ht₀; norm_num at ht₀
  refine ⟨fun ξ => ξ j₀, β, by fun_prop, fun t ξ => by simp, fun ξ => by simp, hβ,
    fun p hp => ?_⟩
  rw [pos_iff_ne_zero]
  intro hzero
  rw [eLpNorm_eq_zero_iff hp] at hzero
  have hcont := continuous_commut_realA_coord hβ hβ j₀
  have hfun := (hcont.ae_eq_iff_eq volume continuous_zero).1 hzero
  have := congr_fun hfun (t₀ • e)
  rw [commut_realA_coord hβ hβ j₀] at this
  simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at this
  rcases this with h | h
  · rcases h with h | h
    · norm_num at h
    · exact Real.pi_ne_zero h
  · exact hval (mul_eq_zero.2 h)

end LinearSymbol

end VacuumTransport
