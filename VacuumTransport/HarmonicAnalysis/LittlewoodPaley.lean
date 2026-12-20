module

public import VacuumTransport.HarmonicAnalysis.MikhlinSymbol

/-!
# The two-sided Littlewood–Paley inequality

With `Δ_j = ψ(2^{-j} D)` (`lpDelta`, kernel `lpKer j = 𝓕⁻¹ψ(2^{-j}·)`) and the square function
`S f = (Σ_{j ∈ ℤ} |Δ_j f|²)^{1/2}` (`lpSquare`, valued in `ℝ≥0∞`):

* `lp_square_le_finset`, `lintegral_lpSquare_le`: `∫ (S f)^p ≤ C₁(m, p) ∫ |f|^p`, `1 < p < ∞`. The
  hypotheses of `littlewood_paley_square_le` for every signed sum `Σ ε_j ψ(2^{-j}ξ)` come from the
  Mikhlin kernel estimates for the symbol `1` (`mikhlinSymbol_one`, `czSmooth_dyKernelSum`,
  `eLpNorm_kconv_dyKernelSum_le`).
* `lpSym_mul_fattened`: `ψ_j (ψ_{j-1} + ψ_j + ψ_{j+1}) = ψ_j`; `integral_lpDelta_mul`:
  `∫ Δ_j f Δ_l g = ∫ ψ_j ψ_l 𝓕f 𝓕⁻¹g` (Parseval); `tendsto_sum_integral_lpDelta`: the discrete
  Calderón reproducing formula `Σ_{|j| ≤ J} ∫ Δ_j f Δ̃_j g → ∫ f g`, `Δ̃_j = Δ_{j-1} + Δ_j + Δ_{j+1}`.
* `enorm_sum_integral_lpDelta_le`: Cauchy–Schwarz in `ℓ²`, Hölder in `x`, the bounded overlap
  `Σ_j |Δ̃_j g|² ≤ 9 Σ_l |Δ_l g|²` and the upper bound at the dual exponent.
* `eLpNorm_le_lpSquare`: `‖f‖_p ≤ C₂(m, p) ‖S f‖_p` for Schwartz `f`, by norming `L^p` with simple
  functions approximated by Schwartz functions in `L^{p'}`.
* `littlewood_paley_square_equiv`: both inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

section LittlewoodPaley

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The constant symbol `1` is a Mikhlin symbol with constant `1`. -/
lemma mikhlinSymbol_one (N : ℕ) : MikhlinSymbol (fun _ : E => (1 : ℂ)) N 1 where
  nonneg := zero_le_one
  smooth := contDiffOn_const
  bound k _ ξ _ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp

/-- The Littlewood–Paley kernel `𝓕⁻¹ ψ(2^{-j} ·)`. -/
def lpKer (j : ℤ) : E → ℂ := dyKernel (fun _ : E => (1 : ℂ)) j

/-- The Littlewood–Paley piece `Δ_j f = ψ(2^{-j} D) f`. -/
def lpDelta (j : ℤ) (f : E → ℂ) : E → ℂ := kconv (lpKer j) f

lemma rad_norm_le_one (b : Bool) : ‖(rad b : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_rad]

/-- **The Littlewood–Paley upper bound on a finite set of bands**: for `1 < p < ∞`,
`∫ (Σ_{j ∈ F} |Δ_j f|²)^{p/2} ≤ C(m, p) ∫ |f|^p`, uniformly in the finite set `F ⊆ ℤ`. The
hypotheses of `littlewood_paley_square_le` (uniform `L²` and Calderón–Zygmund bounds for every
signed sum `Σ ε_j ψ(2^{-j}ξ)`) come from `eLpNorm_kconv_dyKernelSum_le` and
`czSmooth_dyKernelSum` for the Mikhlin symbol `1`. -/
theorem lp_square_le_finset (hm : 1 ≤ m) (F : Finset ℤ) {p : ℝ} (hp : 1 < p) {f : E → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ j ∈ F, ‖lpDelta j f x‖ ^ 2) ^ p)
      ≤ ENNReal.ofReal (lpSquareConst m 2 (mikhlinSmoothConst m) p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  classical
  set e := F.equivFin with he
  set K : Fin F.card → E → ℂ := fun i => lpKer (e.symm i : ℤ) with hK
  have hreidx : ∀ g : ℤ → ℝ, ∑ i, g (e.symm i : ℤ) = ∑ j ∈ F, g j := by
    intro g
    rw [Equiv.sum_comp e.symm (fun x : F => g x), Finset.sum_coe_sort F g]
  set cε : (Fin F.card → Bool) → ℤ → ℂ := fun ε j =>
    if h : j ∈ F then (rad (ε (e ⟨j, h⟩)) : ℂ) else 0 with hcε
  have hc : ∀ ε j, ‖cε ε j‖ ≤ 1 := by
    intro ε j
    simp only [hcε]
    split_ifs
    · exact rad_norm_le_one _
    · simp
  have hsk : ∀ ε, signedKernel K ε = dyKernelSum (fun _ : E => (1 : ℂ)) F (cε ε) := by
    intro ε
    funext x
    simp only [signedKernel, dyKernelSum]
    rw [← Equiv.sum_comp e, ← Finset.sum_coe_sort F]
    refine Fintype.sum_congr _ _ fun i => ?_
    simp only [hK, hcε, lpKer, Equiv.symm_apply_apply]
    simp only [i.2, dite_true]
  have h1 := mikhlinSymbol_one (m := m) (m + 2)
  have hKi : ∀ i, Integrable (K i) volume := fun i => by
    have hEq : K i = dyKernelSum (fun _ : E => (1 : ℂ)) {(e.symm i : ℤ)} 1 := by
      funext x; simp [dyKernelSum, hK, lpKer]
    rw [hEq]; exact integrable_dyKernelSum h1 _ _
  have hL2 : ∀ ε h, MemLp h 2 volume →
      eLpNorm (kconv (signedKernel K ε) h) 2 volume ≤ ENNReal.ofReal 2 * eLpNorm h 2 volume := by
    intro ε h hh
    rw [hsk]
    have := eLpNorm_kconv_dyKernelSum_le h1 F (cε ε) (hc ε) hh
    rwa [mul_one] at this
  have hsm : ∀ ε, CZSmooth (signedKernel K ε) (mikhlinSmoothConst m) := by
    intro ε
    rw [hsk]
    have := czSmooth_dyKernelSum h1 F (cε ε) (hc ε)
    rwa [mul_one] at this
  have h := littlewood_paley_square_le hm hKi two_pos mikhlinSmoothConst_nonneg hL2 hsm hp hf
  have hx : ∀ x, ∑ i, ‖kconv (K i) f x‖ ^ 2 = ∑ j ∈ F, ‖lpDelta j f x‖ ^ 2 := fun x =>
    hreidx fun j => ‖lpDelta j f x‖ ^ 2
  simp only [hx] at h
  exact h

lemma integrable_lpKer (j : ℤ) : Integrable (lpKer (m := m) j) volume := by
  have hEq : lpKer (m := m) j = dyKernelSum (fun _ : E => (1 : ℂ)) {j} 1 := by
    funext x; simp [dyKernelSum, lpKer]
  rw [hEq]; exact integrable_dyKernelSum (mikhlinSymbol_one 0) _ _

lemma aestronglyMeasurable_lpDelta (j : ℤ) {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (lpDelta j f) volume :=
  aestronglyMeasurable_kconv (integrable_lpKer j).1 hf

/-- **The Littlewood–Paley square function** `S f = (Σ_{j ∈ ℤ} |Δ_j f|²)^{1/2}`, valued in
`ℝ≥0∞`. -/
def lpSquare (f : E → ℂ) (x : E) : ℝ≥0∞ := (∑' j : ℤ, ‖lpDelta j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

lemma ofReal_sqrt_sum_rpow {ι : Type*} (F : Finset ι) (z : ι → ℂ) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (Real.sqrt (∑ j ∈ F, ‖z j‖ ^ 2) ^ p) = (∑ j ∈ F, ‖z j‖ₑ ^ 2) ^ (p / 2) := by
  have hS : 0 ≤ ∑ j ∈ F, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS, ← ENNReal.ofReal_rpow_of_nonneg hS (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · ring

lemma tendsto_sum_Icc_tsum (a : ℤ → ℝ≥0∞) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, a j) atTop (𝓝 (∑' j, a j)) := by
  have h : Tendsto (fun s : Finset ℤ => ∑ j ∈ s, a j) atTop (𝓝 (∑' j, a j)) :=
    CompleteLattice.summable.hasSum
  exact h.comp Finset.tendsto_Icc_neg

/-- **Littlewood–Paley, upper bound for the full square function**:
`∫ (S f)^p ≤ C(m, p) ∫ |f|^p` for `1 < p < ∞` (monotone limit of `lp_square_le_finset`). -/
theorem lintegral_lpSquare_le (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) {f : E → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ x, lpSquare f x ^ p
      ≤ ENNReal.ofReal (lpSquareConst m 2 (mikhlinSmoothConst m) p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set G : ℕ → E → ℝ≥0∞ := fun J x =>
    (∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖lpDelta j f x‖ₑ ^ 2) ^ (p / 2) with hG
  have hpt : ∀ x, lpSquare f x ^ p = liminf (fun J => G J x) atTop := by
    intro x
    have ht := ((ENNReal.continuous_rpow_const (y := p / 2)).tendsto _).comp
      (tendsto_sum_Icc_tsum fun j => ‖lpDelta j f x‖ₑ ^ 2)
    have ht' : Tendsto (fun J => G J x) atTop
        (𝓝 ((∑' (j : ℤ), ‖lpDelta j f x‖ₑ ^ 2) ^ (p / 2))) := ht
    rw [ht'.liminf_eq, lpSquare, ← ENNReal.rpow_mul]
    congr 1; ring
  have hGm : ∀ J, AEMeasurable (G J) volume := fun J =>
    (Finset.aemeasurable_fun_sum _ fun j _ =>
      ((aestronglyMeasurable_lpDelta j hf.aestronglyMeasurable).eNorm.pow_const 2)).pow_const _
  simp_rw [hpt]
  refine (lintegral_liminf_le' hGm).trans (liminf_le_of_frequently_le' (Frequently.of_forall
    fun J => ?_))
  have h := lp_square_le_finset hm (Finset.Icc (-(J : ℤ)) J) hp hf
  simp only [ofReal_sqrt_sum_rpow _ _ hp0] at h
  exact h

/-! ### The reverse inequality: the fattened partition and `ℓ²`-duality -/

lemma lpPsi_neg (ξ : E) : lpPsi (-ξ) = lpPsi ξ := by
  rw [lpPsi, lpPsi, smul_neg, (lpBump m).neg, (lpBump m).neg]

/-- The Littlewood–Paley symbol `ψ_j(ξ) = ψ(2^{-j}ξ)`. -/
abbrev lpSym (j : ℤ) (ξ : E) : ℂ := dySymbol (fun _ : E => (1 : ℂ)) j ξ

lemma lpSym_neg (l : ℤ) (ξ : E) : lpSym l (-ξ) = lpSym l ξ := by
  simp only [lpSym, dySymbol, smul_neg, lpPsiC, lpPsi_neg]

lemma lpDelta_schwartz (f : 𝓢(E, ℂ)) (j : ℤ) :
    lpDelta j f = ⇑(SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f
      (𝓕⁻ (dySymbolS (mikhlinSymbol_one (m := m) 0) j) : 𝓢(E, ℂ))) := by
  rw [lpDelta, ← kconv_schwartz_eq, SchwartzMap.fourierInv_coe]
  rfl

lemma fourier_lpDelta_schwartz (f : 𝓢(E, ℂ)) (j : ℤ) (ξ : E) :
    (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f
      (𝓕⁻ (dySymbolS (mikhlinSymbol_one (m := m) 0) j) : 𝓢(E, ℂ))) : 𝓢(E, ℂ)) ξ
      = 𝓕 (⇑f) ξ * lpSym j ξ := by
  rw [fourier_kconv_schwartz, ← SchwartzMap.fourier_coe
    (𝓕⁻ (dySymbolS (mikhlinSymbol_one (m := m) 0) j) : 𝓢(E, ℂ)),
    FourierTransform.fourier_fourierInv_eq]
  rfl

lemma continuous_lpDelta_schwartz (f : 𝓢(E, ℂ)) (j : ℤ) : Continuous (lpDelta j (⇑f)) := by
  rw [lpDelta_schwartz]; exact SchwartzMap.continuous _

lemma memLp_lpDelta_schwartz (f : 𝓢(E, ℂ)) (j : ℤ) (q : ℝ≥0∞) :
    MemLp (lpDelta j (⇑f)) q volume := by
  rw [lpDelta_schwartz]; exact SchwartzMap.memLp _ _ _

/-- **Pairing of two Littlewood–Paley pieces** (Parseval for Schwartz functions):
`∫ Δ_j f · Δ_l g = ∫ ψ_j ψ_l 𝓕f 𝓕⁻¹g`. -/
theorem integral_lpDelta_mul (f g : 𝓢(E, ℂ)) (j l : ℤ) :
    ∫ x, lpDelta j f x * lpDelta l g x
      = ∫ ξ, lpSym j ξ * lpSym l ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) := by
  set U := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f
    (𝓕⁻ (dySymbolS (mikhlinSymbol_one (m := m) 0) j) : 𝓢(E, ℂ)) with hU
  set V := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g
    (𝓕⁻ (dySymbolS (mikhlinSymbol_one (m := m) 0) l) : 𝓢(E, ℂ)) with hV
  rw [lpDelta_schwartz f j, lpDelta_schwartz g l, ← hU, ← hV]
  have hVV : (⇑V : E → ℂ) = ⇑(𝓕 (𝓕⁻ V : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) := by
    rw [FourierTransform.fourier_fourierInv_eq]
  rw [hVV, ← SchwartzMap.integral_fourier_mul_eq U (𝓕⁻ V : 𝓢(E, ℂ))]
  congr 1
  funext ξ
  rw [hU, fourier_lpDelta_schwartz, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe V, hV, fourier_lpDelta_schwartz, lpSym_neg,
    ← Real.fourierInv_eq_fourier_neg]
  ring

lemma lpPsi_ne_zero_bounds {η : E} (h : lpPsi η ≠ 0) : 1 / 2 < ‖η‖ ∧ ‖η‖ < 2 :=
  ⟨not_le.1 fun h' => h (lpPsi_eq_zero_of_le h'), not_le.1 fun h' => h (lpPsi_eq_zero_of_ge h')⟩

/-- **The fattened partition** `ψ_j (ψ_{j-1} + ψ_j + ψ_{j+1}) = ψ_j`. -/
theorem lpSym_mul_fattened (j : ℤ) (ξ : E) :
    lpSym j ξ * ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), lpSym l ξ = lpSym j ξ := by
  by_cases h0 : lpPsi ((2 : ℝ) ^ (-j) • ξ) = 0
  · simp only [lpSym, dySymbol, lpPsiC, h0, Complex.ofReal_zero, zero_mul]
  obtain ⟨hb1, hb2⟩ := lpPsi_ne_zero_bounds h0
  have hξ : ξ ≠ 0 := by rintro rfl; rw [smul_zero, norm_zero] at hb1; norm_num at hb1
  have h2j : (0 : ℝ) < 2 ^ (-j) := zpow_pos two_pos _
  rw [norm_smul, Real.norm_of_nonneg h2j.le] at hb1 hb2
  set T : Finset ℤ := {j - 1, j, j + 1} with hT
  have hzero : ∀ l ∉ T, lpPsi ((2 : ℝ) ^ (-l) • ξ) = 0 := by
    intro l hl
    simp only [hT, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    have hsplit : (2 : ℝ) ^ (-l) * ‖ξ‖ = 2 ^ (j - l) * (2 ^ (-j) * ‖ξ‖) := by
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; ring
    rcases lt_or_gt_of_ne hl.2.1 with h | h
    · apply lpPsi_eq_zero_of_ge
      rw [norm_smul, Real.norm_of_nonneg (zpow_pos two_pos _).le, hsplit]
      have : (4 : ℝ) ≤ 2 ^ (j - l) := by
        calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
          _ ≤ 2 ^ (j - l) := zpow_le_zpow_right₀ one_le_two (by omega)
      nlinarith
    · apply lpPsi_eq_zero_of_le
      rw [norm_smul, Real.norm_of_nonneg (zpow_pos two_pos _).le, hsplit]
      have : (2 : ℝ) ^ (j - l) ≤ 1 / 4 := by
        calc (2 : ℝ) ^ (j - l) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
          _ = 1 / 4 := by norm_num
      have : 0 < (2 : ℝ) ^ (j - l) := zpow_pos two_pos _
      nlinarith
  have hsum : ∑ l ∈ T, lpPsi ((2 : ℝ) ^ (-l) • ξ) = 1 :=
    (hasSum_sum_of_ne_finset_zero hzero).unique (lp_partition hξ)
  have hsumC : ∑ l ∈ T, lpSym l ξ = 1 := by
    simp only [lpSym, dySymbol, lpPsiC, mul_one]
    exact_mod_cast hsum
  rw [hsumC, mul_one]

/-- The fattened piece `Δ̃_j = Δ_{j-1} + Δ_j + Δ_{j+1}`. -/
def lpDeltaT (j : ℤ) (g : E → ℂ) (x : E) : ℂ := ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), lpDelta l g x

lemma integrable_fourier_mul_fourierInv (f g : 𝓢(E, ℂ)) :
    Integrable (fun ξ => 𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) volume := by
  have h := ((𝓕 f : 𝓢(E, ℂ)).memLp 2 volume).integrable_mul ((𝓕⁻ g : 𝓢(E, ℂ)).memLp 2 volume)
  simp only [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] at h
  exact h

lemma integrable_lpSym_mul (f g : 𝓢(E, ℂ)) (c : E → ℂ) (hc : Continuous c)
    (hcb : ∀ ξ, ‖c ξ‖ ≤ 1) : Integrable (fun ξ => c ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ)) volume := by
  have hi := integrable_fourier_mul_fourierInv f g
  refine hi.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · refine hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcb ξ)

lemma continuous_lpSym (j : ℤ) : Continuous (lpSym (m := m) j) :=
  (contDiff_dySymbol (mikhlinSymbol_one (m := m) 0) j).continuous

lemma norm_lpSym_le (j : ℤ) (ξ : E) : ‖lpSym j ξ‖ ≤ 1 := by
  simp only [lpSym, dySymbol, mul_one]; exact norm_lpPsiC_le_one _

/-- `∫ Δ_j f · Δ̃_j g = ∫ ψ_j 𝓕f 𝓕⁻¹g`. -/
theorem integral_lpDelta_mul_lpDeltaT (f g : 𝓢(E, ℂ)) (j : ℤ) :
    ∫ x, lpDelta j f x * lpDeltaT j g x = ∫ ξ, lpSym j ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) := by
  have hint : ∀ l, Integrable (fun x => lpDelta j f x * lpDelta l g x) volume := fun l =>
    (memLp_lpDelta_schwartz f j 2).integrable_mul (memLp_lpDelta_schwartz g l 2)
  have hint' : ∀ l, Integrable (fun ξ => lpSym j ξ * lpSym l ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ))
      volume := fun l =>
    integrable_lpSym_mul f g _ ((continuous_lpSym j).mul (continuous_lpSym l)) fun ξ => by
      rw [norm_mul]
      calc ‖lpSym j ξ‖ * ‖lpSym l ξ‖ ≤ 1 * 1 :=
            mul_le_mul (norm_lpSym_le j ξ) (norm_lpSym_le l ξ) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  calc ∫ x, lpDelta j f x * lpDeltaT j g x
      = ∫ x, ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), lpDelta j f x * lpDelta l g x := by
        simp only [lpDeltaT, Finset.mul_sum]
    _ = ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ∫ x, lpDelta j f x * lpDelta l g x :=
        integral_finsetSum _ fun l _ => hint l
    _ = ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ),
          ∫ ξ, lpSym j ξ * lpSym l ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) :=
        Finset.sum_congr rfl fun l _ => integral_lpDelta_mul f g j l
    _ = ∫ ξ, ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ),
          lpSym j ξ * lpSym l ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) :=
        (integral_finsetSum _ fun l _ => hint' l).symm
    _ = ∫ ξ, lpSym j ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) := by
        congr 1
        funext ξ
        rw [← Finset.sum_mul, ← Finset.mul_sum, lpSym_mul_fattened]

/-- **Discrete Calderón reproducing formula**: `Σ_{|j| ≤ J} ∫ Δ_j f · Δ̃_j g → ∫ f g` for
Schwartz `f`, `g`. -/
theorem tendsto_sum_integral_lpDelta (hm : 1 ≤ m) (f g : 𝓢(E, ℂ)) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, ∫ x, lpDelta j f x * lpDeltaT j g x)
      atTop (𝓝 (∫ x, f x * g x)) := by
  have : Nontrivial E := ⟨⟨0, EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), fun h => by
    have := congrArg (fun v : E => v ⟨0, hm⟩) h
    simp at this⟩⟩
  have hfg : ∫ x, f x * g x = ∫ ξ, 𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ := by
    have h := SchwartzMap.integral_fourier_mul_eq f (𝓕⁻ g : 𝓢(E, ℂ))
    rw [FourierTransform.fourier_fourierInv_eq] at h
    rw [← h, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
  rw [hfg]
  simp_rw [integral_lpDelta_mul_lpDeltaT]
  have hi := integrable_fourier_mul_fourierInv f g
  have hsum : ∀ J : ℕ, ∑ j ∈ Finset.Icc (-(J : ℤ)) J, ∫ ξ, lpSym j ξ * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ)
      = ∫ ξ, (∑ j ∈ Finset.Icc (-(J : ℤ)) J, lpSym j ξ) * (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ) := by
    intro J
    rw [← integral_finsetSum _ fun j _ => integrable_lpSym_mul f g _ (continuous_lpSym j)
      (norm_lpSym_le j)]
    simp only [Finset.sum_mul]
  simp_rw [hsum]
  refine tendsto_integral_of_dominated_convergence (fun ξ => 2 * ‖𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ‖)
    (fun J => ?_) (hi.norm.const_mul _) (fun J => Eventually.of_forall fun ξ => ?_) ?_
  · exact ((continuous_finsetSum _ fun j _ => continuous_lpSym j).aestronglyMeasurable).mul
      hi.aestronglyMeasurable
  · rw [norm_mul]
    gcongr
    have := norm_dySum_le (mikhlinSymbol_one (m := m) 0) (Finset.Icc (-(J : ℤ)) J) 1
      (fun _ => by simp) ξ
    simpa [lpSym] using this
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have h := (tendsto_lpPsiC_partial hξ).mul_const (𝓕 (⇑f) ξ * 𝓕⁻ (⇑g) ξ)
    rw [one_mul] at h
    refine h.congr fun J => ?_
    simp only [lpSym, dySymbol, mul_one]

lemma norm_lpDeltaT_sq_le (j : ℤ) (g : E → ℂ) (x : E) :
    ‖lpDeltaT j g x‖ ^ 2 ≤ 3 * ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ‖lpDelta l g x‖ ^ 2 := by
  calc ‖lpDeltaT j g x‖ ^ 2
      ≤ (∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ‖lpDelta l g x‖) ^ 2 := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (({j - 1, j, j + 1} : Finset ℤ).card : ℝ)
          * ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ‖lpDelta l g x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 3 * ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ‖lpDelta l g x‖ ^ 2 := by
        gcongr
        exact_mod_cast Finset.card_le_three

lemma sum_fattened_le (J : ℕ) (a : ℤ → ℝ) (ha : ∀ l, 0 ≤ a l) :
    ∑ j ∈ Finset.Icc (-(J : ℤ)) J, ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), a l
      ≤ 3 * ∑ l ∈ Finset.Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ), a l := by
  set S := Finset.Icc (-(J : ℤ)) J with hS
  set S' := Finset.Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ) with hS'
  have hshift : ∀ k : ℤ, -1 ≤ k → k ≤ 1 → ∑ j ∈ S, a (j + k) ≤ ∑ l ∈ S', a l := by
    intro k hk1 hk2
    rw [← Finset.sum_image (f := a) (g := fun j => j + k) (fun x _ y _ h => by simpa using h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => ha l)
    intro l hl
    simp only [Finset.mem_image, Finset.mem_Icc, hS] at hl
    obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hl
    simp only [hS', Finset.mem_Icc]
    push_cast
    constructor <;> omega
  have hT : ∀ j : ℤ, ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), a l
      = a (j + -1) + a (j + 0) + a (j + 1) := by
    intro j
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton,
      add_zero, ← sub_eq_add_neg, add_assoc]
  calc ∑ j ∈ S, ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), a l
      = ∑ j ∈ S, a (j + -1) + ∑ j ∈ S, a (j + 0) + ∑ j ∈ S, a (j + 1) := by
        simp_rw [hT, Finset.sum_add_distrib]
    _ ≤ ∑ l ∈ S', a l + ∑ l ∈ S', a l + ∑ l ∈ S', a l := by
        gcongr
        · exact hshift _ le_rfl (by norm_num)
        · exact hshift _ (by norm_num) (by norm_num)
        · exact hshift _ (by norm_num) le_rfl
    _ = 3 * ∑ l ∈ S', a l := by ring

lemma enorm_sum_mul_le {ι : Type*} (S : Finset ι) (u v : ι → ℂ) :
    ‖∑ j ∈ S, u j * v j‖ₑ ≤ (∑ j ∈ S, ‖u j‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∑ j ∈ S, ‖v j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 := ofReal_sqrt_sum_rpow S u one_pos
  have h2 := ofReal_sqrt_sum_rpow S v one_pos
  rw [Real.rpow_one] at h1 h2
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl, ← h1, ← h2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖∑ j ∈ S, u j * v j‖ ≤ ∑ j ∈ S, ‖u j‖ * ‖v j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
    _ ≤ Real.sqrt (∑ j ∈ S, ‖u j‖ ^ 2) * Real.sqrt (∑ j ∈ S, ‖v j‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **The `ℓ²`–Hölder bound on finitely many bands**:
`|Σ_{|j| ≤ J} ∫ Δ_j f Δ̃_j g| ≤ ‖S f‖_p (3^q C_q ∫ |g|^q)^{1/q}`. -/
theorem enorm_sum_integral_lpDelta_le (hm : 1 ≤ m) {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : 𝓢(E, ℂ)) (J : ℕ) :
    ‖∑ j ∈ Finset.Icc (-(J : ℤ)) J, ∫ x, lpDelta j f x * lpDeltaT j g x‖ₑ
      ≤ (∫⁻ x, lpSquare f x ^ p) ^ (1 / p)
        * (ENNReal.ofReal (3 ^ q * lpSquareConst m 2 (mikhlinSmoothConst m) q)
          * ∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) := by
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  set S := Finset.Icc (-(J : ℤ)) J with hS
  set S' := Finset.Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ) with hS'
  have hT : ∀ j, MemLp (lpDeltaT j g) 2 volume := fun j =>
    memLp_finsetSum _ fun l _ => memLp_lpDelta_schwartz g l 2
  have hint : ∀ j ∈ S, Integrable (fun x => lpDelta j f x * lpDeltaT j g x) volume := fun j _ =>
    (memLp_lpDelta_schwartz f j 2).integrable_mul (hT j)
  set A : E → ℝ≥0∞ := fun x => (∑ j ∈ S, ‖lpDelta j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) with hA
  set B : E → ℝ≥0∞ := fun x => (∑ j ∈ S, ‖lpDeltaT j g x‖ₑ ^ 2) ^ (1 / 2 : ℝ) with hB
  have hAm : AEMeasurable A volume :=
    (Finset.aemeasurable_fun_sum _ fun j _ =>
      ((continuous_lpDelta_schwartz f j).aestronglyMeasurable.eNorm.pow_const 2)).pow_const _
  have hBm : AEMeasurable B volume :=
    (Finset.aemeasurable_fun_sum _ fun j _ => ((hT j).aestronglyMeasurable.eNorm.pow_const 2)).pow_const _
  have hA_le : ∫⁻ x, A x ^ p ≤ ∫⁻ x, lpSquare f x ^ p := by
    refine lintegral_mono fun x => ?_
    simp only [hA, lpSquare]
    gcongr
    exact sum_le_tsum _
  have hB_le : ∫⁻ x, B x ^ q ≤ ENNReal.ofReal (3 ^ q * lpSquareConst m 2 (mikhlinSmoothConst m) q)
      * ∫⁻ x, ‖g x‖ₑ ^ q := by
    have hgq : MemLp (⇑g) (ENNReal.ofReal q) volume := g.memLp _ _
    have hsq := lp_square_le_finset hm S' (hpq.symm.lt) hgq
    have hpt : ∀ x, B x ^ q ≤ ENNReal.ofReal (3 ^ q)
        * ENNReal.ofReal (Real.sqrt (∑ l ∈ S', ‖lpDelta l g x‖ ^ 2) ^ q) := by
      intro x
      have e1 : B x ^ q = ENNReal.ofReal (Real.sqrt (∑ j ∈ S, ‖lpDeltaT j g x‖ ^ 2) ^ q) := by
        rw [ofReal_sqrt_sum_rpow _ _ hq0, hB, ← ENNReal.rpow_mul]; congr 1; ring
      rw [e1, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum : ∑ j ∈ S, ‖lpDeltaT j g x‖ ^ 2 ≤ 9 * ∑ l ∈ S', ‖lpDelta l g x‖ ^ 2 := by
        calc ∑ j ∈ S, ‖lpDeltaT j g x‖ ^ 2
            ≤ ∑ j ∈ S, 3 * ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ‖lpDelta l g x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => norm_lpDeltaT_sq_le j g x
          _ = 3 * ∑ j ∈ S, ∑ l ∈ ({j - 1, j, j + 1} : Finset ℤ), ‖lpDelta l g x‖ ^ 2 := by
              rw [Finset.mul_sum]
          _ ≤ 3 * (3 * ∑ l ∈ S', ‖lpDelta l g x‖ ^ 2) := by
              gcongr; exact sum_fattened_le J _ fun l => by positivity
          _ = 9 * ∑ l ∈ S', ‖lpDelta l g x‖ ^ 2 := by ring
      have h0 : 0 ≤ ∑ l ∈ S', ‖lpDelta l g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      calc Real.sqrt (∑ j ∈ S, ‖lpDeltaT j g x‖ ^ 2) ^ q
          ≤ Real.sqrt (9 * ∑ l ∈ S', ‖lpDelta l g x‖ ^ 2) ^ q := by gcongr
        _ = 3 ^ q * Real.sqrt (∑ l ∈ S', ‖lpDelta l g x‖ ^ 2) ^ q := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
    calc ∫⁻ x, B x ^ q
        ≤ ∫⁻ x, ENNReal.ofReal (3 ^ q)
            * ENNReal.ofReal (Real.sqrt (∑ l ∈ S', ‖lpDelta l g x‖ ^ 2) ^ q) := lintegral_mono hpt
      _ = ENNReal.ofReal (3 ^ q)
            * ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ l ∈ S', ‖lpDelta l g x‖ ^ 2) ^ q) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 ^ q) * (ENNReal.ofReal (lpSquareConst m 2 (mikhlinSmoothConst m) q)
            * ∫⁻ x, ‖g x‖ₑ ^ q) := by gcongr
      _ = ENNReal.ofReal (3 ^ q * lpSquareConst m 2 (mikhlinSmoothConst m) q)
            * ∫⁻ x, ‖g x‖ₑ ^ q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  calc ‖∑ j ∈ S, ∫ x, lpDelta j f x * lpDeltaT j g x‖ₑ
      = ‖∫ x, ∑ j ∈ S, lpDelta j f x * lpDeltaT j g x‖ₑ := by rw [integral_finsetSum _ hint]
    _ ≤ ∫⁻ x, ‖∑ j ∈ S, lpDelta j f x * lpDeltaT j g x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, (A * B) x := lintegral_mono fun x => enorm_sum_mul_le S _ _
    _ ≤ (∫⁻ x, A x ^ p) ^ (1 / p) * (∫⁻ x, B x ^ q) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hAm hBm
    _ ≤ (∫⁻ x, lpSquare f x ^ p) ^ (1 / p)
          * (ENNReal.ofReal (3 ^ q * lpSquareConst m 2 (mikhlinSmoothConst m) q)
            * ∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) := by
        gcongr

/-- **Duality against Schwartz functions**: `|∫ f g| ≤ ‖S f‖_p (3^q C_q ∫ |g|^q)^{1/q}` (limit of
`enorm_sum_integral_lpDelta_le` along the reproducing formula). -/
theorem enorm_integral_mul_le_lpSquare (hm : 1 ≤ m) {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : 𝓢(E, ℂ)) :
    ‖∫ x, f x * g x‖ₑ ≤ (∫⁻ x, lpSquare f x ^ p) ^ (1 / p)
        * (ENNReal.ofReal (3 ^ q * lpSquareConst m 2 (mikhlinSmoothConst m) q)
          * ∫⁻ x, ‖g x‖ₑ ^ q) ^ (1 / q) :=
  le_of_tendsto' ((continuous_eNorm.tendsto _).comp (tendsto_sum_integral_lpDelta hm f g))
    fun J => enorm_sum_integral_lpDelta_le hm hpq f g J

/-- The lower Littlewood–Paley constant `(3^q C_q)^{1/q}`, `q = p/(p − 1)`. -/
def lpLowerConst (m : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (3 ^ (p / (p - 1)) * lpSquareConst m 2 (mikhlinSmoothConst m) (p / (p - 1)))
    ^ (1 / (p / (p - 1)))

/-- **The reverse Littlewood–Paley inequality** `‖f‖_p ≤ C(m, p) ‖S f‖_p` for Schwartz `f` and
`1 < p < ∞` (`L²`-polarization `Σ_j ∫ Δ_j f Δ̃_j g = ∫ f g` with the fattened partition, Hölder in
`ℓ²` and in `x`, the upper bound at the dual exponent, and norming by simple functions). -/
theorem eLpNorm_le_lpSquare (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (⇑f) (ENNReal.ofReal p) volume
      ≤ lpLowerConst m p * (∫⁻ x, lpSquare f x ^ p) ^ (1 / p) := by
  set q := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 := hpq.symm.pos
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := holderConjugate_ennreal_ofReal hpq
  set K := lpLowerConst m p * (∫⁻ x, lpSquare f x ^ p) ^ (1 / p) with hK
  have hqne0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqreal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hS : ∀ g : 𝓢(E, ℂ), ‖∫ x, f x * g x‖ₑ ≤ K * eLpNorm (⇑g) (ENNReal.ofReal q) volume := by
    intro g
    refine (enorm_integral_mul_le_lpSquare hm hpq f g).trans (le_of_eq ?_)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 hqtop g.continuous.aestronglyMeasurable, hqreal,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hK, lpLowerConst]
    ring
  refine eLpNorm_le_of_forall_simpleFunc (q' := ENNReal.ofReal q) f.continuous.aestronglyMeasurable
    fun g hg _ => ?_
  have hgq : MemLp (⇑g) (ENNReal.ofReal q) volume := eLpNorm_simpleFunc_lt_top hg _
  have hfp : MemLp (⇑f) (ENNReal.ofReal p) volume := f.memLp _ _
  by_cases hg0 : eLpNorm (⇑g) (ENNReal.ofReal q) volume = 0
  · have hz : (⇑g : E → ℂ) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hqne0).1 hg0
    have : ∫ x, f x * g x = 0 := by
      have h' : (fun x => f x * g x) =ᵐ[volume] fun _ => (0 : ℂ) := hz.mono fun x hx => by
        simp only [Pi.zero_apply] at hx; simp [hx]
      rw [integral_congr_ae h', integral_zero]
    rw [this, eNorm_zero]; exact zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
  have hKfin : K ≠ ⊤ := by
    intro h; rw [h, ENNReal.top_mul hg0] at hb; exact lt_irrefl _ hb
  have hffin : eLpNorm (⇑f) (ENNReal.ofReal p) volume ≠ ⊤ := hfp.eLpNorm_ne_top
  set L := (K + eLpNorm (⇑f) (ENNReal.ofReal p) volume).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  set δ : ℝ := ε / (L + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hpq.symm.lt.le
  obtain ⟨g₀, hg1, hg2, hg3⟩ := hgq.exist_eLpNorm_sub_le hqtop hq1 hδ0
  set g' : 𝓢(E, ℂ) := hg1.toSchwartzMap hg2 with hg'
  have hgc : (⇑g' : E → ℂ) = g₀ := rfl
  rw [← hgc] at hg3
  have hdiff : MemLp ((⇑g : E → ℂ) - ⇑g') (ENNReal.ofReal q) volume := hgq.sub (g'.memLp _ _)
  have hsplit : ∫ x, f x * g x = (∫ x, f x * g' x) + ∫ x, f x * ((⇑g : E → ℂ) - ⇑g') x := by
    have h1 : Integrable (fun x => f x * g' x) volume :=
      hfp.integrable_mul (g'.memLp (ENNReal.ofReal q) volume)
    have h2 : Integrable (fun x => f x * ((⇑g : E → ℂ) - ⇑g') x) volume := hfp.integrable_mul hdiff
    rw [← integral_add h1 h2]
    congr 1; funext x; simp [mul_sub]
  have hg'le : eLpNorm (⇑g') (ENNReal.ofReal q) volume
      ≤ eLpNorm (⇑g) (ENNReal.ofReal q) volume + ENNReal.ofReal δ := by
    have e : (⇑g' : E → ℂ) = ⇑g - (⇑g - ⇑g') := by abel
    rw [e]
    exact (eLpNorm_sub_le hq1).trans (by gcongr)
  calc ‖∫ x, f x * g x‖ₑ
      ≤ ‖(∫ x, f x * g' x)‖ₑ + ‖∫ x, f x * ((⇑g : E → ℂ) - ⇑g') x‖ₑ := by
        rw [hsplit]; exact eNorm_add_le _ _
    _ ≤ K * eLpNorm (⇑g') (ENNReal.ofReal q) volume
          + eLpNorm (⇑f) (ENNReal.ofReal p) volume
            * eLpNorm ((⇑g : E → ℂ) - ⇑g') (ENNReal.ofReal q) volume := by
        gcongr
        · exact hS g'
        · exact enorm_integral_mul_le hfp.aestronglyMeasurable hdiff.aestronglyMeasurable
    _ ≤ K * (eLpNorm (⇑g) (ENNReal.ofReal q) volume + ENNReal.ofReal δ)
          + eLpNorm (⇑f) (ENNReal.ofReal p) volume * ENNReal.ofReal δ := by gcongr
    _ = K * eLpNorm (⇑g) (ENNReal.ofReal q) volume
          + (K + eLpNorm (⇑f) (ENNReal.ofReal p) volume) * ENNReal.ofReal δ := by ring
    _ ≤ K * eLpNorm (⇑g) (ENNReal.ofReal q) volume + ε := by
        gcongr
        rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hKfin, hffin⟩), ← hL,
          ← ENNReal.ofReal_mul hL0, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
          ENNReal.coe_toReal, hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **The two-sided Littlewood–Paley inequality** (`littlewood_paley_square_equiv`): for
`1 < p < ∞` and Schwartz `f`, the square function `S f = (Σ_{j ∈ ℤ} |ψ(2^{-j}D) f|²)^{1/2}`
satisfies `∫ (S f)^p ≤ C₁(m, p) ∫ |f|^p` and `‖f‖_p ≤ C₂(m, p) ‖S f‖_p`. -/
theorem littlewood_paley_square_equiv (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    ∫⁻ x, lpSquare f x ^ p
        ≤ ENNReal.ofReal (lpSquareConst m 2 (mikhlinSmoothConst m) p) * ∫⁻ x, ‖f x‖ₑ ^ p ∧
      eLpNorm (⇑f) (ENNReal.ofReal p) volume
        ≤ lpLowerConst m p * (∫⁻ x, lpSquare f x ^ p) ^ (1 / p) :=
  ⟨lintegral_lpSquare_le hm hp (f.memLp _ _), eLpNorm_le_lpSquare hm hp f⟩

end LittlewoodPaley

end VacuumTransport
