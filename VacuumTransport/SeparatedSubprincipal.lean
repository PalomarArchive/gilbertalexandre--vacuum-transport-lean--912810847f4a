module

public import VacuumTransport.LocalizationAndCutoffs
public import VacuumTransport.TorusWard

/-!
# The normalized principal equation, cap interpolation and the separated/subprincipal symbols
(Sections 4–5)

The exponent algebra, the order of limits and the symbol calculus of Sections 4 and 5 of the paper.

* **Prop. M12** (`m12_interpolation_exponent`, `holder_interp_step`, `M12_tendsto_zero`): for
  `3 < p < 6`, `θ = p/3 − 1 ∈ (0, 1)` with `1/3 = θ/(p/2) + (1 − θ)/p`; the three pieces
  `X₀ = O(2^{j₀} ‖w_i‖₃)`, `X₁ = O(2^{-j₀ min(1, θ)})`, `X₂ = O(‖B_i‖_∞)` force
  `‖P_b(D̂) u_i‖₃ → 0` (`i → ∞` at fixed `j₀`, then `j₀ → ∞`).
* **Lemma tri** (`shell_exponent`, `shell_term_summable`): with `ϰ = ⌊m/2⌋ + 1` and
  `N₀ = 2m + 2ϰ + 1`, the shell exponent is `2m − 1 + 2ϰ − N₀ = −2`, and the shell series converges.
* **Prop. M13** (`capTheta_spec`, `cap_count_power`, `cap_interpolation_bound`): for `q > 3`,
  `θ = q/(3(q − 2)) ∈ (0, 1)`, `1/3 = (1 − θ)/2 + θ/q`, `((N^{1/q})^θ)³ = N^{1/(q−2)}`, and the
  Riesz–Thorin output gives `Σ_γ ‖T_γ f‖₃³ ≤ C δ^{−(m−1)/(q−2)} ‖f‖₃³`.
* **Direction transfer** (`direction_transfer`, `(553)`): `|\widehat{ν+λ} − \hat ν| ≤ 2|λ|/|ν|`
  when `|λ| ≤ |ν|/2`, in every real normed space (in particular `EuclideanSpace ℝ (Fin m)`).
* **`(M14)`–`(M15)`** (`sep_symbol_quotient`, `Vhat_g_zero_left`, `Vhat_separated_quotient`,
  `separated_symbol_limit`): on the sector `ξ₁ = λ, ξ₂ = ν, ξ₃ = −(ν + λ)`,
  `Σ a₁(ξ_j)/|λ| = a₁(e) − Da₁(n)e + O(ρ)` and `V̂_b/(|ν||ν + λ|) = d_bP_b(n)[U₁] + O(ρ)`, so the
  product is `Ψ(e, n) + O(ρ)` with `Ψ = (a₁(e) − Da₁(n)e) d_bP_b(n)[U₁](U₂, U₃)`.
* **Prop. M21** (`Pform_g_add`, `M21_zeroth_order_cancel`, `M21_expansion`): the exact quadratic
  expansion of `P_b(ν + λ)`, the cancellation of `P_b(ν) r₁(ν)` for odd `r₁`, and the leading
  symbol `½ (e·∂_ξP_b(n) r(n) − P_b(n) e·∂_ξ r₁(n)) + O(|λ|/|ν|)`.

Norms on covectors are those of `Cov m = Fin m → ℝ` (sup norm); the analytic lemmas are stated for an
arbitrary finite-dimensional real normed space, so the `O(ρ)` statements hold for every norm. The
Fourier transforms, Mikhlin multipliers, Riesz–Thorin and Hölder interpolation are not formalized:
their outputs enter as hypotheses of the limit theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology Set Metric Finset
open scoped ContDiff

noncomputable section

namespace VacuumTransport

/-! ### Prop. M12: the normalized principal equation -/

/-- **The Hölder interpolation exponent of Prop. M12**: for `3 < p < 6`, `θ = p/3 − 1 ∈ (0, 1)` and
`1/3 = θ/(p/2) + (1 − θ)/p`. -/
theorem m12_interpolation_exponent {p : ℝ} (hp3 : 3 < p) (hp6 : p < 6) :
    0 < p / 3 - 1 ∧ p / 3 - 1 < 1 ∧ 1 / 3 = (p / 3 - 1) / (p / 2) + (1 - (p / 3 - 1)) / p := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hp : p ≠ 0 := by linarith
  field_simp; ring

/-- **One step of Hölder interpolation**: if `x ≤ a^θ b^{1−θ}` with `a ≤ A t` and `b ≤ B`, then
`x ≤ A^θ B^{1−θ} t^θ` (here `a = ‖X₁‖_{p/2}`, `b = ‖X₁‖_p`, `t = 2^{-j₀}`). -/
theorem holder_interp_step {θ a b x t A B : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hA : 0 ≤ A) (hx : x ≤ a ^ θ * b ^ (1 - θ)) (hat : a ≤ A * t)
    (hbB : b ≤ B) : x ≤ A ^ θ * B ^ (1 - θ) * t ^ θ := by
  have h1 : a ^ θ ≤ (A * t) ^ θ := Real.rpow_le_rpow ha hat hθ0
  have h2 : b ^ (1 - θ) ≤ B ^ (1 - θ) := Real.rpow_le_rpow hb hbB (by linarith)
  calc x ≤ a ^ θ * b ^ (1 - θ) := hx
    _ ≤ (A * t) ^ θ * B ^ (1 - θ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hb _) (Real.rpow_nonneg (by positivity) _)
    _ = A ^ θ * B ^ (1 - θ) * t ^ θ := by rw [Real.mul_rpow hA ht]; ring

/-- **Prop. M12**: the three-piece decomposition `P_b(D̂)u = X₀ + X₁ + X₂` at the lowpass
`S_{j₀}`, with `‖X₀‖₃ ≤ C 2^{j₀} ‖w_i‖₃`, `‖X₂‖₃ ≤ C ‖B_i‖_∞` and
`‖X₁‖₃ ≤ C (2^{-j₀})^{min(1, p/3 − 1)}` (Hölder interpolation for `p < 6`, the direct bound for
`p ≥ 6`), forces `‖P_b(D̂)u_i‖₃ → 0`: let `i → ∞` at fixed `j₀`, then `j₀ → ∞`. -/
theorem M12_tendsto_zero {p : ℝ} (hp : 3 < p) {N w B : ℕ → ℝ} {X₀ X₁ X₂ : ℕ → ℕ → ℝ} {C : ℝ}
    (hN : ∀ i, 0 ≤ N i) (hsplit : ∀ j₀ i, N i ≤ X₀ j₀ i + X₁ j₀ i + X₂ j₀ i)
    (h₀ : ∀ j₀ i, X₀ j₀ i ≤ C * 2 ^ j₀ * w i) (hw : Tendsto w atTop (𝓝 0))
    (h₂ : ∀ j₀ i, X₂ j₀ i ≤ C * B i) (hB : Tendsto B atTop (𝓝 0))
    (h₁ : ∀ j₀ i, X₁ j₀ i ≤ C * ((1 / 2 : ℝ) ^ j₀) ^ min 1 (p / 3 - 1)) :
    Tendsto N atTop (𝓝 0) := by
  set α := min 1 (p / 3 - 1) with hα_def
  have hα : 0 < α := lt_min one_pos (by linarith)
  refine tendsto_zero_of_eventually_abs_le fun ε hε => ?_
  obtain ⟨δ, hδ0, -, hδ⟩ := exists_small_rpow hα C (ε / 3) (by linarith)
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
  have hX1 : ∀ i, X₁ j₀ i ≤ ε / 3 := fun i => by
    refine (h₁ j₀ i).trans ?_
    calc C * ((1 / 2 : ℝ) ^ j₀) ^ α ≤ |C| * ((1 / 2 : ℝ) ^ j₀) ^ α :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by positivity) _)
      _ ≤ |C| * δ ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hj₀.le hα.le) (abs_nonneg C)
      _ ≤ ε / 3 := hδ
  have hw' : Tendsto (fun i => C * 2 ^ j₀ * w i) atTop (𝓝 0) := by
    simpa using hw.const_mul (C * 2 ^ j₀)
  have hB' : Tendsto (fun i => C * B i) atTop (𝓝 0) := by simpa using hB.const_mul C
  filter_upwards [eventually_abs_le_of_tendsto_zero hw' (by linarith : (0 : ℝ) < ε / 3),
    eventually_abs_le_of_tendsto_zero hB' (by linarith : (0 : ℝ) < ε / 3)] with i h1 h2
  rw [abs_of_nonneg (hN i)]
  have := hsplit j₀ i; have := h₀ j₀ i; have := h₂ j₀ i; have := hX1 i
  linarith [le_abs_self (C * 2 ^ j₀ * w i), le_abs_self (C * B i)]

/-! ### Lemma tri: the shell count -/

/-- The number of derivatives in Mikhlin's theorem, `ϰ = ⌊m/2⌋ + 1`. -/
def kappaMikhlin (m : ℕ) : ℕ := m / 2 + 1

/-- The Fourier-coefficient decay order `N₀ = 2m + 2ϰ + 1` of Lemma tri. -/
def Nzero (m : ℕ) : ℕ := 2 * m + 2 * kappaMikhlin m + 1

/-- **The shell exponent of Lemma tri (`line 508`)**: `2m − 1 + 2ϰ − N₀ = −2`. -/
theorem shell_exponent (m : ℕ) :
    (2 * (m : ℤ) - 1 + 2 * (kappaMikhlin m : ℤ)) - (Nzero m : ℤ) = -2 := by
  simp only [Nzero]; push_cast; ring

/-- The `ℓ^∞`-shell `‖n‖_∞ = ϖ` contributes `(1 + ϖ)^{2m−1} (1 + ϖ)^{2ϰ} (1 + ϖ)^{−N₀} = (1+ϖ)^{−2}`. -/
theorem shell_term (m w : ℕ) :
    (1 + (w : ℝ)) ^ (2 * (m : ℤ) - 1) * (1 + (w : ℝ)) ^ (2 * (kappaMikhlin m : ℤ))
      * (1 + (w : ℝ)) ^ (-(Nzero m : ℤ)) = (1 + (w : ℝ)) ^ (-2 : ℤ) := by
  have hne : (1 + (w : ℝ)) ≠ 0 := by positivity
  rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← shell_exponent m]
  ring_nf

/-- `Σ_ϖ (1 + ϖ)^{−2} < ∞`. -/
theorem shell_summable : Summable (fun w : ℕ => (1 + (w : ℝ)) ^ (-2 : ℤ)) := by
  have h := (summable_nat_add_iff 1).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two)
  refine h.congr fun w => ?_
  push_cast
  rw [zpow_neg, zpow_two, one_div, sq, add_comm]

/-- **The shell series of Lemma tri converges.** -/
theorem shell_term_summable (m : ℕ) :
    Summable (fun w : ℕ => (1 + (w : ℝ)) ^ (2 * (m : ℤ) - 1)
      * (1 + (w : ℝ)) ^ (2 * (kappaMikhlin m : ℤ)) * (1 + (w : ℝ)) ^ (-(Nzero m : ℤ))) := by
  simpa only [shell_term] using shell_summable

/-! ### Prop. M13: cap interpolation -/

/-- The Riesz–Thorin parameter `θ = q/(3(q − 2))` of Prop. M13. -/
def capTheta (q : ℝ) : ℝ := q / (3 * (q - 2))

/-- **The exponents of Prop. M13**: for `q > 3`, `θ ∈ (0, 1)`, `1/3 = (1 − θ)/2 + θ/q` and
`3θ/q = 1/(q − 2)`. -/
theorem capTheta_spec {q : ℝ} (hq : 3 < q) :
    0 < capTheta q ∧ capTheta q < 1 ∧ 1 / 3 = (1 - capTheta q) / 2 + capTheta q / q ∧
      3 * capTheta q / q = 1 / (q - 2) := by
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨div_pos hq0 (by positivity), ?_, ?_, ?_⟩
  · rw [capTheta, div_lt_one (by positivity)]; linarith
  · unfold capTheta; field_simp; ring
  · unfold capTheta; field_simp

/-- `((N^{1/q})^θ)³ = N^{1/(q−2)}`. -/
theorem cap_count_power {q N : ℝ} (hq : 3 < q) (hN : 0 ≤ N) :
    ((N ^ (1 / q)) ^ capTheta q) ^ 3 = N ^ (1 / (q - 2)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN, ← Real.rpow_mul hN, ← (capTheta_spec hq).2.2.2]
  congr 1
  have : q ≠ 0 := by linarith
  push_cast
  field_simp

/-- **Prop. M13 (`eq:M13`)**: if the operator `𝒯 f = (χ_γ(D̂) f)_γ` has `L²` bound `C₂` and
`L^q` bound `C_q N_δ^{1/q}`, the cubed Riesz–Thorin output gives
`Σ_γ ‖χ_γ(D̂) f‖₃³ ≤ C₂^{3(1−θ)} C_q^{3θ} N_δ^{1/(q−2)} ‖f‖₃³`, and `N_δ ≤ C_m δ^{−(m−1)}` turns it
into `C δ^{−(m−1)/(q−2)} ‖f‖₃³`. -/
theorem cap_interpolation_bound {m : ℕ} {q S F N C₂ Cq Cm δ : ℝ} (hq : 3 < q) (hF : 0 ≤ F)
    (hN : 0 ≤ N) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq) (hCm : 0 ≤ Cm) (hδ : 0 < δ)
    (hRT : S ≤ (C₂ ^ (1 - capTheta q) * (Cq * N ^ (1 / q)) ^ capTheta q) ^ 3 * F)
    (hcount : N ≤ Cm * δ ^ (-((m : ℝ) - 1))) :
    S ≤ C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q) * N ^ (1 / (q - 2)) * F ∧
      S ≤ C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q) * Cm ^ (1 / (q - 2))
        * δ ^ (-((m : ℝ) - 1) / (q - 2)) * F := by
  have hq2 : 0 < q - 2 := by linarith
  have hpow : ∀ (x y : ℝ), 0 ≤ x → (x ^ y) ^ 3 = x ^ (3 * y) := fun x y hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf
  have hcube : (C₂ ^ (1 - capTheta q) * (Cq * N ^ (1 / q)) ^ capTheta q) ^ 3
      = C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q) * N ^ (1 / (q - 2)) := by
    rw [mul_pow, Real.mul_rpow hCq (Real.rpow_nonneg hN _), mul_pow, hpow C₂ _ hC₂,
      hpow Cq _ hCq, cap_count_power hq hN]
    ring
  have h1 : S ≤ C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q) * N ^ (1 / (q - 2)) * F := by
    rwa [hcube] at hRT
  refine ⟨h1, h1.trans ?_⟩
  have hK : 0 ≤ C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q) :=
    mul_nonneg (Real.rpow_nonneg hC₂ _) (Real.rpow_nonneg hCq _)
  have hNle : N ^ (1 / (q - 2)) ≤ Cm ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2)) := by
    calc N ^ (1 / (q - 2)) ≤ (Cm * δ ^ (-((m : ℝ) - 1))) ^ (1 / (q - 2)) :=
          Real.rpow_le_rpow hN hcount (by positivity)
      _ = Cm ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2)) := by
          rw [Real.mul_rpow hCm (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
          congr 2; ring
  calc C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q) * N ^ (1 / (q - 2)) * F
      ≤ C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q)
          * (Cm ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2))) * F := by gcongr
    _ = _ := by ring

/-! ### Direction transfer `(553)` -/

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Direction transfer (`(553)`, Lemma caploc(2), Lemma transfer)**: if `|λ| ≤ |ν|/2` then
`|\widehat{ν + λ} − \hat ν| ≤ 2|λ|/|ν|`, in any real normed space. -/
theorem direction_transfer {ν l : E} (hν : 0 < ‖ν‖) (hl : ‖l‖ ≤ ‖ν‖ / 2) :
    ‖‖ν + l‖⁻¹ • (ν + l) - ‖ν‖⁻¹ • ν‖ ≤ 2 * ‖l‖ / ‖ν‖ := by
  set N := ‖ν‖
  set s := ‖ν + l‖
  have hdiff : |N - s| ≤ ‖l‖ := by
    have := abs_norm_sub_norm_le ν (ν + l)
    rwa [show ν - (ν + l) = -l by abel, norm_neg] at this
  have hs : N / 2 ≤ s := by
    have := (abs_le.mp hdiff).2; linarith
  have hs0 : 0 < s := by linarith
  have e : s⁻¹ • (ν + l) - N⁻¹ • ν = (s⁻¹ - N⁻¹) • (ν + l) + N⁻¹ • l := by
    simp only [sub_smul, smul_add]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν)]
  have h1 : |s⁻¹ - N⁻¹| * s = |N - s| / N := by
    rw [show s⁻¹ - N⁻¹ = (N - s) / (s * N) by field_simp, abs_div,
      abs_of_pos (mul_pos hs0 hν)]
    field_simp
  rw [h1]
  calc |N - s| / N + N⁻¹ * ‖l‖ ≤ ‖l‖ / N + ‖l‖ / N := by
        rw [inv_mul_eq_div]; gcongr
    _ = 2 * ‖l‖ / N := by ring

/-- The direction transfer in `EuclideanSpace ℝ (Fin m)`, the setting of the paper. -/
theorem direction_transfer_euclidean {m : ℕ} {ν l : EuclideanSpace ℝ (Fin m)} (hν : 0 < ‖ν‖)
    (hl : ‖l‖ ≤ (1 / 2) * ‖ν‖) :
    ‖‖ν + l‖⁻¹ • (ν + l) - ‖ν‖⁻¹ • ν‖ ≤ 2 * ‖l‖ / ‖ν‖ :=
  direction_transfer hν (by linarith)

/-- **The dyadic form of `(553)`**: with `|λ| ≤ 2^{k−K+1}`, `|ν| ≥ 2^{k−1}` and `K ≥ 3`, the high
direction moves by at most `2^{3−K}`. -/
theorem direction_transfer_dyadic {ν l : E} {k K : ℤ} (hK : 3 ≤ K)
    (hl : ‖l‖ ≤ (2 : ℝ) ^ (k - K + 1)) (hν : (2 : ℝ) ^ (k - 1) ≤ ‖ν‖) :
    ‖‖ν + l‖⁻¹ • (ν + l) - ‖ν‖⁻¹ • ν‖ ≤ (2 : ℝ) ^ (3 - K) := by
  have h2 : (0 : ℝ) < 2 ^ (k - 1) := zpow_pos two_pos _
  have hν0 : 0 < ‖ν‖ := lt_of_lt_of_le h2 hν
  have hpow : (2 : ℝ) ^ (k - K + 1) * 2 ≤ 2 ^ (k - 1) := by
    rw [← zpow_add_one₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have hl2 : ‖l‖ ≤ ‖ν‖ / 2 := by linarith
  refine (direction_transfer hν0 hl2).trans ?_
  rw [div_le_iff₀ hν0]
  have e : (2 : ℝ) ^ (3 - K) * 2 ^ (k - 1) = 2 * 2 ^ (k - K + 1) := by
    rw [← zpow_add₀ two_ne_zero, ← zpow_one_add₀ two_ne_zero]; ring_nf
  have h3 : (2 : ℝ) ^ (3 - K) * 2 ^ (k - 1) ≤ 2 ^ (3 - K) * ‖ν‖ :=
    mul_le_mul_of_nonneg_left hν (zpow_pos two_pos _).le
  linarith

end Direction

/-! ### A uniform Taylor bound near the unit sphere -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed annulus `{1/2 ≤ ‖x‖ ≤ 3/2}`. -/
def annulus (E : Type*) [NormedAddCommGroup E] : Set E := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2}

lemma isCompact_annulus : IsCompact (annulus E) := by
  have h : annulus E = closedBall (0 : E) (3 / 2) ∩ {x | 1 / 2 ≤ ‖x‖} := by
    ext x; simp [annulus, and_comm]
  rw [h]
  exact (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const continuous_norm)

lemma annulus_subset_ne : annulus E ⊆ {x | x ≠ 0} := by
  intro x hx h; simp only [annulus, Set.mem_ofPred_eq, h, norm_zero] at hx; linarith [hx.1]

lemma closedBall_unit_subset_annulus {n : E} (hn : ‖n‖ = 1) :
    closedBall n (1 / 2) ⊆ annulus E := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  have h1 := norm_sub_norm_le x n
  have h2 := norm_sub_norm_le n x
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- `Df` is Lipschitz on the annulus for `f ∈ C²` off the origin. -/
lemma fderiv_lipschitz_annulus {f : E → ℝ} (hf : ContDiffOn ℝ 2 f {x | x ≠ 0}) :
    ∃ K : NNReal, LipschitzOnWith K (fderiv ℝ f) (annulus E) := by
  have hopen : IsOpen {x : E | x ≠ 0} := isOpen_ne
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) {x | x ≠ 0} := hf.fderiv_of_isOpen hopen (by norm_num)
  have hloc : LocallyLipschitzOn (annulus E) (fderiv ℝ f) := by
    intro x hx
    obtain ⟨K, t, ht, hK⟩ :=
      (hf1.contDiffAt (hopen.mem_nhds (annulus_subset_ne hx))).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  exact hloc.exists_lipschitzOnWith_of_compact isCompact_annulus

/-- **Uniform second-order Taylor bound near the unit sphere**: a function `C²` away from the
origin satisfies `|f(n + v) − f(n) − Df(n)v| ≤ M ‖v‖²` for all unit `n` and `‖v‖ ≤ 1/2`. -/
theorem taylor_two_unit {f : E → ℝ} (hf : ContDiffOn ℝ 2 f {x | x ≠ 0}) :
    ∃ M, 0 ≤ M ∧ ∀ n v : E, ‖n‖ = 1 → ‖v‖ ≤ 1 / 2 →
      |f (n + v) - f n - fderiv ℝ f n v| ≤ M * ‖v‖ ^ 2 := by
  have hopen : IsOpen {x : E | x ≠ 0} := isOpen_ne
  obtain ⟨K, hK⟩ := fderiv_lipschitz_annulus hf
  set M : ℝ := (K : ℝ)
  refine ⟨M, K.coe_nonneg, fun n v hn hv => ?_⟩
  have hdiff0 : ∀ x ∈ closedBall n (1 / 2), DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by norm_num) x (annulus_subset_ne (closedBall_unit_subset_annulus hn hx))
      |>.differentiableAt (hopen.mem_nhds (annulus_subset_ne
        (closedBall_unit_subset_annulus hn hx))))
  have hn' : n ∈ annulus E := closedBall_unit_subset_annulus hn (mem_closedBall_self (by norm_num))
  have hlip : ∀ x ∈ closedBall n (1 / 2), ‖fderiv ℝ f x - fderiv ℝ f n‖ ≤ M * ‖x - n‖ := by
    intro x hx
    have := hK.dist_le_mul x (closedBall_unit_subset_annulus hn hx) n hn'
    rwa [dist_eq_norm, dist_eq_norm] at this
  set g : E → ℝ := fun x => f x - fderiv ℝ f n (x - n)
  have hgderiv : ∀ x ∈ closedBall n ‖v‖, HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f n) x := by
    intro x hx
    have hx' : x ∈ closedBall n (1 / 2) := closedBall_subset_closedBall hv hx
    have h1 := (hdiff0 x hx').hasFDerivAt
    have h2 : HasFDerivAt (fun y => fderiv ℝ f n (y - n)) (fderiv ℝ f n) x := by
      have h := (fderiv ℝ f n).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const n)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    exact h1.sub h2
  have hbound : ∀ x ∈ closedBall n ‖v‖, ‖fderiv ℝ g x‖ ≤ M * ‖v‖ := by
    intro x hx
    rw [(hgderiv x hx).fderiv]
    refine (hlip x (closedBall_subset_closedBall hv hx)).trans ?_
    rw [mem_closedBall, dist_eq_norm] at hx
    exact mul_le_mul_of_nonneg_left hx K.coe_nonneg
  have hmv := (convex_closedBall n ‖v‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hgderiv x hx).differentiableAt) hbound (mem_closedBall_self (norm_nonneg v))
    (show n + v ∈ closedBall n ‖v‖ by simp)
  have hg : g (n + v) - g n = f (n + v) - f n - fderiv ℝ f n v := by simp [g]; ring
  rw [hg, Real.norm_eq_abs, add_sub_cancel_left] at hmv
  calc |f (n + v) - f n - fderiv ℝ f n v| ≤ M * ‖v‖ * ‖v‖ := hmv
    _ = M * ‖v‖ ^ 2 := by ring

/-- **Bounds on the unit sphere**: `|f(e)| ≤ A` and `|Df(n)e| ≤ A` for unit `e`, `n`. -/
theorem unit_sphere_bounds {f : E → ℝ} (hf : ContDiffOn ℝ 2 f {x | x ≠ 0}) :
    ∃ A, 0 ≤ A ∧ ∀ n e : E, ‖n‖ = 1 → ‖e‖ = 1 → |f e| ≤ A ∧ |fderiv ℝ f n e| ≤ A := by
  obtain ⟨A₀, hA₀⟩ := isCompact_annulus.exists_bound_of_continuousOn
    ((hf.continuousOn).mono (annulus_subset_ne (E := E)))
  obtain ⟨K, hK⟩ := fderiv_lipschitz_annulus hf
  have hunit : ∀ e : E, ‖e‖ = 1 → e ∈ annulus E := fun e he => by
    simp only [annulus, Set.mem_ofPred_eq, he]; norm_num
  by_cases hex : ∃ n₀ : E, ‖n₀‖ = 1
  · obtain ⟨n₀, hn₀⟩ := hex
    refine ⟨max A₀ (‖fderiv ℝ f n₀‖ + 2 * K), le_max_of_le_right (by positivity),
      fun n e hn he => ⟨?_, ?_⟩⟩
    · rw [← Real.norm_eq_abs]; exact (hA₀ e (hunit e he)).trans (le_max_left _ _)
    · have hdist : ‖fderiv ℝ f n - fderiv ℝ f n₀‖ ≤ K * ‖n - n₀‖ := by
        have := hK.dist_le_mul n (hunit n hn) n₀ (hunit n₀ hn₀)
        rwa [dist_eq_norm, dist_eq_norm] at this
      have hnn : ‖n - n₀‖ ≤ 2 := (norm_sub_le n n₀).trans (by rw [hn, hn₀]; norm_num)
      have hop : ‖fderiv ℝ f n‖ ≤ ‖fderiv ℝ f n₀‖ + 2 * K := by
        refine (norm_le_norm_add_norm_sub' _ (fderiv ℝ f n₀)).trans ?_
        have := mul_le_mul_of_nonneg_left hnn K.coe_nonneg
        linarith
      calc |fderiv ℝ f n e| = ‖fderiv ℝ f n e‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f n‖ * ‖e‖ := (fderiv ℝ f n).le_opNorm e
        _ = ‖fderiv ℝ f n‖ := by rw [he, mul_one]
        _ ≤ max A₀ (‖fderiv ℝ f n₀‖ + 2 * K) := hop.trans (le_max_right _ _)
  · push Not at hex
    exact ⟨0, le_rfl, fun n _ hn _ => absurd hn (hex n)⟩

end Taylor

/-! ### `(M15)`: the separated symbol quotient -/

section SepSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Oddness cancels `|λ|` before any angular expansion** (`line 641`): for an odd, positively
`1`-homogeneous `a₁ ∈ C²(ℝ^m∖0)`, on `ξ₁ = λ`, `ξ₂ = ν`, `ξ₃ = −(ν + λ)` with `ρ = |λ|/|ν| ≤ 1/2`,
`(a₁(ξ₁) + a₁(ξ₂) + a₁(ξ₃))/|λ| = a₁(e) − Da₁(n)e + O(ρ)`, `e = \hat λ`, `n = \hat ν`. -/
theorem sep_symbol_quotient {a₁ : E → ℝ} (hC2 : ContDiffOn ℝ 2 a₁ {x | x ≠ 0})
    (hodd : ∀ x, a₁ (-x) = -a₁ x) (hhom : ∀ (t : ℝ) (x : E), 0 < t → a₁ (t • x) = t * a₁ x) :
    ∃ C, 0 ≤ C ∧ ∀ l ν : E, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
      |(a₁ l + a₁ ν + a₁ (-(ν + l))) / ‖l‖
          - (a₁ (‖l‖⁻¹ • l) - fderiv ℝ a₁ (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l))| ≤ C * (‖l‖ / ‖ν‖) := by
  obtain ⟨M, hM0, hM⟩ := taylor_two_unit hC2
  refine ⟨M, hM0, fun l ν hl hν hlν => ?_⟩
  set a := ‖l‖
  set N := ‖ν‖
  have ha : 0 < a := norm_pos_iff.mpr hl
  have hN : 0 < N := norm_pos_iff.mpr hν
  set e := a⁻¹ • l
  set n := N⁻¹ • ν
  set v := N⁻¹ • l
  have hn1 : ‖n‖ = 1 := norm_smul_inv_norm hν
  have hv : ‖v‖ = a / N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), inv_mul_eq_div]
  have hv2 : ‖v‖ ≤ 1 / 2 := by rw [hv, div_le_iff₀ hN]; linarith
  have hl_eq : l = a • e := (smul_inv_smul₀ ha.ne' l).symm
  have hν_eq : ν = N • n := (smul_inv_smul₀ hN.ne' ν).symm
  have hsum_eq : ν + l = N • (n + v) := by
    simp only [smul_add, n, v, smul_inv_smul₀ hN.ne']
  have hve : v = (a / N) • e := by
    simp only [v, e, smul_smul]; congr 1; field_simp
  have h1 : a₁ l = a * a₁ e := by rw [hl_eq, hhom a e ha]
  have h2 : a₁ ν = N * a₁ n := by rw [hν_eq, hhom N n hN]
  have h3 : a₁ (-(ν + l)) = -(N * a₁ (n + v)) := by rw [hodd, hsum_eq, hhom N _ hN]
  have hDv : fderiv ℝ a₁ n v = (a / N) * fderiv ℝ a₁ n e := by
    rw [hve, map_smul, smul_eq_mul]
  have hT := hM n v hn1 hv2
  set T := a₁ (n + v) - a₁ n - fderiv ℝ a₁ n v
  have key : (a₁ l + a₁ ν + a₁ (-(ν + l))) / a - (a₁ e - fderiv ℝ a₁ n e) = -(N / a) * T := by
    rw [h1, h2, h3]
    simp only [T, hDv]
    field_simp
    ring
  rw [key, abs_mul, abs_neg, abs_of_pos (div_pos hN ha)]
  calc N / a * |T| ≤ N / a * (M * ‖v‖ ^ 2) := by gcongr
    _ = M * (a / N) := by rw [hv]; field_simp

end SepSymbol

/-! ### Bilinear forms on covectors -/

section Bilinear

variable {m : ℕ}

/-- A real bilinear form on covectors `Cov m = Fin m → ℝ`. -/
structure IsBilinCov (f : Cov m → Cov m → ℝ) : Prop where
  add_left : ∀ x x' y, f (x + x') y = f x y + f x' y
  smul_left : ∀ (r : ℝ) x y, f (r • x) y = r * f x y
  add_right : ∀ x y y', f x (y + y') = f x y + f x y'
  smul_right : ∀ (r : ℝ) x y, f x (r • y) = r * f x y

namespace IsBilinCov

variable {f : Cov m → Cov m → ℝ} (hf : IsBilinCov f)
include hf

lemma expand (x y : Cov m) :
    f x y = ∑ α, ∑ β, x α * y β * f (Pi.single α 1) (Pi.single β 1) := by
  have h1 : ∀ y, f x y = ∑ α, x α * f (Pi.single α 1) y := fun y => by
    conv_lhs => rw [vec_eq_sum_single x]
    rw [sum_of_additive (fun z => f z y) (fun a b => hf.add_left a b y)]
    exact Finset.sum_congr rfl fun α _ => hf.smul_left _ _ _
  have h2 : ∀ z, f z y = ∑ β, y β * f z (Pi.single β 1) := fun z => by
    conv_lhs => rw [vec_eq_sum_single y]
    rw [sum_of_additive (fun w => f z w) (fun a b => hf.add_right z a b)]
    exact Finset.sum_congr rfl fun β _ => hf.smul_right _ _ _
  rw [h1]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- **Every bilinear form on covectors is bounded**: `|f(x, y)| ≤ C ‖x‖ ‖y‖`. -/
lemma bound : ∃ C, 0 ≤ C ∧ ∀ x y : Cov m, |f x y| ≤ C * ‖x‖ * ‖y‖ := by
  refine ⟨∑ α, ∑ β, |f (Pi.single α 1) (Pi.single β 1)|, by positivity, fun x y => ?_⟩
  have hx : ∀ α, |x α| ≤ ‖x‖ := fun α => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x α
  have hy : ∀ β, |y β| ≤ ‖y‖ := fun β => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y β
  rw [hf.expand x y]
  calc |∑ α, ∑ β, x α * y β * f (Pi.single α 1) (Pi.single β 1)|
      ≤ ∑ α, ∑ β, |x α * y β * f (Pi.single α 1) (Pi.single β 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ α, ∑ β, ‖x‖ * ‖y‖ * |f (Pi.single α 1) (Pi.single β 1)| :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hx α) (hy β) (abs_nonneg _)
            (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ α, ∑ β, |f (Pi.single α 1) (Pi.single β 1)|) * ‖x‖ * ‖y‖ := by
        simp only [← Finset.mul_sum]; ring

lemma zero_right (x : Cov m) : f x 0 = 0 := by
  have := hf.smul_right 0 x 0; rwa [zero_smul, zero_mul] at this

lemma zero_left (y : Cov m) : f 0 y = 0 := by
  have := hf.smul_left 0 0 y; rwa [zero_smul, zero_mul] at this

lemma neg_right (x y : Cov m) : f x (-y) = -f x y := by
  rw [← neg_one_smul ℝ y, hf.smul_right]; ring

lemma neg_left (x y : Cov m) : f (-x) y = -f x y := by
  rw [← neg_one_smul ℝ x, hf.smul_left]; ring

lemma smul_smul (s t : ℝ) (x y : Cov m) : f (s • x) (t • y) = s * t * f x y := by
  rw [hf.smul_left, hf.smul_right]; ring

end IsBilinCov

/-- `B(ν, ν) + R` divided by `|ν||ν + λ|` is `B(n, n) + O(|λ|/|ν|)` (scalar form). -/
lemma quot_scalar_bound {N s a Q R c c' : ℝ} (hN : 0 < N) (hs : N / 2 ≤ s) (hNs : |N - s| ≤ a)
    (hQ : |Q| ≤ c) (hR : |R| ≤ c' * a * N) (hc : 0 ≤ c) (hc' : 0 ≤ c') (ha : 0 ≤ a) :
    |(N ^ 2 * Q + R) / (N * s) - Q| ≤ 2 * (c + c') * (a / N) := by
  have hs0 : 0 < s := by linarith
  have key : (N ^ 2 * Q + R) / (N * s) - Q = (Q * (N - s) * N + R) / (N * s) := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos (mul_pos hN hs0), div_le_iff₀ (mul_pos hN hs0)]
  have h1 : |Q * (N - s) * N + R| ≤ c * a * N + c' * a * N := by
    calc |Q * (N - s) * N + R| ≤ |Q * (N - s) * N| + |R| := abs_add_le _ _
      _ = |Q| * |N - s| * N + |R| := by rw [abs_mul, abs_mul, abs_of_pos hN]
      _ ≤ c * a * N + c' * a * N := by gcongr
  have h2 : 2 * (c + c') * (a / N) * (N * s) = 2 * (c + c') * a * s := by field_simp
  rw [h2]
  have h3 : 0 ≤ (c + c') * a := by positivity
  nlinarith

/-- **Quotient of a bilinear form on the separated sector**: if `|R| ≤ c' |λ| |ν|`, then
`(B(ν, ν) + R)/(|ν||ν + λ|) = B(n, n) + O(|λ|/|ν|)` with an explicit constant. -/
theorem IsBilinCov.quotient_bound {f : Cov m → Cov m → ℝ} (hf : IsBilinCov f) {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hfc : ∀ x y, |f x y| ≤ c * ‖x‖ * ‖y‖) {l ν : Cov m}
    (hν : ν ≠ 0) (hl : ‖l‖ ≤ ‖ν‖ / 2) {R : ℝ} (hR : |R| ≤ c' * ‖l‖ * ‖ν‖) :
    |(f ν ν + R) / (‖ν‖ * ‖ν + l‖) - f (‖ν‖⁻¹ • ν) (‖ν‖⁻¹ • ν)| ≤ 2 * (c + c') * (‖l‖ / ‖ν‖) := by
  have hN : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hn1 : ‖‖ν‖⁻¹ • ν‖ = 1 := norm_smul_inv_norm hν
  have hνn : f ν ν = ‖ν‖ ^ 2 * f (‖ν‖⁻¹ • ν) (‖ν‖⁻¹ • ν) := by
    conv_lhs => rw [← smul_inv_smul₀ hN.ne' ν]
    rw [hf.smul_smul]; ring
  have hdiff : |‖ν‖ - ‖ν + l‖| ≤ ‖l‖ := by
    have := abs_norm_sub_norm_le ν (ν + l)
    rwa [show ν - (ν + l) = -l by abel, norm_neg] at this
  have hs : ‖ν‖ / 2 ≤ ‖ν + l‖ := by have := (abs_le.mp hdiff).2; linarith
  rw [hνn]
  refine quot_scalar_bound hN hs hdiff ?_ hR hc hc' (norm_nonneg _)
  have := hfc (‖ν‖⁻¹ • ν) (‖ν‖⁻¹ • ν)
  rwa [hn1, mul_one, mul_one] at this

end Bilinear

/-! ### The cubic vertex `V̂_b` and `(M14)`–`(M15)` -/

section Vertex

variable {m : ℕ} [NeZero m]

lemma isBilin_dBformI (G : Mat m) (j : ℝ) (H U W : Mat m) :
    IsBilinCov (fun x y => dBformI G j H x U y W) where
  add_left _ _ _ := by
    simp only [dBformI, dBcoreI, BcoreVarI, BcoreI, contrI_add_right, bdotI_add_left,
      bdotI_add_right]; ring
  smul_left _ _ _ := by
    simp only [dBformI, dBcoreI, BcoreVarI, BcoreI, contrI_smul_right, bdotI_smul_left,
      bdotI_smul_right]; ring
  add_right _ _ _ := by
    simp only [dBformI, dBcoreI, BcoreVarI, BcoreI, contrI_add_right, bdotI_add_left,
      bdotI_add_right]; ring
  smul_right _ _ _ := by
    simp only [dBformI, dBcoreI, BcoreVarI, BcoreI, contrI_smul_right, bdotI_smul_left,
      bdotI_smul_right]; ring

/-- The Fourier cubic vertex `V̂_b(ξ; U₁, U₂, U₃) = Σ_cyc d_bC[U₁](iξ₂U₂, iξ₃U₃)` (`line 562`),
the general-metric `VhatI` at `G = b⁻¹`, `j = j_b`. -/
def Vhat_g (b : LorentzMetric m) (ξ₁ ξ₂ ξ₃ : Cov m) (U₁ U₂ U₃ : Mat m) : ℝ :=
  VhatI b.inv b.jb ξ₁ U₁ ξ₂ U₂ ξ₃ U₃

variable (b : LorentzMetric m)

/-- `d_bP_b(tn)[H] = t² d_bP_b(n)[H]`. -/
lemma dMetricP_g_smul (H : Mat m) (t : ℝ) (n : Cov m) (U W : Mat m) :
    dMetricP_g b H (t • n) U W = t ^ 2 * dMetricP_g b H n U W := by
  rw [← dBformI_diag, ← dBformI_diag,
    (isBilin_dBformI b.inv b.jb H U W).smul_smul t t n n]; ring

/-- **The vertex at `ξ₁ = 0`, `ξ₂ = n`, `ξ₃ = −n`**: the two cyclic terms differentiating the first
slot vanish, and the remaining one is `d_bP_b(n)[U₁](U₂, U₃)`. -/
theorem Vhat_g_zero_left (n : Cov m) (U₁ U₂ U₃ : Mat m) :
    dBformI b.inv b.jb U₂ (-n) U₃ 0 U₁ = 0 ∧ dBformI b.inv b.jb U₃ 0 U₁ n U₂ = 0 ∧
      Vhat_g b 0 n (-n) U₁ U₂ U₃ = dMetricP_g b U₁ n U₂ U₃ := by
  have h2 : dBformI b.inv b.jb U₂ (-n) U₃ 0 U₁ = 0 :=
    (isBilin_dBformI b.inv b.jb U₂ U₃ U₁).zero_right _
  have h3 : dBformI b.inv b.jb U₃ 0 U₁ n U₂ = 0 :=
    (isBilin_dBformI b.inv b.jb U₃ U₁ U₂).zero_left _
  refine ⟨h2, h3, ?_⟩
  rw [Vhat_g, VhatI, h2, h3, (isBilin_dBformI b.inv b.jb U₁ U₂ U₃).neg_right, dBformI_diag]
  ring

/-- With the Euclidean-normalized direction `n̂ = n/‖n‖`:
`V̂_b(0, n, −n; U₁, U₂, U₃) = ‖n‖² d_bP_b(n̂)[U₁](U₂, U₃)`. -/
theorem Vhat_g_zero_left_unit {n : Cov m} (hn : n ≠ 0) (U₁ U₂ U₃ : Mat m) :
    Vhat_g b 0 n (-n) U₁ U₂ U₃ = ‖n‖ ^ 2 * dMetricP_g b U₁ (‖n‖⁻¹ • n) U₂ U₃ := by
  rw [(Vhat_g_zero_left b n U₁ U₂ U₃).2.2, dMetricP_g_smul, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_pow, one_mul]

/-- **`(M15)`, the vertex quotient**: on `ξ₁ = λ`, `ξ₂ = ν`, `ξ₃ = −(ν + λ)` with `|λ| ≤ |ν|/2`,
`V̂_b/(|ν||ν + λ|) = d_bP_b(n)[U₁](U₂, U₃) + O(|λ|/|ν|)`. -/
theorem Vhat_separated_quotient (U₁ U₂ U₃ : Mat m) :
    ∃ C, 0 ≤ C ∧ ∀ l ν : Cov m, ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
      |Vhat_g b l ν (-(ν + l)) U₁ U₂ U₃ / (‖ν‖ * ‖ν + l‖)
          - dMetricP_g b U₁ (‖ν‖⁻¹ • ν) U₂ U₃| ≤ C * (‖l‖ / ‖ν‖) := by
  have hf₁ := isBilin_dBformI b.inv b.jb U₁ U₂ U₃
  have hf₂ := isBilin_dBformI b.inv b.jb U₂ U₃ U₁
  have hf₃ := isBilin_dBformI b.inv b.jb U₃ U₁ U₂
  obtain ⟨c₁, hc₁, hb₁⟩ := hf₁.bound
  obtain ⟨c₂, hc₂, hb₂⟩ := hf₂.bound
  obtain ⟨c₃, hc₃, hb₃⟩ := hf₃.bound
  refine ⟨2 * (c₁ + (c₁ + 2 * c₂ + c₃)), by positivity, fun l ν hν hl => ?_⟩
  set R := dBformI b.inv b.jb U₁ ν U₂ l U₃ + dBformI b.inv b.jb U₂ (ν + l) U₃ l U₁
    - dBformI b.inv b.jb U₃ l U₁ ν U₂
  have n1 : dBformI b.inv b.jb U₁ ν U₂ (-(ν + l)) U₃
      = -(dBformI b.inv b.jb U₁ ν U₂ ν U₃ + dBformI b.inv b.jb U₁ ν U₂ l U₃) := by
    rw [show dBformI b.inv b.jb U₁ ν U₂ (-(ν + l)) U₃
        = -dBformI b.inv b.jb U₁ ν U₂ (ν + l) U₃ from hf₁.neg_right ν (ν + l),
      show dBformI b.inv b.jb U₁ ν U₂ (ν + l) U₃
        = dBformI b.inv b.jb U₁ ν U₂ ν U₃ + dBformI b.inv b.jb U₁ ν U₂ l U₃ from
        hf₁.add_right ν ν l]
  have n2 : dBformI b.inv b.jb U₂ (-(ν + l)) U₃ l U₁ = -dBformI b.inv b.jb U₂ (ν + l) U₃ l U₁ := by
    exact hf₂.neg_left (ν + l) l
  have hV : Vhat_g b l ν (-(ν + l)) U₁ U₂ U₃ = dBformI b.inv b.jb U₁ ν U₂ ν U₃ + R := by
    simp only [Vhat_g, VhatI, R]
    rw [n1, n2]
    ring
  have hN : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hsum : ‖ν + l‖ ≤ 2 * ‖ν‖ := (norm_add_le _ _).trans (by linarith)
  have hR : |R| ≤ (c₁ + 2 * c₂ + c₃) * ‖l‖ * ‖ν‖ := by
    have e1 := hb₁ ν l
    have e2 := hb₂ (ν + l) l
    have e3 := hb₃ l ν
    have e2' : c₂ * ‖ν + l‖ * ‖l‖ ≤ c₂ * (2 * ‖ν‖) * ‖l‖ := by gcongr
    calc |R| ≤ |dBformI b.inv b.jb U₁ ν U₂ l U₃| + |dBformI b.inv b.jb U₂ (ν + l) U₃ l U₁|
          + |dBformI b.inv b.jb U₃ l U₁ ν U₂| := by
          have := abs_sub (dBformI b.inv b.jb U₁ ν U₂ l U₃
            + dBformI b.inv b.jb U₂ (ν + l) U₃ l U₁) (dBformI b.inv b.jb U₃ l U₁ ν U₂)
          linarith [abs_add_le (dBformI b.inv b.jb U₁ ν U₂ l U₃)
            (dBformI b.inv b.jb U₂ (ν + l) U₃ l U₁)]
      _ ≤ c₁ * ‖ν‖ * ‖l‖ + c₂ * (2 * ‖ν‖) * ‖l‖ + c₃ * ‖l‖ * ‖ν‖ := by linarith
      _ = (c₁ + 2 * c₂ + c₃) * ‖l‖ * ‖ν‖ := by ring
  rw [hV, ← dBformI_diag]
  exact hf₁.quotient_bound hc₁ (by positivity) hb₁ hν hl hR

/-- `σ(e, n) = a₁(e) − Da₁(n)·e` of `(M15)`. -/
def sepWeight (a₁ : Cov m → ℝ) (e n : Cov m) : ℝ := a₁ e - fderiv ℝ a₁ n e

/-- **`(M15)`**: `Ψ(e, n)(U₁, U₂, U₃) = (a₁(e) − Da₁(n)e) d_bP_b(n)[U₁](U₂, U₃)`. -/
def Psi_g (a₁ : Cov m → ℝ) (e n : Cov m) (U₁ U₂ U₃ : Mat m) : ℝ :=
  sepWeight a₁ e n * dMetricP_g b U₁ n U₂ U₃

/-- **The separated-sector symbol of `(M14)` is `Ψ + O(ρ)`** (`eq:M15`): with
`ξ₁ = λ`, `ξ₂ = ν`, `ξ₃ = −(ν + λ)`, `|ξ₃| = |ν + λ|` and `ρ = |λ|/|ν| ≤ 1/2`,
`Σ_j a₁(ξ_j) V̂_b / (|ξ₁||ξ₂||ξ₃|) = Ψ(\hat λ, \hat ν)(U₁, U₂, U₃) + O(ρ)`. -/
theorem separated_symbol_limit {a₁ : Cov m → ℝ} (hC2 : ContDiffOn ℝ 2 a₁ {x | x ≠ 0})
    (hodd : ∀ x, a₁ (-x) = -a₁ x) (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a₁ (t • x) = t * a₁ x)
    (U₁ U₂ U₃ : Mat m) :
    ∃ C, 0 ≤ C ∧ ∀ l ν : Cov m, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
      |(a₁ l + a₁ ν + a₁ (-(ν + l))) * Vhat_g b l ν (-(ν + l)) U₁ U₂ U₃
          / (‖l‖ * ‖ν‖ * ‖-(ν + l)‖)
        - Psi_g b a₁ (‖l‖⁻¹ • l) (‖ν‖⁻¹ • ν) U₁ U₂ U₃| ≤ C * (‖l‖ / ‖ν‖) := by
  obtain ⟨Ca, hCa, ha⟩ := sep_symbol_quotient hC2 hodd hhom
  obtain ⟨Cv, hCv, hv⟩ := Vhat_separated_quotient b U₁ U₂ U₃
  obtain ⟨A, hA, hAb⟩ := unit_sphere_bounds hC2
  obtain ⟨c₁, hc₁, hb₁⟩ := (isBilin_dBformI b.inv b.jb U₁ U₂ U₃).bound
  refine ⟨Ca * (c₁ + Cv) + 2 * A * Cv, by positivity, fun l ν hl hν hlν => ?_⟩
  have hN : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hlpos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hρ : ‖l‖ / ‖ν‖ ≤ 1 := by rw [div_le_one hN]; linarith
  have he1 : ‖‖l‖⁻¹ • l‖ = 1 := norm_smul_inv_norm hl
  have hn1 : ‖‖ν‖⁻¹ • ν‖ = 1 := norm_smul_inv_norm hν
  set Qa := (a₁ l + a₁ ν + a₁ (-(ν + l))) / ‖l‖
  set Qv := Vhat_g b l ν (-(ν + l)) U₁ U₂ U₃ / (‖ν‖ * ‖ν + l‖)
  set σ := sepWeight a₁ (‖l‖⁻¹ • l) (‖ν‖⁻¹ • ν)
  set D := dMetricP_g b U₁ (‖ν‖⁻¹ • ν) U₂ U₃
  have hsplit : (a₁ l + a₁ ν + a₁ (-(ν + l))) * Vhat_g b l ν (-(ν + l)) U₁ U₂ U₃
      / (‖l‖ * ‖ν‖ * ‖-(ν + l)‖) = Qa * Qv := by
    rw [norm_neg]; simp only [Qa, Qv]; field_simp
  have hQa : |Qa - σ| ≤ Ca * (‖l‖ / ‖ν‖) := ha l ν hl hν hlν
  have hQv : |Qv - D| ≤ Cv * (‖l‖ / ‖ν‖) := hv l ν hν hlν
  have hD : |D| ≤ c₁ := by
    have := hb₁ (‖ν‖⁻¹ • ν) (‖ν‖⁻¹ • ν)
    rw [hn1, mul_one, mul_one, dBformI_diag] at this; exact this
  have hσ : |σ| ≤ 2 * A := by
    obtain ⟨h1, h2⟩ := hAb (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l) hn1 he1
    calc |σ| ≤ |a₁ (‖l‖⁻¹ • l)| + |fderiv ℝ a₁ (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l)| := abs_sub _ _
      _ ≤ 2 * A := by linarith
  have hQvb : |Qv| ≤ c₁ + Cv := by
    have h1 : |Qv| ≤ |D| + |Qv - D| := by
      have := abs_add_le D (Qv - D); rwa [add_sub_cancel] at this
    have h2 : Cv * (‖l‖ / ‖ν‖) ≤ Cv := mul_le_of_le_one_right hCv hρ
    linarith
  rw [hsplit, Psi_g]
  have e : Qa * Qv - σ * D = (Qa - σ) * Qv + σ * (Qv - D) := by ring
  rw [e]
  calc |(Qa - σ) * Qv + σ * (Qv - D)| ≤ |Qa - σ| * |Qv| + |σ| * |Qv - D| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Ca * (‖l‖ / ‖ν‖) * (c₁ + Cv) + 2 * A * (Cv * (‖l‖ / ‖ν‖)) := by
        gcongr
    _ = (Ca * (c₁ + Cv) + 2 * A * Cv) * (‖l‖ / ‖ν‖) := by ring

end Vertex

/-! ### Prop. M21: the first change in the high symbol -/

section Subprincipal

variable {m : ℕ} [NeZero m] (b : LorentzMetric m)

/-- **The exact quadratic expansion of `P_b`** (`P_b` is a quadratic polynomial):
`P_b(ν + λ) = P_b(ν) + λ·∂_ξP_b(ν) + P_b(λ)`. -/
theorem Pform_g_add (ν l : Cov m) (U W : Mat m) :
    Pform_g b (ν + l) U W = Pform_g b ν U W + dP_g b ν l U W + Pform_g b l U W := by
  have h := PcoreI_line ν l b.inv_symM (1 : ℝ) U W
  rw [one_smul, one_mul, one_pow, one_mul] at h
  simp only [Pform_g, PformI, dP_g, dPformI, h]
  ring

lemma isBilin_dP_g (U W : Mat m) : IsBilinCov (fun x y => dP_g b x y U W) where
  add_left x x' y := by
    simp only [dP_g, dPformI]
    rw [dPcoreI_comm _ _ b.inv_symM, dPcoreI_add_dir, dPcoreI_comm x _ b.inv_symM,
      dPcoreI_comm x' _ b.inv_symM]; ring
  smul_left r x y := by
    simp only [dP_g, dPformI]
    rw [dPcoreI_comm _ _ b.inv_symM, dPcoreI_smul_dir, dPcoreI_comm x _ b.inv_symM]; ring
  add_right x y y' := by simp only [dP_g, dPformI, dPcoreI_add_dir]; ring
  smul_right r x y := by simp only [dP_g, dPformI, dPcoreI_smul_dir]; ring

/-- `P_b(ξ) = ½ ξ·∂_ξP_b(ξ)`. -/
lemma Pform_g_eq_half_dP (x : Cov m) (U W : Mat m) :
    Pform_g b x U W = (1 / 2) * dP_g b x x U W := by
  simp only [Pform_g, PformI, dP_g, dPformI, dPcoreI_self]; ring

lemma Pform_g_smul (t : ℝ) (x : Cov m) (U W : Mat m) :
    Pform_g b (t • x) U W = t ^ 2 * Pform_g b x U W := by
  rw [Pform_g_eq_half_dP, Pform_g_eq_half_dP, (isBilin_dP_g b U W).smul_smul]; ring

/-- `P_b` is even in `ξ`. -/
lemma Pform_g_neg (x : Cov m) (U W : Mat m) : Pform_g b (-x) U W = Pform_g b x U W := by
  rw [← neg_one_smul ℝ x, Pform_g_smul]; ring

/-- **The symmetrization of Prop. M21** (`line 784`): the plane-wave coefficient
`r₁(ξ₃) P_b(ν)(U₃, U₂)` with `ξ₃ = −(ν + λ)`, averaged with its exchange `ν ↔ ξ₃` of the identical
high inputs, is `½ [P_b(ν + λ) r₁(ν) − P_b(ν) r₁(ν + λ)]`; this uses that `P_b` is even and
symmetric and that `r₁` is odd. -/
theorem M21_symmetrization {r₁ : Cov m → ℝ} (hodd : ∀ x, r₁ (-x) = -r₁ x) (ν l : Cov m)
    (U₂ U₃ : Mat m) :
    (1 / 2) * (r₁ (-(ν + l)) * Pform_g b ν U₃ U₂ + r₁ ν * Pform_g b (-(ν + l)) U₂ U₃)
      = (1 / 2) * (Pform_g b (ν + l) U₂ U₃ * r₁ ν - Pform_g b ν U₂ U₃ * r₁ (ν + l)) := by
  rw [hodd, Pform_g_neg, Pform_g, PformI_symm b.jb ν b.inv_symM U₃ U₂, ← Pform_g]
  ring

/-- **The zeroth-order cancellation of Prop. M21**: in
`½ [P_b(ν + λ) r₁(ν) − P_b(ν) r₁(ν + λ)]` the terms `P_b(ν) r₁(ν)` cancel identically, leaving
`½ [(λ·∂_ξP_b(ν) + P_b(λ)) r₁(ν) − P_b(ν)(r₁(ν + λ) − r₁(ν))]`. -/
theorem M21_zeroth_order_cancel (r₁ : Cov m → ℝ) (ν l : Cov m) (U₂ U₃ : Mat m) :
    (1 / 2) * (Pform_g b (ν + l) U₂ U₃ * r₁ ν - Pform_g b ν U₂ U₃ * r₁ (ν + l))
      = (1 / 2) * ((dP_g b ν l U₂ U₃ + Pform_g b l U₂ U₃) * r₁ ν
        - Pform_g b ν U₂ U₃ * (r₁ (ν + l) - r₁ ν)) := by
  rw [Pform_g_add]; ring

/-- The scalar estimate behind `(M21)`. -/
lemma m21_scalar {N a s B M dPne Pe Pn rn Dr T : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hs : N / 2 ≤ s) (hNs : |N - s| ≤ a) (hB : 0 ≤ B) (hM : 0 ≤ M) (hdP : |dPne| ≤ B)
    (hPe : |Pe| ≤ B) (hPn : |Pn| ≤ B) (hrn : |rn| ≤ B) (hDr : |Dr| ≤ B)
    (hT : |T| ≤ M * (a / N) ^ 2) :
    |(1 / 2) * ((N * a * dPne + a ^ 2 * Pe) * (N * rn) - N ^ 2 * Pn * (N * (a / N * Dr + T)))
        / (a * N * s) - (1 / 2) * (dPne * rn - Pn * Dr)| ≤ (3 * B ^ 2 + B * M) * (a / N) := by
  have hs0 : 0 < s := by linarith
  set Y := (N - s) * (dPne * rn - Pn * Dr) + a * Pe * rn - N ^ 2 / a * Pn * T
  have key : (1 / 2) * ((N * a * dPne + a ^ 2 * Pe) * (N * rn) - N ^ 2 * Pn * (N * (a / N * Dr + T)))
      / (a * N * s) - (1 / 2) * (dPne * rn - Pn * Dr) = Y / (2 * s) := by
    simp only [Y]; field_simp; ring
  have hL : |dPne * rn - Pn * Dr| ≤ 2 * B ^ 2 := by
    calc |dPne * rn - Pn * Dr| ≤ |dPne| * |rn| + |Pn| * |Dr| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ B * B + B * B := by gcongr
      _ = 2 * B ^ 2 := by ring
  have h3 : |N ^ 2 / a * Pn * T| ≤ B * M * a := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < N ^ 2 / a)]
    calc N ^ 2 / a * |Pn| * |T| ≤ N ^ 2 / a * B * (M * (a / N) ^ 2) := by gcongr
      _ = B * M * a := by field_simp
  have hY : |Y| ≤ a * (3 * B ^ 2 + B * M) := by
    calc |Y| ≤ |(N - s) * (dPne * rn - Pn * Dr)| + |a * Pe * rn| + |N ^ 2 / a * Pn * T| := by
          have := abs_sub ((N - s) * (dPne * rn - Pn * Dr) + a * Pe * rn) (N ^ 2 / a * Pn * T)
          linarith [abs_add_le ((N - s) * (dPne * rn - Pn * Dr)) (a * Pe * rn)]
      _ ≤ a * (2 * B ^ 2) + a * B * B + B * M * a := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha]
          gcongr
      _ = a * (3 * B ^ 2 + B * M) := by ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), div_le_iff₀ (by positivity)]
  have h4 : (3 * B ^ 2 + B * M) * (a / N) * (2 * s) = a * (3 * B ^ 2 + B * M) * (2 * s / N) := by
    field_simp
  have h5 : 1 ≤ 2 * s / N := by rw [le_div_iff₀ hN]; linarith
  rw [h4]
  have h6 : 0 ≤ a * (3 * B ^ 2 + B * M) := by positivity
  nlinarith

/-- **Prop. M21 (`eq:M21`)**: for a positively `1`-homogeneous `r₁ ∈ C²(ℝ^m∖0)` (in the paper
`r₁(ν) = |ν| r(\hat ν)` with `r` odd; oddness is used only in `M21_symmetrization`), on
`|λ| ≤ |ν|/2`,
`½ [P_b(ν + λ) r₁(ν) − P_b(ν) r₁(ν + λ)] / (|λ||ν||ν + λ|)
  = ½ [(e·∂_ξP_b)(n) r(n) − P_b(n) (e·∂_ξ r₁)(n)] + O(|λ|/|ν|)` with `e = \hat λ`, `n = \hat ν`. -/
theorem M21_expansion {r₁ : Cov m → ℝ} (hC2 : ContDiffOn ℝ 2 r₁ {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → r₁ (t • x) = t * r₁ x)
    (U₂ U₃ : Mat m) :
    ∃ C, 0 ≤ C ∧ ∀ l ν : Cov m, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
      |(1 / 2) * (Pform_g b (ν + l) U₂ U₃ * r₁ ν - Pform_g b ν U₂ U₃ * r₁ (ν + l))
          / (‖l‖ * ‖ν‖ * ‖ν + l‖)
        - (1 / 2) * (dP_g b (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l) U₂ U₃ * r₁ (‖ν‖⁻¹ • ν)
          - Pform_g b (‖ν‖⁻¹ • ν) U₂ U₃ * fderiv ℝ r₁ (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l))|
        ≤ C * (‖l‖ / ‖ν‖) := by
  obtain ⟨M, hM0, hM⟩ := taylor_two_unit hC2
  obtain ⟨A, hA, hAb⟩ := unit_sphere_bounds hC2
  have hf := isBilin_dP_g b U₂ U₃
  obtain ⟨c, hc, hbc⟩ := hf.bound
  set B := max A c
  refine ⟨3 * B ^ 2 + B * M, by positivity, fun l ν hl hν hlν => ?_⟩
  set a := ‖l‖
  set N := ‖ν‖
  have ha : 0 < a := norm_pos_iff.mpr hl
  have hN : 0 < N := norm_pos_iff.mpr hν
  set e := a⁻¹ • l
  set n := N⁻¹ • ν
  set v := N⁻¹ • l
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm hl
  have hn1 : ‖n‖ = 1 := norm_smul_inv_norm hν
  have hv : ‖v‖ = a / N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), inv_mul_eq_div]
  have hv2 : ‖v‖ ≤ 1 / 2 := by rw [hv, div_le_iff₀ hN]; linarith
  have hl_eq : l = a • e := (smul_inv_smul₀ ha.ne' l).symm
  have hν_eq : ν = N • n := (smul_inv_smul₀ hN.ne' ν).symm
  have hsum_eq : ν + l = N • (n + v) := by
    simp only [smul_add, n, v, smul_inv_smul₀ hN.ne']
  have hve : v = (a / N) • e := by
    simp only [v, e, smul_smul]; congr 1; field_simp
  -- homogeneity
  have hdP : dP_g b ν l U₂ U₃ = N * a * dP_g b n e U₂ U₃ := by
    rw [hν_eq, hl_eq]; exact hf.smul_smul N a n e
  have hPl : Pform_g b l U₂ U₃ = a ^ 2 * Pform_g b e U₂ U₃ := by
    rw [hl_eq, Pform_g_smul]
  have hPν : Pform_g b ν U₂ U₃ = N ^ 2 * Pform_g b n U₂ U₃ := by
    rw [hν_eq, Pform_g_smul]
  have hrν : r₁ ν = N * r₁ n := by rw [hν_eq, hhom N n hN]
  have hDv : fderiv ℝ r₁ n v = a / N * fderiv ℝ r₁ n e := by
    rw [hve, map_smul, smul_eq_mul]
  have hrsum : r₁ (ν + l) - r₁ ν = N * (a / N * fderiv ℝ r₁ n e
      + (r₁ (n + v) - r₁ n - fderiv ℝ r₁ n v)) := by
    rw [hsum_eq, hhom N _ hN, hrν, ← hDv]; ring
  -- bounds on unit vectors
  have hB_A : A ≤ B := le_max_left _ _
  have hB_c : c ≤ B := le_max_right _ _
  have hBnn : 0 ≤ B := le_trans hA hB_A
  have hdPb : |dP_g b n e U₂ U₃| ≤ B := by
    have := hbc n e; rw [hn1, he1, mul_one, mul_one] at this; linarith
  have hPunit : ∀ x : Cov m, ‖x‖ = 1 → |Pform_g b x U₂ U₃| ≤ B := fun x hx => by
    rw [Pform_g_eq_half_dP, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := hbc x x; rw [hx, mul_one, mul_one] at this
    linarith
  obtain ⟨hrb, hDrb⟩ := hAb n e hn1 he1
  have hrnb : |r₁ n| ≤ B := (hAb n n hn1 hn1).1.trans hB_A
  have hdiff : |N - ‖ν + l‖| ≤ a := by
    have := abs_norm_sub_norm_le ν (ν + l)
    rwa [show ν - (ν + l) = -l by abel, norm_neg] at this
  have hs : N / 2 ≤ ‖ν + l‖ := by have := (abs_le.mp hdiff).2; linarith
  have hT : |r₁ (n + v) - r₁ n - fderiv ℝ r₁ n v| ≤ M * (a / N) ^ 2 := by
    have := hM n v hn1 hv2; rwa [hv] at this
  rw [M21_zeroth_order_cancel, hrsum, hdP, hPl, hPν, hrν]
  exact m21_scalar hN ha hs hdiff hBnn hM0 hdPb (hPunit e he1) (hPunit n hn1) hrnb
    (hDrb.trans hB_A) hT

end Subprincipal

/-! ### Non-vacuity -/

section Witnesses

/-- **Prop. M12 hypotheses are satisfiable with a nonzero norm sequence** (`p = 4`,
`‖P_b(D̂)u_i‖₃ = 1/(i+1)` carried entirely by `X₀`). -/
theorem exists_M12_witness :
    ∃ (N w B : ℕ → ℝ) (X₀ X₁ X₂ : ℕ → ℕ → ℝ) (C : ℝ), N 0 = 1 ∧ (∀ i, 0 ≤ N i) ∧
      (∀ j₀ i, N i ≤ X₀ j₀ i + X₁ j₀ i + X₂ j₀ i) ∧ (∀ j₀ i, X₀ j₀ i ≤ C * 2 ^ j₀ * w i) ∧
      Tendsto w atTop (𝓝 0) ∧ (∀ j₀ i, X₂ j₀ i ≤ C * B i) ∧ Tendsto B atTop (𝓝 0) ∧
      (∀ j₀ i, X₁ j₀ i ≤ C * ((1 / 2 : ℝ) ^ j₀) ^ min 1 ((4 : ℝ) / 3 - 1)) := by
  refine ⟨fun i => 1 / ((i : ℝ) + 1), fun i => 1 / ((i : ℝ) + 1), fun _ => 0,
    fun _ i => 1 / ((i : ℝ) + 1), fun _ _ => 0, fun _ _ => 0, 1, by simp,
    fun i => by positivity, fun _ _ => by simp, fun j₀ i => ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun _ _ => by simp, tendsto_const_nhds,
    fun j₀ _ => by simp only [one_mul]; positivity⟩
  have h : (1 : ℝ) ≤ 2 ^ j₀ := one_le_pow₀ one_le_two
  have h0 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by positivity
  nlinarith

/-- **Prop. M13 hypotheses are satisfiable with a nonzero cap sum** (`q = 4`, `m = 4`). -/
theorem exists_cap_witness :
    ∃ S F N C₂ Cq Cm δ : ℝ, S = 1 ∧ 0 ≤ F ∧ 0 ≤ N ∧ 0 ≤ C₂ ∧ 0 ≤ Cq ∧ 0 ≤ Cm ∧ 0 < δ ∧
      S ≤ (C₂ ^ (1 - capTheta 4) * (Cq * N ^ (1 / (4 : ℝ))) ^ capTheta 4) ^ 3 * F ∧
      N ≤ Cm * δ ^ (-(((4 : ℕ) : ℝ) - 1)) :=
  ⟨1, 1, 1, 1, 1, 1, 1, rfl, zero_le_one, zero_le_one, zero_le_one, zero_le_one, zero_le_one,
    one_pos, by simp, by simp⟩

/-- **A nonzero odd positively `1`-homogeneous smooth symbol** (the coordinate `ξ ↦ ξ₀`), so the
hypotheses of `sep_symbol_quotient`, `separated_symbol_limit`, `M21_symmetrization` and
`M21_expansion` are jointly satisfiable. -/
theorem exists_odd_homogeneous_symbol (m : ℕ) [NeZero m] :
    ∃ a₁ : Cov m → ℝ, ContDiffOn ℝ 2 a₁ {x | x ≠ 0} ∧ (∀ x, a₁ (-x) = -a₁ x) ∧
      (∀ (t : ℝ) (x : Cov m), 0 < t → a₁ (t • x) = t * a₁ x) ∧ a₁ (Pi.single 0 1) = 1 :=
  ⟨fun x => x 0, ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin m => ℝ) (n := 2) 0)).contDiffOn,
    fun _ => rfl,
    fun _ _ _ => rfl, by simp⟩

/-- **A nondegenerate separated pair** for the direction transfer: `ν = 2e₀`, `λ = e₀ ≠ 0`. -/
theorem exists_direction_transfer_witness (m : ℕ) [NeZero m] :
    ∃ ν l : Cov m, l ≠ 0 ∧ 0 < ‖ν‖ ∧ ‖l‖ ≤ ‖ν‖ / 2 ∧
      ‖‖ν + l‖⁻¹ • (ν + l) - ‖ν‖⁻¹ • ν‖ ≤ 2 * ‖l‖ / ‖ν‖ := by
  have h1 : ‖(Pi.single 0 (1 : ℝ) : Cov m)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  have h2 : ‖(2 : ℝ) • (Pi.single 0 (1 : ℝ) : Cov m)‖ = 2 := by
    rw [norm_smul, h1]; norm_num
  refine ⟨(2 : ℝ) • Pi.single 0 1, Pi.single 0 1, ?_, by rw [h2]; norm_num, by rw [h1, h2]; norm_num,
    direction_transfer (by rw [h2]; norm_num) (by rw [h1, h2]; norm_num)⟩
  intro h
  have := congrFun h 0
  simp at this

end Witnesses

end VacuumTransport

end
