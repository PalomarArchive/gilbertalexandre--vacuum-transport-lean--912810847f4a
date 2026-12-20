module

public import VacuumTransport.SeparatedSubprincipal

/-!
# `eLpNorm` proofs of Propositions M12, M13 and M19 (Sections 4.1, 4.3, 5.2)

The Lebesgue-space steps of the three propositions, over an arbitrary measure space `(α, μ)`, with
Mathlib's `MeasureTheory.eLpNorm` and Bochner integrals.

* **Interpolation** (`eLpNorm_le_interpolate`): `‖f‖_r ≤ ‖f‖_{r₀}^θ ‖f‖_{r₁}^{1−θ}` whenever
  `1/r = θ/r₀ + (1 − θ)/r₁`, `θ ∈ [0, 1]` (log-convexity, from Hölder `lintegral_mul_norm_pow_le`).
* **Prop. M12** (`M12_X1_interp`, `M12_X1_large`, `M12_eLpNorm_tendsto_zero`): for `3 < p < 6`,
  `‖X₁‖_{p/2} ≤ C₁ 2^{−j₀}` and `‖X₁‖_p ≤ M` give `‖X₁‖₃ ≤ C₁^θ M^{1−θ} 2^{−j₀θ}`, `θ = p/3 − 1`; for
  `p ≥ 6` on a finite measure space, `eLpNorm_le_eLpNorm_mul_rpow_measure_univ` gives
  `‖X₁‖₃ = O(2^{−j₀})`; with `eLpNorm_add_le` the three pieces force `‖P_b(D̂)u_i‖_{L³} → 0`.
* **Prop. M13** (`eLpNorm_count_prod_rpow`, `M13_capSum_le`): on `Y = Γ × α` with counting × `μ`
  measure, `‖𝒯f‖_{L^q(Y)}^q = Σ_γ ‖(𝒯f)_γ‖_q^q`, and the Riesz–Thorin bound on `Y` cubes to
  `Σ_γ ‖χ_γ(D̂)f‖₃³ ≤ C₂^{3(1−θ)} C_q^{3θ} N_δ^{1/(q−2)} ‖f‖₃³`.
* The Hölder triples and the skew freezing identity are used for individual products.
  The band-summed testing argument is in `HarmonicAnalysis/MixedM19`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace VacuumTransport

section Interpolation

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- **Log-convexity of `eLpNorm` (Hölder interpolation)**: if `1/r = θ/r₀ + (1 − θ)/r₁` with
`θ ∈ [0, 1]`, then `‖f‖_r ≤ ‖f‖_{r₀}^θ ‖f‖_{r₁}^{1−θ}`. -/
theorem eLpNorm_le_interpolate {f : α → E} (hf : AEStronglyMeasurable f μ) {r₀ r r₁ θ : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hr₁ : 0 < r₁) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hrel : 1 / r = θ / r₀ + (1 - θ) / r₁) :
    eLpNorm f (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal r₀) μ ^ θ * eLpNorm f (ENNReal.ofReal r₁) μ ^ (1 - θ) := by
  have hne : ∀ s : ℝ, 0 < s → ENNReal.ofReal s ≠ 0 := fun s hs => (ENNReal.ofReal_pos.mpr hs).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (hne r hr) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (hne r₀ hr₀) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (hne r₁ hr₁) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hr₀.le, ENNReal.toReal_ofReal hr₁.le]
  set a := θ * r / r₀ with ha
  set b := (1 - θ) * r / r₁ with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by linarith) hr.le) hr₁.le
  have hab : a + b = 1 := by
    have : a + b = r * (θ / r₀ + (1 - θ) / r₁) := by simp only [ha, hb]; ring
    rw [this, ← hrel]; field_simp
  have hpt : ∀ x, ‖f x‖ₑ ^ r = (‖f x‖ₑ ^ r₀) ^ a * (‖f x‖ₑ ^ r₁) ^ b := fun x => by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
      (mul_nonneg hr₀.le ha0) (mul_nonneg hr₁.le hb0)]
    congr 1
    simp only [ha, hb]; field_simp; ring
  have hhol := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hf.eNorm.pow_const r₀)
    (hf.eNorm.pow_const r₁) ha0 hb0 hab
  simp_rw [← hpt] at hhol
  have hr' : 0 ≤ 1 / r := by positivity
  calc (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ ((∫⁻ x, ‖f x‖ₑ ^ r₀ ∂μ) ^ a * (∫⁻ x, ‖f x‖ₑ ^ r₁ ∂μ) ^ b) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hhol hr'
    _ = ((∫⁻ x, ‖f x‖ₑ ^ r₀ ∂μ) ^ (1 / r₀)) ^ θ * ((∫⁻ x, ‖f x‖ₑ ^ r₁ ∂μ) ^ (1 / r₁)) ^ (1 - θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · simp only [ha]; field_simp
        · simp only [hb]; field_simp


/-- `(3 : ℝ≥0∞) = ENNReal.ofReal 3`. -/
lemma ennreal_three_eq : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp

/-- **`X₁` in the regime `3 < p < 6` (Prop. M12)**: with `θ = p/3 − 1`, the bounds
`‖X₁‖_{p/2} ≤ C₁ t` and `‖X₁‖_p ≤ M` give `‖X₁‖₃ ≤ C₁^θ M^{1−θ} t^θ` (Hölder interpolation with
`1/3 = θ/(p/2) + (1 − θ)/p`). -/
theorem M12_X1_interp {f : α → E} (hf : AEStronglyMeasurable f μ) {p C₁ M t : ℝ} (hp3 : 3 < p)
    (hp6 : p < 6) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (h₁ : eLpNorm f (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal (C₁ * t))
    (h₂ : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M) :
    eLpNorm f 3 μ ≤ ENNReal.ofReal (C₁ ^ (p / 3 - 1) * M ^ (1 - (p / 3 - 1)) * t ^ (p / 3 - 1)) := by
  obtain ⟨hθ0, hθ1, hrel⟩ := m12_interpolation_exponent hp3 hp6
  set θ := p / 3 - 1
  rw [ennreal_three_eq]
  refine (eLpNorm_le_interpolate hf (by linarith) (by norm_num) (by linarith) hθ0.le hθ1.le
    hrel).trans ?_
  calc eLpNorm f (ENNReal.ofReal (p / 2)) μ ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ)
      ≤ ENNReal.ofReal (C₁ * t) ^ θ * ENNReal.ofReal M ^ (1 - θ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h₁ hθ0.le) (ENNReal.rpow_le_rpow h₂ (by linarith))
    _ = ENNReal.ofReal (C₁ ^ θ * M ^ (1 - θ) * t ^ θ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le,
          ENNReal.ofReal_rpow_of_nonneg hM (by linarith), ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow hC₁ ht]
        ring_nf

/-- **`X₁` in the regime `p ≥ 6` (Prop. M12)**: on a finite measure space the exponent comparison
`3 ≤ p/2` gives `‖X₁‖₃ ≤ ‖X₁‖_{p/2} μ(α)^{1/3 − 2/p} ≤ C₁ t μ(α)^{1/3 − 2/p}`. -/
theorem M12_X1_large {f : α → E} (hf : AEStronglyMeasurable f μ) {p C₁ t : ℝ} (hp6 : 6 ≤ p)
    (hC₁ : 0 ≤ C₁) (ht : 0 ≤ t) (hfin : μ Set.univ < ⊤)
    (h₁ : eLpNorm f (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal (C₁ * t)) :
    eLpNorm f 3 μ ≤ ENNReal.ofReal (C₁ * (μ Set.univ).toReal ^ (1 / 3 - 2 / p) * t) := by
  have h3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [ennreal_three_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hexp : 1 / (3 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (p / 2)).toReal = 1 / 3 - 2 / p := by
    rw [ENNReal.toReal_ofReal (by linarith)]; norm_num
  have hexp0 : 0 ≤ 1 / 3 - 2 / p := by
    rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h3 hf).trans ?_
  rw [hexp]
  calc eLpNorm f (ENNReal.ofReal (p / 2)) μ * μ Set.univ ^ (1 / 3 - 2 / p)
      ≤ ENNReal.ofReal (C₁ * t) * μ Set.univ ^ (1 / 3 - 2 / p) := by gcongr
    _ = ENNReal.ofReal (C₁ * (μ Set.univ).toReal ^ (1 / 3 - 2 / p) * t) := by
        rw [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
          hexp0, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring_nf

/-- **Prop. M12 (`eq:M12`) with genuine `L³` norms**: if `P_b(D̂)u_i = X₀ + X₁ + X₂` for every lowpass
index `j₀`, with `‖X₀‖₃ ≤ C₀ 2^{j₀} ‖w_i‖₃`, `‖X₂‖₃ ≤ C₂ ‖B_i‖_∞`, `‖X₁‖_{p/2} ≤ C₁ 2^{−j₀}`, and
either `‖X₁‖_p ≤ M` (when `3 < p < 6`) or finite total measure (when `p ≥ 6`, the fixed support), then
`‖P_b(D̂)u_i‖_{L³} → 0`. The triangle inequality is `eLpNorm_add_le`; the two regimes are
`M12_X1_interp` and `M12_X1_large`. -/
theorem M12_eLpNorm_tendsto_zero {p : ℝ} (hp : 3 < p) {Pu : ℕ → α → E}
    {X₀ X₁ X₂ : ℕ → ℕ → α → E} {w B : ℕ → ℝ} {C₀ C₁ C₂ M : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M) (hw0 : ∀ i, 0 ≤ w i) (hB0 : ∀ i, 0 ≤ B i)
    (hsplit : ∀ j₀ i, Pu i = X₀ j₀ i + X₁ j₀ i + X₂ j₀ i)
    (hm₁ : ∀ j₀ i, AEStronglyMeasurable (X₁ j₀ i) μ)
    (h₀ : ∀ j₀ i, eLpNorm (X₀ j₀ i) 3 μ ≤ ENNReal.ofReal (C₀ * 2 ^ j₀ * w i))
    (hw : Tendsto w atTop (𝓝 0))
    (h₂ : ∀ j₀ i, eLpNorm (X₂ j₀ i) 3 μ ≤ ENNReal.ofReal (C₂ * B i))
    (hB : Tendsto B atTop (𝓝 0))
    (h₁ : ∀ j₀ i, eLpNorm (X₁ j₀ i) (ENNReal.ofReal (p / 2)) μ
      ≤ ENNReal.ofReal (C₁ * (1 / 2) ^ j₀))
    (h₁p : p < 6 → ∀ j₀ i, eLpNorm (X₁ j₀ i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M)
    (hfin : 6 ≤ p → μ Set.univ < ⊤) :
    Tendsto (fun i => eLpNorm (Pu i) 3 μ) atTop (𝓝 0) := by
  -- a uniform bound `‖X₁‖₃ ≤ K (2^{-j₀})^{min(1, p/3 - 1)}` in both regimes
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ j₀ i,
      eLpNorm (X₁ j₀ i) 3 μ ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ j₀) ^ min 1 (p / 3 - 1)) := by
    rcases lt_or_ge p 6 with hp6 | hp6
    · refine ⟨C₁ ^ (p / 3 - 1) * M ^ (1 - (p / 3 - 1)), by positivity, fun j₀ i => ?_⟩
      have hmin : min 1 (p / 3 - 1) = p / 3 - 1 := min_eq_right (by linarith)
      rw [hmin]
      exact M12_X1_interp (hm₁ j₀ i) hp (hp6) hC₁ hM (by positivity) (h₁ j₀ i) (h₁p hp6 j₀ i)
    · refine ⟨C₁ * (μ Set.univ).toReal ^ (1 / 3 - 2 / p), by positivity, fun j₀ i => ?_⟩
      have hmin : min 1 (p / 3 - 1) = 1 := min_eq_left (by linarith)
      rw [hmin, Real.rpow_one]
      exact M12_X1_large (hm₁ j₀ i) hp6 hC₁ (by positivity) (hfin hp6) (h₁ j₀ i)
  -- the triangle inequality in `L³`
  have nb₀ : ∀ (j₀ : ℕ) i, 0 ≤ C₀ * 2 ^ j₀ * w i := fun j₀ i =>
    mul_nonneg (by positivity) (hw0 i)
  have nb₁ : ∀ j₀ : ℕ, 0 ≤ K * ((1 / 2 : ℝ) ^ j₀) ^ min 1 (p / 3 - 1) := fun j₀ => by positivity
  have nb₂ : ∀ i, 0 ≤ C₂ * B i := fun i => mul_nonneg hC₂ (hB0 i)
  have htri : ∀ j₀ i, eLpNorm (Pu i) 3 μ ≤ ENNReal.ofReal (C₀ * 2 ^ j₀ * w i
      + K * ((1 / 2 : ℝ) ^ j₀) ^ min 1 (p / 3 - 1) + C₂ * B i) := fun j₀ i => by
    rw [hsplit j₀ i]
    have h1 : (1 : ℝ≥0∞) ≤ 3 := by norm_num
    calc eLpNorm (X₀ j₀ i + X₁ j₀ i + X₂ j₀ i) 3 μ
        ≤ eLpNorm (X₀ j₀ i + X₁ j₀ i) 3 μ + eLpNorm (X₂ j₀ i) 3 μ := eLpNorm_add_le h1
      _ ≤ eLpNorm (X₀ j₀ i) 3 μ + eLpNorm (X₁ j₀ i) 3 μ + eLpNorm (X₂ j₀ i) 3 μ := by
          gcongr; exact eLpNorm_add_le h1
      _ ≤ _ := by
          rw [ENNReal.ofReal_add (add_nonneg (nb₀ j₀ i) (nb₁ j₀)) (nb₂ i),
            ENNReal.ofReal_add (nb₀ j₀ i) (nb₁ j₀)]
          gcongr
          · exact h₀ j₀ i
          · exact hK j₀ i
          · exact h₂ j₀ i
  have hfinite : ∀ i, eLpNorm (Pu i) 3 μ ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htri 0 i)
  -- reduce to the real-valued order of limits `M12_tendsto_zero`
  set C := max C₀ (max K C₂)
  have hreal : Tendsto (fun i => (eLpNorm (Pu i) 3 μ).toReal) atTop (𝓝 0) := by
    refine M12_tendsto_zero hp (X₀ := fun j₀ i => C₀ * 2 ^ j₀ * w i)
      (X₁ := fun j₀ _ => K * ((1 / 2 : ℝ) ^ j₀) ^ min 1 (p / 3 - 1)) (X₂ := fun _ i => C₂ * B i)
      (C := C) (fun i => ENNReal.toReal_nonneg) (fun j₀ i => ?_) (fun j₀ i => ?_) hw
      (fun j₀ i => ?_) hB (fun j₀ i => ?_)
    · exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg (nb₀ j₀ i) (nb₁ j₀)) (nb₂ i))
        (htri j₀ i)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (hw0 i)
    · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans' (le_max_right _ _)) (hB0 i)
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (by positivity)
  have h := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h
  exact h.congr fun i => ENNReal.ofReal_toReal (hfinite i)

end Interpolation

/-! ### Prop. M13 on the counting × measure space `Y = Γ_δ × ℝ^m` -/

section CapSpace

variable {α E Γ : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] [NormedAddCommGroup E]
  [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- **The `L^q(Y)` norm on `Y = Γ × α` with counting × `μ` measure** (the space of Prop. M13):
`‖𝒯f‖_{L^q(Y)}^q = Σ_γ ‖(𝒯f)_γ‖_{L^q(μ)}^q`. -/
theorem eLpNorm_count_prod_rpow {F : Γ × α → E}
    (hF : AEStronglyMeasurable F ((Measure.count : Measure Γ).prod μ)) {q : ℝ} (hq : 0 < q) :
    eLpNorm F (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod μ) ^ q
      = ∑ γ, eLpNorm (fun x => F (γ, x)) (ENNReal.ofReal q) μ ^ q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hsec : ∀ γ, AEStronglyMeasurable (fun x => F (γ, x)) μ := by
    have := hF.prodMk_left (μ := (Measure.count : Measure Γ))
    rwa [Measure.ae_count_iff] at this
  have hpow : ∀ (G : ℝ≥0∞), (G ^ (1 / q)) ^ q = G := fun G => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hF,
    ENNReal.toReal_ofReal hq.le, hpow,
    lintegral_prod _ (hF.eNorm.pow_const q), lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top (hsec γ),
    ENNReal.toReal_ofReal hq.le, hpow]

/-- **Prop. M13 (`eq:M13`) in `L³`**: if the cap operator `𝒯f = (χ_γ(D̂)f)_γ` satisfies the
Riesz–Thorin bound `‖𝒯f‖_{L³(Y)} ≤ C₂^{1−θ} (C_q N_δ^{1/q})^θ ‖f‖_{L³}` on `Y = Γ_δ × α` with
counting × `μ` measure, then `Σ_γ ‖χ_γ(D̂)f‖₃³ ≤ C₂^{3(1−θ)} C_q^{3θ} N_δ^{1/(q−2)} ‖f‖₃³`. -/
theorem M13_capSum_le {F : Γ × α → E}
    (hF : AEStronglyMeasurable F ((Measure.count : Measure Γ).prod μ)) {f : α → E}
    {q C₂ Cq : ℝ} (hq : 3 < q) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq)
    (hRT : eLpNorm F 3 ((Measure.count : Measure Γ).prod μ)
      ≤ ENNReal.ofReal (C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q))
        ^ capTheta q) * eLpNorm f 3 μ) :
    ∑ γ, eLpNorm (fun x => F (γ, x)) 3 μ ^ (3 : ℝ)
      ≤ ENNReal.ofReal (C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2))) * eLpNorm f 3 μ ^ (3 : ℝ) := by
  have hN : (0 : ℝ) ≤ Fintype.card Γ := Nat.cast_nonneg _
  have hpow : ∀ (x y : ℝ), 0 ≤ x → (x ^ y) ^ (3 : ℝ) = x ^ (3 * y) := fun x y hx => by
    rw [← Real.rpow_mul hx]; ring_nf
  have hcube : (C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q)
      ^ (3 : ℝ) = C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2)) := by
    have hexp : 1 / q * (3 * capTheta q) = 1 / (q - 2) := by
      rw [← (capTheta_spec hq).2.2.2]; ring
    rw [Real.mul_rpow (by positivity) (by positivity), hpow C₂ _ hC₂, hpow _ _ (by positivity),
      Real.mul_rpow hCq (by positivity), ← Real.rpow_mul hN, hexp]
    ring
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  rw [h3, ← eLpNorm_count_prod_rpow hF (by norm_num : (0 : ℝ) < 3), ← h3]
  calc eLpNorm F 3 ((Measure.count : Measure Γ).prod μ) ^ (3 : ℝ)
      ≤ (ENNReal.ofReal (C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q))
          ^ capTheta q) * eLpNorm f 3 μ) ^ (3 : ℝ) := ENNReal.rpow_le_rpow hRT (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hcube]

end CapSpace

/-! ### Prop. M19: trilinear Hölder bounds and the skew freezing cancellation -/

section Mixed

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Three-factor Hölder for a dominated integrand**: if `a⁻¹ + b⁻¹ + c⁻¹ = 1` and
`|e| ≤ |f g h|` a.e., then `|∫ e| ≤ ‖f‖_a ‖g‖_b ‖h‖_c`. -/
theorem norm_integral_le_holder3 {a b c : ℝ≥0∞} (habc : a⁻¹ + b⁻¹ + c⁻¹ = 1)
    {f g h e : α → ℝ} (hf : MemLp f a μ) (hg : MemLp g b μ) (hh : MemLp h c μ)
    (hm : AEStronglyMeasurable e μ) (he : ∀ᵐ x ∂μ, |e x| ≤ |f x * g x * h x|) :
    Integrable e μ ∧ ‖∫ x, e x ∂μ‖ ≤ (eLpNorm f a μ * eLpNorm g b μ * eLpNorm h c μ).toReal := by
  have : ENNReal.HolderTriple a b (a⁻¹ + b⁻¹)⁻¹ := ENNReal.HolderTriple.of a b
  have : ENNReal.HolderTriple (a⁻¹ + b⁻¹)⁻¹ c 1 := ⟨by rw [inv_inv, habc, inv_one]⟩
  have hfg : eLpNorm (fun x => f x * g x) (a⁻¹ + b⁻¹)⁻¹ μ ≤ eLpNorm f a μ * eLpNorm g b μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := a) (q := b)
      (fun x y : ℝ => x * y) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [norm_mul])
  have hfgh : eLpNorm (fun x => f x * g x * h x) 1 μ
      ≤ eLpNorm (fun x => f x * g x) (a⁻¹ + b⁻¹)⁻¹ μ * eLpNorm h c μ := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := (a⁻¹ + b⁻¹)⁻¹) (q := c) (r := 1)
      (f := fun x => f x * g x) (g := h) (fun x y : ℝ => x * y) 1 continuous_mul
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) hh.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [norm_mul])
    rwa [ENNReal.coe_one, one_mul] at this
  have hfin : eLpNorm f a μ * eLpNorm g b μ * eLpNorm h c μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.ne hg.ne) hh.ne
  have hmem : MemLp (fun x => f x * g x * h x) 1 μ :=
    (hfgh.trans (mul_le_mul_left hfg _)).trans_lt (lt_top_iff_ne_top.2 hfin)
  have hint := memLp_one_iff_integrable.mp hmem
  refine ⟨hint.norm.mono' hm (he.mono fun x hx => by simpa [Real.norm_eq_abs] using hx), ?_⟩
  refine (norm_integral_le_lintegral_norm e).trans (ENNReal.toReal_mono hfin ?_)
  calc ∫⁻ x, ENNReal.ofReal ‖e x‖ ∂μ ≤ ∫⁻ x, ‖f x * g x * h x‖ₑ ∂μ :=
        lintegral_mono_ae (he.mono fun x hx => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hx))
    _ ≤ eLpNorm (fun x => f x * g x * h x) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm f a μ * eLpNorm g b μ * eLpNorm h c μ := hfgh.trans (mul_le_mul_left hfg _)

/-- `ofReal` of three positive reals with reciprocals summing to one. -/
lemma ofReal_inv_sum_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x⁻¹ + y⁻¹ + z⁻¹ = 1) :
    (ENNReal.ofReal x)⁻¹ + (ENNReal.ofReal y)⁻¹ + (ENNReal.ofReal z)⁻¹ = 1 := by
  rw [← ENNReal.ofReal_inv_of_pos hx, ← ENNReal.ofReal_inv_of_pos hy,
    ← ENNReal.ofReal_inv_of_pos hz, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), h, ENNReal.ofReal_one]

/-- **The forcing exponents of Prop. M19**: `(p − 3)/p + 2/p + 1/p = 1`, i.e. the reciprocals of
`(p/(p−3), p/2, p)` sum to one in `ℝ≥0∞`. -/
theorem M19_forcing_exponents {p : ℝ} (hp : 3 < p) :
    (ENNReal.ofReal (p / (p - 3)))⁻¹ + (ENNReal.ofReal (p / 2))⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
  have h3 : 0 < p - 3 := by linarith
  refine ofReal_inv_sum_three (div_pos (by linarith) h3) (by linarith) (by linarith) ?_
  have : p ≠ 0 := by linarith
  field_simp; ring

/-- **The `t`-exponents of Prop. M19**, `t = p/(p−2)`: `1/t + 1/p + 1/p = 1`. -/
theorem M19_freeze_exponents {p : ℝ} (hp : 3 < p) :
    (ENNReal.ofReal (p / (p - 2)))⁻¹ + (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
  have h2 : 0 < p - 2 := by linarith
  refine ofReal_inv_sum_three (div_pos (by linarith) h2) (by linarith) (by linarith) ?_
  have : p ≠ 0 := by linarith
  field_simp; ring

/-- **The Hölder triple of the projection commutator**: `1/t = (p − 3)/p + 1/p`, so
`|V_k| ≤ m* |𝒜_r w_k|` lies in `L^t` (`t = p/(p−2)`). -/
theorem M19_holderTriple_t {p : ℝ} (hp : 3 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 3))) (ENNReal.ofReal p)
      (ENNReal.ofReal (p / (p - 2))) := by
  have h2 : 0 < p - 2 := by linarith
  have h3 : 0 < p - 3 := by linarith
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) h3), ← ENNReal.ofReal_inv_of_pos
    (by linarith), ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) h2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have : p ≠ 0 := by linarith
  field_simp; ring

/-- **`p/2` and `t = p/(p−2)` are Hölder conjugate** (the pairing of `(M20)` against the vector
Bernstein bound). -/
theorem M19_holderConjugate_t {p : ℝ} (hp : 3 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p / 2)) (ENNReal.ofReal (p / (p - 2))) := by
  have h2 : 0 < p - 2 := by linarith
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos
    (div_pos (by linarith) h2), ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one,
    ← ENNReal.ofReal_one]
  congr 1
  have : p ≠ 0 := by linarith
  field_simp; ring

/-- **The forcing term `E₁` of Prop. M19** (H\"older `(p/(p−3), p/2, p)`):
`|∫ m* Sq(d_kF) Sq(𝒜_r w_k)| ≤ ‖m*‖_{p/(p−3)} ‖Sq(d_kF)‖_{p/2} ‖Sq(𝒜_r w_k)‖_p`. -/
theorem M19_forcing_bound {p : ℝ} (hp : 3 < p) {mStar sqF sqA : α → ℝ}
    (hm : MemLp mStar (ENNReal.ofReal (p / (p - 3))) μ) (hF : MemLp sqF (ENNReal.ofReal (p / 2)) μ)
    (hA : MemLp sqA (ENNReal.ofReal p) μ) :
    ‖∫ x, mStar x * sqF x * sqA x ∂μ‖ ≤ (eLpNorm mStar (ENNReal.ofReal (p / (p - 3))) μ
      * eLpNorm sqF (ENNReal.ofReal (p / 2)) μ * eLpNorm sqA (ENNReal.ofReal p) μ).toReal :=
  (norm_integral_le_holder3 (M19_forcing_exponents hp) hm hF hA
    ((hm.aestronglyMeasurable.mul hF.aestronglyMeasurable).mul hA.aestronglyMeasurable)
    (Eventually.of_forall fun _ => le_rfl)).2

/-- **The projection commutator `E₂` of Prop. M19**: with `t = p/(p−2)`, first
`‖m* Sq(𝒜_r w_k)‖_t ≤ ‖m*‖_{p/(p−3)} ‖Sq(𝒜_r w_k)‖_p` (`M19_holderTriple_t`), then the pairing of
`L^{p/2}` against `L^t` (`M19_holderConjugate_t`). -/
theorem M19_commutator_bound {p : ℝ} (hp : 3 < p) {sqComm mStar sqA : α → ℝ}
    (hC : MemLp sqComm (ENNReal.ofReal (p / 2)) μ)
    (hm : MemLp mStar (ENNReal.ofReal (p / (p - 3))) μ) (hA : MemLp sqA (ENNReal.ofReal p) μ) :
    ‖∫ x, sqComm x * (mStar x * sqA x) ∂μ‖ ≤ (eLpNorm sqComm (ENNReal.ofReal (p / 2)) μ
      * eLpNorm mStar (ENNReal.ofReal (p / (p - 3))) μ * eLpNorm sqA (ENNReal.ofReal p) μ).toReal := by
  have := M19_holderTriple_t hp
  have := M19_holderConjugate_t hp
  have hmA : eLpNorm (fun x => mStar x * sqA x) (ENNReal.ofReal (p / (p - 2))) μ
      ≤ eLpNorm mStar (ENNReal.ofReal (p / (p - 3))) μ * eLpNorm sqA (ENNReal.ofReal p) μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ)
      (p := ENNReal.ofReal (p / (p - 3))) (q := ENNReal.ofReal p)
      (fun x y : ℝ => x * y) 1 continuous_mul hm.aestronglyMeasurable hA.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [norm_mul])
  have hCmA : eLpNorm (fun x => sqComm x * (mStar x * sqA x)) 1 μ
      ≤ eLpNorm sqComm (ENNReal.ofReal (p / 2)) μ
        * eLpNorm (fun x => mStar x * sqA x) (ENNReal.ofReal (p / (p - 2))) μ := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ)
      (p := ENNReal.ofReal (p / 2)) (q := ENNReal.ofReal (p / (p - 2))) (r := 1)
      (f := sqComm) (g := fun x => mStar x * sqA x) (fun x y : ℝ => x * y) 1 continuous_mul
      hC.aestronglyMeasurable (hm.aestronglyMeasurable.mul hA.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp [norm_mul])
    rwa [ENNReal.coe_one, one_mul] at this
  have hfin : eLpNorm sqComm (ENNReal.ofReal (p / 2)) μ
      * eLpNorm mStar (ENNReal.ofReal (p / (p - 3))) μ * eLpNorm sqA (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne hm.ne) hA.ne
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hfin ?_)
  calc ∫⁻ x, ENNReal.ofReal ‖sqComm x * (mStar x * sqA x)‖ ∂μ
      = ∫⁻ x, ‖sqComm x * (mStar x * sqA x)‖ₑ ∂μ := by simp_rw [ofReal_norm]
    _ ≤ eLpNorm (fun x => sqComm x * (mStar x * sqA x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ _ := hCmA.trans (by rw [mul_assoc]; exact mul_le_mul_right hmA _)

/-- **The skew freezing cancellation (Prop. M19, `lines 757–759`)**: for a symmetric coefficient
`𝔠` and a skew-adjoint `𝒜` on a real inner-product space (e.g. `L²`),
`2 ⟨X, 𝔠 𝒜 X⟩ = ⟨X, [𝔠, 𝒜] X⟩`, so the high–high frozen term only sees the commutator. -/
theorem skew_freezing_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c A : H →L[ℝ] H) (hc : ∀ x y, inner ℝ (c x) y = inner ℝ x (c y))
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) (X : H) :
    2 * inner ℝ X (c (A X)) = inner ℝ X (c (A X) - A (c X)) := by
  have h : inner ℝ X (A (c X)) = -inner ℝ X (c (A X)) := by
    rw [real_inner_comm, hA, hc]
  rw [inner_sub_right, h]; ring

lemma memLp_of_le_ofReal {f : α → ℝ} {q : ℝ≥0∞} {K : ℝ} (h : eLpNorm f q μ ≤ ENNReal.ofReal K) :
    MemLp f q μ := h.trans_lt ENNReal.ofReal_lt_top

lemma toReal_mul3_le {x y z : ℝ≥0∞} {a K : ℝ} (hK : 0 ≤ K) (ha : x.toReal ≤ a)
    (hy : y ≤ ENNReal.ofReal K) (hz : z ≤ ENNReal.ofReal K) :
    (x * y * z).toReal ≤ a * K * K := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hy' := ENNReal.toReal_le_of_le_ofReal hK hy
  have hz' := ENNReal.toReal_le_of_le_ofReal hK hz
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg.trans ha
  gcongr

end Mixed

/-! ### Non-vacuity -/

section Witnesses

lemma eLpNorm_const_dirac (c : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm (fun _ : Unit => c) q (Measure.dirac ()) = ‖c‖ₑ := by
  rw [eLpNorm_const c hq (NeZero.ne _), measure_univ, ENNReal.one_rpow, mul_one]

lemma enorm_inv_succ (i : ℕ) : ‖(1 : ℝ) / ((i : ℝ) + 1)‖ₑ = ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]

/-- **Prop. M12 in `L³`: the hypotheses are satisfiable with `‖P_b(D̂)u_0‖₃ = 1`** (`p = 4`,
`P_b(D̂)u_i ≡ 1/(i+1)` on a point mass, carried by `X₀`). -/
theorem exists_M12_eLpNorm_witness :
    ∃ (Pu : ℕ → Unit → ℝ) (X₀ X₁ X₂ : ℕ → ℕ → Unit → ℝ) (w B : ℕ → ℝ),
      eLpNorm (Pu 0) 3 (Measure.dirac ()) = 1 ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ B i) ∧
      (∀ j₀ i, Pu i = X₀ j₀ i + X₁ j₀ i + X₂ j₀ i) ∧
      (∀ j₀ i, AEStronglyMeasurable (X₁ j₀ i) (Measure.dirac ())) ∧
      (∀ j₀ i, eLpNorm (X₀ j₀ i) 3 (Measure.dirac ()) ≤ ENNReal.ofReal (1 * 2 ^ j₀ * w i)) ∧
      Tendsto w atTop (𝓝 0) ∧
      (∀ j₀ i, eLpNorm (X₂ j₀ i) 3 (Measure.dirac ()) ≤ ENNReal.ofReal (0 * B i)) ∧
      Tendsto B atTop (𝓝 0) ∧
      (∀ j₀ i, eLpNorm (X₁ j₀ i) (ENNReal.ofReal (4 / 2)) (Measure.dirac ())
        ≤ ENNReal.ofReal (0 * (1 / 2) ^ j₀)) ∧
      (∀ j₀ i, eLpNorm (X₁ j₀ i) (ENNReal.ofReal 4) (Measure.dirac ()) ≤ ENNReal.ofReal 0) := by
  refine ⟨fun i _ => 1 / ((i : ℝ) + 1), fun _ i _ => 1 / ((i : ℝ) + 1), fun _ _ => 0,
    fun _ _ => 0, fun i => 1 / ((i : ℝ) + 1), fun _ => 0, ?_, fun i => by positivity,
    fun _ => le_rfl, fun _ _ => by simp, fun _ _ => aestronglyMeasurable_zero, fun j₀ i => ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun _ _ => by simp, tendsto_const_nhds,
    fun _ _ => by simp, fun _ _ => by simp⟩
  · rw [eLpNorm_const_dirac _ (by norm_num)]; simp
  · rw [eLpNorm_const_dirac _ (by norm_num), enorm_inv_succ]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ 2 ^ j₀ := one_le_pow₀ one_le_two
    have h0 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by positivity
    nlinarith

/-- **Prop. M13 on `Y = Γ × α`: the hypotheses are satisfiable with a nonzero cap sum** (one cap on
a point mass, `q = 4`). -/
theorem exists_M13_witness :
    ∃ (F : Unit × Unit → ℝ) (f : Unit → ℝ),
      AEStronglyMeasurable F ((Measure.count : Measure Unit).prod (Measure.dirac ())) ∧
      eLpNorm F 3 ((Measure.count : Measure Unit).prod (Measure.dirac ()))
        ≤ ENNReal.ofReal (1 ^ (1 - capTheta 4) * (1 * (Fintype.card Unit : ℝ) ^ (1 / (4 : ℝ)))
          ^ capTheta 4) * eLpNorm f 3 (Measure.dirac ()) ∧
      ∑ γ, eLpNorm (fun x => F (γ, x)) 3 (Measure.dirac ()) ^ (3 : ℝ) = 1 := by
  have hF : AEStronglyMeasurable (fun _ : Unit × Unit => (1 : ℝ))
      ((Measure.count : Measure Unit).prod (Measure.dirac ())) := aestronglyMeasurable_const
  have hsum : ∑ γ : Unit, eLpNorm (fun _ : Unit => (1 : ℝ)) 3 (Measure.dirac ()) ^ (3 : ℝ) = 1 := by
    rw [eLpNorm_const_dirac _ (by norm_num)]; simp
  have hcube : eLpNorm (fun _ : Unit × Unit => (1 : ℝ)) 3
      ((Measure.count : Measure Unit).prod (Measure.dirac ())) ^ (3 : ℝ) = 1 := by
    have := eLpNorm_count_prod_rpow hF (q := 3) (by norm_num)
    rw [← ennreal_three_eq] at this
    rw [this]; exact hsum
  have hone : eLpNorm (fun _ : Unit × Unit => (1 : ℝ)) 3
      ((Measure.count : Measure Unit).prod (Measure.dirac ())) = 1 := by
    have h := congrArg (fun y : ℝ≥0∞ => y ^ (1 / 3 : ℝ)) hcube
    rwa [← ENNReal.rpow_mul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.one_rpow] at h
  refine ⟨fun _ => 1, fun _ => 1, hF, ?_, hsum⟩
  rw [hone, eLpNorm_const_dirac _ (by norm_num)]
  simp

/-- **Prop. M19 forcing bound: nonzero inputs** (`p = 4`, all three factors `≡ 1` on a point mass,
`∫ m* Sq(d_kF) Sq(𝒜_r w_k) = 1`). -/
theorem exists_M19_forcing_witness :
    ∃ (mStar sqF sqA : Unit → ℝ),
      MemLp mStar (ENNReal.ofReal (4 / (4 - 3))) (Measure.dirac ()) ∧
      MemLp sqF (ENNReal.ofReal (4 / 2)) (Measure.dirac ()) ∧
      MemLp sqA (ENNReal.ofReal 4) (Measure.dirac ()) ∧
      ∫ x, mStar x * sqF x * sqA x ∂(Measure.dirac ()) = 1 := by
  have hm : ∀ q : ℝ≥0∞, q ≠ 0 → MemLp (fun _ : Unit => (1 : ℝ)) q (Measure.dirac ()) := fun q hq => by
    rw [MemLp, eLpNorm_const_dirac _ hq]; simp
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, hm _ (by norm_num), hm _ (by norm_num),
    hm _ (by norm_num), ?_⟩
  simp

/-- **The skew cancellation is non-degenerate**: on `H = ℂ` (a real inner-product space), complex
conjugation is symmetric, multiplication by `i` is skew, and `⟨X, 𝔠𝒜X⟩ = −2 ≠ 0` at `X = 1 + i`. -/
theorem exists_skew_freezing_witness :
    ∃ (c A : ℂ →L[ℝ] ℂ) (X : ℂ), (∀ x y, inner ℝ (c x) y = inner ℝ x (c y)) ∧
      (∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) ∧ inner ℝ X (c (A X)) = -2 := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap, ContinuousLinearMap.mul ℝ ℂ Complex.I,
    1 + Complex.I, fun x y => ?_, fun x y => ?_, ?_⟩
  · simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.inner,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [ContinuousLinearMap.mul_apply', Complex.inner, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.mul_apply',
      Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      map_add, map_one, Complex.conj_I]
    norm_num

end Witnesses

end VacuumTransport

end
