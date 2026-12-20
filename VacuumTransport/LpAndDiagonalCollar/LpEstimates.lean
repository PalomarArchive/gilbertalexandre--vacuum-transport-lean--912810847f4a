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
* **Prop. M19** (`norm_integral_le_holder3`, `M19_forcing_bound`, `M19_commutator_bound`,
  `M19_holderTriple_t`, `M19_holderConjugate_t`, `skew_freezing_cancel`, `M19_tendsto_zero`): the
  Hölder triples `(p/(p−3), p/2, p)` and `(t, p, p)`, `t = p/(p−2)`, with their `ENNReal.HolderTriple`
  instances; the skew freezing identity `2⟨X, 𝔠𝒜X⟩ = ⟨X, [𝔠, 𝒜]X⟩` on any real inner-product space;
  and `Σ_k ∫ C_b ∂w_k · ∂V_k → 0` from `MixedTestInputs`.

What is not formalized: the Mikhlin multiplier bounds that produce the three pieces of M12, the
Riesz–Thorin theorem itself (its output is the hypothesis `hRT` of `M13_capSum_le`), and the pointwise
square-function, maximal-function and Hajłasz dominations of M19 (the fields `dom₁`–`dom₃`, `comm` of
`MixedTestInputs`). Everything downstream of those inputs is proved with genuine `eLpNorm`s.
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
    (he : ∀ᵐ x ∂μ, |e x| ≤ |f x * g x * h x|) :
    ‖∫ x, e x ∂μ‖ ≤ (eLpNorm f a μ * eLpNorm g b μ * eLpNorm h c μ).toReal := by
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
  norm_integral_le_holder3 (M19_forcing_exponents hp) hm hF hA (Eventually.of_forall fun _ => le_rfl)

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

/-- **The analytic inputs of Prop. M19** on a measure space `(α, μ)` and a real inner-product space
`H` (the `L²` pairing of the frozen term). The split `Σ_k ∫ C_b ∂w_k · ∂V_k = −E₁ − E₂ − E₃ − E₄`
comes from testing the band-localized equation against `V_k`. The fields `dom₁`–`dom₃` and `comm`
are the pointwise square-function, maximal-function and Hajłasz kernel dominations (Cauchy–Schwarz
in `k`, `(M18)`, `(M20)`, the vector Bernstein bound); they are hypotheses. The Hölder steps, the skew
cancellation and the limit are proved in `M19_tendsto_zero`. -/
structure MixedTestInputs (μ : Measure α) (p : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  hp : 3 < p
  /-- Integrand of `Σ_k ∫ C_b ∂w_k · ∂V_k`. -/
  mix : ℕ → α → ℝ
  /-- Integrands of the forcing `E₁`, the projection commutator `E₂` and the `∂m_k` part of `E₃`. -/
  e₁ : ℕ → α → ℝ
  e₂ : ℕ → α → ℝ
  e₃ : ℕ → α → ℝ
  /-- The high–high frozen part `∫ X_k · 𝔠_k 𝒜_{r,k} X_k = ⟨X, 𝔠 𝒜 X⟩`. -/
  X : ℕ → H
  c : ℕ → H →L[ℝ] H
  A : ℕ → H →L[ℝ] H
  c_symm : ∀ i x y, inner ℝ (c i x) y = inner ℝ x (c i y)
  A_skew : ∀ i x y, inner ℝ (A i x) y = -inner ℝ x (A i y)
  split : ∀ i, ∫ x, mix i x ∂μ = -(∫ x, e₁ i x ∂μ) - (∫ x, e₂ i x ∂μ) - (∫ x, e₃ i x ∂μ)
    - inner ℝ (X i) (c i (A i (X i)))
  /-- `m* = sup_k |m_k|`, `Sq(d_kF)`, `Sq(𝒜_r w_k)`, `Sq(2^k[d_k, B]∂w)`, `sup_k |∂m_k|`, `Sq(∂w_k)`,
  `Sq(Ξ_k * |∂w_k|)` and `M♯ = 𝓜(sup_k |∂𝔠_k|)`. -/
  mStar : ℕ → α → ℝ
  sqF : ℕ → α → ℝ
  sqA : ℕ → α → ℝ
  sqComm : ℕ → α → ℝ
  dm : ℕ → α → ℝ
  sqX : ℕ → α → ℝ
  sqXi : ℕ → α → ℝ
  Msharp : ℕ → α → ℝ
  /-- `‖B_i‖_∞`. -/
  Bsup : ℕ → ℝ
  dom₁ : ∀ i, ∀ᵐ x ∂μ, |e₁ i x| ≤ |mStar i x * sqF i x * sqA i x|
  dom₂ : ∀ i, ∀ᵐ x ∂μ, |e₂ i x| ≤ |sqComm i x * mStar i x * sqA i x|
  dom₃ : ∀ i, ∀ᵐ x ∂μ, |e₃ i x| ≤ |Bsup i * dm i x * sqX i x * sqA i x|
  comm : ∀ i, |inner ℝ (X i) (c i (A i (X i)) - A i (c i (X i)))|
    ≤ ∫ x, |Msharp i x * sqX i x * sqXi i x| ∂μ
  K : ℝ
  K_nonneg : 0 ≤ K
  mStar_lim : Tendsto (fun i => eLpNorm (mStar i) (ENNReal.ofReal (p / (p - 3))) μ) atTop (𝓝 0)
  Msharp_lim : Tendsto (fun i => eLpNorm (Msharp i) (ENNReal.ofReal (p / (p - 2))) μ) atTop (𝓝 0)
  Bsup_lim : Tendsto Bsup atTop (𝓝 0)
  mStar_mem : ∀ i, MemLp (mStar i) (ENNReal.ofReal (p / (p - 3))) μ
  Msharp_mem : ∀ i, MemLp (Msharp i) (ENNReal.ofReal (p / (p - 2))) μ
  sqF_le : ∀ i, eLpNorm (sqF i) (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal K
  sqA_le : ∀ i, eLpNorm (sqA i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K
  sqComm_le : ∀ i, eLpNorm (sqComm i) (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal K
  dm_le : ∀ i, eLpNorm (dm i) (ENNReal.ofReal (p / (p - 2))) μ ≤ ENNReal.ofReal K
  sqX_le : ∀ i, eLpNorm (sqX i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K
  sqXi_le : ∀ i, eLpNorm (sqXi i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K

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

/-- **Prop. M19 (`eq:M19`)**: under `MixedTestInputs`, `Σ_k ∫ C_b ∂w_k · ∂V_k → 0`. The forcing and
the projection commutator are bounded by the Hölder triple `(p/(p−3), p/2, p)`; the `∂m_k` part of
the frozen coefficient by `(t, p, p)`, `t = p/(p−2)`; the high–high part equals
`½ ⟨X, [𝔠, 𝒜]X⟩` by `skew_freezing_cancel` and is bounded by `(t, p, p)` again. The two
vanishing factors are `‖m*‖_{p/(p−3)} → 0` and `‖M♯‖_t → 0`, plus `‖B_i‖_∞ → 0`. -/
theorem M19_tendsto_zero {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : MixedTestInputs μ p H) : Tendsto (fun i => ∫ x, D.mix i x ∂μ) atTop (𝓝 0) := by
  have hp := D.hp
  set pM := ENNReal.ofReal (p / (p - 3))
  set pT := ENNReal.ofReal (p / (p - 2))
  set a : ℕ → ℝ := fun i => (eLpNorm (D.mStar i) pM μ).toReal
  set b : ℕ → ℝ := fun i => (eLpNorm (D.Msharp i) pT μ).toReal
  have hK := D.K_nonneg
  have hexp₂ : (ENNReal.ofReal (p / 2))⁻¹ + pM⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
    rw [add_comm (ENNReal.ofReal (p / 2))⁻¹]; exact M19_forcing_exponents hp
  have h₁ : ∀ i, |∫ x, D.e₁ i x ∂μ| ≤ a i * D.K * D.K := fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_holder3 (M19_forcing_exponents hp) (D.mStar_mem i)
      (memLp_of_le_ofReal (D.sqF_le i)) (memLp_of_le_ofReal (D.sqA_le i)) (D.dom₁ i)).trans
      (toReal_mul3_le hK le_rfl (D.sqF_le i) (D.sqA_le i))
  have h₂ : ∀ i, |∫ x, D.e₂ i x ∂μ| ≤ a i * D.K * D.K := fun i => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_holder3 hexp₂ (memLp_of_le_ofReal (D.sqComm_le i)) (D.mStar_mem i)
      (memLp_of_le_ofReal (D.sqA_le i)) (D.dom₂ i)).trans ?_
    rw [show eLpNorm (D.sqComm i) (ENNReal.ofReal (p / 2)) μ * eLpNorm (D.mStar i) pM μ
        * eLpNorm (D.sqA i) (ENNReal.ofReal p) μ = eLpNorm (D.mStar i) pM μ
        * eLpNorm (D.sqA i) (ENNReal.ofReal p) μ * eLpNorm (D.sqComm i) (ENNReal.ofReal (p / 2)) μ
        by ring]
    exact toReal_mul3_le hK le_rfl (D.sqA_le i) (D.sqComm_le i)
  have h₃ : ∀ i, |∫ x, D.e₃ i x ∂μ| ≤ abs (D.Bsup i) * D.K * D.K * D.K := fun i => by
    rw [← Real.norm_eq_abs]
    have hBdm : eLpNorm (fun x => D.Bsup i * D.dm i x) pT μ
        = ‖D.Bsup i‖ₑ * eLpNorm (D.dm i) pT μ := by
      rw [show (fun x => D.Bsup i * D.dm i x) = D.Bsup i • D.dm i from rfl]
      exact eLpNorm_const_smul _ _ _ _
    have hmem : MemLp (fun x => D.Bsup i * D.dm i x) pT μ := by
      rw [MemLp, hBdm]
      exact ENNReal.mul_lt_top eNorm_lt_top (memLp_of_le_ofReal (D.dm_le i))
    refine (norm_integral_le_holder3 (M19_freeze_exponents hp) hmem
      (memLp_of_le_ofReal (D.sqX_le i)) (memLp_of_le_ofReal (D.sqA_le i)) (D.dom₃ i)).trans ?_
    rw [hBdm]
    refine toReal_mul3_le hK ?_ (D.sqX_le i) (D.sqA_le i)
    rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hK (D.dm_le i)) (abs_nonneg _)
  have h₄ : ∀ i, |inner ℝ (D.X i) (D.c i (D.A i (D.X i)))| ≤ 1 / 2 * (b i * D.K * D.K) := fun i => by
    have hcan := skew_freezing_cancel (D.c i) (D.A i) (D.c_symm i) (D.A_skew i) (D.X i)
    have hint : ∫ x, |D.Msharp i x * D.sqX i x * D.sqXi i x| ∂μ ≤ b i * D.K * D.K := by
      have := norm_integral_le_holder3 (M19_freeze_exponents hp) (D.Msharp_mem i)
        (memLp_of_le_ofReal (D.sqX_le i)) (memLp_of_le_ofReal (D.sqXi_le i))
        (e := fun x => |D.Msharp i x * D.sqX i x * D.sqXi i x|)
        (Eventually.of_forall fun x => by rw [abs_abs])
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at this
      exact this.trans (toReal_mul3_le hK le_rfl (D.sqX_le i) (D.sqXi_le i))
    have := (D.comm i).trans hint
    rw [← hcan, abs_mul, abs_two] at this
    linarith
  -- the bound and its limit
  have hbound : ∀ i, ‖∫ x, D.mix i x ∂μ‖ ≤ a i * D.K * D.K + a i * D.K * D.K
      + abs (D.Bsup i) * D.K * D.K * D.K + 1 / 2 * (b i * D.K * D.K) := fun i => by
    rw [Real.norm_eq_abs, D.split i]
    have e1 := h₁ i; have e2 := h₂ i; have e3 := h₃ i; have e4 := h₄ i
    have t1 := abs_sub (-(∫ x, D.e₁ i x ∂μ) - (∫ x, D.e₂ i x ∂μ) - (∫ x, D.e₃ i x ∂μ))
      (inner ℝ (D.X i) (D.c i (D.A i (D.X i))))
    have t2 := abs_sub (-(∫ x, D.e₁ i x ∂μ) - (∫ x, D.e₂ i x ∂μ)) (∫ x, D.e₃ i x ∂μ)
    have t3 := abs_sub (-(∫ x, D.e₁ i x ∂μ)) (∫ x, D.e₂ i x ∂μ)
    rw [abs_neg] at t3
    linarith
  have ha : Tendsto a atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp D.mStar_lim
    rw [ENNReal.toReal_zero] at this
    exact this
  have hb : Tendsto b atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp D.Msharp_lim
    rw [ENNReal.toReal_zero] at this
    exact this
  have hB : Tendsto (fun i => abs (D.Bsup i)) atTop (𝓝 0) := by
    simpa using D.Bsup_lim.abs
  refine squeeze_zero_norm hbound ?_
  have := ((((ha.mul_const D.K).mul_const D.K).add ((ha.mul_const D.K).mul_const D.K)).add
    (((hB.mul_const D.K).mul_const D.K).mul_const D.K)).add
      (((hb.mul_const D.K).mul_const D.K).const_mul (1 / 2))
  simpa using this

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

/-- **`MixedTestInputs` is satisfiable with a nonzero mixed pairing**: on a point mass, with the
forcing `E₁ = 1/(i+1)` dominated by `m* = 1/(i+1)`, `∫ mix_0 = −1`. -/
theorem exists_MixedTestInputs_witness :
    ∃ D : MixedTestInputs (Measure.dirac ()) 4 ℝ, ∫ x, D.mix 0 x ∂(Measure.dirac ()) = -1 := by
  have hconst : ∀ (c : ℝ) (q : ℝ≥0∞), q ≠ 0 →
      eLpNorm (fun _ : Unit => c) q (Measure.dirac ()) = ‖c‖ₑ := fun c q hq => eLpNorm_const_dirac c hq
  have hq1 : ENNReal.ofReal (4 / (4 - 3)) ≠ 0 := by norm_num
  have hq2 : ENNReal.ofReal (4 / (4 - 2)) ≠ 0 := by norm_num
  have hq3 : ENNReal.ofReal (4 / 2) ≠ 0 := by norm_num
  have hq4 : ENNReal.ofReal 4 ≠ 0 := by norm_num
  refine ⟨{
    hp := by norm_num
    mix := fun i _ => -(1 / ((i : ℝ) + 1))
    e₁ := fun i _ => 1 / ((i : ℝ) + 1)
    e₂ := fun _ _ => 0
    e₃ := fun _ _ => 0
    X := fun _ => 0
    c := fun _ => 0
    A := fun _ => 0
    c_symm := fun _ _ _ => by simp
    A_skew := fun _ _ _ => by simp
    split := fun i => by simp
    mStar := fun i _ => 1 / ((i : ℝ) + 1)
    sqF := fun _ _ => 1
    sqA := fun _ _ => 1
    sqComm := fun _ _ => 0
    dm := fun _ _ => 0
    sqX := fun _ _ => 0
    sqXi := fun _ _ => 0
    Msharp := fun _ _ => 0
    Bsup := fun _ => 0
    dom₁ := fun _ => Eventually.of_forall fun _ => by simp
    dom₂ := fun _ => Eventually.of_forall fun _ => by simp
    dom₃ := fun _ => Eventually.of_forall fun _ => by simp
    comm := fun _ => by simp
    K := 1
    K_nonneg := zero_le_one
    mStar_lim := ?_
    Msharp_lim := by simp [hconst _ _ hq2]
    Bsup_lim := tendsto_const_nhds
    mStar_mem := fun i => by rw [MemLp, hconst _ _ hq1]; exact eNorm_lt_top
    Msharp_mem := fun i => by rw [MemLp, hconst _ _ hq2]; exact eNorm_lt_top
    sqF_le := fun _ => by rw [hconst _ _ hq3]; simp
    sqA_le := fun _ => by rw [hconst _ _ hq4]; simp
    sqComm_le := fun _ => by rw [hconst _ _ hq3]; simp
    dm_le := fun _ => by rw [hconst _ _ hq2]; simp
    sqX_le := fun _ => by rw [hconst _ _ hq4]; simp
    sqXi_le := fun _ => by rw [hconst _ _ hq4]; simp }, ?_⟩
  · simp_rw [hconst _ _ hq1, enorm_inv_succ]
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  · simp

end Witnesses

end VacuumTransport

end
