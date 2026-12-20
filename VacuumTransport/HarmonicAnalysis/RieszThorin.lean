module

public import VacuumTransport.HarmonicAnalysis.Interpolation

/-!
# The Riesz–Thorin theorem and the sharp cap interpolation of Proposition 19

* `eLpNorm_le_of_forall_simpleFunc` (**norming of `L^q` by simple functions**, `1 ≤ q ≤ ∞`,
  `σ`-finite target): `|∫ h g| ≤ C ‖g‖_{q'}` for all integrable simple `g` implies `‖h‖_q ≤ C`.
  The dual test function `conj(h/|h|) |h|^{q−1} 1_S` on the exhausting sets
  `S = spanningSets ∩ {|h| ≤ n}` is approximated by simple functions of smaller modulus
  (`exists_simpleFunc_norm_le_tendsto`).
* `riesz_thorin_bilinear_core`, `riesz_thorin_bilinear`: for a `ℂ`-linear operator `T` on simple
  functions (`IsAELinear`) bounded `L^{p_j} → L^{q_j}` with constants `M_j`,
  `|∫ T f · g| ≤ M₀^{1−θ} M₁^θ ‖f‖_{p_θ} ‖g‖_{q_θ'}`, by Hadamard's three lines
  (`hadamard_three_lines`) applied to the entire function
  `F(z) = ∫ T(|f|^{r(z)} f/|f|) |g|^{s(z)} g/|g|`, a finite exponential sum
  (`integral_map_mul_map_eq_sum`).
* `riesz_thorin_interpolation` (**Riesz–Thorin**): `‖T f‖_{q_θ} ≤ M₀^{1−θ} M₁^θ ‖f‖_{p_θ}` for all
  `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞` and `θ ∈ [0, 1]`; `riesz_thorin_of_tendsto` extends the bound to limits
  (`fₙ → f` in `L^{p_θ}`, `T fₙ → T' f` a.e.) by Fatou.
* `M13_eLpNorm_le_rieszThorin`, `M13_capSum_le_rieszThorin` (**Proposition 19, `(M13)`, sharp**):
  for a `ℂ`-linear cap operator on `Y = Γ × α` with `L²` bound `C₂` and `L^q` bound `C_q N^{1/q}`,
  `‖S f‖_{L³(Y)} ≤ C₂^{1−θ} (C_q N^{1/q})^θ ‖f‖₃` and
  `Σ_γ ‖(S f)_γ‖₃³ ≤ C₂^{3(1−θ)} C_q^{3θ} N^{1/(q−2)} ‖f‖₃³` for every `q ≥ 3` and `f ∈ L³`, with
  constant `1` (the Marcinkiewicz factor `K_q` and the restriction `q > 3` of
  `M13_capSum_le_of_endpoint_bounds` are removed). The extension from simple functions splits
  `f − fₙ` into an `L²` part (`|f| > 1`) and an `L^q` part (`|f| ≤ 1`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace VacuumTransport

local infixr:25 " →ₛ " => SimpleFunc

section Duality

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- Every measurable `G : β → ℂ` is the pointwise limit of simple functions `gₙ` with
`‖gₙ x‖ ≤ ‖G x‖` (a unimodular simple approximation of the phase times `eapprox ‖G‖`). -/
lemma exists_simpleFunc_norm_le_tendsto {G : β → ℂ} (hG : Measurable G) :
    ∃ g : ℕ → β →ₛ ℂ, (∀ n x, ‖g n x‖ ≤ ‖G x‖) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)) := by
  set u : β → ℂ := fun x => ((‖G x‖⁻¹ : ℝ) : ℂ) * G x with hu_def
  have hu : Measurable u := (Complex.measurable_ofReal.comp hG.norm.inv).mul hG
  have hu1 : ∀ x, u x ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro x
    rw [Metric.mem_closedBall, dist_zero_right, hu_def, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_norm]
    rcases eq_or_ne (G x) 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  set U : ℕ → β →ₛ ℂ := fun n => SimpleFunc.approxOn u hu (Metric.closedBall 0 1) 0 h0 n
  set A : ℕ → β →ₛ ℝ≥0∞ := fun n => SimpleFunc.eapprox (fun x => ‖G x‖ₑ) n
  have hA_le : ∀ n x, A n x ≤ ‖G x‖ₑ := by
    intro n x
    rw [← SimpleFunc.iSup_eapprox_apply hG.eNorm x]
    exact le_iSup (fun n => (SimpleFunc.eapprox (fun x => ‖G x‖ₑ) n) x) n
  refine ⟨fun n => U n * (A n).map (fun t : ℝ≥0∞ => ((t.toReal : ℝ) : ℂ)), ?_, ?_⟩
  · intro n x
    simp only [mul_apply, SimpleFunc.coe_map, Function.comp_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, ENNReal.abs_toReal]
    have hU : ‖U n x‖ ≤ 1 := by
      have := SimpleFunc.approxOn_mem hu h0 n x
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hAx : (A n x).toReal ≤ ‖G x‖ := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono eNorm_ne_top (hA_le n x)
    calc ‖U n x‖ * (A n x).toReal ≤ 1 * ‖G x‖ :=
          mul_le_mul hU hAx ENNReal.toReal_nonneg zero_le_one
      _ = ‖G x‖ := one_mul _
  · intro x
    have hUx : Tendsto (fun n => U n x) atTop (𝓝 (u x)) :=
      SimpleFunc.tendsto_approxOn hu h0 (subset_closure (hu1 x))
    have hAx : Tendsto (fun n => (A n x).toReal) atTop (𝓝 ‖G x‖) := by
      rw [← toReal_eNorm]
      exact (ENNReal.tendsto_toReal eNorm_ne_top).comp
        (SimpleFunc.tendsto_eapprox hG.eNorm x)
    have hlim : u x * ((‖G x‖ : ℝ) : ℂ) = G x := by
      rcases eq_or_ne (G x) 0 with h | h
      · simp [hu_def, h]
      · have hn : (‖G x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
        simp only [hu_def, Complex.ofReal_inv]
        field_simp
    rw [← hlim]
    simp only [mul_apply, SimpleFunc.coe_map, Function.comp_apply]
    exact hUx.mul ((Complex.continuous_ofReal.tendsto _).comp hAx)

/-- Transfer of a duality bound from simple test functions to a bounded measurable `G` with
finite-measure support, on which `h` is bounded. -/
lemma enorm_integral_mul_le_of_simple {h : β → ℂ} {C : ℝ≥0∞} {q' : ℝ≥0∞}
    (hC : ∀ g : β →ₛ ℂ, Integrable g ν → Integrable (fun x => h x * g x) ν →
      ‖∫ x, h x * g x ∂ν‖ₑ ≤ C * eLpNorm g q' ν)
    {G : β → ℂ} (hG : Measurable G) {S : Set β} (hS : MeasurableSet S) (hSν : ν S < ∞)
    {a b : ℝ} (hGb : ∀ x, ‖G x‖ ≤ S.indicator (fun _ => a) x) (hhb : ∀ x ∈ S, ‖h x‖ ≤ b)
    (hh : AEStronglyMeasurable h ν) :
    ‖∫ x, h x * G x ∂ν‖ₑ ≤ C * eLpNorm G q' ν := by
  obtain ⟨g, hg_le, hg_lim⟩ := exists_simpleFunc_norm_le_tendsto hG
  have hbound_int : Integrable (S.indicator fun _ => a) ν :=
    (integrableOn_const hSν.ne).integrable_indicator hS
  have hb2 : Integrable (S.indicator fun _ => b * a) ν :=
    (integrableOn_const hSν.ne).integrable_indicator hS
  have hprod_le : ∀ (k : β → ℂ), (∀ x, ‖k x‖ ≤ ‖G x‖) →
      ∀ x, ‖h x * k x‖ ≤ S.indicator (fun _ => b * a) x := by
    intro k hk x
    by_cases hx : x ∈ S
    · have ha := hGb x
      rw [indicator_of_mem hx] at ha ⊢
      rw [norm_mul]
      exact mul_le_mul (hhb x hx) ((hk x).trans ha) (norm_nonneg _)
        ((norm_nonneg _).trans (hhb x hx))
    · have ha := hGb x
      rw [indicator_of_notMem hx] at ha ⊢
      have : k x = 0 := norm_le_zero_iff.1 ((hk x).trans ha)
      simp [this]
  have hg_int : ∀ n, Integrable (g n) ν := fun n =>
    Integrable.mono' hbound_int (g n).aestronglyMeasurable
      (Eventually.of_forall fun x => (hg_le n x).trans (hGb x))
  have hhg_int : ∀ n, Integrable (fun x => h x * g n x) ν := fun n =>
    Integrable.mono' hb2 (hh.mul (g n).aestronglyMeasurable)
      (Eventually.of_forall (hprod_le (g n) (hg_le n)))
  have hlim : Tendsto (fun n => ∫ x, h x * g n x ∂ν) atTop (𝓝 (∫ x, h x * G x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (S.indicator fun _ => b * a)
      (fun n => (hhg_int n).aestronglyMeasurable) hb2
      (fun n => Eventually.of_forall (hprod_le (g n) (hg_le n)))
      (Eventually.of_forall fun x => (hg_lim x).const_mul (h x))
  have hle : ∀ n, ‖∫ x, h x * g n x ∂ν‖ₑ ≤ C * eLpNorm G q' ν := fun n =>
    (hC (g n) (hg_int n) (hhg_int n)).trans
      (mul_le_mul_right (eLpNorm_mono (g n).aestronglyMeasurable fun x => hg_le n x) _)
  exact le_of_tendsto' (continuous_eNorm.tendsto _ |>.comp hlim) hle

/-- The phase `z/|z|` (and `0` at `z = 0`). -/
def phase (z : ℂ) : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z

lemma measurable_phase : Measurable phase :=
  (Complex.measurable_ofReal.comp measurable_norm.inv).mul measurable_id

lemma norm_phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  rw [phase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma mul_conj_phase (z : ℂ) : z * conj (phase z) = (‖z‖ : ℂ) := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  rw [phase, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm z, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

/-- The exhausting sets `Sₙ = spanningSets ν n ∩ {‖h‖ ≤ n}`. -/
def exhaust (ν : Measure β) [SigmaFinite ν] (h : β → ℂ) (n : ℕ) : Set β :=
  spanningSets ν n ∩ {x | ‖h x‖ ≤ n}

lemma measurableSet_exhaust [SigmaFinite ν] {h : β → ℂ} (hh : Measurable h) (n : ℕ) :
    MeasurableSet (exhaust ν h n) :=
  (measurableSet_spanningSets ν n).inter (measurableSet_le hh.norm measurable_const)

lemma measure_exhaust_lt_top [SigmaFinite ν] (h : β → ℂ) (n : ℕ) : ν (exhaust ν h n) < ∞ :=
  (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top ν n)

lemma monotone_exhaust [SigmaFinite ν] (h : β → ℂ) : Monotone (exhaust ν h) := by
  intro n k hnk x hx
  refine ⟨monotone_spanningSets ν hnk hx.1, ?_⟩
  have hx2 : ‖h x‖ ≤ n := hx.2
  exact hx2.trans (Nat.cast_le.2 hnk)

lemma exists_mem_exhaust [SigmaFinite ν] (h : β → ℂ) (x : β) : ∃ n, x ∈ exhaust ν h n := by
  obtain ⟨N, hN⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ x : x ∈ ⋃ n, spanningSets ν n)
  obtain ⟨M, hM⟩ := exists_nat_ge ‖h x‖
  refine ⟨max N M, monotone_spanningSets ν (le_max_left N M) hN, ?_⟩
  exact hM.trans (Nat.cast_le.2 (le_max_right N M))

/-- The `L^∞` case of norming. -/
lemma eLpNorm_top_le_of_forall_simpleFunc [SigmaFinite ν] {h : β → ℂ} (hh : Measurable h)
    {C : ℝ≥0∞}
    (hC : ∀ g : β →ₛ ℂ, Integrable g ν → Integrable (fun x => h x * g x) ν →
      ‖∫ x, h x * g x ∂ν‖ₑ ≤ C * eLpNorm g 1 ν) :
    eLpNorm h ∞ ν ≤ C := by
  by_contra hlt
  push Not at hlt
  rw [eLpNorm_exponent_top hh.aestronglyMeasurable] at hlt
  obtain ⟨t, hCt, ht⟩ := exists_between hlt
  have htop : t ≠ ∞ := (ht.trans_le le_top).ne
  set P : Set β := {x | t < ‖h x‖ₑ} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const hh.eNorm
  have hP0 : ν P ≠ 0 := by
    intro h0
    have : eLpNormEssSup h ν ≤ t := eLpNormEssSup_le_of_ae_eNorm_bound (by
      rw [ae_iff]; simpa [hP, not_le] using h0)
    exact absurd ht (not_lt.2 this)
  obtain ⟨n, hn⟩ : ∃ n, ν (P ∩ exhaust ν h n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP0
    have hcov : P = ⋃ n, P ∩ exhaust ν h n := by
      ext x
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hx => ⟨_, hx, (exists_mem_exhaust h x).choose_spec⟩, fun ⟨_, hx, _⟩ => hx⟩
    rw [hcov]
    exact measure_iUnion_null hall
  set A := P ∩ exhaust ν h n
  have hAm : MeasurableSet A := hPm.inter (measurableSet_exhaust hh n)
  have hAfin : ν A < ∞ := (measure_mono inter_subset_right).trans_lt (measure_exhaust_lt_top h n)
  set G : β → ℂ := A.indicator fun x => conj (phase (h x)) with hG
  have hGm : Measurable G :=
    ((Complex.continuous_conj.measurable.comp (measurable_phase.comp hh))).indicator hAm
  have hGb : ∀ x, ‖G x‖ ≤ A.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hG, indicator_of_mem hx, Complex.norm_conj]; exact norm_phase_le _
    · simp [hG, indicator_of_notMem hx]
  have hhb : ∀ x ∈ A, ‖h x‖ ≤ (n : ℝ) := fun x hx => hx.2.2
  have hbound := enorm_integral_mul_le_of_simple hC hGm hAm hAfin hGb hhb
    hh.aestronglyMeasurable
  have hhG : (fun x => h x * G x) = fun x => ((A.indicator (fun x => ‖h x‖) x : ℝ) : ℂ) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [hG, indicator_of_mem hx, mul_conj_phase]
    · simp [hG, indicator_of_notMem hx]
  have hint : Integrable (A.indicator fun x => ‖h x‖) ν := by
    refine Integrable.mono' ((integrableOn_const (C := (n : ℝ)) hAfin.ne).integrable_indicator hAm)
      (hh.norm.aestronglyMeasurable.indicator hAm) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp [indicator_of_mem hx, hhb x hx]
    · simp [indicator_of_notMem hx]
  have hval : ‖∫ x, h x * G x ∂ν‖ₑ = ∫⁻ x in A, ‖h x‖ₑ ∂ν := by
    rw [hhG, integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x => indicator_nonneg (fun _ _ => norm_nonneg _) x),
      ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => norm_nonneg _) x),
      ← lintegral_indicator hAm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp [indicator_of_mem hx, ofReal_norm]
    · simp [indicator_of_notMem hx]
  have hlow : t * ν A ≤ ∫⁻ x in A, ‖h x‖ₑ ∂ν := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono hh.eNorm fun x hx => hx.1.le
  have hnorm1 : eLpNorm G 1 ν ≤ ν A := by
    calc eLpNorm G 1 ν ≤ eLpNorm (A.indicator fun _ => (1 : ℝ)) 1 ν :=
          eLpNorm_mono hGm.aestronglyMeasurable fun x => by
            simpa [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)]
              using hGb x
      _ = ν A := by
          rw [eLpNorm_indicator_const hAm.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]; simp
  have hA0 : ν A ≠ 0 := hn
  have key : t * ν A ≤ C * ν A :=
    hlow.trans (hval ▸ hbound |>.trans (mul_le_mul_right hnorm1 _))
  have : t ≤ C := (ENNReal.mul_le_mul_iff_left hA0 hAfin.ne).1 key
  exact absurd hCt (not_lt.2 this)

/-- One step of the finite-exponent norming: on a set `S` of finite measure where `|h| ≤ b`,
`∫_S |h|^Q ≤ C^Q`, tested against the dual function `conj(h/|h|) |h|^{Q-1} 1_S`. -/
lemma lintegral_indicator_rpow_le_of_forall_simpleFunc {h : β → ℂ} (hh : Measurable h)
    {Q : ℝ} (hQ : 1 ≤ Q) {q' : ℝ≥0∞} (hq' : q'⁻¹ = ENNReal.ofReal (1 - 1 / Q)) {C : ℝ≥0∞}
    (hC : ∀ g : β →ₛ ℂ, Integrable g ν → Integrable (fun x => h x * g x) ν →
      ‖∫ x, h x * g x ∂ν‖ₑ ≤ C * eLpNorm g q' ν)
    {S : Set β} (hS : MeasurableSet S) (hSν : ν S < ∞) {b : ℝ}
    (hhb : ∀ x ∈ S, ‖h x‖ ≤ b) :
    ∫⁻ x, ‖S.indicator h x‖ₑ ^ Q ∂ν ≤ C ^ Q := by
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ
  set I := ∫⁻ x, ‖S.indicator h x‖ₑ ^ Q ∂ν with hI
  set G : β → ℂ := S.indicator fun x => conj (phase (h x)) * ((‖h x‖ ^ (Q - 1) : ℝ) : ℂ)
    with hG
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ hS
    exact (Complex.continuous_conj.measurable.comp (measurable_phase.comp hh)).mul
      (Complex.measurable_ofReal.comp (hh.norm.pow_const _))
  have hGb : ∀ x, ‖G x‖ ≤ S.indicator (fun _ => b ^ (Q - 1)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hG, indicator_of_mem hx, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖phase (h x)‖ * ‖h x‖ ^ (Q - 1) ≤ 1 * b ^ (Q - 1) :=
            mul_le_mul (norm_phase_le _) (Real.rpow_le_rpow (norm_nonneg _) (hhb x hx)
              (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
        _ = b ^ (Q - 1) := one_mul _
    · simp [hG, indicator_of_notMem hx]
  have hpow : ∀ x : β, ‖h x‖ * ‖h x‖ ^ (Q - 1) = ‖h x‖ ^ Q := by
    intro x
    rcases eq_or_ne ‖h x‖ 0 with h0 | h0
    · rw [h0, zero_mul, Real.zero_rpow hQ0.ne']
    · rw [Real.rpow_sub_one h0, mul_div_cancel₀ _ h0]
  have hhG : (fun x => h x * G x) = fun x => ((S.indicator (fun x => ‖h x‖ ^ Q) x : ℝ) : ℂ) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [hG, indicator_of_mem hx, ← mul_assoc, mul_conj_phase]
      push_cast [← hpow x]
      ring
    · simp [hG, indicator_of_notMem hx]
  have hint : Integrable (S.indicator fun x => ‖h x‖ ^ Q) ν := by
    refine Integrable.mono' ((integrableOn_const (C := b ^ Q) hSν.ne).integrable_indicator hS)
      ((hh.norm.pow_const Q).aestronglyMeasurable.indicator hS) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hhb x hx) hQ0.le
    · simp [indicator_of_notMem hx]
  have hpt : ∀ x, ENNReal.ofReal (S.indicator (fun x => ‖h x‖ ^ Q) x) = ‖S.indicator h x‖ₑ ^ Q := by
    intro x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ0.le, ofReal_norm]
    · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hQ0]
  have hval : ‖∫ x, h x * G x ∂ν‖ₑ = I := by
    rw [hhG, integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x => indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) x),
      ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => indicator_nonneg (fun _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _) x), hI]
    exact lintegral_congr hpt
  have hIfin : I < ∞ := by
    calc I ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal b ^ Q) x ∂ν := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ S
          · simp only [indicator_of_mem hx]
            have hle : ‖h x‖ₑ ≤ ENNReal.ofReal b := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hhb x hx)
            exact ENNReal.rpow_le_rpow hle hQ0.le
          · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hQ0]
      _ = ENNReal.ofReal b ^ Q * ν S := lintegral_indicator_const hS _
      _ < ∞ := ENNReal.mul_lt_top (by finiteness) hSν
  have hGnorm : eLpNorm G q' ν ≤ I ^ (1 - 1 / Q) := by
    rcases eq_or_lt_of_le hQ with hQ1 | hQ1
    · -- `Q = 1`, `q' = ∞`
      subst hQ1
      have hq'top : q' = ∞ := by simpa using hq'
      subst hq'top
      simp only [div_one, sub_self, ENNReal.rpow_zero]
      rw [eLpNorm_exponent_top hGm.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall fun x => ?_) |>.trans
        (by simp)
      by_cases hx : x ∈ S
      · simp only [hG, indicator_of_mem hx, sub_self, Real.rpow_zero, Complex.ofReal_one, mul_one,
          Complex.norm_conj]
        exact norm_phase_le _
      · simp [hG, indicator_of_notMem hx]
    · -- `Q > 1`, `q' = Q/(Q-1)` finite
      have hpos : 0 < 1 - 1 / Q := by
        rw [sub_pos, div_lt_one hQ0]; exact hQ1
      set Q' := 1 / (1 - 1 / Q) with hQ'
      have hQ'pos : 0 < Q' := by positivity
      have hq'eq : q' = ENNReal.ofReal Q' := by
        rw [← inv_inv q', hq', hQ', ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one]
        exact (one_div _).symm
      have hexp : (Q - 1) * Q' = Q := by rw [hQ']; field_simp
      rw [hq'eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hQ'pos)
        ENNReal.ofReal_ne_top hGm.aestronglyMeasurable, ENNReal.toReal_ofReal hQ'pos.le]
      have h1 : 1 / Q' = 1 - 1 / Q := by rw [hQ']; field_simp
      rw [h1]
      refine ENNReal.rpow_le_rpow (le_of_eq (lintegral_congr fun x => ?_)) hpos.le
      by_cases hx : x ∈ S
      · simp only [hG, indicator_of_mem hx]
        rcases eq_or_ne (h x) 0 with h0 | h0
        · simp [h0, phase, ENNReal.zero_rpow_of_pos hQ'pos, ENNReal.zero_rpow_of_pos hQ0]
        · rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            hQ'pos.le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ0.le]
          congr 1
          rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have hph : ‖phase (h x)‖ = 1 := by
            rw [phase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
          rw [hph, one_mul, ← Real.rpow_mul (norm_nonneg _), hexp]
      · simp [hG, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hQ'pos,
          ENNReal.zero_rpow_of_pos hQ0]
  have hkey : I ≤ C * I ^ (1 - 1 / Q) := by
    have := enorm_integral_mul_le_of_simple hC hGm hS hSν hGb (b := b) hhb hh.aestronglyMeasurable
    rw [hval] at this
    exact this.trans (mul_le_mul_right hGnorm _)
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0]; exact bot_le
  have hsplit : I = I ^ (1 / Q) * I ^ (1 - 1 / Q) := by
    rw [← ENNReal.rpow_add _ _ hI0 hIfin.ne, add_sub_cancel, ENNReal.rpow_one]
  have hne : I ^ (1 - 1 / Q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hIfin.ne).ne'
  have hnt : I ^ (1 - 1 / Q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [sub_nonneg, div_le_one hQ0]; exact hQ) hIfin.ne
  have h1 : I ^ (1 / Q) ≤ C := by
    refine (ENNReal.mul_le_mul_iff_left hne hnt).1 ?_
    rw [← hsplit]
    exact hkey
  calc I = (I ^ (1 / Q)) ^ Q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hQ0.ne', ENNReal.rpow_one]
    _ ≤ C ^ Q := ENNReal.rpow_le_rpow h1 hQ0.le

/-- **Norming of `L^q` by simple functions** (`L^q`–`L^{q'}` duality for `1 ≤ q ≤ ∞` on a
`σ`-finite space): if `|∫ h g dν| ≤ C ‖g‖_{q'}` for every integrable simple `g` with `h g`
integrable, then `‖h‖_q ≤ C`. -/
theorem eLpNorm_le_of_forall_simpleFunc [SigmaFinite ν] {h : β → ℂ}
    (hh : AEStronglyMeasurable h ν) {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] {C : ℝ≥0∞}
    (hC : ∀ g : β →ₛ ℂ, Integrable g ν → Integrable (fun x => h x * g x) ν →
      ‖∫ x, h x * g x ∂ν‖ₑ ≤ C * eLpNorm g q' ν) :
    eLpNorm h q ν ≤ C := by
  set h' := hh.mk h
  have hm : Measurable h' := hh.stronglyMeasurable_mk.measurable
  have hae : h =ᵐ[ν] h' := hh.ae_eq_mk
  have hC' : ∀ g : β →ₛ ℂ, Integrable g ν → Integrable (fun x => h' x * g x) ν →
      ‖∫ x, h' x * g x ∂ν‖ₑ ≤ C * eLpNorm g q' ν := by
    intro g hg hhg
    have heq : (fun x => h x * g x) =ᵐ[ν] fun x => h' x * g x := hae.mono fun x hx => by
      simp only [hx]
    rw [← integral_congr_ae heq]
    exact hC g hg (hhg.congr heq.symm)
  rw [eLpNorm_congr_ae hae]
  have hinv : q⁻¹ + q'⁻¹ = 1 := by simpa using hqq.inv_add_inv_eq_inv
  rcases eq_or_ne q ∞ with rfl | hqtop
  · have hq' : q' = 1 := by simpa using hinv
    subst hq'
    exact eLpNorm_top_le_of_forall_simpleFunc hm hC'
  have hqinv : q⁻¹ ≤ 1 := hinv ▸ le_self_add
  have hq1 : 1 ≤ q := ENNReal.inv_le_one.1 hqinv
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  set Q := q.toReal with hQdef
  have hQ : 1 ≤ Q := by
    rw [hQdef, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqtop hq1
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hqQ : q = ENNReal.ofReal Q := (ENNReal.ofReal_toReal hqtop).symm
  have hq'inv : q'⁻¹ = ENNReal.ofReal (1 - 1 / Q) := by
    have h1 : q'⁻¹ = 1 - q⁻¹ :=
      ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.2 hq0) (by rw [add_comm]; exact hinv)
    rw [h1, hqQ, ← ENNReal.ofReal_inv_of_pos hQ0, ENNReal.ofReal_sub 1 (by positivity),
      ENNReal.ofReal_one, one_div]
  have hstep : ∀ n, ∫⁻ x, ‖(exhaust ν h' n).indicator h' x‖ₑ ^ Q ∂ν ≤ C ^ Q := fun n =>
    lintegral_indicator_rpow_le_of_forall_simpleFunc hm hQ hq'inv hC'
      (measurableSet_exhaust hm n) (measure_exhaust_lt_top h' n) (b := n) (fun x hx => hx.2)
  have hmono : Monotone fun n x => ‖(exhaust ν h' n).indicator h' x‖ₑ ^ Q := by
    intro n k hnk x
    refine ENNReal.rpow_le_rpow ?_ hQ0.le
    by_cases hx : x ∈ exhaust ν h' n
    · rw [indicator_of_mem hx, indicator_of_mem (monotone_exhaust h' hnk hx)]
    · rw [indicator_of_notMem hx, eNorm_zero]; exact bot_le
  have hsup : ∫⁻ x, ‖h' x‖ₑ ^ Q ∂ν
      = ⨆ n, ∫⁻ x, ‖(exhaust ν h' n).indicator h' x‖ₑ ^ Q ∂ν := by
    rw [← lintegral_iSup (fun n => ((hm.indicator (measurableSet_exhaust hm n)).eNorm.pow_const Q))
      hmono]
    refine lintegral_congr fun x => le_antisymm ?_ (iSup_le fun n => ?_)
    · obtain ⟨n, hn⟩ := exists_mem_exhaust (ν := ν) h' x
      exact le_iSup_of_le n (by rw [indicator_of_mem hn])
    · refine ENNReal.rpow_le_rpow ?_ hQ0.le
      by_cases hx : x ∈ exhaust ν h' n
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, eNorm_zero]; exact bot_le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm.aestronglyMeasurable, ← hQdef, hsup]
  calc (⨆ n, ∫⁻ x, ‖(exhaust ν h' n).indicator h' x‖ₑ ^ Q ∂ν) ^ (1 / Q)
      ≤ (C ^ Q) ^ (1 / Q) := ENNReal.rpow_le_rpow (iSup_le hstep) (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hQ0.ne', ENNReal.rpow_one]

end Duality

/-! ### The analytic family `|c|^r c/|c|` -/

section RieszThorin

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- `|c|^r · c/|c|` (and `0` at `c = 0`): the analytic family of the Riesz–Thorin proof. -/
def cpowPhase (r c : ℂ) : ℂ := if c = 0 then 0 else ((‖c‖ : ℂ) ^ r) * phase c

@[simp] lemma cpowPhase_zero (r : ℂ) : cpowPhase r 0 = 0 := by simp [cpowPhase]

lemma cpowPhase_of_ne {r c : ℂ} (hc : c ≠ 0) : cpowPhase r c = ((‖c‖ : ℂ) ^ r) * phase c := by
  simp [cpowPhase, hc]

lemma norm_phase_of_ne {c : ℂ} (hc : c ≠ 0) : ‖phase c‖ = 1 := by
  rw [phase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]

@[simp] lemma cpowPhase_one (c : ℂ) : cpowPhase 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
  rw [cpowPhase_of_ne hc, Complex.cpow_one, phase, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

lemma norm_cpowPhase (r : ℂ) {c : ℂ} (hc : c ≠ 0) : ‖cpowPhase r c‖ = ‖c‖ ^ r.re := by
  rw [cpowPhase_of_ne hc, norm_mul, norm_phase_of_ne hc, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hc)]

lemma norm_cpowPhase_le_rpow (r c : ℂ) {e : ℝ} (he : r.re = e) (he0 : 0 < e) :
    ‖cpowPhase r c‖ = ‖c‖ ^ e := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Real.zero_rpow he0.ne']
  · rw [norm_cpowPhase r hc, he]

/-- On `0 ≤ Re r ≤ E`, `‖cpowPhase r c‖ ≤ max 1 ‖c‖ ^ E`. -/
lemma norm_cpowPhase_le_max (r c : ℂ) {E : ℝ} (h0 : 0 ≤ r.re) (hE : r.re ≤ E) :
    ‖cpowPhase r c‖ ≤ max 1 ‖c‖ ^ E := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [cpowPhase_zero, norm_zero]; positivity
  rw [norm_cpowPhase r hc]
  calc ‖c‖ ^ r.re ≤ max 1 ‖c‖ ^ r.re :=
        Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) h0
    _ ≤ max 1 ‖c‖ ^ E := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hE

lemma differentiable_cpowPhase {r : ℂ → ℂ} (hr : Differentiable ℂ r) (c : ℂ) :
    Differentiable ℂ fun z => cpowPhase (r z) c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [cpowPhase_zero]; exact differentiable_const 0
  simp only [cpowPhase_of_ne hc]
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc
  exact (hr.const_cpow (Or.inl hn)).mul_const _

/-! ### Indicator simple functions and finite expansions -/

/-- The simple function `1_A`. -/
def indSF (A : Set α) (hA : MeasurableSet A) : α →ₛ ℂ :=
  SimpleFunc.piecewise A hA (SimpleFunc.const α 1) (SimpleFunc.const α 0)

lemma indSF_apply (A : Set α) (hA : MeasurableSet A) (x : α) :
    indSF A hA x = A.indicator 1 x := by
  simp [indSF, SimpleFunc.coe_piecewise, Set.piecewise, Set.indicator]

lemma simpleFunc_sum_apply {ι : Type*} (s : Finset ι) (F : ι → α →ₛ ℂ) (x : α) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add,
      Pi.add_apply, ih]

/-- The nonzero values of a simple function. -/
def rangeNZ (f : α →ₛ ℂ) : Finset ℂ := f.range.filter (· ≠ 0)

/-- **Finite expansion**: `f.map φ = Σ_{c ≠ 0} φ(c) 1_{f = c}` whenever `φ 0 = 0`. -/
lemma map_eq_sum_indSF (f : α →ₛ ℂ) {φ : ℂ → ℂ} (hφ : φ 0 = 0) :
    f.map φ = ∑ c ∈ rangeNZ f, φ c • indSF (f ⁻¹' {c}) (f.measurableSet_preimage _) := by
  ext x
  rw [simpleFunc_sum_apply, SimpleFunc.map_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, indSF_apply, smul_eq_mul]
  rcases eq_or_ne (f x) 0 with h0 | h0
  · rw [h0, hφ]
    refine (Finset.sum_eq_zero fun c hc => ?_).symm
    have hc0 : c ≠ 0 := (Finset.mem_filter.1 hc).2
    rw [indicator_of_notMem (by simp [h0, Ne.symm hc0]), mul_zero]
  · rw [Finset.sum_eq_single (f x)]
    · rw [indicator_of_mem (by simp), Pi.one_apply, mul_one]
    · intro c _ hc
      rw [indicator_of_notMem (by simpa [eq_comm] using hc), mul_zero]
    · intro hx
      exact absurd (Finset.mem_filter.2 ⟨f.mem_range_self x, h0⟩) hx

/-- A `ℂ`-linear operator on simple functions, with values in functions modulo `ν`-null sets. -/
structure IsAELinear (T : (α →ₛ ℂ) → β → ℂ) (ν : Measure β) : Prop where
  add : ∀ f g, T (f + g) =ᵐ[ν] T f + T g
  smul : ∀ (c : ℂ) f, T (c • f) =ᵐ[ν] c • T f

lemma IsAELinear.zero {T : (α →ₛ ℂ) → β → ℂ} (hT : IsAELinear T ν) : T 0 =ᵐ[ν] 0 := by
  have h := hT.smul 0 0
  rw [zero_smul, zero_smul] at h
  exact h

lemma IsAELinear.sum {T : (α →ₛ ℂ) → β → ℂ} (hT : IsAELinear T ν) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (F : ι → α →ₛ ℂ) :
    T (∑ i ∈ s, c i • F i) =ᵐ[ν] ∑ i ∈ s, c i • T (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    filter_upwards [hT.add (c i • F i) (∑ j ∈ s, c j • F j), hT.smul (c i) (F i), ih]
      with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl

/-- Hölder's inequality for the pairing `∫ u v`. -/
lemma enorm_integral_mul_le {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} {u v : γ → ℂ}
    (hu : AEStronglyMeasurable u ρ) (hv : AEStronglyMeasurable v ρ) {Q Q' : ℝ≥0∞}
    [Q.HolderConjugate Q'] :
    ‖∫ y, u y * v y ∂ρ‖ₑ ≤ eLpNorm u Q ρ * eLpNorm v Q' ρ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h1 : ∫⁻ y, ‖u y * v y‖ₑ ∂ρ = eLpNorm (fun y => u y * v y) 1 ρ :=
    (eLpNorm_one_eq_lintegral_eNorm (hu.mul hv)).symm
  rw [h1]
  calc eLpNorm (fun y => u y * v y) 1 ρ
      ≤ (1 : ℝ≥0) * eLpNorm u Q ρ * eLpNorm v Q' ρ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm (fun a b : ℂ => a * b) 1 continuous_mul hu hv
          (Eventually.of_forall fun y => by simp)
    _ = eLpNorm u Q ρ * eLpNorm v Q' ρ := by simp

/-- **The finite expansion of the Riesz–Thorin pairing**:
`∫ T(f.map φ) · g.map ψ = Σ_{c,d ≠ 0} φ(c) ψ(d) ∫ T(1_{f=c}) 1_{g=d}`. -/
lemma integral_map_mul_map_eq_sum {T : (α →ₛ ℂ) → β → ℂ} (hT : IsAELinear T ν)
    (f : α →ₛ ℂ) (g : β →ₛ ℂ) {Q Q' : ℝ≥0∞} [Q.HolderConjugate Q']
    (hmem : ∀ c ∈ rangeNZ f, MemLp (T (indSF (f ⁻¹' {c}) (f.measurableSet_preimage _))) Q ν)
    (hg : Integrable g ν) {φ ψ : ℂ → ℂ} (hφ : φ 0 = 0) (hψ : ψ 0 = 0) :
    ∫ y, T (f.map φ) y * g.map ψ y ∂ν
      = ∑ c ∈ rangeNZ f, ∑ d ∈ rangeNZ g, φ c * ψ d *
          ∫ y, T (indSF (f ⁻¹' {c}) (f.measurableSet_preimage _)) y *
            (g ⁻¹' {d}).indicator 1 y ∂ν := by
  set Ac := fun c => indSF (f ⁻¹' {c}) (f.measurableSet_preimage {c})
  have hexp := hT.sum (rangeNZ f) φ Ac
  rw [← map_eq_sum_indSF f hφ] at hexp
  have hgexp : ∀ y, g.map ψ y = ∑ d ∈ rangeNZ g, ψ d * (g ⁻¹' {d}).indicator 1 y := by
    intro y
    rw [map_eq_sum_indSF g hψ, simpleFunc_sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, indSF_apply, smul_eq_mul]
  have hint : ∀ c ∈ rangeNZ f, ∀ d ∈ rangeNZ g,
      Integrable (fun y => T (Ac c) y * (g ⁻¹' {d}).indicator 1 y) ν := by
    intro c hc d hd
    have hd0 : d ≠ 0 := (Finset.mem_filter.1 hd).2
    have hBfin : ν (g ⁻¹' {d}) < ∞ := SimpleFunc.integrable_iff.1 hg d hd0
    have hBmem : MemLp ((g ⁻¹' {d}).indicator (1 : β → ℂ)) Q' ν := by
      refine (eLpNorm_indicator_const_le (μ := ν) (1 : ℂ) Q'
        (g.measurableSet_preimage {d}).nullMeasurableSet).trans_lt ?_
      exact ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBfin.ne)
    exact (hmem c hc).integrable_mul hBmem
  calc ∫ y, T (f.map φ) y * g.map ψ y ∂ν
      = ∫ y, ∑ c ∈ rangeNZ f, ∑ d ∈ rangeNZ g,
          φ c * ψ d * (T (Ac c) y * (g ⁻¹' {d}).indicator 1 y) ∂ν := by
        refine integral_congr_ae (hexp.mono fun y hy => ?_)
        dsimp only
        rw [hy, hgexp, Finset.sum_apply, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = ∑ c ∈ rangeNZ f, ∑ d ∈ rangeNZ g, φ c * ψ d *
          ∫ y, T (Ac c) y * (g ⁻¹' {d}).indicator 1 y ∂ν := by
        rw [integral_finsetSum _ fun c hc => integrable_finsetSum _ fun d hd =>
          (hint c hc d hd).const_mul _]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [integral_finsetSum _ fun d hd => (hint c hc d hd).const_mul _]
        exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _

/-- **The norm of the analytic family**: if `‖h‖_{1/c} = 1` and `Re r = cⱼ/c`, then
`‖|h|^r h/|h|‖_{1/cⱼ} ≤ 1` (for `cⱼ = 0` this is the bound `‖·‖_∞ ≤ 1`). -/
lemma eLpNorm_map_cpowPhase_le_one {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    (h : γ →ₛ ℂ) {c cj : ℝ} (hc : 0 < c) (hcj : 0 ≤ cj) {r : ℂ} (hr : r.re = cj / c)
    (h1 : eLpNorm h (ENNReal.ofReal c)⁻¹ ρ = 1) :
    eLpNorm (h.map (cpowPhase r)) (ENNReal.ofReal cj)⁻¹ ρ ≤ 1 := by
  rcases eq_or_lt_of_le hcj with hcj0 | hcjpos
  · subst hcj0
    simp only [ENNReal.ofReal_zero, ENNReal.inv_zero]
    rw [eLpNorm_exponent_top (h.map (cpowPhase r)).aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall fun x => ?_)).trans
      (by simp)
    rw [SimpleFunc.map_apply]
    rcases eq_or_ne (h x) 0 with h0 | h0
    · simp [h0]
    · rw [norm_cpowPhase r h0, hr, zero_div, Real.rpow_zero]
  · have he : 0 < cj / c := div_pos hcjpos hc
    have hcongr : eLpNorm (h.map (cpowPhase r)) (ENNReal.ofReal cj)⁻¹ ρ
        = eLpNorm (fun x => ‖h x‖ ^ (cj / c)) (ENNReal.ofReal cj)⁻¹ ρ := by
      refine eLpNorm_congr_norm_ae (h.map (cpowPhase r)).aestronglyMeasurable
        (h.measurable.norm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [SimpleFunc.map_apply, norm_cpowPhase_le_rpow r (h x) hr he, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hcongr, eLpNorm_norm_rpow _ h.aestronglyMeasurable he]
    have hexp : (ENNReal.ofReal cj)⁻¹ * ENNReal.ofReal (cj / c) = (ENNReal.ofReal c)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hc, div_eq_mul_inv, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simpa using hcjpos) ENNReal.ofReal_ne_top, one_mul]
    rw [hexp, h1, ENNReal.one_rpow]

lemma holderConjugate_ofReal {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ((ENNReal.ofReal (1 - b))⁻¹).HolderConjugate (ENNReal.ofReal b)⁻¹ := by
  rw [ENNReal.holderConjugate_iff, inv_inv, inv_inv, ← ENNReal.ofReal_add (by linarith [hb.2])
    hb.1, sub_add_cancel, ENNReal.ofReal_one]

lemma integrable_map_of_integrable {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {h : γ →ₛ ℂ} (hh : Integrable h ρ) {φ : ℂ → ℂ} (hφ : φ 0 = 0) : Integrable (h.map φ) ρ :=
  SimpleFunc.integrable_iff_finMeasSupp.2 ((SimpleFunc.integrable_iff_finMeasSupp.1 hh).map hφ)

lemma coe_indSF (A : Set α) (hA : MeasurableSet A) : ⇑(indSF A hA) = A.indicator fun _ => 1 :=
  funext fun x => indSF_apply A hA x

lemma integrable_indSF {A : Set α} (hA : MeasurableSet A) (hAfin : μ A < ∞) :
    Integrable (indSF A hA) μ := by
  rw [coe_indSF]; exact (integrableOn_const hAfin.ne).integrable_indicator hA

lemma eLpNorm_indSF_lt_top {A : Set α} (hA : MeasurableSet A) (hAfin : μ A < ∞) (p : ℝ≥0∞) :
    eLpNorm (indSF A hA) p μ < ∞ := by
  rw [coe_indSF]
  refine (eLpNorm_indicator_const_le (μ := μ) (1 : ℂ) p hA.nullMeasurableSet).trans_lt ?_
  exact ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by positivity) hAfin.ne)

/-- The exponent family `r(z) = ((1 − z) a₀ + z a₁)/a_θ` (constant `1` if `a_θ = 0`). -/
def expFamily (a₀ a₁ aθ : ℝ) (z : ℂ) : ℂ := if aθ = 0 then 1 else ((1 - z) * a₀ + z * a₁) / aθ

lemma differentiable_expFamily (a₀ a₁ aθ : ℝ) : Differentiable ℂ (expFamily a₀ a₁ aθ) := by
  unfold expFamily
  rcases eq_or_ne aθ 0 with h | h
  · simp only [h, ↓reduceIte]; exact differentiable_const 1
  · simp only [h, ↓reduceIte]; fun_prop

lemma re_expFamily (a₀ a₁ aθ : ℝ) (z : ℂ) :
    (expFamily a₀ a₁ aθ z).re = if aθ = 0 then 1 else ((1 - z.re) * a₀ + z.re * a₁) / aθ := by
  unfold expFamily
  split_ifs
  · simp
  · rw [Complex.div_ofReal_re]; simp

lemma expFamily_theta {a₀ a₁ θ : ℝ} :
    expFamily a₀ a₁ ((1 - θ) * a₀ + θ * a₁) θ = 1 := by
  unfold expFamily
  split_ifs with h
  · rfl
  · have : ((1 - (θ : ℂ)) * a₀ + θ * a₁) = (((1 - θ) * a₀ + θ * a₁ : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_self (by exact_mod_cast h)]

lemma map_cpowPhase_one (h : α →ₛ ℂ) : h.map (cpowPhase 1) = h := by
  ext x; simp [SimpleFunc.map_apply]

/-- **Riesz–Thorin, bilinear core** (three-lines on `F(z) = ∫ T(f_z) g_z`): for normalized simple
`f`, `g` (`‖f‖_{p_θ} = ‖g‖_{q_θ'} = 1`), `|∫ T f · g| ≤ M₀^{1−θ} M₁^θ`. Exponents are recorded by
reciprocals: `p_j = 1/a_j`, `q_j = 1/(1 − b_j)`, `q_j' = 1/b_j`. -/
theorem riesz_thorin_bilinear_core {T : (α →ₛ ℂ) → β → ℂ} (hT : IsAELinear T ν)
    {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : b₀ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) (ENNReal.ofReal (1 - b₀))⁻¹ ν
      ≤ ENNReal.ofReal M₀ * eLpNorm f (ENNReal.ofReal a₀)⁻¹ μ)
    (h₁ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) (ENNReal.ofReal (1 - b₁))⁻¹ ν
      ≤ ENNReal.ofReal M₁ * eLpNorm f (ENNReal.ofReal a₁)⁻¹ μ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (f : α →ₛ ℂ) (hf : Integrable f μ) (g : β →ₛ ℂ) (hg : Integrable g ν)
    (hf1 : eLpNorm f (ENNReal.ofReal ((1 - θ) * a₀ + θ * a₁))⁻¹ μ = 1)
    (hg1 : eLpNorm g (ENNReal.ofReal ((1 - θ) * b₀ + θ * b₁))⁻¹ ν = 1) :
    ‖∫ y, T f y * g y ∂ν‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  set aθ := (1 - θ) * a₀ + θ * a₁ with haθ
  set bθ := (1 - θ) * b₀ + θ * b₁ with hbθ
  have h1θ : 0 < 1 - θ := by linarith
  have haθ0 : 0 ≤ aθ := by positivity
  have hbθ0 : 0 ≤ bθ := by have := hb₀.1; have := hb₁.1; positivity
  have ha_zero : aθ = 0 → a₀ = 0 ∧ a₁ = 0 := fun h => by
    constructor <;> nlinarith [mul_nonneg h1θ.le ha₀, mul_nonneg hθ0.le ha₁]
  have hb_zero : bθ = 0 → b₀ = 0 ∧ b₁ = 0 := fun h => by
    constructor <;> nlinarith [mul_nonneg h1θ.le hb₀.1, mul_nonneg hθ0.le hb₁.1]
  set rf := expFamily a₀ a₁ aθ
  set rg := expFamily b₀ b₁ bθ
  have := holderConjugate_ofReal hb₀
  -- membership of the indicator images
  have hmem : ∀ c ∈ rangeNZ f,
      MemLp (T (indSF (f ⁻¹' {c}) (f.measurableSet_preimage _))) (ENNReal.ofReal (1 - b₀))⁻¹ ν := by
    intro c hc
    have hfin : μ (f ⁻¹' {c}) < ∞ :=
      SimpleFunc.integrable_iff.1 hf c (Finset.mem_filter.1 hc).2
    exact (h₀ _ (integrable_indSF _ hfin)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (eLpNorm_indSF_lt_top _ hfin _))
  set I : ℂ → ℂ → ℂ := fun c d => ∫ y, T (indSF (f ⁻¹' {c}) (f.measurableSet_preimage _)) y *
    (g ⁻¹' {d}).indicator 1 y ∂ν
  set F : ℂ → ℂ := fun z => ∑ c ∈ rangeNZ f, ∑ d ∈ rangeNZ g,
    cpowPhase (rf z) c * cpowPhase (rg z) d * I c d with hFdef
  have hF : ∀ z, F z = ∫ y, T (f.map (cpowPhase (rf z))) y * g.map (cpowPhase (rg z)) y ∂ν :=
    fun z => (integral_map_mul_map_eq_sum hT f g (Q := (ENNReal.ofReal (1 - b₀))⁻¹)
      (Q' := (ENNReal.ofReal b₀)⁻¹) hmem hg (cpowPhase_zero _)
      (cpowPhase_zero _)).symm
  have hFd : Differentiable ℂ F := by
    have hc : ∀ c, Differentiable ℂ fun z => cpowPhase (rf z) c := fun c =>
      differentiable_cpowPhase (differentiable_expFamily _ _ _) c
    have hd : ∀ d, Differentiable ℂ fun z => cpowPhase (rg z) d := fun d =>
      differentiable_cpowPhase (differentiable_expFamily _ _ _) d
    simp only [hFdef]
    fun_prop
  -- bounds for the exponents on the strip
  set Ef : ℝ := if aθ = 0 then 1 else (a₀ + a₁) / aθ with hEf
  set Eg : ℝ := if bθ = 0 then 1 else (b₀ + b₁) / bθ with hEg
  have hrf_strip : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → 0 ≤ (rf z).re ∧ (rf z).re ≤ Ef := by
    intro z hz
    rw [re_expFamily, hEf]
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · have hpos : 0 < aθ := lt_of_le_of_ne haθ0 (Ne.symm h)
      refine ⟨div_nonneg (by nlinarith [hz.1, hz.2]) hpos.le, div_le_div_of_nonneg_right ?_
        hpos.le⟩
      nlinarith [hz.1, hz.2]
  have hrg_strip : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → 0 ≤ (rg z).re ∧ (rg z).re ≤ Eg := by
    intro z hz
    rw [re_expFamily, hEg]
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · have hpos : 0 < bθ := lt_of_le_of_ne hbθ0 (Ne.symm h)
      refine ⟨div_nonneg (by nlinarith [hz.1, hz.2, hb₀.1, hb₁.1]) hpos.le,
        div_le_div_of_nonneg_right ?_ hpos.le⟩
      nlinarith [hz.1, hz.2, hb₀.1, hb₁.1]
  have hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ c ∈ rangeNZ f, ∑ d ∈ rangeNZ g, max 1 ‖c‖ ^ Ef * max 1 ‖d‖ ^ Eg * ‖I c d‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Icc (0 : ℝ) 1 := hz
    simp only [Function.comp_apply, hFdef]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun d _ => ?_))
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_cpowPhase_le_max _ _ (hrf_strip z hz').1 (hrf_strip z hz').2
    · exact norm_cpowPhase_le_max _ _ (hrg_strip z hz').1 (hrg_strip z hz').2
  -- the two boundary lines
  have hbdry : ∀ (j : ℝ) (bj aj Mj : ℝ), (j = 0 ∧ aj = a₀ ∧ bj = b₀ ∧ Mj = M₀) ∨
      (j = 1 ∧ aj = a₁ ∧ bj = b₁ ∧ Mj = M₁) → ∀ t : ℝ, ‖F (j + t * Complex.I)‖ ≤ Mj := by
    intro j bj aj Mj hj t
    set z : ℂ := j + t * Complex.I
    have hzre : z.re = j := by simp [z]
    have hbj : bj ∈ Icc (0 : ℝ) 1 := by rcases hj with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> assumption
    have haj : 0 ≤ aj := by rcases hj with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ <;> assumption
    have hMj : 0 ≤ Mj := by rcases hj with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> assumption
    have := holderConjugate_ofReal hbj
    have hTb : ∀ f' : α →ₛ ℂ, Integrable f' μ → eLpNorm (T f') (ENNReal.ofReal (1 - bj))⁻¹ ν
        ≤ ENNReal.ofReal Mj * eLpNorm f' (ENNReal.ofReal aj)⁻¹ μ := by
      rcases hj with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
      · exact h₀
      · exact h₁
    have hrfre : (rf z).re = if aθ = 0 then 1 else aj / aθ := by
      rw [re_expFamily, hzre]
      rcases hj with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ <;> simp
    have hrgre : (rg z).re = if bθ = 0 then 1 else bj / bθ := by
      rw [re_expFamily, hzre]
      rcases hj with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ <;> simp
    -- the norms of `f_z` and `g_z`
    have hfz : eLpNorm (f.map (cpowPhase (rf z))) (ENNReal.ofReal aj)⁻¹ μ ≤ 1 := by
      rcases eq_or_ne aθ 0 with h0 | h0
      · have hrf1 : rf z = 1 := by simp [rf, expFamily, h0]
        have haj0 : aj = 0 := by
          rcases hj with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩
          · exact (ha_zero h0).1
          · exact (ha_zero h0).2
        rw [hrf1, map_cpowPhase_one, haj0, ← hf1, h0]
      · have hpos : 0 < aθ := lt_of_le_of_ne haθ0 (Ne.symm h0)
        exact eLpNorm_map_cpowPhase_le_one f hpos haj (by rw [hrfre]; simp [h0]) hf1
    have hgz : eLpNorm (g.map (cpowPhase (rg z))) (ENNReal.ofReal bj)⁻¹ ν ≤ 1 := by
      rcases eq_or_ne bθ 0 with h0 | h0
      · have hrg1 : rg z = 1 := by simp [rg, expFamily, h0]
        have hbj0 : bj = 0 := by
          rcases hj with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
          · exact (hb_zero h0).1
          · exact (hb_zero h0).2
        rw [hrg1, map_cpowPhase_one, hbj0, ← hg1, h0]
      · have hpos : 0 < bθ := lt_of_le_of_ne hbθ0 (Ne.symm h0)
        exact eLpNorm_map_cpowPhase_le_one g hpos hbj.1 (by rw [hrgre]; simp [h0]) hg1
    have hfzint : Integrable (f.map (cpowPhase (rf z))) μ :=
      integrable_map_of_integrable hf (cpowPhase_zero _)
    have hTfz := hTb _ hfzint
    have hTmeas : AEStronglyMeasurable (T (f.map (cpowPhase (rf z)))) ν :=
      aestronglyMeasurable_of_eLpNorm_ne_top (hTfz.trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top (hfz.trans_lt ENNReal.one_lt_top))).ne
    have hle : ‖F z‖ₑ ≤ ENNReal.ofReal Mj := by
      rw [hF z]
      calc ‖∫ y, T (f.map (cpowPhase (rf z))) y * g.map (cpowPhase (rg z)) y ∂ν‖ₑ
          ≤ eLpNorm (T (f.map (cpowPhase (rf z)))) (ENNReal.ofReal (1 - bj))⁻¹ ν *
              eLpNorm (g.map (cpowPhase (rg z))) (ENNReal.ofReal bj)⁻¹ ν :=
            enorm_integral_mul_le hTmeas (SimpleFunc.aestronglyMeasurable _)
        _ ≤ (ENNReal.ofReal Mj * 1) * 1 := by
            gcongr
            exact hTfz.trans (mul_le_mul_right hfz _)
        _ = ENNReal.ofReal Mj := by simp
    rw [← ofReal_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hMj).1 hle
  have hθval : F θ = ∫ y, T f y * g y ∂ν := by
    rw [hF]
    have h1 : rf θ = 1 := expFamily_theta
    have h2 : rg θ = 1 := expFamily_theta
    rw [h1, h2, map_cpowPhase_one, map_cpowPhase_one]
  have h3 := hadamard_three_lines hFd.diffContOnCl hB
    (fun t => by simpa using hbdry 0 b₀ a₀ M₀ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) t)
    (fun t => by simpa using hbdry 1 b₁ a₁ M₁ (Or.inr ⟨rfl, rfl, rfl, rfl⟩) t)
    ⟨hθ0.le, hθ1.le⟩ 0
  rw [← hθval]
  simpa using h3

lemma eLpNorm_simpleFunc_lt_top {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} {h : γ →ₛ ℂ}
    (hh : Integrable h ρ) (p : ℝ≥0∞) : eLpNorm h p ρ < ∞ :=
  SimpleFunc.memLp_of_finite_measure_preimage p (SimpleFunc.integrable_iff.1 hh)

lemma enorm_ofReal_complex {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Riesz–Thorin, bilinear form**: for integrable simple `f`, `g`,
`|∫ T f · g| ≤ M₀^{1−θ} M₁^θ ‖f‖_{p_θ} ‖g‖_{q_θ'}`. -/
theorem riesz_thorin_bilinear {T : (α →ₛ ℂ) → β → ℂ} (hT : IsAELinear T ν)
    {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : b₀ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) (ENNReal.ofReal (1 - b₀))⁻¹ ν
      ≤ ENNReal.ofReal M₀ * eLpNorm f (ENNReal.ofReal a₀)⁻¹ μ)
    (h₁ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) (ENNReal.ofReal (1 - b₁))⁻¹ ν
      ≤ ENNReal.ofReal M₁ * eLpNorm f (ENNReal.ofReal a₁)⁻¹ μ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (f : α →ₛ ℂ) (hf : Integrable f μ) (g : β →ₛ ℂ) (hg : Integrable g ν) :
    ‖∫ y, T f y * g y ∂ν‖ₑ ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
      eLpNorm f (ENNReal.ofReal ((1 - θ) * a₀ + θ * a₁))⁻¹ μ *
      eLpNorm g (ENNReal.ofReal ((1 - θ) * b₀ + θ * b₁))⁻¹ ν := by
  set P := (ENNReal.ofReal ((1 - θ) * a₀ + θ * a₁))⁻¹ with hP
  set Q' := (ENNReal.ofReal ((1 - θ) * b₀ + θ * b₁))⁻¹ with hQ'
  have hinv0 : ∀ x : ℝ, (ENNReal.ofReal x)⁻¹ ≠ 0 := fun x =>
    ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  set nf := eLpNorm f P μ with hnf_def
  set ng := eLpNorm g Q' ν with hng_def
  have hnf : nf < ∞ := eLpNorm_simpleFunc_lt_top hf P
  have hng : ng < ∞ := eLpNorm_simpleFunc_lt_top hg Q'
  rcases eq_or_ne nf 0 with hf0 | hf0
  · have hfae : ⇑f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (hinv0 _)).1 hf0
    have hp0 : eLpNorm f (ENNReal.ofReal a₀)⁻¹ μ = 0 := by
      rw [eLpNorm_congr_ae hfae, eLpNorm_zero]
    have hTf : T f =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff (hinv0 _)).1
      (le_antisymm ((h₀ f hf).trans (by rw [hp0, mul_zero])) bot_le)
    have : ∫ y, T f y * g y ∂ν = 0 :=
      integral_eq_zero_of_ae (hTf.mono fun y hy => by simp [hy])
    rw [this, eNorm_zero]; exact bot_le
  rcases eq_or_ne ng 0 with hg0 | hg0
  · have hgae : ⇑g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff (hinv0 _)).1 hg0
    have : ∫ y, T f y * g y ∂ν = 0 :=
      integral_eq_zero_of_ae (hgae.mono fun y hy => by simp [hy])
    rw [this, eNorm_zero]; exact bot_le
  have hnfpos : 0 < nf.toReal := ENNReal.toReal_pos hf0 hnf.ne
  have hngpos : 0 < ng.toReal := ENNReal.toReal_pos hg0 hng.ne
  set cf : ℂ := ((nf.toReal⁻¹ : ℝ) : ℂ) with hcf
  set cg : ℂ := ((ng.toReal⁻¹ : ℝ) : ℂ) with hcg
  have hnorm1 : ∀ (h : β →ₛ ℂ) (n : ℝ≥0∞) (R : ℝ≥0∞) (ρ : Measure β), eLpNorm h R ρ = n →
      n ≠ 0 → n < ∞ → eLpNorm (((n.toReal⁻¹ : ℝ) : ℂ) • h) R ρ = 1 := by
    intro h n R ρ hn hn0 hntop
    rw [FunLike.coe_smul, eLpNorm_const_smul, hn, enorm_ofReal_complex (inv_nonneg.2
      ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hn0 hntop.ne),
      ENNReal.ofReal_toReal hntop.ne, ENNReal.inv_mul_cancel hn0 hntop.ne]
  have hf1 : eLpNorm (cf • f) P μ = 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← hnf_def, hcf, enorm_ofReal_complex (inv_nonneg.2
      ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos hnfpos,
      ENNReal.ofReal_toReal hnf.ne, ENNReal.inv_mul_cancel hf0 hnf.ne]
  have hg1 : eLpNorm (cg • g) Q' ν = 1 := hnorm1 g ng Q' ν rfl hg0 hng
  have hcore := riesz_thorin_bilinear_core hT ha₀ ha₁ hb₀ hb₁ hM₀ hM₁ h₀ h₁ hθ0 hθ1 (cf • f)
    (hf.smul cf) (cg • g) (hg.smul cg) hf1 hg1
  have hscale : ∫ y, T (cf • f) y * (cg • g) y ∂ν = cf * cg * ∫ y, T f y * g y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((hT.smul cf f).mono fun y hy => ?_)
    dsimp only
    rw [hy, FunLike.coe_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hscale, norm_mul, norm_mul] at hcore
  have hcfn : ‖cf‖ = nf.toReal⁻¹ := by
    rw [hcf, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnfpos.le)]
  have hcgn : ‖cg‖ = ng.toReal⁻¹ := by
    rw [hcg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hngpos.le)]
  rw [hcfn, hcgn] at hcore
  have hreal : ‖∫ y, T f y * g y ∂ν‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * nf.toReal * ng.toReal := by
    have h' := hcore
    rw [show nf.toReal⁻¹ * ng.toReal⁻¹ * ‖∫ y, T f y * g y ∂ν‖
      = ‖∫ y, T f y * g y ∂ν‖ / (nf.toReal * ng.toReal) by field_simp] at h'
    rwa [div_le_iff₀ (mul_pos hnfpos hngpos), ← mul_assoc] at h'
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖∫ y, T f y * g y ∂ν‖
      ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ * nf.toReal * ng.toReal) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * nf * ng := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hnf.ne, ENNReal.ofReal_toReal hng.ne]

lemma inv_eq_ofReal_toReal_inv {p : ℝ≥0∞} (hp : 1 ≤ p) : p⁻¹ = ENNReal.ofReal p⁻¹.toReal :=
  (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp).ne')).symm

lemma eq_inv_ofReal_toReal_inv {p : ℝ≥0∞} (hp : 1 ≤ p) : p = (ENNReal.ofReal p⁻¹.toReal)⁻¹ := by
  rw [← inv_eq_ofReal_toReal_inv hp, inv_inv]

lemma toReal_inv_mem_Icc {p : ℝ≥0∞} (hp : 1 ≤ p) : p⁻¹.toReal ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top
    (ENNReal.inv_le_one.2 hp)).trans_eq ENNReal.toReal_one⟩

/-- **The Riesz–Thorin interpolation theorem** on a `σ`-finite target space. Let `T` be a
`ℂ`-linear operator from simple functions on `(α, μ)` to (classes of) functions on `(β, ν)` with
`‖T f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for integrable simple `f`, where
`1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`. Then for `θ ∈ [0, 1]` and `1/p = (1 − θ)/p₀ + θ/p₁`,
`1/q = (1 − θ)/q₀ + θ/q₁`, `‖T f‖_q ≤ M₀^{1−θ} M₁^θ ‖f‖_p`. -/
theorem riesz_thorin_interpolation [SigmaFinite ν] {T : (α →ₛ ℂ) → β → ℂ}
    (hT : IsAELinear T ν) {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm f p₁ μ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (f : α →ₛ ℂ) (hf : Integrable f μ) :
    eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ0
  · subst hθ0
    have hpp : p = p₀ := by rw [← inv_inv p, hp]; simp
    have hqq : q = q₀ := by rw [← inv_inv q, hq]; simp
    rw [hpp, hqq]
    simpa using h₀ f hf
  rcases eq_or_lt_of_le hθ.2 with hθ1 | hθ1
  · subst hθ1
    have hpp : p = p₁ := by rw [← inv_inv p, hp]; simp
    have hqq : q = q₁ := by rw [← inv_inv q, hq]; simp
    rw [hpp, hqq]
    simpa using h₁ f hf
  set a₀ := p₀⁻¹.toReal with ha₀
  set a₁ := p₁⁻¹.toReal with ha₁
  set b₀ := 1 - q₀⁻¹.toReal with hb₀
  set b₁ := 1 - q₁⁻¹.toReal with hb₁
  have ha₀I := toReal_inv_mem_Icc hp₀
  have ha₁I := toReal_inv_mem_Icc hp₁
  have hb₀I : b₀ ∈ Icc (0 : ℝ) 1 := by
    have := toReal_inv_mem_Icc hq₀; constructor <;> linarith [this.1, this.2]
  have hb₁I : b₁ ∈ Icc (0 : ℝ) 1 := by
    have := toReal_inv_mem_Icc hq₁; constructor <;> linarith [this.1, this.2]
  have hq₀' : q₀ = (ENNReal.ofReal (1 - b₀))⁻¹ := by
    rw [hb₀, sub_sub_cancel]; exact eq_inv_ofReal_toReal_inv hq₀
  have hq₁' : q₁ = (ENNReal.ofReal (1 - b₁))⁻¹ := by
    rw [hb₁, sub_sub_cancel]; exact eq_inv_ofReal_toReal_inv hq₁
  have h₀' : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) (ENNReal.ofReal (1 - b₀))⁻¹ ν
      ≤ ENNReal.ofReal M₀ * eLpNorm f (ENNReal.ofReal a₀)⁻¹ μ := by
    rw [← hq₀', ha₀, ← eq_inv_ofReal_toReal_inv hp₀]; exact h₀
  have h₁' : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) (ENNReal.ofReal (1 - b₁))⁻¹ ν
      ≤ ENNReal.ofReal M₁ * eLpNorm f (ENNReal.ofReal a₁)⁻¹ μ := by
    rw [← hq₁', ha₁, ← eq_inv_ofReal_toReal_inv hp₁]; exact h₁
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hpθ : p = (ENNReal.ofReal ((1 - θ) * a₀ + θ * a₁))⁻¹ := by
    rw [← inv_inv p, hp, inv_eq_ofReal_toReal_inv hp₀, inv_eq_ofReal_toReal_inv hp₁,
      ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ ha₀I.1) (mul_nonneg hθ0.le ha₁I.1)]
  set bθ := (1 - θ) * b₀ + θ * b₁ with hbθ
  have hbθI : bθ ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hb₀I.1, hb₀I.2, hb₁I.1, hb₁I.2]
  have hqθ : q = (ENNReal.ofReal (1 - bθ))⁻¹ := by
    have hq0I := toReal_inv_mem_Icc hq₀
    have hq1I := toReal_inv_mem_Icc hq₁
    rw [← inv_inv q, hq, inv_eq_ofReal_toReal_inv hq₀, inv_eq_ofReal_toReal_inv hq₁,
      ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ hq0I.1) (mul_nonneg hθ0.le hq1I.1)]
    congr 2
    rw [hbθ, hb₀, hb₁]; ring
  have := holderConjugate_ofReal hbθI
  have hTf := h₀ f hf
  have hmeas : AEStronglyMeasurable (T f) ν :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hTf.trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (eLpNorm_simpleFunc_lt_top hf p₀))).ne
  rw [hqθ, hpθ]
  refine eLpNorm_le_of_forall_simpleFunc hmeas (q' := (ENNReal.ofReal bθ)⁻¹) fun g hg _ => ?_
  have hb := riesz_thorin_bilinear hT ha₀I.1 ha₁I.1 hb₀I hb₁I hM₀ hM₁ h₀' h₁' hθ0 hθ1 f hf g hg
  exact hb

/-- **Riesz–Thorin beyond simple functions** (Fatou extension): if simple `fₙ → f` in `L^{p}`
and `T fₙ → T' f` a.e., then `‖T' f‖_q ≤ M₀^{1−θ} M₁^θ ‖f‖_p`. Combined with the density of
simple functions in `L^p` (`p < ∞`) this extends the bound to the closure of `T` on `L^p`. -/
theorem riesz_thorin_of_tendsto [SigmaFinite ν] {T : (α →ₛ ℂ) → β → ℂ}
    (hT : IsAELinear T ν) {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀)
    (hq₁ : 1 ≤ q₁) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : α →ₛ ℂ, Integrable f μ → eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm f p₁ μ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {f : α → ℂ} (fs : ℕ → α →ₛ ℂ)
    (hfs : ∀ n, Integrable (fs n) μ) (hlim : Tendsto (fun n => eLpNorm (⇑(fs n) - f) p μ) atTop (𝓝 0))
    {Tf : β → ℂ} (hTlim : ∀ᵐ y ∂ν, Tendsto (fun n => T (fs n) y) atTop (𝓝 (Tf y))) :
    eLpNorm Tf q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.inv_le_one, hp]
    calc ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹
        ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by
          gcongr
          · exact ENNReal.inv_le_one.2 hp₀
          · exact ENNReal.inv_le_one.2 hp₁
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1]; simp
  have hbound := fun n => riesz_thorin_interpolation hT hp₀ hp₁ hq₀ hq₁ hM₀ hM₁ h₀ h₁ hθ hp hq
    (fs n) (hfs n)
  have hTmeas : ∀ n, AEStronglyMeasurable (T (fs n)) ν := fun n =>
    aestronglyMeasurable_of_eLpNorm_ne_top ((h₀ _ (hfs n)).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (eLpNorm_simpleFunc_lt_top (hfs n) p₀))).ne
  have h1 : ∀ n, eLpNorm (fs n) p μ ≤ eLpNorm f p μ + eLpNorm (⇑(fs n) - f) p μ := fun n => by
    calc eLpNorm (fs n) p μ = eLpNorm (f + (⇑(fs n) - f)) p μ := by congr 1; abel
      _ ≤ _ := eLpNorm_add_le hp1
  have hlim3 : Tendsto (fun n => ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
      (eLpNorm f p μ + eLpNorm (⇑(fs n) - f) p μ)) atTop
      (𝓝 (ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * (eLpNorm f p μ + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hlim) (Or.inr ENNReal.ofReal_ne_top)
  rw [add_zero] at hlim3
  have hTfm : AEStronglyMeasurable Tf ν := aestronglyMeasurable_of_tendsto_ae atTop hTmeas hTlim
  calc eLpNorm Tf q ν ≤ liminf (fun n => eLpNorm (T (fs n)) q ν) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hTmeas Tf hTfm hTlim
    _ ≤ liminf (fun n => ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          (eLpNorm f p μ + eLpNorm (⇑(fs n) - f) p μ)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => (hbound n).trans
          (mul_le_mul_right (h1 n) _))
    _ = ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := hlim3.liminf_eq

/-- **Dominated convergence in `eLpNorm`**: if `‖wₙ‖ ≤ G` with `∫ G^R < ∞` and `wₙ → 0`
pointwise, then `‖wₙ‖_R → 0`. -/
lemma tendsto_eLpNorm_zero_of_dominated {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {w : ℕ → γ → ℂ} (hw : ∀ n, Measurable (w n)) {G : γ → ℝ≥0∞} {R : ℝ}
    (hR : 0 < R) (hGfin : ∫⁻ x, G x ^ R ∂ρ ≠ ∞) (hwG : ∀ n x, ‖w n x‖ₑ ≤ G x)
    (hlim : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n) (ENNReal.ofReal R) ρ) atTop (𝓝 0) := by
  have hint : Tendsto (fun n => ∫⁻ x, ‖w n x‖ₑ ^ R ∂ρ) atTop (𝓝 (∫⁻ _, 0 ∂ρ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => G x ^ R)
      (fun n => ((hw n).eNorm.pow_const R)) (fun n => Eventually.of_forall fun x =>
        ENNReal.rpow_le_rpow (hwG n x) hR.le) hGfin (Eventually.of_forall fun x => ?_)
    have h1 : Tendsto (fun n => ‖w n x‖ₑ) atTop (𝓝 0) := by
      have := (continuous_eNorm.tendsto (0 : ℂ)).comp (hlim x)
      rw [eNorm_zero] at this
      exact this
    have h2 := (ENNReal.continuous_rpow_const (y := R)).tendsto 0 |>.comp h1
    rw [ENNReal.zero_rpow_of_pos hR] at h2
    exact h2
  rw [lintegral_zero] at hint
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / R)).tendsto 0 |>.comp hint
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hR) ENNReal.ofReal_ne_top
    (hw n).aestronglyMeasurable, ENNReal.toReal_ofReal hR.le]

end RieszThorin

/-! ### Proposition 19 `(M13)` with the sharp Riesz–Thorin constant -/

section CapRieszThorin

variable {α Γ : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
  [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- The exponents of Prop. 19 for `q ≥ 3`: `θ = q/(3(q − 2)) ∈ (0, 1]`,
`1/3 = (1 − θ)/2 + θ/q` and `3θ/q = 1/(q − 2)`. -/
theorem capTheta_spec_of_three_le {q : ℝ} (hq : 3 ≤ q) :
    0 < capTheta q ∧ capTheta q ≤ 1 ∧ 1 / 3 = (1 - capTheta q) / 2 + capTheta q / q ∧
      3 * capTheta q / q = 1 / (q - 2) := by
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨div_pos hq0 (by positivity), ?_, ?_, ?_⟩
  · rw [capTheta, div_le_one (by positivity)]; linarith
  · unfold capTheta; field_simp; ring
  · unfold capTheta; field_simp

lemma lintegral_rpow_lt_top_of_memLp {f : α → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : MemLp f (ENNReal.ofReal R) μ) : ∫⁻ x, ‖f x‖ₑ ^ R ∂μ < ∞ := by
  have h := hf
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hR) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hR.le] at h
  have h2 := ENNReal.rpow_lt_top_of_nonneg (y := R) hR.le h.ne
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hR.ne', ENNReal.rpow_one] at h2

/-- A cap operator `f ↦ S f` on `Y = Γ × α` (counting × `μ`), `ℂ`-linear modulo null sets. -/
structure IsCapLinear (S : (α → ℂ) → Γ × α → ℂ) (μ : Measure α) : Prop where
  add : ∀ f g, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
    S (f + g) =ᵐ[(Measure.count : Measure Γ).prod μ] S f + S g
  smul : ∀ (c : ℂ) f, AEStronglyMeasurable f μ →
    S (c • f) =ᵐ[(Measure.count : Measure Γ).prod μ] c • S f

/-- **Proposition 19 `(M13)` with the sharp Riesz–Thorin constant**: for a `ℂ`-linear cap operator
on `Y = Γ × α` with `‖S f‖_{L²(Y)} ≤ C₂ ‖f‖₂` and `‖S f‖_{L^q(Y)} ≤ C_q N^{1/q} ‖f‖_q`
(`N = #Γ`, `q ≥ 3`), every `f ∈ L³` satisfies
`‖S f‖_{L³(Y)} ≤ C₂^{1−θ} (C_q N^{1/q})^θ ‖f‖₃`, `θ = q/(3(q − 2))`, with constant `1` (no
Marcinkiewicz factor). For `2 < q < 3` the exponent `3` lies outside `[2, q]` and no
interpolation bound of this form holds. -/
theorem M13_eLpNorm_le_rieszThorin {S : (α → ℂ) → Γ × α → ℂ} (hS : IsCapLinear S μ)
    {q C₂ Cq : ℝ} (hq : 3 ≤ q) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq)
    (h₂ : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal C₂ * eLpNorm f (ENNReal.ofReal 2) μ)
    (h_q : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal q) μ)
    {f : α → ℂ} (hf : MemLp f 3 μ) :
    eLpNorm (S f) 3 ((Measure.count : Measure Γ).prod μ)
      ≤ ENNReal.ofReal (C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q))
        ^ capTheta q) * eLpNorm f 3 μ := by
  obtain ⟨hθ0, hθ1, hθrel, -⟩ := capTheta_spec_of_three_le hq
  set θ := capTheta q with hθ
  set Mq := Cq * (Fintype.card Γ : ℝ) ^ (1 / q) with hMq_def
  have hMq : 0 ≤ Mq := by positivity
  have hq0 : 0 < q := by linarith
  set Y := (Measure.count : Measure Γ).prod μ with hY
  -- Riesz–Thorin on simple functions
  set T : (α →ₛ ℂ) → Γ × α → ℂ := fun s => S s with hTdef
  have hT : IsAELinear T Y :=
    ⟨fun s t => by
      simp only [hTdef, FunLike.coe_add]
      exact hS.add _ _ s.aestronglyMeasurable t.aestronglyMeasurable,
     fun c s => by
      simp only [hTdef, FunLike.coe_smul]
      exact hS.smul c _ s.aestronglyMeasurable⟩
  have h2le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one_le_two
  have hqle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * (ENNReal.ofReal 2)⁻¹
      + ENNReal.ofReal θ * (ENNReal.ofReal q)⁻¹ := by
    have h1θ : 0 ≤ 1 - θ := by linarith
    rw [← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (mul_nonneg h1θ (by norm_num)) (mul_nonneg hθ0.le (by positivity))]
    have : (1 - θ) * 2⁻¹ + θ * q⁻¹ = 3⁻¹ := by
      have := hθrel; field_simp at this ⊢; linarith
    rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hTsimple : ∀ s : α →ₛ ℂ, Integrable s μ →
      eLpNorm (T s) (ENNReal.ofReal 2) Y ≤ ENNReal.ofReal C₂ * eLpNorm s (ENNReal.ofReal 2) μ :=
    fun s _ => h₂ s s.aestronglyMeasurable
  have hTsimple' : ∀ s : α →ₛ ℂ, Integrable s μ →
      eLpNorm (T s) (ENNReal.ofReal q) Y ≤ ENNReal.ofReal Mq * eLpNorm s (ENNReal.ofReal q) μ :=
    fun s _ => h_q s s.aestronglyMeasurable
  -- a measurable representative of `f`
  set f' := hf.aestronglyMeasurable.mk f with hf'def
  have hf'm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'3 : MemLp f' 3 μ := hf.ae_eq hff'
  have hSae : S f =ᵐ[Y] S f' := by
    have hd : f - f' =ᵐ[μ] 0 := hff'.mono fun x hx => by simp [hx]
    have hSd : S (f - f') =ᵐ[Y] 0 := (eLpNorm_eq_zero_iff (by simp)).1
      (le_antisymm ((h₂ _ (hf.aestronglyMeasurable.sub hf'm.aestronglyMeasurable)).trans
        (by rw [eLpNorm_congr_ae hd, eLpNorm_zero, mul_zero])) bot_le)
    have hadd := hS.add f' (f - f') hf'm.aestronglyMeasurable
      (hf.aestronglyMeasurable.sub hf'm.aestronglyMeasurable)
    rw [show f' + (f - f') = f by abel] at hadd
    filter_upwards [hadd, hSd] with y h1 h2
    rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
  -- simple approximations
  have h0 : (0 : ℂ) ∈ range f' ∪ {0} := by simp
  set s : ℕ → α →ₛ ℂ := fun n => SimpleFunc.approxOn f' hf'm (range f' ∪ {0}) 0 h0 n with hsdef
  have hs_le : ∀ n x, ‖s n x‖ ≤ 2 * ‖f' x‖ := fun n x => by
    have := SimpleFunc.norm_approxOn_zero_le hf'm h0 x n; linarith
  have hs_lim : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f' x)) := fun x =>
    SimpleFunc.tendsto_approxOn hf'm h0 (subset_closure (by simp))
  have hs_int : ∀ n, Integrable (s n) μ := by
    intro n
    have hmem : MemLp (s n) 3 μ :=
      (hf'3.const_smul (2 : ℂ)).of_le (s n).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simpa [norm_smul] using hs_le n x)
    exact SimpleFunc.integrable_iff.2 ((SimpleFunc.memLp_iff (by norm_num) (by norm_num)).1 hmem)
  -- the two error pieces
  set U : Set α := {x | 1 < ‖f' x‖} with hU
  have hUm : MeasurableSet U := measurableSet_lt measurable_const hf'm.norm
  set d : ℕ → α → ℂ := fun n => f' - s n with hd
  have hd_le : ∀ n x, ‖d n x‖ ≤ 3 * ‖f' x‖ := fun n x => by
    calc ‖d n x‖ = ‖f' x - s n x‖ := rfl
      _ ≤ ‖f' x‖ + ‖s n x‖ := norm_sub_le _ _
      _ ≤ 3 * ‖f' x‖ := by linarith [hs_le n x]
  have hd_lim : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0) := fun x => by
    have := (tendsto_const_nhds (x := f' x)).sub (hs_lim x)
    rw [sub_self] at this
    exact this
  have hdm : ∀ n, Measurable (d n) := fun n => hf'm.sub (s n).measurable
  set u : ℕ → α → ℂ := fun n => U.indicator (d n) with hu
  set v : ℕ → α → ℂ := fun n => Uᶜ.indicator (d n) with hv
  have hf'fin : ∫⁻ x, ‖f' x‖ₑ ^ (3 : ℝ) ∂μ < ∞ :=
    lintegral_rpow_lt_top_of_memLp (by norm_num) (by simpa using hf'3)
  have hu0 : Tendsto (fun n => eLpNorm (u n) (ENNReal.ofReal 2) μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (fun n => (hdm n).indicator hUm)
      (G := U.indicator fun x => ENNReal.ofReal (3 * ‖f' x‖)) two_pos ?_ ?_ ?_
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ∫⁻ x, ‖f' x‖ₑ ^ (3 : ℝ) ∂μ)
        (a := 9) (by simp) hf'fin.ne) ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx' : 1 < ‖f' x‖ := hx
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
        have h1 : ‖f' x‖ ^ (2 : ℝ) ≤ ‖f' x‖ ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num)
        have h2 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
        rw [h2]
        nlinarith
      · simp [indicator_of_notMem hx]
    · intro n x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd_le n x)
      · simp [indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ U
      · simpa [indicator_of_mem hx] using hd_lim x
      · simp [indicator_of_notMem hx]
  have hv0 : Tendsto (fun n => eLpNorm (v n) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (fun n => (hdm n).indicator hUm.compl)
      (G := Uᶜ.indicator fun x => ENNReal.ofReal (3 * ‖f' x‖)) hq0 ?_ ?_ ?_
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ∫⁻ x, ‖f' x‖ₑ ^ (3 : ℝ) ∂μ)
        (a := ENNReal.ofReal ((3 : ℝ) ^ q)) (by simp) hf'fin.ne) ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Uᶜ
      · rw [indicator_of_mem hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (by positivity)
          hq0.le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx' : ‖f' x‖ ≤ 1 := not_lt.1 hx
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
        have h1 : ‖f' x‖ ^ q ≤ ‖f' x‖ ^ (3 : ℝ) := by
          rcases eq_or_lt_of_le (norm_nonneg (f' x)) with h0 | h0
          · rw [← h0, Real.zero_rpow hq0.ne', Real.zero_rpow (by norm_num)]
          · exact Real.rpow_le_rpow_of_exponent_ge h0 hx' hq
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq0]
    · intro n x
      by_cases hx : x ∈ Uᶜ
      · simp only [indicator_of_mem hx]
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd_le n x)
      · simp [indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ Uᶜ
      · simpa [indicator_of_mem hx] using hd_lim x
      · simp [indicator_of_notMem hx]
  -- splitting `S f'`
  have hsplit : ∀ n, S f' =ᵐ[Y] S (s n) + (S (u n) + S (v n)) := by
    intro n
    have hfs : f' = ⇑(s n) + (u n + v n) := by
      funext x
      simp only [hu, hv, Pi.add_apply, indicator_self_add_compl_apply, hd, Pi.sub_apply]
      ring
    have h1 := hS.add (s n) (u n + v n) (s n).aestronglyMeasurable
      (((hdm n).indicator hUm).add ((hdm n).indicator hUm.compl)).aestronglyMeasurable
    have h2 := hS.add (u n) (v n) ((hdm n).indicator hUm).aestronglyMeasurable
      ((hdm n).indicator hUm.compl).aestronglyMeasurable
    rw [← hfs] at h1
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, Pi.add_apply, Pi.add_apply, hy2, Pi.add_apply]
  -- convergence of the operator images of the two pieces
  have hSu : Tendsto (fun n => eLpNorm (S (u n) - 0) (ENNReal.ofReal 2) Y) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ENNReal.ofReal C₂ * eLpNorm (u n) (ENNReal.ofReal 2) μ) atTop
        (𝓝 (ENNReal.ofReal C₂ * 0)) := ENNReal.Tendsto.const_mul hu0 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      fun n => ?_
    rw [sub_zero]
    exact h₂ _ ((hdm n).indicator hUm).aestronglyMeasurable
  obtain ⟨φ₁, hφ₁, hae₁⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simp) hSu).exists_seq_tendsto_ae
  have hSv : Tendsto (fun k => eLpNorm (S (v (φ₁ k)) - 0) (ENNReal.ofReal q) Y) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ENNReal.ofReal Mq * eLpNorm (v n) (ENNReal.ofReal q) μ) atTop
        (𝓝 (ENNReal.ofReal Mq * 0)) := ENNReal.Tendsto.const_mul hv0 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hb.comp hφ₁.tendsto_atTop) (fun _ => bot_le) fun k => ?_
    rw [sub_zero]
    exact h_q _ ((hdm _).indicator hUm.compl).aestronglyMeasurable
  obtain ⟨φ₂, hφ₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hq0) hSv).exists_seq_tendsto_ae
  set φ := φ₁ ∘ φ₂ with hφ
  have hφmono : StrictMono φ := hφ₁.comp hφ₂
  have hconv : ∀ᵐ y ∂Y, Tendsto (fun k => T (s (φ k)) y) atTop (𝓝 (S f' y)) := by
    filter_upwards [hae₁, hae₂, ae_all_iff.2 hsplit] with y hy1 hy2 hy3
    have hy1' : Tendsto (fun k => S (u (φ k)) y) atTop (𝓝 0) := hy1.comp hφ₂.tendsto_atTop
    have heq : ∀ k, T (s (φ k)) y = S f' y - (S (u (φ k)) y + S (v (φ k)) y) := fun k => by
      rw [hy3 (φ k), Pi.add_apply, Pi.add_apply]; simp [hTdef]
    simp only [heq]
    have h4 : Tendsto (fun k => S f' y - (S (u (φ k)) y + S (v (φ k)) y)) atTop
        (𝓝 (S f' y - (0 + 0))) := tendsto_const_nhds.sub (hy1'.add hy2)
    rw [add_zero, sub_zero] at h4
    exact h4
  have hs3 : Tendsto (fun k => eLpNorm (⇑(s (φ k)) - f') 3 μ) atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_zero_of_dominated (ρ := μ) (w := fun n => ⇑(s n) - f')
      (fun n => (s n).measurable.sub hf'm) (G := fun x => ENNReal.ofReal (3 * ‖f' x‖))
      (R := 3) (by norm_num) ?_ ?_ ?_
    · have h3 : ENNReal.ofReal 3 = 3 := by norm_num
      rw [h3] at h
      exact h.comp hφmono.tendsto_atTop
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ∫⁻ x, ‖f' x‖ₑ ^ (3 : ℝ) ∂μ)
        (a := ENNReal.ofReal ((3 : ℝ) ^ (3 : ℝ))) (by simp) hf'fin.ne) ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) (norm_nonneg _)]
    · intro n x
      rw [← ofReal_norm, Pi.sub_apply, norm_sub_rev]
      exact ENNReal.ofReal_le_ofReal (hd_le n x)
    · intro x
      have := (hs_lim x).sub (tendsto_const_nhds (x := f' x))
      rw [sub_self] at this
      exact this
  have hfin := riesz_thorin_of_tendsto hT h2le hqle h2le hqle hC₂ hMq hTsimple hTsimple'
    ⟨hθ0.le, hθ1⟩ hp3 hp3 (f := f') (fun k => s (φ k)) (fun k => hs_int _) hs3 hconv
  rw [eLpNorm_congr_ae hSae, eLpNorm_congr_ae hff']
  exact hfin

/-- **Proposition 19 `(M13)`, summed form with the sharp constant**: for `q ≥ 3` and `f ∈ L³`,
`Σ_γ ‖(S f)_γ‖₃³ ≤ C₂^{3(1−θ)} C_q^{3θ} N^{1/(q−2)} ‖f‖₃³` (constant `1`, no Marcinkiewicz factor
`K_q`, and the endpoint `q = 3` included). -/
theorem M13_capSum_le_rieszThorin {S : (α → ℂ) → Γ × α → ℂ} (hS : IsCapLinear S μ)
    {q C₂ Cq : ℝ} (hq : 3 ≤ q) (hC₂ : 0 ≤ C₂) (hCq : 0 ≤ Cq)
    (h₂ : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal C₂ * eLpNorm f (ENNReal.ofReal 2) μ)
    (h_q : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal q) μ)
    {f : α → ℂ} (hf : MemLp f 3 μ) :
    ∑ γ, eLpNorm (fun x => S f (γ, x)) 3 μ ^ (3 : ℝ)
      ≤ ENNReal.ofReal (C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2))) * eLpNorm f 3 μ ^ (3 : ℝ) := by
  have hRT := M13_eLpNorm_le_rieszThorin hS hq hC₂ hCq h₂ h_q hf
  obtain ⟨hθ0, hθ1, -, hθexp⟩ := capTheta_spec_of_three_le hq
  have hF : AEStronglyMeasurable (S f) ((Measure.count : Measure Γ).prod μ) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hRT.trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top hf)).ne
  have hN : (0 : ℝ) ≤ Fintype.card Γ := Nat.cast_nonneg _
  have hpow : ∀ (x y : ℝ), 0 ≤ x → (x ^ y) ^ (3 : ℝ) = x ^ (3 * y) := fun x y hx => by
    rw [← Real.rpow_mul hx]; ring_nf
  have hcube : (C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q)
      ^ (3 : ℝ) = C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2)) := by
    have hexp : 1 / q * (3 * capTheta q) = 1 / (q - 2) := by rw [← hθexp]; ring
    rw [Real.mul_rpow (by positivity) (by positivity), hpow C₂ _ hC₂, hpow _ _ (by positivity),
      Real.mul_rpow hCq (by positivity), ← Real.rpow_mul hN, hexp]
    ring
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  rw [h3, ← eLpNorm_count_prod_rpow hF (by norm_num : (0 : ℝ) < 3), ← h3]
  calc eLpNorm (S f) 3 ((Measure.count : Measure Γ).prod μ) ^ (3 : ℝ)
      ≤ (ENNReal.ofReal (C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q))
          ^ capTheta q) * eLpNorm f 3 μ) ^ (3 : ℝ) := ENNReal.rpow_le_rpow hRT (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hcube]

end CapRieszThorin

end VacuumTransport
