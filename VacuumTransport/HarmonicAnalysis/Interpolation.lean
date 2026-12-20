module

public import VacuumTransport.HarmonicAnalysis.Maximal
public import VacuumTransport.LpAndDiagonalCollar.LpEstimates
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Hadamard

/-!
# Real and complex interpolation (Section 2.4 of the paper)

* `lintegral_rpow_eq_lintegral_distribution` (**layer cake**): for an a.e.-measurable
  `g : β → ℝ≥0∞` on an s-finite space and `p > 0`,
  `∫ g^p dν = ∫_0^∞ ν{t < g} p t^{p−1} dt` (no finiteness assumption on `g`).
* `marcinkiewicz_top` (**Marcinkiewicz, `p₁ = ∞`**): an operator `T` (values in `ℝ≥0∞`, i.e. the
  modulus of the output) which is a.e. subadditive, of weak type `(p₀,p₀)` with constant `M₀` and
  bounded `L^∞ → L^∞` with constant `M₁` satisfies, for every `p₀ < p < ∞`,
  `∫ (Tf)^p ≤ p (2M₀)^{p₀} (2M₁)^{p−p₀}/(p − p₀) · ∫ ‖f‖^p`. The proof truncates `f` at height
  `t/(2M₁)`, applies the weak bound to the large part, and swaps the integrals (Tonelli).
* `marcinkiewicz` (**Marcinkiewicz, `p₁ < ∞`**): weak types `(p₀,p₀)` and `(p₁,p₁)` with
  `p₀ < p < p₁` give `∫ (Tf)^p ≤ p (2^{p₀}M₀^{p₀}c^{p₀−p}/(p−p₀) + 2^{p₁}M₁^{p₁}c^{p₁−p}/(p₁−p)) ∫‖f‖^p`
  for every truncation height `c > 0`; `marcinkiewicz_interpolation` chooses `c` and obtains the
  homogeneous bound `p (2^{p₀}/(p−p₀) + 2^{p₁}/(p₁−p)) (M₀^{1−θ} M₁^θ)^p`, `1/p = (1−θ)/p₀ + θ/p₁`.
* `hlMaximal_Lp_bound`: for `1 < p ≤ ∞`, `‖M f‖_p ≤ C(d, p) ‖f‖_p` on any finite-dimensional space
  with an additive Haar measure (`C = 1` for `p = ∞`).
* `hadamard_three_lines`: `|F(θ + it)| ≤ M₀^{1−θ} M₁^θ` on the closed strip, from Mathlib's
  `Complex.HadamardThreeLines`.
* `M13_capSum_le_of_endpoint_bounds` (**Proposition 19, `(M13)`, from the two endpoint bounds**):
  for a subadditive cap operator on `Y = Γ × α` (counting × `μ`) with an `L²` bound `C₂` and an
  `L^q` bound `C_q N^{1/q}` (`q > 3`), `Σ_γ ‖(𝒯f)_γ‖₃³ ≤ K_q C₂^{3(1−θ)} C_q^{3θ} N^{1/(q−2)} ‖f‖₃³`;
  this replaces the postulated interpolation hypothesis `hRT` of `M13_capSum_le`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace VacuumTransport

/-! ### One-dimensional power integrals -/

section PowerIntegrals

/-- `∫_{(0,s)} t^r dt = s^{r+1}/(r+1)` for `r > −1`, as a lower Lebesgue integral. -/
theorem lintegral_Ioo_rpow {r s : ℝ} (hr : -1 < r) (hs : 0 ≤ s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (s ^ (r + 1) / (r + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 s) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) hr).1
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le r),
    ← intervalIntegral.integral_of_le hs, integral_rpow (Or.inl hr),
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

/-- `∫_{(s,∞)} t^r dt = −s^{r+1}/(r+1)` for `r < −1` and `s > 0`. -/
theorem lintegral_Ioi_rpow {r s : ℝ} (hr : r < -1) (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (-s ^ (r + 1) / (r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hr hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.rpow_nonneg (hs.trans ht).le r),
    integral_Ioi_rpow_of_lt hr hs]

/-- `∫_{(0,s)} p t^{p−1} dt = s^p` for `p > 0`. -/
lemma lintegral_Ioo_deriv_rpow {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (p * t ^ (p - 1)) = ENNReal.ofReal (s ^ p) := by
  simp_rw [ENNReal.ofReal_mul hp.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow (by linarith) hs,
    ← ENNReal.ofReal_mul hp.le, sub_add_cancel]
  congr 1
  field_simp

/-- The pointwise layer-cake identity `a^p = ∫_0^∞ 1_{t < a} p t^{p−1} dt` in `[0, ∞]`. -/
lemma rpow_eq_lintegral_indicator {p : ℝ} (hp : 0 < p) (a : ℝ≥0∞) :
    a ^ p = ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < a}.indicator
      (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
  have hmeas : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hset : {t : ℝ | ENNReal.ofReal t < ⊤} ∩ Ioi 0 = Ioi 0 := by
      ext t; simp
    rw [hset, ENNReal.top_rpow_of_pos hp]
    refine (eq_top_iff.2 ?_).symm
    have hlim : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ p)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hp)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [← lintegral_Ioo_deriv_rpow hp hs]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  · have hs : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    have hset : {t : ℝ | ENNReal.ofReal t < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hs] at h1
        exact ⟨h2, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2.le).1 h1⟩
      · rintro ⟨h2, h1⟩
        refine ⟨?_, h2⟩
        rw [hs]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2.le).2 h1
    rw [hset, lintegral_Ioo_deriv_rpow hp ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ← hs]

end PowerIntegrals

/-! ### The layer-cake formula in `[0, ∞]` -/

section LayerCake

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- **Layer cake** for `[0, ∞]`-valued functions:
`∫ g^p dν = ∫_0^∞ ν{y : t < g y} p t^{p−1} dt`. -/
theorem lintegral_rpow_eq_lintegral_distribution [SFinite ν] {g : β → ℝ≥0∞}
    (hg : AEMeasurable g ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, g y ^ p ∂ν
      = ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < g y} * ENNReal.ofReal (p * t ^ (p - 1)) := by
  have hφ : Measurable fun t : ℝ => ENNReal.ofReal (p * t ^ (p - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have hΦ : Measurable fun z : ℝ≥0∞ × ℝ =>
      {t : ℝ | ENNReal.ofReal t < z.1}.indicator (fun t => ENNReal.ofReal (p * t ^ (p - 1))) z.2 := by
    have : (fun z : ℝ≥0∞ × ℝ =>
        {t : ℝ | ENNReal.ofReal t < z.1}.indicator (fun t => ENNReal.ofReal (p * t ^ (p - 1))) z.2)
        = fun z => if ENNReal.ofReal z.2 < z.1 then ENNReal.ofReal (p * z.2 ^ (p - 1)) else 0 := by
      funext z; simp only [indicator, mem_ofPred_eq]
    rw [this]
    exact Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      measurable_fst) (hφ.comp measurable_snd) measurable_const
  simp_rw [rpow_eq_lintegral_indicator hp (g _)]
  rw [lintegral_lintegral_swap (μ := ν) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun y t => {t : ℝ | ENNReal.ofReal t < g y}.indicator
      (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t)
    (hΦ.comp_aemeasurable (hg.comp_fst.prodMk measurable_snd.aemeasurable))]
  refine lintegral_congr fun t => ?_
  have : (fun y => {t : ℝ | ENNReal.ofReal t < g y}.indicator
      (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t)
      = {y | ENNReal.ofReal t < g y}.indicator fun _ => ENNReal.ofReal (p * t ^ (p - 1)) := by
    funext y; simp only [indicator, mem_ofPred_eq]
  rw [this, lintegral_indicator_const₀ (nullMeasurableSet_lt aemeasurable_const hg), mul_comm]

end LayerCake

/-! ### Marcinkiewicz interpolation -/

section Marcinkiewicz

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E]

/-- **Weak type `(p, p)`** with constant `M`, in distribution form: for `t > 0`,
`ν{t < T f} ≤ M^p t^{−p} ∫ ‖f‖^p`. The operator takes values in `[0, ∞]` (for a vector-valued
operator, apply this to the pointwise norm of its output). -/
def WeakTypeBound (T : (α → E) → β → ℝ≥0∞) (p M : ℝ) (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ f : α → E, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
    ν {y | ENNReal.ofReal t < T f y} ≤ ENNReal.ofReal (M ^ p * t ^ (-p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ

/-- **Strong type `(∞, ∞)`** with constant `M`: `T f ≤ M ‖f‖_∞` a.e. -/
def LinftyBound (T : (α → E) → β → ℝ≥0∞) (M : ℝ) (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ f : α → E, AEStronglyMeasurable f μ → ∀ᵐ y ∂ν, T f y ≤ ENNReal.ofReal M * eLpNormEssSup f μ

/-- **A.e. subadditivity** `T(f + g) ≤ T f + T g` on a.e.-strongly measurable inputs. -/
def AESubadditive (T : (α → E) → β → ℝ≥0∞) (μ : Measure α) (ν : Measure β) : Prop :=
  ∀ f g : α → E, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
    ∀ᵐ y ∂ν, T (f + g) y ≤ T f y + T g y

/-- The large part `f 1_{s < ‖f‖}` of `f` at height `s`. -/
def truncAbove (f : α → E) (s : ℝ) : α → E := {x | s < ‖f x‖}.indicator f

/-- The small part `f 1_{‖f‖ ≤ s}` of `f` at height `s`. -/
def truncBelow (f : α → E) (s : ℝ) : α → E := {x | s < ‖f x‖}ᶜ.indicator f

lemma truncAbove_add_truncBelow (f : α → E) (s : ℝ) : truncAbove f s + truncBelow f s = f :=
  indicator_self_add_compl _ _

lemma aestronglyMeasurable_truncAbove {f : α → E} (hf : AEStronglyMeasurable f μ) (s : ℝ) :
    AEStronglyMeasurable (truncAbove f s) μ :=
  hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable)

lemma aestronglyMeasurable_truncBelow {f : α → E} (hf : AEStronglyMeasurable f μ) (s : ℝ) :
    AEStronglyMeasurable (truncBelow f s) μ :=
  hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable).compl

lemma eLpNormEssSup_truncBelow_le (f : α → E) {s : ℝ} :
    eLpNormEssSup (truncBelow f s) μ ≤ ENNReal.ofReal s := by
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x => ?_)
  by_cases hx : s < ‖f x‖
  · simp [truncBelow, hx]
  · simp only [truncBelow, mem_compl_iff, mem_ofPred_eq, hx, not_false_eq_true,
      indicator_of_mem]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (not_lt.1 hx)

lemma enorm_truncAbove_rpow (f : α → E) (s : ℝ) {q : ℝ} (hq : 0 < q) (x : α) :
    ‖truncAbove f s x‖ₑ ^ q = if s < ‖f x‖ then ENNReal.ofReal (‖f x‖ ^ q) else 0 := by
  by_cases hx : s < ‖f x‖
  · simp only [truncAbove, hx, ↓reduceIte, mem_ofPred_eq, indicator_of_mem]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  · simp [truncAbove, hx, ENNReal.zero_rpow_of_pos hq]

lemma enorm_truncBelow_rpow (f : α → E) (s : ℝ) {q : ℝ} (hq : 0 < q) (x : α) :
    ‖truncBelow f s x‖ₑ ^ q = if s < ‖f x‖ then 0 else ENNReal.ofReal (‖f x‖ ^ q) := by
  by_cases hx : s < ‖f x‖
  · simp [truncBelow, hx, ENNReal.zero_rpow_of_pos hq]
  · simp only [truncBelow, mem_compl_iff, mem_ofPred_eq, hx, not_false_eq_true,
      indicator_of_mem, ↓reduceIte]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

/-- The integrand `1_{c t < a} K t^r a^q` of the large-part estimate. -/
def bigKernel (c K r q a t : ℝ) : ℝ≥0∞ :=
  if c * t < a then ENNReal.ofReal (K * t ^ r * a ^ q) else 0

/-- The integrand `1_{a ≤ c t} K t^r a^q` of the small-part estimate. -/
def smallKernel (c K r q a t : ℝ) : ℝ≥0∞ :=
  if c * t < a then 0 else ENNReal.ofReal (K * t ^ r * a ^ q)

lemma measurable_bigKernel (c K r q : ℝ) :
    Measurable fun z : ℝ × ℝ => bigKernel c K r q z.1 z.2 :=
  Measurable.ite (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst)
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_snd.pow_const r)).mul
      (measurable_fst.pow_const q))) measurable_const

lemma measurable_smallKernel (c K r q : ℝ) :
    Measurable fun z : ℝ × ℝ => smallKernel c K r q z.1 z.2 :=
  Measurable.ite (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst)
    measurable_const (ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (measurable_snd.pow_const r)).mul (measurable_fst.pow_const q)))

/-- Tonelli for a kernel evaluated at `a(x)`. -/
lemma lintegral_kernel_swap [SFinite μ] {a : α → ℝ} (ha : AEMeasurable a μ) {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : Measurable fun z : ℝ × ℝ => Φ z.1 z.2) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, Φ (a x) t ∂μ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), Φ (a x) t) ∂μ :=
  (lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x t => Φ (a x) t) (hΦ.comp_aemeasurable
      (ha.comp_fst.prodMk measurable_snd.aemeasurable))).symm

/-- `∫_0^∞ 1_{ct < a} K t^r a^q dt = K a^q (a/c)^{r+1}/(r+1)` for `r > −1`. -/
lemma lintegral_bigKernel {c K r q a : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hr : -1 < r) (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ), bigKernel c K r q a t
      = ENNReal.ofReal (K * a ^ q * ((a / c) ^ (r + 1) / (r + 1))) := by
  have hKa : 0 ≤ K * a ^ q := mul_nonneg hK (Real.rpow_nonneg ha q)
  have hfun : (fun t => bigKernel c K r q a t)
      = (Iio (a / c)).indicator fun t => ENNReal.ofReal (K * a ^ q) * ENNReal.ofReal (t ^ r) := by
    funext t
    simp only [bigKernel, indicator, mem_Iio, lt_div_iff₀' hc]
    split_ifs
    · rw [← ENNReal.ofReal_mul hKa]; ring_nf
    · rfl
  rw [hfun, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioo_rpow hr (div_nonneg ha hc.le), ← ENNReal.ofReal_mul hKa]

/-- `∫_0^∞ 1_{a ≤ ct} K t^r a^q dt = −K a^q (a/c)^{r+1}/(r+1)` for `r < −1`, `q > 0`. -/
lemma lintegral_smallKernel {c K r q a : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hr : r < -1) (hq : 0 < q)
    (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ), smallKernel c K r q a t
      = ENNReal.ofReal (K * a ^ q * (-(a / c) ^ (r + 1) / (r + 1))) := by
  rcases ha.eq_or_lt with rfl | ha'
  · have h0 : ∀ t, smallKernel c K r q 0 t = 0 := fun t => by
      simp [smallKernel, Real.zero_rpow hq.ne']
    simp [h0, Real.zero_rpow hq.ne']
  have hKa : 0 ≤ K * a ^ q := mul_nonneg hK (Real.rpow_nonneg ha q)
  have hac : 0 < a / c := div_pos ha' hc
  have hfun : (fun t => smallKernel c K r q a t)
      = (Ici (a / c)).indicator fun t => ENNReal.ofReal (K * a ^ q) * ENNReal.ofReal (t ^ r) := by
    funext t
    simp only [smallKernel, indicator, mem_Ici, div_le_iff₀' hc]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_le.2 h1)
    · rfl
    · rw [← ENNReal.ofReal_mul hKa]; ring_nf
    · exact absurd (not_lt.1 h1) h2
  rw [hfun, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.2 (Ici_subset_Ioi.2 hac), ← setLIntegral_congr Ioi_ae_eq_Ici,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_rpow hr hac,
    ← ENNReal.ofReal_mul hKa]

lemma rpow_split_aux {a b q s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hqs : q + s ≠ 0) :
    a ^ q * (a * b) ^ s = b ^ s * a ^ (q + s) := by
  rw [Real.mul_rpow ha hb.le, Real.rpow_add' ha hqs]; ring

/-- `∫ ofReal (C ‖f‖^p) = ofReal C · ∫ ‖f‖ₑ^p`. -/
lemma lintegral_ofReal_mul_norm_rpow {f : α → E} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (C * ‖f x‖ ^ p) ∂μ = ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul hC, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-- The `p₁ = ∞` distribution estimate: on `{t < T f}` the large part exceeds `t/2`. -/
lemma distribution_le_of_linfty {T : (α → E) → β → ℝ≥0∞} {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hsub : AESubadditive T μ ν) (hinf : LinftyBound T M₁ μ ν) {f : α → E}
    (hf : AEStronglyMeasurable f μ) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal t < T f y}
      ≤ ν {y | ENNReal.ofReal (t / 2) < T (truncAbove f ((2 * M₁)⁻¹ * t)) y} := by
  have hsum := hsub _ _ (aestronglyMeasurable_truncAbove hf ((2 * M₁)⁻¹ * t))
    (aestronglyMeasurable_truncBelow hf ((2 * M₁)⁻¹ * t))
  rw [truncAbove_add_truncBelow] at hsum
  have hh := hinf _ (aestronglyMeasurable_truncBelow hf ((2 * M₁)⁻¹ * t))
  have hbound : ENNReal.ofReal M₁ * eLpNormEssSup (truncBelow f ((2 * M₁)⁻¹ * t)) μ
      ≤ ENNReal.ofReal (t / 2) := by
    calc ENNReal.ofReal M₁ * eLpNormEssSup (truncBelow f ((2 * M₁)⁻¹ * t)) μ
        ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ((2 * M₁)⁻¹ * t) := by
          gcongr; exact eLpNormEssSup_truncBelow_le f
      _ = ENNReal.ofReal (t / 2) := by
          rw [← ENNReal.ofReal_mul hM₁.le]; congr 1; field_simp
  refine measure_mono_ae ?_
  filter_upwards [hsum, hh] with y h1 h2
  intro hy
  change ENNReal.ofReal t < T f y at hy
  by_contra hle
  push Not at hle
  have hTf : T f y ≤ ENNReal.ofReal t := by
    calc T f y ≤ T (truncAbove f ((2 * M₁)⁻¹ * t)) y + T (truncBelow f ((2 * M₁)⁻¹ * t)) y := h1
      _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hle (h2.trans hbound)
      _ = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact absurd hy (not_lt.2 hTf)

/-- The real identity behind the weight `p t^{p−1} (t/2)^{−p₀} = p 2^{p₀} t^{p−1−p₀}`. -/
lemma weight_identity {M p₀ p t a : ℝ} (ht : 0 < t) :
    M ^ p₀ * (t / 2) ^ (-p₀) * a * (p * t ^ (p - 1)) = p * 2 ^ p₀ * M ^ p₀ * t ^ (p - 1 - p₀) * a := by
  rw [Real.rpow_neg (by positivity), Real.div_rpow ht.le zero_le_two, Real.rpow_sub ht (p - 1) p₀]
  have h1 : 0 < t ^ p₀ := Real.rpow_pos_of_pos ht p₀
  have h2 : 0 < (2 : ℝ) ^ p₀ := Real.rpow_pos_of_pos two_pos p₀
  field_simp

/-- The large-part estimate at a fixed level `t`, for any weak type `(q, q)` bound. -/
lemma distribution_big_mul_le {T : (α → E) → β → ℝ≥0∞} {q M c p : ℝ} (hq : 0 < q) (hM : 0 ≤ M)
    (hweak : WeakTypeBound T q M μ ν) {f : α → E} (hf : AEStronglyMeasurable f μ) {t : ℝ}
    (ht : 0 < t) :
    ν {y | ENNReal.ofReal (t / 2) < T (truncAbove f (c * t)) y} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ ∫⁻ x, bigKernel c (p * 2 ^ q * M ^ q) (p - 1 - q) q ‖f x‖ t ∂μ := by
  have hA : 0 ≤ M ^ q * (t / 2) ^ (-q) :=
    mul_nonneg (Real.rpow_nonneg hM q) (Real.rpow_nonneg (by positivity) _)
  calc ν {y | ENNReal.ofReal (t / 2) < T (truncAbove f (c * t)) y} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ (ENNReal.ofReal (M ^ q * (t / 2) ^ (-q)) * ∫⁻ x, ‖truncAbove f (c * t) x‖ₑ ^ q ∂μ)
          * ENNReal.ofReal (p * t ^ (p - 1)) := by
        gcongr
        exact hweak _ (aestronglyMeasurable_truncAbove hf (c * t)) (t / 2) (by positivity)
    _ = ∫⁻ x, ENNReal.ofReal (M ^ q * (t / 2) ^ (-q)) * ‖truncAbove f (c * t) x‖ₑ ^ q
          * ENNReal.ofReal (p * t ^ (p - 1)) ∂μ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x, bigKernel c (p * 2 ^ q * M ^ q) (p - 1 - q) q ‖f x‖ t ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [enorm_truncAbove_rpow f _ hq x]
        simp only [bigKernel]
        split_ifs with hx
        · rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul
            (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) q)), weight_identity ht]
        · simp

/-- **Marcinkiewicz interpolation with `p₁ = ∞`**: if `T` is a.e. subadditive, of weak type
`(p₀, p₀)` with constant `M₀` and bounded on `L^∞` with constant `M₁`, then for `p₀ < p < ∞`,
`∫ (T f)^p dν ≤ p 2^{p₀} M₀^{p₀} (2M₁)^{p−p₀}/(p − p₀) · ∫ ‖f‖^p dμ`. -/
theorem marcinkiewicz_top [SFinite μ] [SFinite ν] {T : (α → E) → β → ℝ≥0∞} {p₀ p M₀ M₁ : ℝ}
    (hp₀ : 0 < p₀) (hp : p₀ < p) (hM₀ : 0 ≤ M₀) (hM₁ : 0 < M₁)
    (hmeas : ∀ f, AEStronglyMeasurable f μ → AEMeasurable (T f) ν)
    (hsub : AESubadditive T μ ν) (hweak : WeakTypeBound T p₀ M₀ μ ν)
    (hinf : LinftyBound T M₁ μ ν) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, T f y ^ p ∂ν ≤ ENNReal.ofReal (p * 2 ^ p₀ * M₀ ^ p₀ * (2 * M₁) ^ (p - p₀) / (p - p₀))
      * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := hp₀.trans hp
  have hK : 0 ≤ p * 2 ^ p₀ * M₀ ^ p₀ :=
    mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hM₀ _)
  have hC : 0 ≤ p * 2 ^ p₀ * M₀ ^ p₀ * (2 * M₁) ^ (p - p₀) / (p - p₀) :=
    div_nonneg (mul_nonneg hK (Real.rpow_nonneg (by positivity) _)) (by linarith)
  rw [lintegral_rpow_eq_lintegral_distribution (hmeas f hf) hp0]
  calc ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, bigKernel (2 * M₁)⁻¹ (p * 2 ^ p₀ * M₀ ^ p₀) (p - 1 - p₀) p₀
          ‖f x‖ t ∂μ := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
        exact (mul_le_mul_left (distribution_le_of_linfty hM₁ hsub hinf hf ht) _).trans
          (distribution_big_mul_le hp₀ hM₀ hweak hf ht)
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), bigKernel (2 * M₁)⁻¹ (p * 2 ^ p₀ * M₀ ^ p₀) (p - 1 - p₀) p₀
          ‖f x‖ t) ∂μ := lintegral_kernel_swap hf.norm.aemeasurable (measurable_bigKernel _ _ _ _)
    _ = ∫⁻ x, ENNReal.ofReal (p * 2 ^ p₀ * M₀ ^ p₀ * (2 * M₁) ^ (p - p₀) / (p - p₀) * ‖f x‖ ^ p)
          ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_bigKernel (by positivity) hK (by linarith) (norm_nonneg _)]
        congr 1
        have e : p - 1 - p₀ + 1 = p - p₀ := by ring
        rw [e, div_inv_eq_mul, mul_div_assoc', mul_assoc, rpow_split_aux (norm_nonneg _)
          (by positivity) (by linarith : p₀ + (p - p₀) ≠ 0), add_sub_cancel]
        ring
    _ = _ := lintegral_ofReal_mul_norm_rpow hC hp0.le

/-- The small-part estimate at a fixed level `t`, for any weak type `(q, q)` bound. -/
lemma distribution_small_mul_le {T : (α → E) → β → ℝ≥0∞} {q M c p : ℝ} (hq : 0 < q) (hM : 0 ≤ M)
    (hweak : WeakTypeBound T q M μ ν) {f : α → E} (hf : AEStronglyMeasurable f μ) {t : ℝ}
    (ht : 0 < t) :
    ν {y | ENNReal.ofReal (t / 2) < T (truncBelow f (c * t)) y} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ ∫⁻ x, smallKernel c (p * 2 ^ q * M ^ q) (p - 1 - q) q ‖f x‖ t ∂μ := by
  have hA : 0 ≤ M ^ q * (t / 2) ^ (-q) :=
    mul_nonneg (Real.rpow_nonneg hM q) (Real.rpow_nonneg (by positivity) _)
  calc ν {y | ENNReal.ofReal (t / 2) < T (truncBelow f (c * t)) y} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ (ENNReal.ofReal (M ^ q * (t / 2) ^ (-q)) * ∫⁻ x, ‖truncBelow f (c * t) x‖ₑ ^ q ∂μ)
          * ENNReal.ofReal (p * t ^ (p - 1)) := by
        gcongr
        exact hweak _ (aestronglyMeasurable_truncBelow hf (c * t)) (t / 2) (by positivity)
    _ = ∫⁻ x, ENNReal.ofReal (M ^ q * (t / 2) ^ (-q)) * ‖truncBelow f (c * t) x‖ₑ ^ q
          * ENNReal.ofReal (p * t ^ (p - 1)) ∂μ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x, smallKernel c (p * 2 ^ q * M ^ q) (p - 1 - q) q ‖f x‖ t ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [enorm_truncBelow_rpow f _ hq x]
        simp only [smallKernel]
        split_ifs with hx
        · simp
        · rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul
            (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) q)), weight_identity ht]

/-- The two-sided distribution estimate: on `{t < T f}` one of the two parts exceeds `t/2`. -/
lemma distribution_le_add {T : (α → E) → β → ℝ≥0∞} (hsub : AESubadditive T μ ν) {f : α → E}
    (hf : AEStronglyMeasurable f μ) (t c : ℝ) :
    ν {y | ENNReal.ofReal t < T f y}
      ≤ ν {y | ENNReal.ofReal (t / 2) < T (truncAbove f (c * t)) y}
        + ν {y | ENNReal.ofReal (t / 2) < T (truncBelow f (c * t)) y} := by
  have hsum := hsub _ _ (aestronglyMeasurable_truncAbove hf (c * t))
    (aestronglyMeasurable_truncBelow hf (c * t))
  rw [truncAbove_add_truncBelow] at hsum
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hsum] with y h1
  intro hy
  change ENNReal.ofReal t < T f y at hy
  by_contra hle
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hle
  have hTf : T f y ≤ ENNReal.ofReal t := by
    calc T f y ≤ T (truncAbove f (c * t)) y + T (truncBelow f (c * t)) y := h1
      _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add hle.1 hle.2
      _ = ENNReal.ofReal t := by
          rcases le_or_gt t 0 with ht | ht
          · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos ht, add_zero]
          · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact absurd hy (not_lt.2 hTf)

/-- **Marcinkiewicz interpolation** (`p₀ < p < p₁ < ∞`, any truncation height `c > 0`): for an
a.e. subadditive operator of weak types `(p₀, p₀)` and `(p₁, p₁)` with constants `M₀`, `M₁`,
`∫ (T f)^p ≤ (p 2^{p₀} M₀^{p₀} c^{p₀−p}/(p − p₀) + p 2^{p₁} M₁^{p₁} c^{p₁−p}/(p₁ − p)) ∫ ‖f‖^p`. -/
theorem marcinkiewicz [SFinite μ] [SFinite ν] {T : (α → E) → β → ℝ≥0∞} {p₀ p₁ p M₀ M₁ c : ℝ}
    (hp₀ : 0 < p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hc : 0 < c)
    (hmeas : ∀ f, AEStronglyMeasurable f μ → AEMeasurable (T f) ν)
    (hsub : AESubadditive T μ ν) (hweak₀ : WeakTypeBound T p₀ M₀ μ ν)
    (hweak₁ : WeakTypeBound T p₁ M₁ μ ν) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, T f y ^ p ∂ν ≤ ENNReal.ofReal (p * 2 ^ p₀ * M₀ ^ p₀ * c ^ (p₀ - p) / (p - p₀)
      + p * 2 ^ p₁ * M₁ ^ p₁ * c ^ (p₁ - p) / (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := hp₀.trans hp₀p
  have hp1 : 0 < p₁ := hp0.trans hpp₁
  set K₀ := p * 2 ^ p₀ * M₀ ^ p₀ with hK₀def
  set K₁ := p * 2 ^ p₁ * M₁ ^ p₁ with hK₁def
  have hK₀ : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hM₀ _)
  have hK₁ : 0 ≤ K₁ :=
    mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hM₁ _)
  have hC₀ : 0 ≤ K₀ * c ^ (p₀ - p) / (p - p₀) :=
    div_nonneg (mul_nonneg hK₀ (Real.rpow_nonneg hc.le _)) (by linarith)
  have hC₁ : 0 ≤ K₁ * c ^ (p₁ - p) / (p₁ - p) :=
    div_nonneg (mul_nonneg hK₁ (Real.rpow_nonneg hc.le _)) (by linarith)
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun a t => bigKernel c K₀ (p - 1 - p₀) p₀ a t
    + smallKernel c K₁ (p - 1 - p₁) p₁ a t with hΦ
  have hΦmeas : Measurable fun z : ℝ × ℝ => Φ z.1 z.2 :=
    (measurable_bigKernel _ _ _ _).add (measurable_smallKernel _ _ _ _)
  have hbig_x : ∀ t : ℝ, AEMeasurable (fun x => bigKernel c K₀ (p - 1 - p₀) p₀ ‖f x‖ t) μ :=
    fun t => (measurable_bigKernel _ _ _ _).comp_aemeasurable
      (hf.norm.aemeasurable.prodMk aemeasurable_const)
  have hbig_t : ∀ a : ℝ, Measurable fun t => bigKernel c K₀ (p - 1 - p₀) p₀ a t :=
    fun a => (measurable_bigKernel _ _ _ _).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_rpow_eq_lintegral_distribution (hmeas f hf) hp0]
  calc ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < T f y} * ENNReal.ofReal (p * t ^ (p - 1))
      ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, Φ ‖f x‖ t ∂μ := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
        simp only [hΦ]
        rw [lintegral_add_left' (hbig_x t)]
        refine (mul_le_mul_left (distribution_le_add hsub hf t c) _).trans ?_
        rw [add_mul]
        exact add_le_add (distribution_big_mul_le hp₀ hM₀ hweak₀ hf ht)
          (distribution_small_mul_le (hp₀.trans (hp₀p.trans hpp₁)) hM₁ hweak₁ hf ht)
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), Φ ‖f x‖ t) ∂μ :=
        lintegral_kernel_swap hf.norm.aemeasurable hΦmeas
    _ = ∫⁻ x, ENNReal.ofReal ((K₀ * c ^ (p₀ - p) / (p - p₀) + K₁ * c ^ (p₁ - p) / (p₁ - p))
          * ‖f x‖ ^ p) ∂μ := by
        refine lintegral_congr fun x => ?_
        have ha := norm_nonneg (f x)
        simp only [hΦ]
        have hn₀ : 0 ≤ (‖f x‖ / c) ^ (p - 1 - p₀ + 1) / (p - 1 - p₀ + 1) :=
          div_nonneg (Real.rpow_nonneg (div_nonneg ha hc.le) _) (by linarith)
        have hn₁ : 0 ≤ -(‖f x‖ / c) ^ (p - 1 - p₁ + 1) / (p - 1 - p₁ + 1) :=
          div_nonneg_of_nonpos (neg_nonpos.2 (Real.rpow_nonneg (div_nonneg ha hc.le) _))
            (by linarith)
        rw [lintegral_add_left (hbig_t _), lintegral_bigKernel hc hK₀ (by linarith) ha,
          lintegral_smallKernel hc hK₁ (by linarith) hp1 ha, ← ENNReal.ofReal_add
            (mul_nonneg (mul_nonneg hK₀ (Real.rpow_nonneg ha _)) hn₀)
            (mul_nonneg (mul_nonneg hK₁ (Real.rpow_nonneg ha _)) hn₁)]
        congr 1
        have e₀ : p - 1 - p₀ + 1 = p - p₀ := by ring
        have e₁ : p - 1 - p₁ + 1 = p - p₁ := by ring
        rw [e₀, e₁, Real.div_rpow ha hc.le, Real.div_rpow ha hc.le]
        have hc0 : ∀ s : ℝ, 0 < c ^ s := fun s => Real.rpow_pos_of_pos hc s
        have hneg₀ : c ^ (p₀ - p) = (c ^ (p - p₀))⁻¹ := by
          rw [← Real.rpow_neg hc.le]; ring_nf
        have hneg₁ : c ^ (p₁ - p) = (c ^ (p - p₁))⁻¹ := by
          rw [← Real.rpow_neg hc.le]; ring_nf
        have ha₀ : ‖f x‖ ^ p₀ * ‖f x‖ ^ (p - p₀) = ‖f x‖ ^ p := by
          rw [← Real.rpow_add' ha (by linarith : p₀ + (p - p₀) ≠ 0), add_sub_cancel]
        have ha₁ : ‖f x‖ ^ p₁ * ‖f x‖ ^ (p - p₁) = ‖f x‖ ^ p := by
          rw [← Real.rpow_add' ha (by linarith : p₁ + (p - p₁) ≠ 0), add_sub_cancel]
        have key₀ : K₀ * ‖f x‖ ^ p₀ * (‖f x‖ ^ (p - p₀) / c ^ (p - p₀) / (p - p₀))
            = K₀ * (‖f x‖ ^ p₀ * ‖f x‖ ^ (p - p₀)) * (1 / c ^ (p - p₀) / (p - p₀)) := by ring
        have key₁ : K₁ * ‖f x‖ ^ p₁ * (-(‖f x‖ ^ (p - p₁) / c ^ (p - p₁)) / (p - p₁))
            = K₁ * (‖f x‖ ^ p₁ * ‖f x‖ ^ (p - p₁)) * (-(1 / c ^ (p - p₁)) / (p - p₁)) := by ring
        rw [key₀, key₁, ha₀, ha₁, hneg₀, hneg₁]
        have hd₀ : p - p₀ ≠ 0 := by linarith
        have hd₁ : p - p₁ ≠ 0 := by linarith
        have hd₁' : p₁ - p ≠ 0 := by linarith
        have hc₀ := (hc0 (p - p₀)).ne'
        have hc₁ := (hc0 (p - p₁)).ne'
        field_simp
        ring
    _ = _ := lintegral_ofReal_mul_norm_rpow (add_nonneg hC₀ hC₁) hp0.le

/-- The interpolation exponent from `1/p = (1 − θ)/p₀ + θ/p₁`. -/
lemma theta_eq_of_inv {p₀ p₁ p θ : ℝ} (hp₀ : 0 < p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁)
    (hθ : 1 / p = (1 - θ) / p₀ + θ / p₁) : θ = p₁ * (p - p₀) / (p * (p₁ - p₀)) := by
  have hp : 0 < p := hp₀.trans hp₀p
  have hp₁ : 0 < p₁ := hp.trans hpp₁
  have e1 : (1 : ℝ) / p * (p * p₀ * p₁) = p₀ * p₁ := by field_simp
  have e2 : ((1 - θ) / p₀ + θ / p₁) * (p * p₀ * p₁) = p * ((1 - θ) * p₁ + θ * p₀) := by
    field_simp
  have h : p₀ * p₁ = p * ((1 - θ) * p₁ + θ * p₀) := by rw [← e1, ← e2, hθ]
  have hd : p * (p₁ - p₀) ≠ 0 := mul_ne_zero hp.ne' (by linarith)
  rw [eq_div_iff hd]
  linear_combination h

/-- `M₀^{p₀} c^{p₀−p} = M₁^{p₁} c^{p₁−p} = (M₀^{1−θ} M₁^θ)^p` for the optimal truncation height
`c = (M₀^{p₀}/M₁^{p₁})^{1/(p₁−p₀)}`. -/
lemma optimal_height_identity {p₀ p₁ p M₀ M₁ θ : ℝ} (hp₀ : 0 < p₀) (hp₀p : p₀ < p)
    (hpp₁ : p < p₁) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hθ : 1 / p = (1 - θ) / p₀ + θ / p₁) :
    M₀ ^ p₀ * ((M₀ ^ p₀ / M₁ ^ p₁) ^ (1 / (p₁ - p₀))) ^ (p₀ - p) = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ p ∧
      M₁ ^ p₁ * ((M₀ ^ p₀ / M₁ ^ p₁) ^ (1 / (p₁ - p₀))) ^ (p₁ - p)
        = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ p := by
  have hp : 0 < p := hp₀.trans hp₀p
  have hθv := theta_eq_of_inv hp₀ hp₀p hpp₁ hθ
  have hr : 0 < M₀ ^ p₀ / M₁ ^ p₁ := div_pos (Real.rpow_pos_of_pos hM₀ _)
    (Real.rpow_pos_of_pos hM₁ _)
  have hc : 0 < (M₀ ^ p₀ / M₁ ^ p₁) ^ (1 / (p₁ - p₀)) := Real.rpow_pos_of_pos hr _
  have hG : 0 < M₀ ^ (1 - θ) * M₁ ^ θ :=
    mul_pos (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_pos_of_pos hM₁ _)
  have hlogc : Real.log ((M₀ ^ p₀ / M₁ ^ p₁) ^ (1 / (p₁ - p₀)))
      = 1 / (p₁ - p₀) * (p₀ * Real.log M₀ - p₁ * Real.log M₁) := by
    rw [Real.log_rpow hr, Real.log_div (Real.rpow_pos_of_pos hM₀ _).ne'
      (Real.rpow_pos_of_pos hM₁ _).ne', Real.log_rpow hM₀, Real.log_rpow hM₁]
  have hlogG : Real.log ((M₀ ^ (1 - θ) * M₁ ^ θ) ^ p)
      = p * ((1 - θ) * Real.log M₀ + θ * Real.log M₁) := by
    rw [Real.log_rpow hG, Real.log_mul (Real.rpow_pos_of_pos hM₀ _).ne'
      (Real.rpow_pos_of_pos hM₁ _).ne', Real.log_rpow hM₀, Real.log_rpow hM₁]
  have hd : p₁ - p₀ ≠ 0 := by linarith
  have hp' : p ≠ 0 := hp.ne'
  have key : ∀ X Y : ℝ, 0 < X → 0 < Y → Real.log X = Real.log Y → X = Y := fun X Y hX hY h => by
    rw [← Real.exp_log hX, ← Real.exp_log hY, h]
  constructor
  · refine key _ _ (mul_pos (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_pos_of_pos hc _))
      (Real.rpow_pos_of_pos hG _) ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos hM₀ _).ne' (Real.rpow_pos_of_pos hc _).ne',
      Real.log_rpow hM₀, Real.log_rpow hc, hlogc, hlogG, hθv]
    field_simp
    ring
  · refine key _ _ (mul_pos (Real.rpow_pos_of_pos hM₁ _) (Real.rpow_pos_of_pos hc _))
      (Real.rpow_pos_of_pos hG _) ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ _).ne' (Real.rpow_pos_of_pos hc _).ne',
      Real.log_rpow hM₁, Real.log_rpow hc, hlogc, hlogG, hθv]
    field_simp
    ring

/-- **Marcinkiewicz interpolation theorem**: for an a.e. subadditive operator `T` of weak types
`(p₀, p₀)` and `(p₁, p₁)` with constants `M₀, M₁ > 0`, `p₀ < p < p₁ < ∞` and
`1/p = (1 − θ)/p₀ + θ/p₁`,
`∫ (T f)^p dν ≤ p (2^{p₀}/(p − p₀) + 2^{p₁}/(p₁ − p)) (M₀^{1−θ} M₁^θ)^p ∫ ‖f‖^p dμ`. -/
theorem marcinkiewicz_interpolation [SFinite μ] [SFinite ν] {T : (α → E) → β → ℝ≥0∞}
    {p₀ p₁ p M₀ M₁ θ : ℝ} (hp₀ : 0 < p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hM₀ : 0 < M₀)
    (hM₁ : 0 < M₁) (hθ : 1 / p = (1 - θ) / p₀ + θ / p₁)
    (hmeas : ∀ f, AEStronglyMeasurable f μ → AEMeasurable (T f) ν)
    (hsub : AESubadditive T μ ν) (hweak₀ : WeakTypeBound T p₀ M₀ μ ν)
    (hweak₁ : WeakTypeBound T p₁ M₁ μ ν) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, T f y ^ p ∂ν ≤ ENNReal.ofReal (p * (2 ^ p₀ / (p - p₀) + 2 ^ p₁ / (p₁ - p))
      * (M₀ ^ (1 - θ) * M₁ ^ θ) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hr : 0 < M₀ ^ p₀ / M₁ ^ p₁ := div_pos (Real.rpow_pos_of_pos hM₀ _)
    (Real.rpow_pos_of_pos hM₁ _)
  obtain ⟨h₀, h₁⟩ := optimal_height_identity hp₀ hp₀p hpp₁ hM₀ hM₁ hθ
  refine (marcinkiewicz hp₀ hp₀p hpp₁ hM₀.le hM₁.le (Real.rpow_pos_of_pos hr (1 / (p₁ - p₀)))
    hmeas hsub hweak₀ hweak₁ hf).trans_eq ?_
  congr 2
  rw [mul_assoc (p * 2 ^ p₀), h₀, mul_assoc (p * 2 ^ p₁), h₁]
  ring

/-- **Chebyshev**: a strong type `(q, q)` bound `∫ (Tf)^q ≤ M^q ∫ ‖f‖^q` implies weak type
`(q, q)` with the same constant. -/
theorem weakTypeBound_of_lintegral_le {T : (α → E) → β → ℝ≥0∞} {q M : ℝ} (hq : 0 < q)
    (hM : 0 ≤ M) (hmeas : ∀ f, AEStronglyMeasurable f μ → AEMeasurable (T f) ν)
    (hstrong : ∀ f, AEStronglyMeasurable f μ →
      ∫⁻ y, T f y ^ q ∂ν ≤ ENNReal.ofReal (M ^ q) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ) :
    WeakTypeBound T q M μ ν := by
  intro f hf t ht
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  have h0 : ENNReal.ofReal (t ^ q) ≠ 0 := (ENNReal.ofReal_pos.2 htq).ne'
  have hmark := mul_meas_ge_le_lintegral₀ ((hmeas f hf).pow_const q) (ENNReal.ofReal (t ^ q))
  have hsub : {y | ENNReal.ofReal t < T f y} ⊆ {y | ENNReal.ofReal (t ^ q) ≤ T f y ^ q} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    rw [← ENNReal.ofReal_rpow_of_nonneg ht.le hq.le]
    exact ENNReal.rpow_le_rpow hy.le hq.le
  calc ν {y | ENNReal.ofReal t < T f y} ≤ ν {y | ENNReal.ofReal (t ^ q) ≤ T f y ^ q} :=
        measure_mono hsub
    _ = (ENNReal.ofReal (t ^ q))⁻¹ * (ENNReal.ofReal (t ^ q)
          * ν {y | ENNReal.ofReal (t ^ q) ≤ T f y ^ q}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (t ^ q))⁻¹ * (ENNReal.ofReal (M ^ q) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ) := by
        exact mul_le_mul_right (hmark.trans (hstrong f hf)) _
    _ = ENNReal.ofReal (M ^ q * t ^ (-q)) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
        rw [Real.rpow_neg ht.le, ENNReal.ofReal_mul (Real.rpow_nonneg hM q),
          ENNReal.ofReal_inv_of_pos htq]
        ring

end Marcinkiewicz

/-! ### `eLpNorm` and `∫ ‖·‖^r` -/

section ELpNorm

variable {β ε : Type*} [MeasurableSpace β] {ν : Measure β} [ENorm ε] [TopologicalSpace ε]

lemma eLpNorm_rpow_eq_lintegral {g : β → ε} (hg : AEStronglyMeasurable g ν) {r : ℝ}
    (hr : 0 < r) : eLpNorm g (ENNReal.ofReal r) ν ^ r = ∫⁻ y, ‖g y‖ₑ ^ r ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

/-- From `∫ ‖g‖^r ≤ C^r ∫ ‖f‖^r` to `‖g‖_r ≤ C ‖f‖_r`. -/
lemma eLpNorm_le_of_lintegral_rpow_le {α ε' : Type*} [MeasurableSpace α] {μ : Measure α}
    [ENorm ε'] [TopologicalSpace ε'] {g : β → ε} {f : α → ε'} {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hg : AEStronglyMeasurable g ν) (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ y, ‖g y‖ₑ ^ r ∂ν ≤ ENNReal.ofReal (C ^ r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ) :
    eLpNorm g (ENNReal.ofReal r) ν ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal r) μ := by
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ENNReal.ofReal_rpow_of_nonneg hC hr.le, eLpNorm_rpow_eq_lintegral hg hr,
    eLpNorm_rpow_eq_lintegral hf hr]
  exact h

/-- From `‖g‖_r ≤ C ‖f‖_r` to `∫ ‖g‖^r ≤ C^r ∫ ‖f‖^r`. -/
lemma lintegral_rpow_le_of_eLpNorm_le {α ε' : Type*} [MeasurableSpace α] {μ : Measure α}
    [ENorm ε'] [TopologicalSpace ε'] {g : β → ε} {f : α → ε'} {r C : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hg : AEStronglyMeasurable g ν) (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm g (ENNReal.ofReal r) ν ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal r) μ) :
    ∫⁻ y, ‖g y‖ₑ ^ r ∂ν ≤ ENNReal.ofReal (C ^ r) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  rw [← eLpNorm_rpow_eq_lintegral hg hr, ← eLpNorm_rpow_eq_lintegral hf hr,
    ← ENNReal.ofReal_rpow_of_nonneg hC hr.le, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  exact ENNReal.rpow_le_rpow h hr.le

end ELpNorm

/-! ### The maximal theorem on `L^p`, `1 < p ≤ ∞` -/

section MaximalLp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

/-- The weak `(1,1)` inequality in the distribution form used by `marcinkiewicz_top`. -/
theorem hlMaximal_weakTypeBound :
    WeakTypeBound (hlMaximal μ (F := F)) 1 ((5 : ℝ) ^ Module.finrank ℝ E) μ μ := by
  intro f _ t ht
  have h := hlMaximal_weak_one_one μ f (ENNReal.ofReal t)
  have h0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  calc μ {x | ENNReal.ofReal t < hlMaximal μ f x}
      = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * μ {x | ENNReal.ofReal t < hlMaximal μ f x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal t)⁻¹ * (5 ^ Module.finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ) :=
        mul_le_mul_right h _
    _ = ENNReal.ofReal (((5 : ℝ) ^ Module.finrank ℝ E) ^ (1 : ℝ) * t ^ (-(1 : ℝ)))
          * ∫⁻ x, ‖f x‖ₑ ^ (1 : ℝ) ∂μ := by
        simp only [Real.rpow_one, ENNReal.rpow_one, Real.rpow_neg_one]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos ht,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        ring

lemma hlMaximal_aeSubadditive : AESubadditive (hlMaximal μ (F := F)) μ μ :=
  fun _ _ hf _ => Eventually.of_forall fun x => hlMaximal_add_le μ hf x

lemma hlMaximal_linftyBound : LinftyBound (hlMaximal μ (F := F)) 1 μ μ :=
  fun f _ => Eventually.of_forall fun x => by
    rw [ENNReal.ofReal_one, one_mul]; exact hlMaximal_le_eLpNormEssSup μ f x

/-- The constant of the maximal theorem on `L^p` (`1` for `p = ∞`). -/
def hlMaximalConst (d : ℕ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then 1 else
    ENNReal.ofReal (p.toReal * 2 * 5 ^ d * 2 ^ (p.toReal - 1) / (p.toReal - 1)) ^ (1 / p.toReal)

/-- **Hardy–Littlewood maximal theorem on `L^p`, `1 < p ≤ ∞`**:
`‖M f‖_p ≤ C(d, p) ‖f‖_p`, by `marcinkiewicz_top` from the weak `(1,1)` and `L^∞` bounds. -/
theorem hlMaximal_Lp_bound {p : ℝ≥0∞} (hp : 1 < p) (f : E → F) :
    eLpNorm (hlMaximal μ f) p μ ≤ hlMaximalConst (Module.finrank ℝ E) p * eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · simpa [hlMaximalConst] using eLpNorm_hlMaximal_top_le μ f
  have hr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hptop hp
  have hr0 : 0 < p.toReal := by linarith
  have hK : 0 < p.toReal * 2 * 5 ^ Module.finrank ℝ E * 2 ^ (p.toReal - 1) / (p.toReal - 1) :=
    div_pos (by positivity) (by linarith)
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
  simp only [hlMaximalConst, hptop, ↓reduceIte]
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · have : eLpNorm f p μ = ∞ := by simp [eLpNorm, hf]
    rw [this, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hK)
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  have hmain := marcinkiewicz_top (μ := μ) (ν := μ) (p₀ := 1) (p := p.toReal)
    (M₀ := (5 : ℝ) ^ Module.finrank ℝ E) (M₁ := 1) one_pos hr (by positivity) one_pos
    (fun f _ => (measurable_hlMaximal μ f).aemeasurable) (hlMaximal_aeSubadditive μ)
    (hlMaximal_weakTypeBound μ) (hlMaximal_linftyBound μ) hf
  simp only [Real.rpow_one, mul_one] at hmain
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (measurable_hlMaximal μ f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simp only [eNorm_eq_self]
  exact hmain

end MaximalLp

/-- **Hardy–Littlewood on `ℝ^m`**: `‖M f‖_p ≤ C(m, p) ‖f‖_p` for `1 < p ≤ ∞`. -/
theorem hlMaximal_Lp_bound_euclidean {m : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    (hp : 1 < p) (f : EuclideanSpace ℝ (Fin m) → F) :
    eLpNorm (hlMaximal volume f) p volume ≤ hlMaximalConst m p * eLpNorm f p volume := by
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using
    hlMaximal_Lp_bound (volume : Measure (EuclideanSpace ℝ (Fin m))) hp f

/-! ### Hadamard's three-lines theorem -/

open Complex in
/-- **Hadamard's three-lines theorem**: if `G` is bounded and continuous on the closed strip
`0 ≤ Re z ≤ 1`, holomorphic on the open strip, `|G(it)| ≤ M₀` and `|G(1 + it)| ≤ M₁`, then
`|G(θ + it)| ≤ M₀^{1−θ} M₁^θ` for `θ ∈ [0, 1]`. -/
theorem hadamard_three_lines {G : ℂ → ℂ} {M₀ M₁ : ℝ}
    (hd : DiffContOnCl ℂ G (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ G) '' HadamardThreeLines.verticalClosedStrip 0 1))
    (h₀ : ∀ t : ℝ, ‖G (t * I)‖ ≤ M₀) (h₁ : ∀ t : ℝ, ‖G (1 + t * I)‖ ≤ M₁) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ‖G (θ + t * I)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  have hz : (θ + t * I : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [HadamardThreeLines.verticalClosedStrip, hθ.1, hθ.2]
  have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' G hz hd hB
    (fun z hz => by
      have hre : z.re = 0 := hz
      have hzI : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
      rw [hzI]; exact h₀ z.im)
    (fun z hz => by
      have hre : z.re = 1 := hz
      have hzI : z = 1 + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
      rw [hzI]; exact h₁ z.im)
  simpa using h

/-! ### Proposition 19 `(M13)` from the endpoint bounds -/

section CapInterpolation

variable {α E Γ : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  [NormedAddCommGroup E] [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- The Marcinkiewicz constant `3 (2²/(3 − 2) + 2^q/(q − 3))` of the cap interpolation. -/
def capInterpConst (q : ℝ) : ℝ := 3 * (2 ^ (2 : ℝ) / (3 - 2) + 2 ^ q / (q - 3))

lemma capInterpConst_pos {q : ℝ} (hq : 3 < q) : 0 < capInterpConst q := by
  unfold capInterpConst
  have : 0 < 2 ^ q / (q - 3) := div_pos (by positivity) (by linarith)
  positivity

/-- **The `L³(Y)` bound of Prop. 19 from its two endpoint bounds**: a subadditive cap operator `S`
on `Y = Γ × α` (counting × `μ`) with `‖S f‖_{L²(Y)} ≤ C₂ ‖f‖₂` and
`‖S f‖_{L^q(Y)} ≤ C_q N^{1/q} ‖f‖_q` (`N = #Γ`, `q > 3`) satisfies
`‖S f‖_{L³(Y)} ≤ K_q^{1/3} C₂^{1−θ} (C_q N^{1/q})^θ ‖f‖₃`, `θ = q/(3(q − 2))`, by
`marcinkiewicz_interpolation` with `(p₀, p, p₁) = (2, 3, q)`. -/
theorem M13_eLpNorm_le_of_endpoint_bounds {S : (α → E) → Γ × α → E} {q C₂ Cq : ℝ}
    (hq : 3 < q) (hC₂ : 0 < C₂) (hCq : 0 < Cq) [Nonempty Γ]
    (hmeas : ∀ f, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (S f) ((Measure.count : Measure Γ).prod μ))
    (hsub : ∀ f g : α → E, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂((Measure.count : Measure Γ).prod μ), ‖S (f + g) y‖ ≤ ‖S f y‖ + ‖S g y‖)
    (h₂ : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal C₂ * eLpNorm f (ENNReal.ofReal 2) μ)
    (h_q : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal q) μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (S f) 3 ((Measure.count : Measure Γ).prod μ)
      ≤ ENNReal.ofReal (capInterpConst q ^ (1 / 3 : ℝ) * (C₂ ^ (1 - capTheta q)
        * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q)) * eLpNorm f 3 μ := by
  obtain ⟨hθ0, hθ1, hθrel, -⟩ := capTheta_spec hq
  have hN : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hM₁ : 0 < Cq * (Fintype.card Γ : ℝ) ^ (1 / q) := mul_pos hCq (Real.rpow_pos_of_pos hN _)
  have hq0 : 0 < q := by linarith
  set T : (α → E) → Γ × α → ℝ≥0∞ := fun f y => ‖S f y‖ₑ with hT
  have hTmeas : ∀ f, AEStronglyMeasurable f μ →
      AEMeasurable (T f) ((Measure.count : Measure Γ).prod μ) := fun f hf => (hmeas f hf).eNorm
  have hTsub : AESubadditive T μ ((Measure.count : Measure Γ).prod μ) := by
    intro f g hf hg
    filter_upwards [hsub f g hf hg] with y hy
    simp only [hT, ← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hy
  have hweak₀ : WeakTypeBound T 2 C₂ μ ((Measure.count : Measure Γ).prod μ) :=
    weakTypeBound_of_lintegral_le two_pos hC₂.le hTmeas fun f hf =>
      lintegral_rpow_le_of_eLpNorm_le two_pos hC₂.le (hmeas f hf) hf (h₂ f hf)
  have hweak₁ : WeakTypeBound T q (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) μ
      ((Measure.count : Measure Γ).prod μ) :=
    weakTypeBound_of_lintegral_le hq0 hM₁.le hTmeas fun f hf =>
      lintegral_rpow_le_of_eLpNorm_le hq0 hM₁.le (hmeas f hf) hf (h_q f hf)
  have hmain := marcinkiewicz_interpolation (p₀ := 2) (p := 3) (p₁ := q) two_pos
    (by norm_num) hq hC₂ hM₁ hθrel hTmeas hTsub hweak₀ hweak₁ hf
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  have hG : 0 ≤ C₂ ^ (1 - capTheta q) * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q :=
    mul_nonneg (Real.rpow_nonneg hC₂.le _) (Real.rpow_nonneg hM₁.le _)
  rw [h3]
  refine eLpNorm_le_of_lintegral_rpow_le (by norm_num) (mul_nonneg (Real.rpow_nonneg
    (capInterpConst_pos hq).le _) hG) (hmeas f hf) hf ?_
  refine hmain.trans_eq ?_
  congr 2
  rw [Real.mul_rpow (Real.rpow_nonneg (capInterpConst_pos hq).le _) hG, ← Real.rpow_mul
    (capInterpConst_pos hq).le]
  norm_num [capInterpConst]

/-- **Proposition 19 `(M13)` with the interpolation step proved**: under the two endpoint bounds,
`Σ_γ ‖(𝒯f)_γ‖₃³ ≤ K_q C₂^{3(1−θ)} C_q^{3θ} N^{1/(q−2)} ‖f‖₃³`. This instantiates
`M13_capSum_le` (whose interpolation hypothesis `hRT` is now a theorem,
`M13_eLpNorm_le_of_endpoint_bounds`, with `C₂` replaced by `K_q^{1/(3(1−θ))} C₂`). -/
theorem M13_capSum_le_of_endpoint_bounds {S : (α → E) → Γ × α → E} {q C₂ Cq : ℝ}
    (hq : 3 < q) (hC₂ : 0 < C₂) (hCq : 0 < Cq) [Nonempty Γ]
    (hmeas : ∀ f, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (S f) ((Measure.count : Measure Γ).prod μ))
    (hsub : ∀ f g : α → E, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂((Measure.count : Measure Γ).prod μ), ‖S (f + g) y‖ ≤ ‖S f y‖ + ‖S g y‖)
    (h₂ : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal C₂ * eLpNorm f (ENNReal.ofReal 2) μ)
    (h_q : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod μ)
        ≤ ENNReal.ofReal (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) * eLpNorm f (ENNReal.ofReal q) μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∑ γ, eLpNorm (fun x => S f (γ, x)) 3 μ ^ (3 : ℝ)
      ≤ ENNReal.ofReal (capInterpConst q * C₂ ^ (3 * (1 - capTheta q)) * Cq ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2))) * eLpNorm f 3 μ ^ (3 : ℝ) := by
  obtain ⟨hθ0, hθ1, -, -⟩ := capTheta_spec hq
  have hK := capInterpConst_pos hq
  have h1θ : 0 < 1 - capTheta q := by linarith
  set C₂' := capInterpConst q ^ (1 / (3 * (1 - capTheta q))) * C₂ with hC₂'
  have hC₂'pos : 0 < C₂' := mul_pos (Real.rpow_pos_of_pos hK _) hC₂
  have hsplit : capInterpConst q ^ (1 / 3 : ℝ) * C₂ ^ (1 - capTheta q) = C₂' ^ (1 - capTheta q) := by
    rw [hC₂', Real.mul_rpow (Real.rpow_nonneg hK.le _) hC₂.le, ← Real.rpow_mul hK.le]
    congr 2
    field_simp
  have hRT := M13_eLpNorm_le_of_endpoint_bounds hq hC₂ hCq hmeas hsub h₂ h_q hf
  rw [← mul_assoc, hsplit] at hRT
  have h := M13_capSum_le (hmeas f hf) hq hC₂'pos.le hCq.le hRT
  refine h.trans_eq ?_
  congr 2
  rw [hC₂', Real.mul_rpow (Real.rpow_nonneg hK.le _) hC₂.le, ← Real.rpow_mul hK.le]
  have : 1 / (3 * (1 - capTheta q)) * (3 * (1 - capTheta q)) = 1 := by field_simp
  rw [this, Real.rpow_one]

end CapInterpolation


end VacuumTransport

end
