module

public import VacuumTransport.HarmonicAnalysis.M7Commutator
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Group.LIntegral
public import VacuumTransport.HarmonicAnalysis.ConcreteM12M19

/-!
# Lemmas `lem:maj`(1), `lem:hajlasz`, `lem:vec` and Proposition `prop:M7` of Section 2.2

* `lintegral_radial_mul_le_hlMaximal` (**Lemma `lem:maj`(1)**): for a radial profile
  `Ψ(z) = ψ₀(|z|) ≥ 0` with `ψ₀` nonincreasing on `[0, ∞)`,
  `∫ Ψ(x − y) ‖f(y)‖ dy ≤ (∫ Ψ) M f(x)`. Layer cake `Ψ = ∫_0^∞ 1_{Ψ > t} dt`, Tonelli, and the
  ball bound `setLIntegral_ball_le_hlMaximal` on each superlevel set, which is a centred ball
  up to a null sphere (`setLIntegral_radial_le`).
* `setLIntegral_ball_sub_le`: `∫_{B(y₀,R)} ‖c(z) − c(y₀)‖ dz ≤ R |B(y₀,R)| M‖Dc‖(y₀)` for
  `c ∈ C¹`, by the fundamental theorem of calculus along segments, Tonelli, and the dilation
  `z ↦ y₀ + t(z − y₀)` (`setLIntegral_ball_comp_homothety`).
* `hajlasz_pointwise` (**Lemma `lem:hajlasz`**):
  `‖c(x) − c(y)‖ ≤ c_d |x − y| (M‖Dc‖(x) + M‖Dc‖(y))` with `c_d = 2 + 3 (3/2)^d`, averaging
  over `B(x, 2|x − y|) ⊂ B(y, 3|x − y|)`.
* **Lemma `lem:vec`** in majorant form, for `(κ_k * a_k)(x) = ∫ κ_k(x − y) a_k(y) dy`
  (`convMaj`; `enorm_integral_conv_le` bounds `|K_k * f_k|` by it):
  `lintegral_sqFun_convMaj_le_two` (`s = 2`) and `lintegral_sqFun_convMaj_le` (`s = 2q > 2`):
  `∫ (Σ_k (κ_k * a_k)²)^q ≤ (B² C_M)^q ∫ (Σ_k a_k²)^q`, from Cauchy–Schwarz in the convolution
  (`convMaj_sq_le`), the Tonelli/maximal pairing (`lintegral_tsum_convMaj_mul_le`), Hölder, the
  maximal theorem at the dual exponent, the self-dual test function `G_n^{q−1}` on truncations
  (`le_rpow_of_le_mul_rpow`) and Fatou. `lintegral_sqFun_radial_le` specializes to radial
  nonincreasing majorants `Ψ_k` with `∫ Ψ_k ≤ B` (e.g. `C₀ Φ_{k,N}`, `N > m`) via `lem:maj`(1).
* **Proposition `prop:M7` on the annular class** (`m7_commutator_bound`): for `𝒜₁ = i a₁(D)`
  (`opA`, `realA`) with `a₁` homogeneous of degree one and smooth off `0`, and
  `1/p₃ = 1/p₁ + 1/p₂`, `1 < pᵢ < ∞`, a single constant `C` gives
  `CommutatorEstimate (realA a₁) |∂·| p₁ p₂ p₃ C (annClass R)` for **every** scale `R > 0`, where
  `annClass R` is the class of real functions whose complexification is Schwartz with Fourier
  support in `{R ≤ |ξ| ≤ 2R}`. Ingredients: `eq:Adiv` (`opA_eq_sum`, `opA_Lp`: `𝒜₁ = Σ_j μ_j(D)∂_j`
  with degree-zero `μ_j`, Mikhlin), the Leibniz rule and Hölder for `𝒜₁(cv)`, Bernstein
  (`bernstein_annulus`: `‖∂_j v‖_p ≤ C R ‖v‖_p`) and reverse Bernstein
  (`reverse_bernstein_annulus`: `‖c‖_p ≤ C R⁻¹ Σ_j ‖∂_j c‖_p`), both from dilated Schwartz
  multipliers (`mikhlinSymbol_schwartz`, `eLpNorm_symbolOp_dilate_le`); the scales cancel.

## Scope

The class `annClass R` is the single-band case of the Bony decomposition (Term III at `l = 0`):
both `c` and `v` live at the frequency `R`, which is what makes the Bernstein pair close the
estimate with an `R`-independent constant. The full Littlewood–Paley proof for arbitrary
`c, v ∈ C_c^∞` (Terms I and II, Lemmas `lem:maj`(2)–(4) and `lem:sq`, and `lem:vec` for
`1 < s < 2` by adjoint duality) is not formalized, so `(M7)` for general test functions remains
the hypothesis `CommutatorEstimate` of the downstream corollaries.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric Set Module
open scoped ENNReal NNReal

noncomputable section

namespace VacuumTransport

/-! ### Lemma `lem:maj`(1): radial majorants -/

section Majorant

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [Nontrivial E]

/-- Closed and open balls are `μ`-a.e. equal (the sphere is null). -/
lemma closedBall_ae_eq_ball (x : E) (r : ℝ) : closedBall x r =ᵐ[μ] ball x r := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere μ x r
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- **One superlevel set**: if `T ⊆ ℝ` is closed downwards in `[0, ∞)`, then
`∫_{|x − y| ∈ T} ‖f‖ ≤ |{z : |z| ∈ T}| M f(x)`. -/
lemma setLIntegral_radial_le (T : Set ℝ) (hT : ∀ s ∈ T, ∀ s', 0 ≤ s' → s' ≤ s → s' ∈ T)
    (f : E → F) (x : E) :
    ∫⁻ y in {y | ‖x - y‖ ∈ T}, ‖f y‖ₑ ∂μ ≤ μ {z | ‖z‖ ∈ T} * hlMaximal μ f x := by
  by_cases hb : BddAbove (T ∩ Ici 0)
  · rcases (T ∩ Ici 0).eq_empty_or_nonempty with he | hne
    · have h0 : {y | ‖x - y‖ ∈ T} = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have : ‖x - y‖ ∈ T ∩ Ici 0 := ⟨hy, norm_nonneg _⟩
        rw [he] at this
        exact this
      rw [h0, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
    set r := sSup (T ∩ Ici 0)
    have hsub : {y | ‖x - y‖ ∈ T} ⊆ closedBall x r := fun y hy => by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact le_csSup hb ⟨hy, norm_nonneg _⟩
    have hball : ball (0 : E) r ⊆ {z | ‖z‖ ∈ T} := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      obtain ⟨s, ⟨hsT, -⟩, hzs⟩ := exists_lt_of_lt_csSup hne hz
      exact hT s hsT _ (norm_nonneg _) hzs.le
    calc ∫⁻ y in {y | ‖x - y‖ ∈ T}, ‖f y‖ₑ ∂μ ≤ ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂μ :=
          lintegral_mono_set hsub
      _ = ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := setLIntegral_congr (closedBall_ae_eq_ball μ x r)
      _ ≤ μ (ball x r) * hlMaximal μ f x := setLIntegral_ball_le_hlMaximal μ f x r
      _ = μ (ball 0 r) * hlMaximal μ f x := by rw [Measure.addHaar_ball_center]
      _ ≤ μ {z | ‖z‖ ∈ T} * hlMaximal μ f x := by gcongr
  · have hall : ∀ s, 0 ≤ s → s ∈ T := fun s hs => by
      rw [not_bddAbove_iff] at hb
      obtain ⟨t, ⟨htT, -⟩, hst⟩ := hb s
      exact hT t htT s hs hst.le
    have h1 : {y | ‖x - y‖ ∈ T} = univ := eq_univ_of_forall fun y => hall _ (norm_nonneg _)
    have h2 : {z : E | ‖z‖ ∈ T} = univ := eq_univ_of_forall fun z => hall _ (norm_nonneg _)
    rw [h1, h2]
    have hU : (⋃ n : ℕ, ball x (n : ℝ)) = univ := iUnion_ball_nat x
    have hd : Directed (· ⊆ ·) fun n : ℕ => ball x (n : ℝ) :=
      Monotone.directed_le fun n n' h => ball_subset_ball (Nat.cast_le.2 h)
    calc ∫⁻ y in univ, ‖f y‖ₑ ∂μ = ⨆ n : ℕ, ∫⁻ y in ball x (n : ℝ), ‖f y‖ₑ ∂μ := by
          rw [← setLIntegral_iUnion_of_directed _ hd, hU]
      _ ≤ μ univ * hlMaximal μ f x := iSup_le fun n =>
          (setLIntegral_ball_le_hlMaximal μ f x n).trans (by gcongr; exact subset_univ _)

lemma ofReal_mul_eq_lintegral (a : ℝ) (c : ℝ≥0∞) :
    ENNReal.ofReal a * c = ∫⁻ t in Ioi 0, (Iio a).indicator (fun _ => c) t := by
  rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero, mul_comm]

/-- **Lemma `lem:maj`(1)**: if `Ψ(z) = ψ₀(|z|)` with `ψ₀ ≥ 0` nonincreasing on `[0, ∞)`, then
`(Ψ ∗ ‖f‖)(x) ≤ ‖Ψ‖₁ M f(x)` pointwise. -/
theorem lintegral_radial_mul_le_hlMaximal {ψ₀ : ℝ → ℝ} (hψ : AntitoneOn ψ₀ (Ici 0))
    (hnn : ∀ s, 0 ≤ s → 0 ≤ ψ₀ s) {f : E → F} (hf : AEStronglyMeasurable f μ) (x : E) :
    ∫⁻ y, ENNReal.ofReal (ψ₀ ‖x - y‖) * ‖f y‖ₑ ∂μ ≤
      (∫⁻ z, ENNReal.ofReal (ψ₀ ‖z‖) ∂μ) * hlMaximal μ f x := by
  -- measurability of the profile
  have hanti : Antitone fun s : ℝ => ψ₀ (max s 0) := fun a b hab =>
    hψ (mem_Ici.2 (le_max_right a 0)) (mem_Ici.2 (le_max_right b 0)) (max_le_max_right 0 hab)
  have hΨm : Measurable fun z : E => ψ₀ ‖z‖ := by
    have : (fun z : E => ψ₀ ‖z‖) = fun z => ψ₀ (max ‖z‖ 0) := funext fun z => by
      rw [max_eq_left (norm_nonneg z)]
    rw [this]
    exact hanti.measurable.comp measurable_norm
  have hΨx : Measurable fun y : E => ψ₀ ‖x - y‖ :=
    hΨm.comp (measurable_const.sub measurable_id)
  set G : E → ℝ → ℝ≥0∞ := fun y t => (Iio (ψ₀ ‖x - y‖)).indicator (fun _ => ‖f y‖ₑ) t with hG
  have hGm : AEMeasurable (Function.uncurry G) (μ.prod (volume.restrict (Ioi 0))) := by
    have hS : MeasurableSet {p : E × ℝ | p.2 < ψ₀ ‖x - p.1‖} :=
      measurableSet_lt measurable_snd (hΨx.comp measurable_fst)
    have hfm : AEMeasurable (fun p : E × ℝ => ‖f p.1‖ₑ) (μ.prod (volume.restrict (Ioi 0))) :=
      hf.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    refine (hfm.indicator hS).congr (Eventually.of_forall fun ⟨y, t⟩ => ?_)
    simp only [hG, Function.uncurry_apply_pair, indicator, mem_Iio, mem_ofPred_eq]
  calc ∫⁻ y, ENNReal.ofReal (ψ₀ ‖x - y‖) * ‖f y‖ₑ ∂μ = ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ), G y t) ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [ofReal_mul_eq_lintegral]
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, G y t ∂μ := lintegral_lintegral_swap hGm
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), μ {z | t < ψ₀ ‖z‖} * hlMaximal μ f x := by
        refine lintegral_mono fun t => ?_
        have hset : MeasurableSet {y : E | ‖x - y‖ ∈ {s | t < ψ₀ s}} :=
          measurableSet_lt measurable_const hΨx
        have e : (fun y => G y t) = {y : E | ‖x - y‖ ∈ {s | t < ψ₀ s}}.indicator
            (fun y => ‖f y‖ₑ) := funext fun y => by
          simp only [hG, indicator, mem_Iio, mem_ofPred_eq]
        rw [e, lintegral_indicator hset]
        exact setLIntegral_radial_le μ {s | t < ψ₀ s}
          (fun s hs s' hs' hss' => lt_of_lt_of_le hs (hψ (mem_Ici.2 hs')
            (mem_Ici.2 (hs'.trans hss')) hss')) f x
    _ = (∫⁻ t in Ioi (0 : ℝ), μ {z | t < ψ₀ ‖z‖}) * hlMaximal μ f x := by
        refine lintegral_mul_const _ (Antitone.measurable fun a b hab => ?_)
        exact measure_mono fun z hz => lt_of_le_of_lt hab hz
    _ = (∫⁻ z, ENNReal.ofReal (ψ₀ ‖z‖) ∂μ) * hlMaximal μ f x := by
        rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun z => hnn _ (norm_nonneg z))
          hΨm.aemeasurable]

end Majorant

/-! ### Lemma `lem:hajlasz`: pointwise Sobolev differences -/

section Hajlasz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Dilation of a ball average**: for `0 < t` and measurable `g ≥ 0`,
`∫_{B(y₀,R)} g(y₀ + t(z − y₀)) dz = t^{−d} ∫_{B(y₀,tR)} g`. -/
lemma setLIntegral_ball_comp_homothety {g : E → ℝ≥0∞} (hg : Measurable g) (y₀ : E) {t : ℝ}
    (ht : 0 < t) (R : ℝ) :
    ∫⁻ z in ball y₀ R, g (y₀ + t • (z - y₀)) ∂μ =
      ENNReal.ofReal (|t ^ finrank ℝ E|⁻¹) * ∫⁻ w in ball y₀ (t * R), g w ∂μ := by
  have hH : Measurable ((ball (0 : E) (t * R)).indicator fun v => g (y₀ + v)) :=
    (hg.comp (measurable_const_add y₀)).indicator measurableSet_ball
  have e1 : ∫⁻ z in ball y₀ R, g (y₀ + t • (z - y₀)) ∂μ =
      ∫⁻ u, ((ball (0 : E) (t * R)).indicator fun v => g (y₀ + v)) (t • u) ∂μ := by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ y₀]
    refine lintegral_congr fun u => ?_
    have hmem : y₀ + u ∈ ball y₀ R ↔ t • u ∈ ball (0 : E) (t * R) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg ht.le, mul_lt_mul_iff_right₀ ht]
    by_cases hu : y₀ + u ∈ ball y₀ R
    · rw [indicator_of_mem hu, indicator_of_mem (hmem.1 hu), add_sub_cancel_left]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hmem.2 h))]
  have e2 : ∫⁻ u, ((ball (0 : E) (t * R)).indicator fun v => g (y₀ + v)) (t • u) ∂μ =
      ENNReal.ofReal (|t ^ finrank ℝ E|⁻¹) *
        ∫⁻ v, (ball (0 : E) (t * R)).indicator (fun v => g (y₀ + v)) v ∂μ := by
    rw [← lintegral_map hH (measurable_const_smul t), Measure.map_addHaar_smul μ ht.ne',
      lintegral_smul_measure, smul_eq_mul, abs_inv]
  have e3 : ∫⁻ v, (ball (0 : E) (t * R)).indicator (fun v => g (y₀ + v)) v ∂μ =
      ∫⁻ w in ball y₀ (t * R), g w ∂μ := by
    rw [← lintegral_indicator measurableSet_ball]
    conv_rhs => rw [← lintegral_add_left_eq_self _ y₀]
    refine lintegral_congr fun v => ?_
    have hmem : y₀ + v ∈ ball y₀ (t * R) ↔ v ∈ ball (0 : E) (t * R) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, mem_ball_zero_iff]
    by_cases hv : v ∈ ball (0 : E) (t * R)
    · rw [indicator_of_mem hv, indicator_of_mem (hmem.2 hv)]
    · rw [indicator_of_notMem hv, indicator_of_notMem (fun h => hv (hmem.1 h))]
  rw [e1, e2, e3]

/-- `‖c(z) − c(y₀)‖ ≤ ∫_0^1 ‖Dc(y₀ + t(z − y₀))‖ ‖z − y₀‖ dt` for `c ∈ C¹`. -/
lemma enorm_sub_le_lintegral_fderiv {c : E → F} (hc : ContDiff ℝ 1 c) (y₀ z : E) :
    ‖c z - c y₀‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ c (y₀ + t • (z - y₀))‖ₑ * ‖z - y₀‖ₑ := by
  have hd : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ c) := hc.continuous_fderiv one_ne_zero
  have hpath : Continuous fun t : ℝ => y₀ + t • (z - y₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => c (y₀ + t • (z - y₀)))
      (fderiv ℝ c (y₀ + t • (z - y₀)) (z - y₀)) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => y₀ + t • (z - y₀)) (z - y₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - y₀)).const_add y₀
    exact (hd _).hasFDerivAt.comp_hasDerivAt t h1
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ c (y₀ + t • (z - y₀)) (z - y₀))
      volume 0 1 :=
    ((hcont.comp hpath).clm_apply continuous_const).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hFTC
  rw [← hFTC, intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  exact ContinuousLinearMap.le_opENorm _ _

/-- **Ball oscillation**: `∫_{B(y₀,R)} ‖c(z) − c(y₀)‖ dz ≤ R |B(y₀,R)| M‖Dc‖(y₀)`. -/
theorem setLIntegral_ball_sub_le {c : E → F} (hc : ContDiff ℝ 1 c) (y₀ : E) {R : ℝ}
    (hR : 0 < R) :
    ∫⁻ z in ball y₀ R, ‖c z - c y₀‖ₑ ∂μ ≤
      ENNReal.ofReal R * μ (ball y₀ R) * hlMaximal μ (fderiv ℝ c) y₀ := by
  have hcont : Continuous (fderiv ℝ c) := hc.continuous_fderiv one_ne_zero
  set g : E → ℝ≥0∞ := fun w => ‖fderiv ℝ c w‖ₑ with hg
  have hgm : Measurable g := hcont.eNorm.measurable
  set H : E → ℝ → ℝ≥0∞ := fun z t => g (y₀ + t • (z - y₀)) * ‖z - y₀‖ₑ with hH
  have hHm : AEMeasurable (Function.uncurry H) ((μ.restrict (ball y₀ R)).prod
      (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Measurable.aemeasurable ?_
    have : Continuous fun p : E × ℝ => y₀ + p.2 • (p.1 - y₀) := by fun_prop
    exact ((hcont.comp this).eNorm.measurable).mul
      (continuous_fst.sub continuous_const).eNorm.measurable
  have hstep : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ z in ball y₀ R, H z t ∂μ ≤
      ENNReal.ofReal R * (μ (ball y₀ R) * hlMaximal μ (fderiv ℝ c) y₀) := by
    intro t ht
    have hle : ∫⁻ z in ball y₀ R, H z t ∂μ ≤
        ∫⁻ z in ball y₀ R, g (y₀ + t • (z - y₀)) * ENNReal.ofReal R ∂μ := by
      refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
      simp only [hH]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le)
    refine hle.trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm,
      setLIntegral_ball_comp_homothety μ hgm y₀ ht.1 R]
    refine mul_le_mul_right ?_ _
    have hball := setLIntegral_ball_le_hlMaximal μ (fderiv ℝ c) y₀ (t * R)
    rw [measure_ball_mul μ y₀ ht.1 hR] at hball
    have htd : ENNReal.ofReal (|t ^ finrank ℝ E|⁻¹) * ENNReal.ofReal t ^ finrank ℝ E = 1 := by
      rw [← ENNReal.ofReal_pow ht.1.le, ← ENNReal.ofReal_mul (by positivity),
        abs_of_pos (pow_pos ht.1 _), inv_mul_cancel₀ (pow_pos ht.1 _).ne', ENNReal.ofReal_one]
    calc ENNReal.ofReal (|t ^ finrank ℝ E|⁻¹) * ∫⁻ w in ball y₀ (t * R), g w ∂μ
        ≤ ENNReal.ofReal (|t ^ finrank ℝ E|⁻¹) *
            (ENNReal.ofReal t ^ finrank ℝ E * μ (ball y₀ R) * hlMaximal μ (fderiv ℝ c) y₀) :=
          mul_le_mul_right hball _
      _ = μ (ball y₀ R) * hlMaximal μ (fderiv ℝ c) y₀ := by
          rw [← mul_assoc, ← mul_assoc, htd, one_mul]
  calc ∫⁻ z in ball y₀ R, ‖c z - c y₀‖ₑ ∂μ
      ≤ ∫⁻ z in ball y₀ R, (∫⁻ t in Ioc (0 : ℝ) 1, H z t) ∂μ :=
        lintegral_mono fun z => enorm_sub_le_lintegral_fderiv hc y₀ z
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in ball y₀ R, H z t ∂μ := lintegral_lintegral_swap hHm
    _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal R * (μ (ball y₀ R) *
          hlMaximal μ (fderiv ℝ c) y₀) := setLIntegral_mono' measurableSet_Ioc hstep
    _ = ENNReal.ofReal R * μ (ball y₀ R) * hlMaximal μ (fderiv ℝ c) y₀ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, mul_assoc]

/-- The constant `c_d = 2 + 3 (3/2)^d` of Lemma `lem:hajlasz`. -/
def hajlaszConst (d : ℕ) : ℝ≥0∞ := 2 + 3 * ENNReal.ofReal (3 / 2) ^ d

/-- **Lemma `lem:hajlasz`** (pointwise Sobolev difference): for `c ∈ C¹` and all `x, y`,
`‖c(x) − c(y)‖ ≤ c_d |x − y| (M‖Dc‖(x) + M‖Dc‖(y))`, `c_d = 2 + 3 (3/2)^d`. -/
theorem hajlasz_pointwise {c : E → F} (hc : ContDiff ℝ 1 c) (x y : E) :
    ‖c x - c y‖ₑ ≤ hajlaszConst (finrank ℝ E) * ‖x - y‖ₑ *
      (hlMaximal μ (fderiv ℝ c) x + hlMaximal μ (fderiv ℝ c) y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set ρ := ‖x - y‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set Mx := hlMaximal μ (fderiv ℝ c) x
  set My := hlMaximal μ (fderiv ℝ c) y
  set B := ball x (2 * ρ)
  have hB0 : μ B ≠ 0 := measure_ball_ne_zero μ x (by positivity)
  have hBt : μ B ≠ ∞ := measure_ball_ne_top μ x _
  have hsub : B ⊆ ball y (3 * ρ) := fun z hz => by
    rw [mem_ball] at hz ⊢
    have : dist x y = ρ := by rw [dist_eq_norm]
    linarith [dist_triangle z x y]
  have hB3 : μ (ball y (3 * ρ)) = ENNReal.ofReal (3 / 2) ^ finrank ℝ E * μ B := by
    rw [show 3 * ρ = 3 / 2 * (2 * ρ) by ring, measure_ball_mul μ y (by norm_num) (by positivity),
      measure_ball_eq_of_pos μ y x (by positivity)]
  have hx := setLIntegral_ball_sub_le μ hc x (show 0 < 2 * ρ by positivity)
  have hy := setLIntegral_ball_sub_le μ hc y (show 0 < 3 * ρ by positivity)
  have hmeas : ∀ w : E, Measurable fun z => ‖c z - c w‖ₑ := fun w =>
    ((hc.continuous.sub continuous_const).eNorm).measurable
  have key : μ B * ‖c x - c y‖ₑ ≤ μ B * (ENNReal.ofReal (2 * ρ) * Mx +
      ENNReal.ofReal (3 * ρ) * ENNReal.ofReal (3 / 2) ^ finrank ℝ E * My) := by
    calc μ B * ‖c x - c y‖ₑ = ∫⁻ _z in B, ‖c x - c y‖ₑ ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in B, (‖c z - c x‖ₑ + ‖c z - c y‖ₑ) ∂μ := by
          refine lintegral_mono fun z => ?_
          rw [← eNorm_neg (c z - c x)]
          refine (eNorm_add_le _ _).trans_eq' ?_
          congr 1; abel
      _ = ∫⁻ z in B, ‖c z - c x‖ₑ ∂μ + ∫⁻ z in B, ‖c z - c y‖ₑ ∂μ :=
          lintegral_add_left (hmeas x) _
      _ ≤ ENNReal.ofReal (2 * ρ) * μ B * Mx + ∫⁻ z in ball y (3 * ρ), ‖c z - c y‖ₑ ∂μ :=
          add_le_add hx (lintegral_mono_set hsub)
      _ ≤ ENNReal.ofReal (2 * ρ) * μ B * Mx +
            ENNReal.ofReal (3 * ρ) * μ (ball y (3 * ρ)) * My := add_le_add le_rfl hy
      _ = μ B * (ENNReal.ofReal (2 * ρ) * Mx +
            ENNReal.ofReal (3 * ρ) * ENNReal.ofReal (3 / 2) ^ finrank ℝ E * My) := by
          rw [hB3]; ring
  have key' := (ENNReal.mul_le_mul_iff_right hB0 hBt).1 key
  refine key'.trans ?_
  have h2 : ENNReal.ofReal (2 * ρ) = 2 * ‖x - y‖ₑ := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm, ENNReal.ofReal_ofNat]
  have h3 : ENNReal.ofReal (3 * ρ) = 3 * ‖x - y‖ₑ := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm, ENNReal.ofReal_ofNat]
  rw [h2, h3, hajlaszConst]
  set K := 3 * ENNReal.ofReal (3 / 2) ^ finrank ℝ E
  calc 2 * ‖x - y‖ₑ * Mx + 3 * ‖x - y‖ₑ * ENNReal.ofReal (3 / 2) ^ finrank ℝ E * My
      = 2 * ‖x - y‖ₑ * Mx + K * ‖x - y‖ₑ * My := by ring
    _ ≤ (2 + K) * ‖x - y‖ₑ * Mx + (2 + K) * ‖x - y‖ₑ * My := by
        gcongr
        · exact le_add_right le_rfl
        · exact le_add_left le_rfl
    _ = (2 + K) * ‖x - y‖ₑ * (Mx + My) := by ring

end Hajlasz

/-! ### A concrete instance of `(M7)`: the annular band-limited class -/

section M7Annulus

open FourierTransform LineDeriv Complex
open scoped SchwartzMap ContDiff

variable {m : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin m)

/-- The coordinate direction `e_j`. -/
abbrev coordDir (j : Fin m) : Eu := EuclideanSpace.single j 1

lemma inner_coordDir (ξ : Eu) (j : Fin m) : inner ℝ ξ (coordDir j) = ξ j := by
  simp [coordDir, EuclideanSpace.inner_single_right]

/-- The partial derivative `∂_j F` of a Schwartz function. -/
def dj (j : Fin m) (F : 𝓢(Eu, ℂ)) : 𝓢(Eu, ℂ) := ∂_{coordDir j} F

lemma dj_apply (j : Fin m) (F : 𝓢(Eu, ℂ)) (x : Eu) : dj j F x = fderiv ℝ F x (coordDir j) := rfl

/-- `𝓕(∂_j F)(ξ) = 2πi ξ_j 𝓕F(ξ)`. -/
lemma fourier_lineDeriv_apply (F : 𝓢(Eu, ℂ)) (j : Fin m) (ξ : Eu) :
    𝓕 (⇑(dj j F)) ξ = (2 * Real.pi * I * (ξ j : ℂ)) * 𝓕 (⇑F) ξ := by
  have h := congrArg (fun G : 𝓢(Eu, ℂ) => G ξ) (SchwartzMap.fourier_lineDerivOp_eq F (coordDir j))
  simp only [← SchwartzMap.fourier_coe] at h ⊢
  rw [dj, h]
  have : (inner ℝ · (coordDir j) : Eu → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (coordDir j)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, inner_coordDir]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- Fourier inversion for Schwartz functions. -/
lemma fourierInv_fourier_schwartz (F : 𝓢(Eu, ℂ)) : 𝓕⁻ (𝓕 (⇑F)) = ⇑F :=
  F.continuous.fourierInv_fourier_eq F.integrable (𝓕 F).integrable

/-- `σ(D)F` only depends on `σ` on the Fourier support of `F`. -/
lemma symbolOp_congr {σ σ' : Eu → ℂ} {f : Eu → ℂ} (h : ∀ ξ, 𝓕 f ξ ≠ 0 → σ ξ = σ' ξ) :
    symbolOp σ f = symbolOp σ' f := by
  unfold symbolOp
  congr 1
  ext ξ
  by_cases hξ : 𝓕 f ξ = 0
  · rw [hξ, mul_zero, mul_zero]
  · rw [h ξ hξ]

/-- `∂_j F = (2πi ξ_j)(D) F`. -/
lemma symbolOp_lineDeriv (F : 𝓢(Eu, ℂ)) (j : Fin m) :
    symbolOp (fun ξ => 2 * Real.pi * I * (ξ j : ℂ)) F = ⇑(dj j F) := by
  rw [← fourierInv_fourier_schwartz (dj j F)]
  unfold symbolOp
  congr 1
  ext ξ
  rw [fourier_lineDeriv_apply]

/-- `(c σ)(D) = c σ(D)`. -/
lemma symbolOp_const_mul (c : ℂ) (σ : Eu → ℂ) (f : Eu → ℂ) :
    symbolOp (fun ξ => c * σ ξ) f = fun x => c * symbolOp σ f x := by
  ext x
  simp only [symbolOp, Real.fourierInv_eq]
  rw [← integral_const_mul]
  congr 1; ext ξ
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- Finite sums of multipliers with integrable symbols. -/
lemma sum_symbolOp {ι : Type*} (s : Finset ι) (σ : ι → Eu → ℂ) (f : ι → Eu → ℂ)
    (hi : ∀ i ∈ s, Integrable (fun ξ => σ i ξ * 𝓕 (f i) ξ)) (x : Eu) :
    ∑ i ∈ s, symbolOp (σ i) (f i) x = 𝓕⁻ (fun ξ => ∑ i ∈ s, σ i ξ * 𝓕 (f i) ξ) x := by
  simp only [symbolOp, Real.fourierInv_eq, Finset.smul_sum]
  rw [integral_finsetSum]
  intro i hi'
  have h := (hi i hi').bdd_mul (c := 1) (f := fun ξ => ((𝐞 (inner ℝ ξ x) : Circle) : ℂ))
    (by fun_prop) (Eventually.of_forall fun ξ => by simp)
  simpa only [Circle.smul_def, smul_eq_mul] using h

/-- `𝓕⁻g` is continuous for integrable `g`. -/
lemma continuous_fourierInv_of_integrable {g : Eu → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have e : 𝓕⁻ g = fun x => ∫ ξ, 𝐞 (inner ℝ ξ x) • g ξ := funext (Real.fourierInv_eq g)
  rw [e]
  refine continuous_of_dominated (fun x => ?_) (fun x => Eventually.of_forall fun ξ => ?_)
    hg.norm (Eventually.of_forall fun ξ => by fun_prop)
  · exact ((by fun_prop : Continuous fun ξ : Eu => ((𝐞 (inner ℝ ξ x) : Circle) : ℂ)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).congr (Eventually.of_forall fun ξ => by
        simp only [Circle.smul_def, smul_eq_mul, Pi.mul_apply])
  · rw [Circle.norm_smul]

/-- `σ 𝓕F` is integrable for bounded a.e.-measurable `σ` and Schwartz `F`. -/
lemma integrable_mul_fourier_schwartz {σ : Eu → ℂ} (hσ : AEStronglyMeasurable σ volume) {B : ℝ}
    (hB : ∀ ξ, ‖σ ξ‖ ≤ B) (F : 𝓢(Eu, ℂ)) : Integrable (fun ξ => σ ξ * 𝓕 (⇑F) ξ) :=
  (𝓕 F).integrable.bdd_mul hσ (Eventually.of_forall hB)

/-! #### The annular cutoff and Bernstein's inequalities -/

/-- `B₁ = 1` on `B(0, 2)`, supported in `B(0, 4)`. -/
def bumpOut : ContDiffBump (0 : Eu) := ⟨2, 4, two_pos, by norm_num⟩

/-- `B₂ = 1` on `B(0, 1/2)`, supported in `B(0, 1)`. -/
def bumpIn : ContDiffBump (0 : Eu) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- **The annular cutoff** `ψ_A = B₁ − B₂`: equal to `1` on `{1 ≤ |η| ≤ 2}` and to `0` on
`{|η| ≤ 1/2}` and `{|η| ≥ 4}`. -/
def annCut (η : Eu) : ℝ := bumpOut η - bumpIn η

lemma annCut_eq_one {η : Eu} (h1 : 1 ≤ ‖η‖) (h2 : ‖η‖ ≤ 2) : annCut η = 1 := by
  rw [annCut, bumpOut.one_of_mem_closedBall (by simpa [bumpOut] using h2),
    bumpIn.zero_of_le_dist (by simpa [bumpIn] using h1)]
  norm_num

lemma annCut_eq_zero {η : Eu} (h : ‖η‖ ≤ 1 / 2) : annCut η = 0 := by
  rw [annCut, bumpOut.one_of_mem_closedBall (by simp [bumpOut]; linarith),
    bumpIn.one_of_mem_closedBall (by simpa [bumpIn] using h)]
  norm_num

lemma contDiff_annCut : ContDiff ℝ (⊤ : ℕ∞) (annCut (m := m)) :=
  bumpOut.contDiff.sub bumpIn.contDiff

lemma hasCompactSupport_annCut : HasCompactSupport (annCut (m := m)) :=
  bumpOut.hasCompactSupport.sub bumpIn.hasCompactSupport

/-- A Schwartz function is a Mikhlin symbol. -/
def schwA (τ : 𝓢(Eu, ℂ)) : ℝ := 1 + ∑ k ∈ Finset.range (m + 3), SchwartzMap.seminorm ℝ k k τ

lemma schwA_pos (τ : 𝓢(Eu, ℂ)) : 0 < schwA τ := by
  unfold schwA
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (m + 3)) =>
    apply_nonneg (SchwartzMap.seminorm ℝ k k) τ
  linarith

lemma mikhlinSymbol_schwartz (τ : 𝓢(Eu, ℂ)) : MikhlinSymbol (⇑τ) (m + 2) (schwA τ) where
  nonneg := (schwA_pos τ).le
  smooth := (τ.smooth (⊤ : ℕ∞)).contDiffOn
  bound k hk ξ _ := by
    refine (SchwartzMap.le_seminorm ℝ k k τ ξ).trans ?_
    unfold schwA
    have := Finset.single_le_sum (s := Finset.range (m + 3))
      (f := fun k => SchwartzMap.seminorm ℝ k k τ)
      (fun k _ => apply_nonneg (SchwartzMap.seminorm ℝ k k) τ)
      (Finset.mem_range.2 (show k < m + 3 by omega))
    linarith

/-- **Dilated Schwartz multipliers**: `‖τ(D/R) f‖_p ≤ C(m, p) A_τ ‖f‖_p`, uniformly in `R`. -/
lemma eLpNorm_symbolOp_dilate_le (hm : 1 ≤ m) (τ : 𝓢(Eu, ℂ)) {R : ℝ} (hR : 0 < R) {p : ℝ}
    (hp : 1 < p) (f : 𝓢(Eu, ℂ)) :
    eLpNorm (symbolOp (fun ξ => τ (R⁻¹ • ξ)) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (mikhlinConst m p * schwA τ) * eLpNorm (⇑f) (ENNReal.ofReal p) volume :=
  mikhlin_multiplier_Lp hm (schwA_pos τ) ((mikhlinSymbol_schwartz τ).comp_smul (inv_pos.2 hR)) hp f

/-- **Annular band-limitation** at scale `R`: `𝓕f` vanishes off `{R ≤ |ξ| ≤ 2R}`. -/
def AnnBand (R : ℝ) (f : Eu → ℂ) : Prop := ∀ ξ, 𝓕 f ξ ≠ 0 → R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * R

lemma annCut_inv_smul_eq_one {R : ℝ} (hR : 0 < R) {ξ : Eu} (h : R ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * R) :
    annCut (R⁻¹ • ξ) = 1 := by
  have hn : ‖R⁻¹ • ξ‖ = R⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  refine annCut_eq_one ?_ ?_ <;> rw [hn]
  · rw [le_inv_mul_iff₀ hR]; linarith [h.1]
  · rw [inv_mul_le_iff₀ hR]; linarith [h.2]

/-- The Bernstein symbol `2πi η_j ψ_A(η)`. -/
def bernFun (j : Fin m) (η : Eu) : ℂ := 2 * Real.pi * I * (η j : ℂ) * (annCut η : ℂ)

lemma contDiff_bernFun (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (bernFun j) := by
  unfold bernFun
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun η : Eu => (η j : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj j : Eu →L[ℝ] ℝ))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun η : Eu => (annCut η : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_annCut
  exact (contDiff_const.mul h1).mul h2

lemma hasCompactSupport_bernFun (j : Fin m) : HasCompactSupport (bernFun j) := by
  have : HasCompactSupport fun η : Eu => (annCut η : ℂ) :=
    hasCompactSupport_annCut.comp_left Complex.ofReal_zero
  exact this.mul_left

/-- The Bernstein symbol as a Schwartz function. -/
def bernSym (j : Fin m) : 𝓢(Eu, ℂ) :=
  (hasCompactSupport_bernFun j).toSchwartzMap (contDiff_bernFun j)

/-- `∂_j F = R (τ_j(D/R)) F` for `F` band-limited to the annulus at scale `R`. -/
lemma dj_eq_symbolOp {R : ℝ} (hR : 0 < R) {F : 𝓢(Eu, ℂ)} (hF : AnnBand R F) (j : Fin m) :
    ⇑(dj j F) = fun x => (R : ℂ) * symbolOp (fun ξ => bernSym j (R⁻¹ • ξ)) F x := by
  rw [← symbolOp_const_mul, ← symbolOp_lineDeriv]
  refine symbolOp_congr fun ξ hξ => ?_
  have h1 := annCut_inv_smul_eq_one hR (hF ξ hξ)
  show 2 * Real.pi * I * (ξ j : ℂ) = (R : ℂ) * bernFun j (R⁻¹ • ξ)
  rw [bernFun, h1, PiLp.smul_apply, smul_eq_mul]
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  push_cast
  field_simp

/-- **Bernstein's inequality** on the annulus: `‖∂_j F‖_p ≤ C R ‖F‖_p`. -/
theorem bernstein_annulus (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {F : 𝓢(Eu, ℂ)} (hF : AnnBand R F)
    (j : Fin m) {p : ℝ} (hp : 1 < p) :
    eLpNorm (⇑(dj j F)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal R * ENNReal.ofReal (mikhlinConst m p * schwA (bernSym j)) *
        eLpNorm (⇑F) (ENNReal.ofReal p) volume := by
  rw [dj_eq_symbolOp hR hF j]
  have e : (fun x => (R : ℂ) * symbolOp (fun ξ => bernSym j (R⁻¹ • ξ)) F x) =
      (R : ℂ) • symbolOp (fun ξ => bernSym j (R⁻¹ • ξ)) F := rfl
  rw [e, eLpNorm_const_smul, mul_assoc]
  have hRe : ‖(R : ℂ)‖ₑ = ENNReal.ofReal R := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [hRe]
  exact mul_le_mul_right (eLpNorm_symbolOp_dilate_le hm _ hR hp F) _

/-- `Σ_j ξ_j² = |ξ|²`. -/
lemma sum_sq_eq_norm_sq (ξ : Eu) : ∑ j, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The division symbol `ξ_j/(2πi|ξ|²) ψ_A(ξ)` (smooth: `ψ_A` vanishes near `0`). -/
def revFun (j : Fin m) (η : Eu) : ℂ :=
  ((η j / (2 * Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ) * (-I) * (annCut η : ℂ)

lemma contDiff_revFun (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (revFun j) := by
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : ‖η‖ < 1 / 2
  · have hev : revFun j =ᶠ[𝓝 η] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hη] with ζ hζ
      rw [revFun, annCut_eq_zero (le_of_lt hζ)]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hη0 : η ≠ 0 := by
      rintro rfl; rw [norm_zero] at hη; norm_num at hη
    have hden : 2 * Real.pi * ‖η‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.2 hη0; positivity
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : Eu => ζ j / (2 * Real.pi * ‖ζ‖ ^ 2)) η :=
      ((ContinuousLinearMap.contDiff (EuclideanSpace.proj j : Eu →L[ℝ] ℝ)).contDiffAt).div
        (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt) hden
    have h2 := (Complex.ofRealCLM.contDiff.contDiffAt (x := _)).comp η h1
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : Eu => (annCut ζ : ℂ)) η :=
      (Complex.ofRealCLM.contDiff.comp contDiff_annCut).contDiffAt
    exact (h2.mul contDiffAt_const).mul h3

lemma hasCompactSupport_revFun (j : Fin m) : HasCompactSupport (revFun j) := by
  have : HasCompactSupport fun η : Eu => (annCut η : ℂ) :=
    hasCompactSupport_annCut.comp_left Complex.ofReal_zero
  exact this.mul_left

/-- The division symbol as a Schwartz function. -/
def revSym (j : Fin m) : 𝓢(Eu, ℂ) :=
  (hasCompactSupport_revFun j).toSchwartzMap (contDiff_revFun j)

/-- `Σ_j R⁻¹ ρ_j(ξ/R) · 2πi ξ_j = ψ_A(ξ/R)`. -/
lemma sum_revSym_mul {R : ℝ} (hR : 0 < R) {ξ : Eu} (hξ : ξ ≠ 0) :
    ∑ j, (R⁻¹ : ℂ) * revSym j (R⁻¹ • ξ) * (2 * Real.pi * I * (ξ j : ℂ)) =
      (annCut (R⁻¹ • ξ) : ℂ) := by
  have hn : ‖R⁻¹ • ξ‖ = R⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have key : ∀ j, (R⁻¹ : ℂ) * revSym j (R⁻¹ • ξ) * (2 * Real.pi * I * (ξ j : ℂ)) =
      (((ξ j) ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) * (annCut (R⁻¹ • ξ) : ℂ) := fun j => by
    show (R⁻¹ : ℂ) * revFun j (R⁻¹ • ξ) * _ = _
    rw [revFun, hn, PiLp.smul_apply, smul_eq_mul]
    have hr : R⁻¹ * (R⁻¹ * ξ j / (2 * Real.pi * (R⁻¹ * ‖ξ‖) ^ 2)) * (2 * Real.pi * ξ j) =
        ξ j ^ 2 / ‖ξ‖ ^ 2 := by
      have := Real.pi_pos
      field_simp
    have hI : (-I) * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
    calc _ = ((R⁻¹ * (R⁻¹ * ξ j / (2 * Real.pi * (R⁻¹ * ‖ξ‖) ^ 2)) *
          (2 * Real.pi * ξ j) : ℝ) : ℂ) * ((-I) * I) * (annCut (R⁻¹ • ξ) : ℂ) := by
          push_cast; ring
      _ = _ := by rw [hr, hI, mul_one]
  simp_rw [key, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, sum_sq_eq_norm_sq, div_self (by positivity)]
  simp

lemma norm_revSym_le (j : Fin m) :
    ∃ B : ℝ, ∀ η, ‖revSym j η‖ ≤ B :=
  ⟨‖(revSym j).toBoundedContinuousFunction‖, fun η => by
    simpa using (revSym j).toBoundedContinuousFunction.norm_coe_le_norm η⟩

/-- **The division identity**: `F = Σ_j R⁻¹ ρ_j(D/R) ∂_j F` on the annulus at scale `R`. -/
lemma eq_sum_symbolOp_dj {R : ℝ} (hR : 0 < R) {F : 𝓢(Eu, ℂ)} (hF : AnnBand R F) (x : Eu) :
    F x = ∑ j, (R⁻¹ : ℂ) * symbolOp (fun ξ => revSym j (R⁻¹ • ξ)) (dj j F) x := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)), Integrable
      (fun ξ => ((R⁻¹ : ℂ) * revSym j (R⁻¹ • ξ)) * 𝓕 (⇑(dj j F)) ξ) := fun j _ => by
    obtain ⟨B, hB⟩ := norm_revSym_le j
    refine integrable_mul_fourier_schwartz (B := ‖(R⁻¹ : ℂ)‖ * B)
      (Continuous.aestronglyMeasurable (by fun_prop)) (fun ξ => ?_) (dj j F)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have e : ∀ j, (R⁻¹ : ℂ) * symbolOp (fun ξ => revSym j (R⁻¹ • ξ)) (dj j F) x =
      symbolOp (fun ξ => (R⁻¹ : ℂ) * revSym j (R⁻¹ • ξ)) (dj j F) x := fun j => by
    rw [symbolOp_const_mul]
  simp_rw [e]
  rw [sum_symbolOp _ _ _ hint]
  conv_lhs => rw [← fourierInv_fourier_schwartz F]
  refine congrArg (fun g : Eu → ℂ => 𝓕⁻ g x) (funext fun ξ => ?_)
  simp_rw [fourier_lineDeriv_apply]
  have hs : ∀ i, (R⁻¹ : ℂ) * revSym i (R⁻¹ • ξ) * (2 * Real.pi * I * (ξ i : ℂ) * 𝓕 (⇑F) ξ) =
      (R⁻¹ : ℂ) * revSym i (R⁻¹ • ξ) * (2 * Real.pi * I * (ξ i : ℂ)) * 𝓕 (⇑F) ξ :=
    fun i => by ring
  simp_rw [hs]
  rw [← Finset.sum_mul]
  by_cases hξ : 𝓕 (⇑F) ξ = 0
  · rw [hξ, mul_zero]
  · have h0 : ξ ≠ 0 := by
      intro h; have := (hF ξ hξ).1; rw [h, norm_zero] at this; linarith
    rw [sum_revSym_mul hR h0, annCut_inv_smul_eq_one hR (hF ξ hξ)]
    simp

/-- **Reverse Bernstein inequality** on the annulus: `‖F‖_p ≤ C R⁻¹ Σ_j ‖∂_j F‖_p`. -/
theorem reverse_bernstein_annulus (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {F : 𝓢(Eu, ℂ)}
    (hF : AnnBand R F) {p : ℝ} (hp : 1 < p) :
    eLpNorm (⇑F) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal R⁻¹ * ∑ j, ENNReal.ofReal (mikhlinConst m p * schwA (revSym j)) *
        eLpNorm (⇑(dj j F)) (ENNReal.ofReal p) volume := by
  have hF' : ⇑F = ∑ j, (R⁻¹ : ℂ) • symbolOp (fun ξ => revSym j (R⁻¹ • ξ)) (dj j F) := by
    ext x
    rw [eq_sum_symbolOp_dj hR hF x, Finset.sum_apply]
    rfl
  rw [hF', Finset.mul_sum]
  refine (eLpNorm_sum_le (by simpa using hp.le)).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [eLpNorm_const_smul, ← mul_assoc]
  have hRe : ‖(R⁻¹ : ℂ)‖ₑ = ENNReal.ofReal R⁻¹ := by
    rw [← ofReal_norm, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hR)]
  rw [hRe, mul_assoc]
  exact mul_le_mul_right (eLpNorm_symbolOp_dilate_le hm _ hR hp _) _

/-! #### The operator `𝒜₁ = i a₁(D)` and `eq:Adiv` -/

/-- **`𝒜₁ = i a₁(D)`**, the exact unsmoothed multiplier. -/
def opA (a₁ : Eu → ℝ) (f : Eu → ℂ) : Eu → ℂ := symbolOp (fun ξ => I * (a₁ ξ : ℂ)) f

/-- The degree-zero symbols `μ_j(ξ) = ξ_j a₁(ξ)/(2π|ξ|²)` of `eq:Adiv`. -/
def muSym (a₁ : Eu → ℝ) (j : Fin m) (ξ : Eu) : ℂ :=
  ((ξ j * a₁ ξ / (2 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)


lemma a₁_zero {a₁ : Eu → ℝ} (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) : a₁ 0 = 0 := by
  have := hhom 2 two_pos 0
  rw [smul_zero] at this
  linarith

lemma contDiffOn_muSym {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (muSym a₁ j) {0}ᶜ := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun ξ : Eu => ξ j * a₁ ξ / (2 * Real.pi * ‖ξ‖ ^ 2))
      {0}ᶜ := by
    refine ((ContinuousLinearMap.contDiff
      (EuclideanSpace.proj j : Eu →L[ℝ] ℝ)).contDiffOn.mul ha).div
      (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn (fun ξ hξ => ?_)
    have := norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hξ)
    positivity
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h1

lemma muSym_homogeneous {a₁ : Eu → ℝ} (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ)
    (j : Fin m) (c : ℝ) (hc : 0 < c) (η : Eu) (hη : η ≠ 0) :
    muSym a₁ j (c • η) = muSym a₁ j η := by
  unfold muSym
  rw [PiLp.smul_apply, smul_eq_mul, hhom c hc, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have := norm_pos_iff.2 hη
  have := Real.pi_pos
  congr 1
  field_simp

lemma sum_muSym_mul {a₁ : Eu → ℝ} {ξ : Eu} (hξ : ξ ≠ 0) :
    ∑ j, muSym a₁ j ξ * (2 * Real.pi * I * (ξ j : ℂ)) = I * (a₁ ξ : ℂ) := by
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have key : ∀ j, muSym a₁ j ξ * (2 * Real.pi * I * (ξ j : ℂ)) =
      ((ξ j ^ 2 / ‖ξ‖ ^ 2 : ℝ) : ℂ) * (I * (a₁ ξ : ℂ)) := fun j => by
    have hr : ξ j * a₁ ξ / (2 * Real.pi * ‖ξ‖ ^ 2) * (2 * Real.pi * ξ j) =
        ξ j ^ 2 / ‖ξ‖ ^ 2 * a₁ ξ := by
      have := Real.pi_pos
      field_simp
    calc _ = ((ξ j * a₁ ξ / (2 * Real.pi * ‖ξ‖ ^ 2) * (2 * Real.pi * ξ j) : ℝ) : ℂ) * I := by
          unfold muSym; push_cast; ring
      _ = _ := by rw [hr]; push_cast; ring
  simp_rw [key, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, sum_sq_eq_norm_sq, div_self (by positivity)]
  simp

lemma exists_bound_muSym {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) (j : Fin m) :
    ∃ B : ℝ, ∀ ξ, ‖muSym a₁ j ξ‖ ≤ B := by
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero (contDiffOn_muSym ha j)
    (muSym_homogeneous hhom j) 0
  refine ⟨A, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp [muSym, hA.nonneg]
  · have := hA.bound 0 le_rfl ξ hξ
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this

lemma aestronglyMeasurable_muSym {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ) (j : Fin m) :
    AEStronglyMeasurable (muSym a₁ j) volume :=
  (measurable_of_continuousOn_compl_singleton 0
    (contDiffOn_muSym ha j).continuousOn).aestronglyMeasurable

lemma integrable_muSym_fourier {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) (j : Fin m) (G : 𝓢(Eu, ℂ)) :
    Integrable (fun ξ => muSym a₁ j ξ * 𝓕 (⇑G) ξ) := by
  obtain ⟨B, hB⟩ := exists_bound_muSym ha hhom j
  exact integrable_mul_fourier_schwartz (aestronglyMeasurable_muSym ha j) hB G

/-- **`eq:Adiv`**: `𝒜₁ F = Σ_j μ_j(D) ∂_j F`. -/
lemma opA_eq_sum {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) (F : 𝓢(Eu, ℂ)) (x : Eu) :
    opA a₁ F x = ∑ j, symbolOp (muSym a₁ j) (dj j F) x := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ξ => muSym a₁ j ξ * 𝓕 (⇑(dj j F)) ξ) := fun j _ =>
    integrable_muSym_fourier ha hhom j (dj j F)
  rw [sum_symbolOp _ _ _ hint, opA, symbolOp]
  refine congrArg (fun g : Eu → ℂ => 𝓕⁻ g x) (funext fun ξ => ?_)
  simp_rw [fourier_lineDeriv_apply]
  by_cases hξ : ξ = 0
  · subst hξ; simp [muSym, a₁_zero hhom]
  · have hs : ∀ j, muSym a₁ j ξ * (2 * Real.pi * I * (ξ j : ℂ) * 𝓕 (⇑F) ξ) =
        muSym a₁ j ξ * (2 * Real.pi * I * (ξ j : ℂ)) * 𝓕 (⇑F) ξ := fun j => by ring
    simp_rw [hs]
    rw [← Finset.sum_mul, sum_muSym_mul hξ]

lemma continuous_opA {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) (F : 𝓢(Eu, ℂ)) :
    Continuous (opA a₁ F) := by
  rw [show opA a₁ F = fun x => ∑ j, symbolOp (muSym a₁ j) (dj j F) x from
    funext (opA_eq_sum ha hhom F)]
  exact continuous_finsetSum _ fun j _ =>
    continuous_fourierInv_of_integrable (integrable_muSym_fourier ha hhom j (dj j F))

/-- **`‖𝒜₁ F‖_p ≤ C Σ_j ‖∂_j F‖_p`** (`eq:Adiv` and Mikhlin's theorem). -/
theorem opA_Lp (hm : 1 ≤ m) {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : 𝓢(Eu, ℂ), eLpNorm (opA a₁ F) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * ∑ j, eLpNorm (⇑(dj j F)) (ENNReal.ofReal p) volume := by
  have h := fun j => homogeneous_zero_Lp hm (contDiffOn_muSym ha j) (muSym_homogeneous hhom j) hp
  choose C hC0 hC using h
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun F => ?_⟩
  have e : opA a₁ F = ∑ j, symbolOp (muSym a₁ j) (dj j F) := by
    ext x; rw [opA_eq_sum ha hhom F x, Finset.sum_apply]
  rw [e, Finset.mul_sum]
  refine (eLpNorm_sum_le (by simpa using hp.le)).trans
    (Finset.sum_le_sum fun j _ => (hC j (dj j F)).trans ?_)
  gcongr
  exact Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ j)

/-! #### The commutator estimate on the annular class -/

/-- `𝒜₁` on real functions, `f ↦ Re 𝒜₁ f` (for odd real `a₁` the real part is all of `𝒜₁ f`). -/
def realA (a₁ : Eu → ℝ) : (Eu → ℝ) → Eu → ℝ := fun f x => (opA a₁ (fun y => (f y : ℂ)) x).re

/-- The gradient size `|∂c|`. -/
def gradNorm : (Eu → ℝ) → Eu → ℝ := fun c x => ‖fderiv ℝ c x‖

/-- **The annular band-limited class** at scale `R`: real functions whose complexification is a
Schwartz function with Fourier support in `{R ≤ |ξ| ≤ 2R}`. -/
def annClass (R : ℝ) : Set (Eu → ℝ) :=
  {f | ∃ F : 𝓢(Eu, ℂ), (∀ x, F x = (f x : ℂ)) ∧ AnnBand R F}

lemma norm_dj_le_gradNorm {c : Eu → ℝ} {F : 𝓢(Eu, ℂ)} (hF : ∀ x, F x = (c x : ℂ)) (j : Fin m)
    (x : Eu) : ‖dj j F x‖ ≤ gradNorm c x := by
  have hc : c = fun y => (F y).re := funext fun y => by rw [hF]; simp
  have hcd : DifferentiableAt ℝ c x := by
    rw [hc]; exact (Complex.reCLM.differentiable.comp F.differentiable) x
  have hFc : ⇑F = fun y => ((c y : ℝ) : ℂ) := funext hF
  have hd : fderiv ℝ (⇑F) x = Complex.ofRealCLM.comp (fderiv ℝ c x) := by
    rw [hFc]; exact (Complex.ofRealCLM.hasFDerivAt.comp x hcd.hasFDerivAt).fderiv
  rw [dj_apply, hd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
    gradNorm]
  calc ‖fderiv ℝ c x (coordDir j)‖ ≤ ‖fderiv ℝ c x‖ * ‖coordDir j‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ c x‖ := by simp [coordDir]

lemma eLpNorm_dj_le_gradNorm {c : Eu → ℝ} {F : 𝓢(Eu, ℂ)} (hF : ∀ x, F x = (c x : ℂ))
    (j : Fin m) (p : ℝ≥0∞) :
    eLpNorm (⇑(dj j F)) p volume ≤ eLpNorm (gradNorm c) p volume :=
  eLpNorm_mono_real (dj j F).continuous.aestronglyMeasurable (norm_dj_le_gradNorm hF j)

lemma eLpNorm_complexify {c : Eu → ℝ} {F : 𝓢(Eu, ℂ)} (hF : ∀ x, F x = (c x : ℂ)) (p : ℝ≥0∞) :
    eLpNorm (⇑F) p volume = eLpNorm c p volume := by
  have hc : c = fun y => (F y).re := funext fun y => by rw [hF]; simp
  refine eLpNorm_congr_norm_ae F.continuous.aestronglyMeasurable ?_
    (Eventually.of_forall fun x => by rw [hF, Complex.norm_real])
  rw [hc]
  exact (Complex.continuous_re.comp F.continuous).aestronglyMeasurable

lemma dj_mul {Fc Fv P : 𝓢(Eu, ℂ)} (hP : ∀ x, P x = Fc x * Fv x) (j : Fin m) (x : Eu) :
    dj j P x = dj j Fc x * Fv x + Fc x * dj j Fv x := by
  have e : ⇑P = ⇑Fc * ⇑Fv := funext hP
  rw [dj_apply, dj_apply, dj_apply, e,
    fderiv_mul (Fc.differentiableAt (x := x)) (Fv.differentiableAt (x := x))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma holderTriple_ofReal {p₁ p₂ p₃ : ℝ} (h1 : 0 < p₁) (h2 : 0 < p₂) (h3 : 0 < p₃)
    (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ENNReal.HolderTriple (ENNReal.ofReal p₁) (ENNReal.ofReal p₂) (ENNReal.ofReal p₃) :=
  ⟨by
    rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
      ← ENNReal.ofReal_inv_of_pos h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [one_div, one_div, one_div] at hp
    linarith⟩

/-- Hölder at `1/p₃ = 1/p₁ + 1/p₂`. -/
lemma eLpNorm_mul_le_holder {p₁ p₂ p₃ : ℝ} (h1 : 0 < p₁) (h2 : 0 < p₂) (h3 : 0 < p₃)
    (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) (f g : Eu → ℂ) :
    eLpNorm (fun x => f x * g x) (ENNReal.ofReal p₃) volume ≤
      eLpNorm f (ENNReal.ofReal p₁) volume * eLpNorm g (ENNReal.ofReal p₂) volume := by
  have := holderTriple_ofReal h1 h2 h3 hp
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (ENNReal.ofReal_pos.2 h3)

lemma m7_mikhlinConst_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ mikhlinConst m p :=
  czLpConst_nonneg two_pos (mul_nonneg mikhlinSmoothConst_nonneg czSmoothConst_nonneg) hp

/-- **Proposition `prop:M7` on the annular class.** For `𝒜₁ = i a₁(D)` with `a₁` homogeneous of
degree one and smooth off `0`, and `1 < p₁, p₂, p₃ < ∞` with `1/p₃ = 1/p₁ + 1/p₂`, there is one
constant `C` such that for every scale `R > 0` and all `c, v` whose Fourier transforms live in
`{R ≤ |ξ| ≤ 2R}`, `‖[𝒜₁, c] v‖_{p₃} ≤ C ‖∂c‖_{p₁} ‖v‖_{p₂}`. -/
theorem m7_commutator_bound (hm : 1 ≤ m) {a₁ : Eu → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : Eu, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (hp₁ : 1 < p₁)
    (hp₂ : 1 < p₂) (hp₃ : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      CommutatorEstimate volume (realA a₁) gradNorm (ENNReal.ofReal p₁) (ENNReal.ofReal p₂)
        (ENNReal.ofReal p₃) (ENNReal.ofReal C) (annClass R) := by
  obtain ⟨CA2, hCA2, hA2⟩ := opA_Lp hm ha hhom hp₂
  obtain ⟨CA3, hCA3, hA3⟩ := opA_Lp hm ha hhom hp₃
  set SB : ℝ := ∑ j : Fin m, mikhlinConst m p₂ * schwA (bernSym j) with hSB
  set SR : ℝ := ∑ j : Fin m, mikhlinConst m p₁ * schwA (revSym j) with hSR
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun j _ =>
    mul_nonneg (m7_mikhlinConst_nonneg hp₂) (schwA_pos _).le
  have hSR0 : 0 ≤ SR := Finset.sum_nonneg fun j _ =>
    mul_nonneg (m7_mikhlinConst_nonneg hp₁) (schwA_pos _).le
  refine ⟨CA3 * (m + SR * SB) + CA2 * SR * SB, by positivity, fun R hR c hc v hv => ?_⟩
  obtain ⟨Fc, hFc, hcb⟩ := hc
  obtain ⟨Fv, hFv, hvb⟩ := hv
  set P : 𝓢(Eu, ℂ) := SchwartzMap.smulLeftCLM ℂ (⇑Fc) Fv with hPdef
  have hP : ∀ x, P x = Fc x * Fv x := fun x => by
    rw [hPdef, SchwartzMap.smulLeftCLM_apply_apply Fc.hasTemperateGrowth, smul_eq_mul]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₃ := by simpa using hp₃.le
  -- the norms
  set Z := eLpNorm (gradNorm c) (ENNReal.ofReal p₁) volume
  set Y := eLpNorm v (ENNReal.ofReal p₂) volume
  have hY : eLpNorm (⇑Fv) (ENNReal.ofReal p₂) volume = Y := eLpNorm_complexify hFv _
  -- reverse Bernstein for `c`
  have hX : eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume ≤
      ENNReal.ofReal R⁻¹ * ENNReal.ofReal SR * Z := by
    refine (reverse_bernstein_annulus hm hR hcb hp₁).trans ?_
    rw [mul_assoc]
    gcongr
    rw [hSR, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (m7_mikhlinConst_nonneg hp₁) (schwA_pos _).le), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by gcongr; exact eLpNorm_dj_le_gradNorm hFc j _
  -- Bernstein for `v`
  have hV : ∑ j, eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume ≤
      ENNReal.ofReal R * ENNReal.ofReal SB * Y := by
    rw [hSB, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (m7_mikhlinConst_nonneg hp₂) (schwA_pos _).le), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hY]
    exact bernstein_annulus hm hR hvb j hp₂
  have hRR : ENNReal.ofReal R⁻¹ * ENNReal.ofReal R = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hR.le), inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]
  have hXV : eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume *
      ∑ j, eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume ≤
      ENNReal.ofReal SR * ENNReal.ofReal SB * (Z * Y) := by
    calc _ ≤ (ENNReal.ofReal R⁻¹ * ENNReal.ofReal SR * Z) *
          (ENNReal.ofReal R * ENNReal.ofReal SB * Y) := by gcongr
      _ = (ENNReal.ofReal R⁻¹ * ENNReal.ofReal R) * (ENNReal.ofReal SR * ENNReal.ofReal SB *
          (Z * Y)) := by ring
      _ = _ := by rw [hRR, one_mul]
  -- the product rule term
  have hdP : ∀ j, eLpNorm (⇑(dj j P)) (ENNReal.ofReal p₃) volume ≤
      Z * Y + eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume *
        eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume := fun j => by
    have e : ⇑(dj j P) = (fun x => dj j Fc x * Fv x) + fun x => Fc x * dj j Fv x :=
      funext fun x => dj_mul hP j x
    rw [e]
    refine (eLpNorm_add_le h1).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_mul_le_holder (by linarith) (by linarith) (by linarith) hp _ _).trans ?_
      rw [hY]
      gcongr
      exact eLpNorm_dj_le_gradNorm hFc j _
    · exact eLpNorm_mul_le_holder (by linarith) (by linarith) (by linarith) hp _ _
  have hAP : eLpNorm (opA a₁ P) (ENNReal.ofReal p₃) volume ≤
      ENNReal.ofReal CA3 * ((m : ℝ≥0∞) + ENNReal.ofReal SR * ENNReal.ofReal SB) * (Z * Y) := by
    refine (hA3 P).trans ?_
    rw [mul_assoc]
    gcongr
    calc ∑ j, eLpNorm (⇑(dj j P)) (ENNReal.ofReal p₃) volume
        ≤ ∑ j : Fin m, (Z * Y + eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume *
          eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume) := Finset.sum_le_sum fun j _ => hdP j
      _ = m * (Z * Y) + eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume *
          ∑ j, eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]
      _ ≤ m * (Z * Y) + ENNReal.ofReal SR * ENNReal.ofReal SB * (Z * Y) := by gcongr
      _ = _ := by ring
  have hcA : eLpNorm (fun x => Fc x * opA a₁ Fv x) (ENNReal.ofReal p₃) volume ≤
      ENNReal.ofReal CA2 * ENNReal.ofReal SR * ENNReal.ofReal SB * (Z * Y) := by
    refine (eLpNorm_mul_le_holder (by linarith) (by linarith) (by linarith) hp _ _).trans ?_
    calc eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume * eLpNorm (opA a₁ Fv) (ENNReal.ofReal p₂) volume
        ≤ eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume *
          (ENNReal.ofReal CA2 * ∑ j, eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume) := by
          gcongr; exact hA2 Fv
      _ = ENNReal.ofReal CA2 * (eLpNorm (⇑Fc) (ENNReal.ofReal p₁) volume *
          ∑ j, eLpNorm (⇑(dj j Fv)) (ENNReal.ofReal p₂) volume) := by ring
      _ ≤ ENNReal.ofReal CA2 * (ENNReal.ofReal SR * ENNReal.ofReal SB * (Z * Y)) := by gcongr
      _ = _ := by ring
  -- the commutator in terms of `P`, `Fc`, `Fv`
  have hPc : (fun y => ((c y * v y : ℝ) : ℂ)) = ⇑P := funext fun y => by
    rw [hP, hFc, hFv]; push_cast; ring
  have hvc : (fun y => (v y : ℂ)) = ⇑Fv := funext fun y => (hFv y).symm
  have hcomm : ∀ x, ‖commut (realA a₁) c v x‖ ≤ ‖(opA a₁ P - fun x => Fc x * opA a₁ Fv x) x‖ :=
    fun x => by
      simp only [commut, realA, hPc, hvc, Pi.sub_apply, hFc]
      rw [Real.norm_eq_abs, ← Complex.re_ofReal_mul, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
  have hcm : AEStronglyMeasurable (commut (realA a₁) c v) volume := by
    have hc' : c = fun y => (Fc y).re := funext fun y => by rw [hFc]; simp
    have e : commut (realA a₁) c v = fun x => (opA a₁ P x).re - c x * (opA a₁ Fv x).re := by
      funext x; simp only [commut, realA, hPc, hvc]
    rw [e, hc']
    exact ((Complex.continuous_re.comp (continuous_opA ha hhom P)).sub
      ((Complex.continuous_re.comp Fc.continuous).mul
        (Complex.continuous_re.comp (continuous_opA ha hhom Fv)))).aestronglyMeasurable
  calc eLpNorm (commut (realA a₁) c v) (ENNReal.ofReal p₃) volume
      ≤ eLpNorm (opA a₁ P - fun x => Fc x * opA a₁ Fv x) (ENNReal.ofReal p₃) volume :=
        eLpNorm_mono hcm hcomm
    _ ≤ eLpNorm (opA a₁ P) (ENNReal.ofReal p₃) volume +
        eLpNorm (fun x => Fc x * opA a₁ Fv x) (ENNReal.ofReal p₃) volume := eLpNorm_sub_le h1
    _ ≤ ENNReal.ofReal CA3 * ((m : ℝ≥0∞) + ENNReal.ofReal SR * ENNReal.ofReal SB) * (Z * Y) +
        ENNReal.ofReal CA2 * ENNReal.ofReal SR * ENNReal.ofReal SB * (Z * Y) := add_le_add hAP hcA
    _ = ENNReal.ofReal (CA3 * (m + SR * SB) + CA2 * SR * SB) * Z * Y := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hCA3,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul hSR0, ENNReal.ofReal_mul (mul_nonneg hCA2 hSR0),
          ENNReal.ofReal_mul hCA2]
        ring

end M7Annulus

/-! ### Lemma `lem:vec`: vector-valued convolution bounds -/

section VectorConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The majorant convolution `(κ * a)(x) = ∫ κ(x − y) a(y) dy`. -/
def convMaj (κ a : E → ℝ≥0∞) (x : E) : ℝ≥0∞ := ∫⁻ y, κ (x - y) * a y ∂μ

lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma measurable_convMaj {κ a : E → ℝ≥0∞} (hκ : Measurable κ) (ha : Measurable a) :
    Measurable (convMaj μ κ a) :=
  Measurable.lintegral_prod_right' (f := fun z : E × E => κ (z.1 - z.2) * a z.2)
    ((hκ.comp (measurable_fst.sub measurable_snd)).mul (ha.comp measurable_snd))

/-- **Cauchy–Schwarz in the convolution**: `(κ * a)(x)² ≤ (∫ κ(x − ·)) (κ * a²)(x)`. -/
lemma convMaj_sq_le {κ a : E → ℝ≥0∞} (hκ : Measurable κ) (ha : Measurable a) (x : E) :
    convMaj μ κ a x ^ 2 ≤ (∫⁻ y, κ (x - y) ∂μ) * convMaj μ κ (fun y => a y ^ 2) x := by
  have hκx : Measurable fun y => κ (x - y) := hκ.comp (measurable_const.sub measurable_id)
  have h22 : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent one_lt_two).2 (by norm_num [Real.conjExponent])
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h22
    (f := fun y => κ (x - y) ^ (1 / 2 : ℝ)) (g := fun y => κ (x - y) ^ (1 / 2 : ℝ) * a y)
    (hκx.pow_const _).aemeasurable ((hκx.pow_const _).mul ha).aemeasurable
  have e1 : ∫⁻ y, ((fun y => κ (x - y) ^ (1 / 2 : ℝ)) *
      fun y => κ (x - y) ^ (1 / 2 : ℝ) * a y) y ∂μ = convMaj μ κ a x := by
    unfold convMaj
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← sq, rpow_half_sq]
  have e2 : ∫⁻ y, (κ (x - y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ = ∫⁻ y, κ (x - y) ∂μ :=
    lintegral_congr fun y => by rw [ENNReal.rpow_two, rpow_half_sq]
  have e3 : ∫⁻ y, (κ (x - y) ^ (1 / 2 : ℝ) * a y) ^ (2 : ℝ) ∂μ =
      convMaj μ κ (fun y => a y ^ 2) x :=
    lintegral_congr fun y => by rw [ENNReal.rpow_two, mul_pow, rpow_half_sq]
  rw [e1, e2, e3] at H
  calc convMaj μ κ a x ^ 2 ≤ ((∫⁻ y, κ (x - y) ∂μ) ^ (1 / 2 : ℝ) *
        convMaj μ κ (fun y => a y ^ 2) x ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, rpow_half_sq, rpow_half_sq]

/-- **The duality pairing** of `lem:vec`: by Tonelli and the majorant hypothesis
(Lemma `lem:maj`(1) for radial kernels), `∫ Σ_k (κ_k * a_k²) |h| ≤ B ∫ (Σ_k a_k²) M h`. -/
lemma lintegral_tsum_convMaj_mul_le {ι : Type*} [Countable ι] {κ a : ι → E → ℝ≥0∞}
    (hκ : ∀ k, Measurable (κ k)) (ha : ∀ k, Measurable (a k)) {B : ℝ≥0∞}
    (hmaj : ∀ k (h : E → ℝ), Measurable h → ∀ y,
      ∫⁻ x, κ k (x - y) * ‖h x‖ₑ ∂μ ≤ B * hlMaximal μ h y)
    {h : E → ℝ} (hh : Measurable h) :
    ∫⁻ x, (∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x) * ‖h x‖ₑ ∂μ ≤
      B * ∫⁻ y, (∑' k, a k y ^ 2) * hlMaximal μ h y ∂μ := by
  have hm2 : ∀ k, Measurable fun z : E × E => κ k (z.1 - z.2) * a k z.2 ^ 2 * ‖h z.1‖ₑ :=
    fun k => (((hκ k).comp (measurable_fst.sub measurable_snd)).mul
      (((ha k).comp measurable_snd).pow_const 2)).mul (hh.eNorm.comp measurable_fst)
  have hc : ∀ k, Measurable (convMaj μ (κ k) fun y => a k y ^ 2) := fun k =>
    measurable_convMaj μ (hκ k) ((ha k).pow_const 2)
  calc ∫⁻ x, (∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x) * ‖h x‖ₑ ∂μ
      = ∑' k, ∫⁻ x, ∫⁻ y, κ k (x - y) * a k y ^ 2 * ‖h x‖ₑ ∂μ ∂μ := by
        simp_rw [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum fun k => (show Measurable fun x =>
          convMaj μ (κ k) (fun y => a k y ^ 2) x * ‖h x‖ₑ from (hc k).mul hh.eNorm).aemeasurable]
        refine tsum_congr fun k => lintegral_congr fun x => ?_
        rw [convMaj, ← lintegral_mul_const _ (show Measurable fun y => κ k (x - y) * a k y ^ 2 from
          ((hκ k).comp (measurable_const.sub measurable_id)).mul ((ha k).pow_const 2))]
    _ = ∑' k, ∫⁻ y, a k y ^ 2 * ∫⁻ x, κ k (x - y) * ‖h x‖ₑ ∂μ ∂μ := by
        refine tsum_congr fun k => ?_
        rw [lintegral_lintegral_swap (hm2 k).aemeasurable]
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul _ (show Measurable fun x => κ k (x - y) * ‖h x‖ₑ from
          ((hκ k).comp (measurable_id.sub measurable_const)).mul hh.eNorm)]
        refine lintegral_congr fun x => ?_
        ring
    _ ≤ ∑' k, ∫⁻ y, a k y ^ 2 * (B * hlMaximal μ h y) ∂μ :=
        tsum_le_tsum fun k => lintegral_mono fun y => by gcongr; exact hmaj k h hh y
    _ = B * ∫⁻ y, (∑' k, a k y ^ 2) * hlMaximal μ h y ∂μ := by
        rw [← lintegral_tsum fun k => (show Measurable fun y =>
            a k y ^ 2 * (B * hlMaximal μ h y) from ((ha k).pow_const 2).mul
              ((measurable_hlMaximal μ h).const_mul B)).aemeasurable,
          ← lintegral_const_mul _ (show Measurable fun y =>
            (∑' k, a k y ^ 2) * hlMaximal μ h y from
              (Measurable.tsum fun k => (ha k).pow_const 2).mul (measurable_hlMaximal μ h))]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        ring

/-- `Σ_k (κ_k * a_k)² ≤ B Σ_k κ_k * a_k²` (Cauchy–Schwarz termwise). -/
lemma tsum_convMaj_sq_le {ι : Type*} {κ a : ι → E → ℝ≥0∞} (hκ : ∀ k, Measurable (κ k))
    (ha : ∀ k, Measurable (a k)) {B : ℝ≥0∞} (hB : ∀ k x, ∫⁻ y, κ k (x - y) ∂μ ≤ B) (x : E) :
    ∑' k, convMaj μ (κ k) (a k) x ^ 2 ≤ B * ∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x := by
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun k => (convMaj_sq_le μ (hκ k) (ha k) x).trans (by gcongr; exact hB k x)

lemma hlMaximal_one_le (y : E) : hlMaximal μ (fun _ : E => (1 : ℝ)) y ≤ 1 :=
  iSup₂_le fun r hr => by
    rw [ballAvg]
    simp only [eNorm_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, one_mul]
    rw [ENNReal.inv_mul_cancel (measure_ball_ne_zero μ y hr) (measure_ball_ne_top μ y r)]

/-- **Lemma `lem:vec`, `s = 2`** (Young termwise, here through the same pairing with `h = 1`):
`∫ Σ_k (κ_k * a_k)² ≤ B² ∫ Σ_k a_k²`. -/
theorem lintegral_sqFun_convMaj_le_two {ι : Type*} [Countable ι] {κ a : ι → E → ℝ≥0∞}
    (hκ : ∀ k, Measurable (κ k)) (ha : ∀ k, Measurable (a k)) {B : ℝ≥0∞}
    (hB : ∀ k x, ∫⁻ y, κ k (x - y) ∂μ ≤ B)
    (hmaj : ∀ k (h : E → ℝ), Measurable h → ∀ y,
      ∫⁻ x, κ k (x - y) * ‖h x‖ₑ ∂μ ≤ B * hlMaximal μ h y) :
    ∫⁻ x, ∑' k, convMaj μ (κ k) (a k) x ^ 2 ∂μ ≤ B ^ 2 * ∫⁻ x, ∑' k, a k x ^ 2 ∂μ := by
  have hHm : Measurable fun x => ∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x :=
    Measurable.tsum fun k => measurable_convMaj μ (hκ k) ((ha k).pow_const 2)
  have h1 := lintegral_tsum_convMaj_mul_le μ hκ ha hmaj (h := fun _ => (1 : ℝ)) measurable_const
  simp only [eNorm_one, mul_one] at h1
  calc ∫⁻ x, ∑' k, convMaj μ (κ k) (a k) x ^ 2 ∂μ
      ≤ ∫⁻ x, B * ∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x ∂μ :=
        lintegral_mono (tsum_convMaj_sq_le μ hκ ha hB)
    _ = B * ∫⁻ x, ∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x ∂μ := lintegral_const_mul _ hHm
    _ ≤ B * (B * ∫⁻ y, (∑' k, a k y ^ 2) * hlMaximal μ (fun _ : E => (1 : ℝ)) y ∂μ) := by
        gcongr
    _ ≤ B * (B * ∫⁻ y, ∑' k, a k y ^ 2 ∂μ) := by
        gcongr with y
        calc (∑' k, a k y ^ 2) * hlMaximal μ (fun _ : E => (1 : ℝ)) y ≤ (∑' k, a k y ^ 2) * 1 := by
              gcongr; exact hlMaximal_one_le μ y
          _ = _ := mul_one _
    _ = B ^ 2 * ∫⁻ x, ∑' k, a k x ^ 2 ∂μ := by ring

lemma rpow_eq_mul_rpow_sub_one {x : ℝ≥0∞} (hx : x ≠ ⊤) {q : ℝ} (hq : 1 < q) :
    x ^ q = x * x ^ (q - 1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
  · conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [ENNReal.rpow_add _ _ h0 hx, ENNReal.rpow_one]

/-- **Self-duality**: `X ≤ K X^{1/q'}` with `X < ∞` gives `X ≤ K^q`. -/
lemma le_rpow_of_le_mul_rpow {X K : ℝ≥0∞} (hX : X ≠ ⊤) {q q' : ℝ} (hqq' : q.HolderConjugate q')
    (h : X ≤ K * X ^ (1 / q')) : X ≤ K ^ q := by
  rcases eq_or_ne X 0 with rfl | h0
  · exact bot_le
  have hq0 : 0 < q := hqq'.pos
  have hq'0 : 0 < q' := hqq'.symm.pos
  have e : X ^ (1 / q) * X ^ (1 / q') = X := by
    rw [← ENNReal.rpow_add _ _ h0 hX, one_div, one_div, hqq'.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hpos : X ^ (1 / q') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hX).ne'
  have hfin : X ^ (1 / q') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hX
  have h1 : X ^ (1 / q) ≤ K := by
    rw [← ENNReal.mul_le_mul_iff_left hpos hfin, e]
    exact h
  calc X = (X ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ K ^ q := ENNReal.rpow_le_rpow h1 hq0.le

/-- **Lemma `lem:vec`, `s = 2q > 2`** (majorant form): if `∫ κ_k(x − ·) ≤ B` and
`∫ κ_k(· − y) |h| ≤ B M h(y)`, then
`‖(Σ_k |κ_k * a_k|²)^{1/2}‖_{2q} ≤ (B² C_M)^{1/2} ‖(Σ_k a_k²)^{1/2}‖_{2q}`, i.e.
`∫ (Σ_k (κ_k * a_k)²)^q ≤ (B² C_M)^q ∫ (Σ_k a_k²)^q`, with `C_M` the maximal constant at the dual
exponent `q' = q/(q − 1)`. Cauchy–Schwarz in the convolution, the duality pairing
`lintegral_tsum_convMaj_mul_le`, Hölder, the maximal theorem, and the self-dual test function
`h = G_n^{q−1}` for the truncations `G_n = min(G, n) 1_{B(0,n)}`; Fatou removes the truncation. -/
theorem lintegral_sqFun_convMaj_le {ι : Type*} [Countable ι] {κ a : ι → E → ℝ≥0∞}
    (hκ : ∀ k, Measurable (κ k)) (ha : ∀ k, Measurable (a k)) {B : ℝ≥0∞}
    (hB : ∀ k x, ∫⁻ y, κ k (x - y) ∂μ ≤ B)
    (hmaj : ∀ k (h : E → ℝ), Measurable h → ∀ y,
      ∫⁻ x, κ k (x - y) * ‖h x‖ₑ ∂μ ≤ B * hlMaximal μ h y)
    {q : ℝ} (hq : 1 < q) :
    ∫⁻ x, (∑' k, convMaj μ (κ k) (a k) x ^ 2) ^ q ∂μ ≤
      (B ^ 2 * hlMaximalConst (finrank ℝ E) (ENNReal.ofReal q.conjExponent)) ^ q *
        ∫⁻ x, (∑' k, a k x ^ 2) ^ q ∂μ := by
  set G : E → ℝ≥0∞ := fun x => ∑' k, convMaj μ (κ k) (a k) x ^ 2 with hG
  set S2 : E → ℝ≥0∞ := fun x => ∑' k, a k x ^ 2 with hS2
  set H : E → ℝ≥0∞ := fun x => ∑' k, convMaj μ (κ k) (fun y => a k y ^ 2) x with hH
  set q' := q.conjExponent with hq'def
  have hqq' : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := by linarith
  have hq'1 : 1 < q' := hqq'.symm.lt
  set CM := hlMaximalConst (finrank ℝ E) (ENNReal.ofReal q')
  have hGm : Measurable G :=
    Measurable.tsum fun k => (measurable_convMaj μ (hκ k) (ha k)).pow_const 2
  have hS2m : Measurable S2 := Measurable.tsum fun k => (ha k).pow_const 2
  have hHm : Measurable H :=
    Measurable.tsum fun k => measurable_convMaj μ (hκ k) ((ha k).pow_const 2)
  have hGH : ∀ x, G x ≤ B * H x := tsum_convMaj_sq_le μ hκ ha hB
  -- truncations
  set T : ℕ → E → ℝ≥0∞ := fun n => (ball (0 : E) n).indicator fun x => min (G x) n with hT
  have hTm : ∀ n, Measurable (T n) := fun n =>
    (hGm.min measurable_const).indicator measurableSet_ball
  have hTle : ∀ n x, T n x ≤ G x := fun n x => by
    by_cases hx : x ∈ ball (0 : E) n
    · simp only [hT, Set.indicator_of_mem hx]; exact min_le_left _ _
    · simp only [hT, Set.indicator_of_notMem hx]; exact bot_le
  have hTtop : ∀ n x, T n x ≠ ⊤ := fun n x => by
    by_cases hx : x ∈ ball (0 : E) n
    · simp only [hT, Set.indicator_of_mem hx]
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
    · simp only [hT, Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top
  have hTfin : ∀ n, ∫⁻ x, T n x ^ q ∂μ ≠ ⊤ := fun n => by
    refine ne_top_of_le_ne_top (b := (n : ℝ≥0∞) ^ q * μ (ball (0 : E) n)) ?_ ?_
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.natCast_ne_top n))
        measure_ball_lt_top.ne
    · rw [← lintegral_indicator_const measurableSet_ball]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ ball (0 : E) n
      · simp only [hT, Set.indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hq0.le
      · simp only [hT, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq0, le_refl]
  -- the core estimate for each truncation
  set K₀ := B ^ 2 * CM * (∫⁻ x, S2 x ^ q ∂μ) ^ (1 / q) with hK₀
  have hcore : ∀ n, ∫⁻ x, T n x ^ q ∂μ ≤ K₀ ^ q := fun n => by
    refine le_rpow_of_le_mul_rpow (hTfin n) hqq' ?_
    set hn : E → ℝ := fun x => (T n x ^ (q - 1)).toReal with hhn
    have hnm : Measurable hn := ((hTm n).pow_const _).ennreal_toReal
    have hne : ∀ x, ‖hn x‖ₑ = T n x ^ (q - 1) := fun x => by
      rw [hhn, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) (hTtop n x))]
    have hmax : (∫⁻ y, hlMaximal μ hn y ^ q' ∂μ) ^ (1 / q') ≤
        CM * (∫⁻ x, T n x ^ q ∂μ) ^ (1 / q') := by
      have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal q' := by simpa using hq'1
      have hp0 : ENNReal.ofReal q' ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hM := hlMaximal_Lp_bound μ hp1 hn
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
          (measurable_hlMaximal μ hn).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
          hnm.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)] at hM
      simp only [eNorm_eq_self, hne] at hM
      refine hM.trans (le_of_eq ?_)
      congr 3
      funext x
      rw [← ENNReal.rpow_mul, hqq'.sub_one_mul_conj]
    calc ∫⁻ x, T n x ^ q ∂μ = ∫⁻ x, T n x * ‖hn x‖ₑ ∂μ :=
          lintegral_congr fun x => by rw [hne, rpow_eq_mul_rpow_sub_one (hTtop n x) hq]
      _ ≤ ∫⁻ x, B * (H x * ‖hn x‖ₑ) ∂μ :=
          lintegral_mono fun x => by
            rw [← mul_assoc]; gcongr; exact (hTle n x).trans (hGH x)
      _ = B * ∫⁻ x, H x * ‖hn x‖ₑ ∂μ := lintegral_const_mul _ (hHm.mul hnm.eNorm)
      _ ≤ B * (B * ∫⁻ y, S2 y * hlMaximal μ hn y ∂μ) := by
          gcongr; exact lintegral_tsum_convMaj_mul_le μ hκ ha hmaj hnm
      _ ≤ B * (B * ((∫⁻ y, S2 y ^ q ∂μ) ^ (1 / q) *
            (∫⁻ y, hlMaximal μ hn y ^ q' ∂μ) ^ (1 / q'))) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqq' hS2m.aemeasurable
            (measurable_hlMaximal μ hn).aemeasurable
      _ ≤ B * (B * ((∫⁻ y, S2 y ^ q ∂μ) ^ (1 / q) *
            (CM * (∫⁻ x, T n x ^ q ∂μ) ^ (1 / q')))) := by gcongr
      _ = K₀ * (∫⁻ x, T n x ^ q ∂μ) ^ (1 / q') := by rw [hK₀]; ring
  -- removing the truncation
  have hlim : ∀ x, Tendsto (fun n => T n x ^ q) atTop (𝓝 (G x ^ q)) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hev : (fun n : ℕ => min (G x) n) =ᶠ[atTop] fun n => T n x := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ ball (0 : E) n := by
        rw [mem_ball_zero_iff]; exact hN.trans_le (by exact_mod_cast hn)
      simp only [hT, Set.indicator_of_mem hx]
    have h1 : Tendsto (fun n : ℕ => min (G x) n) atTop (𝓝 (G x)) := by
      simpa using (tendsto_const_nhds (x := G x)).min ENNReal.tendsto_nat_nhds_top
    exact (ENNReal.continuous_rpow_const.tendsto _).comp (h1.congr' hev)
  calc ∫⁻ x, G x ^ q ∂μ = ∫⁻ x, liminf (fun n => T n x ^ q) atTop ∂μ :=
        lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, T n x ^ q ∂μ) atTop :=
        lintegral_liminf_le fun n => (hTm n).pow_const q
    _ ≤ K₀ ^ q := liminf_le_of_frequently_le' (Frequently.of_forall hcore)
    _ = (B ^ 2 * CM) ^ q * ∫⁻ x, S2 x ^ q ∂μ := by
        rw [hK₀, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- The majorant of a convolution: `‖∫ K(x − y) f(y) dy‖ ≤ (|K| * |f|)(x)`. -/
lemma enorm_integral_conv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : E → ℝ) (f : E → F) (x : E) :
    ‖∫ y, K (x - y) • f y ∂μ‖ₑ ≤ convMaj μ (fun z => ‖K z‖ₑ) (fun y => ‖f y‖ₑ) x := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  unfold convMaj
  refine lintegral_congr fun y => ?_
  rw [eNorm_smul]

/-- **Lemma `lem:vec` for radial kernels**: if `|K_k| ≤ Ψ_k = ψ_k(|·|)` with `ψ_k` nonincreasing and
`∫ Ψ_k ≤ B` (e.g. `Ψ_k = C₀ Φ_{k,N}`, `N > m`), then for `s = 2q > 2`
`∫ (Σ_k (Ψ_k * a_k)²)^q ≤ (B² C_M)^q ∫ (Σ_k a_k²)^q` (Lemma `lem:maj`(1) supplies the majorant
hypothesis of `lintegral_sqFun_convMaj_le`). -/
theorem lintegral_sqFun_radial_le [Nontrivial E] {ι : Type*} [Countable ι] {ψ : ι → ℝ → ℝ}
    (hψ : ∀ k, AntitoneOn (ψ k) (Ici 0)) (hnn : ∀ k s, 0 ≤ s → 0 ≤ ψ k s)
    (hψm : ∀ k, Measurable (ψ k)) {B : ℝ≥0∞}
    (hB : ∀ k, ∫⁻ z, ENNReal.ofReal (ψ k ‖z‖) ∂μ ≤ B) {a : ι → E → ℝ≥0∞}
    (ha : ∀ k, Measurable (a k)) {q : ℝ} (hq : 1 < q) :
    ∫⁻ x, (∑' k, convMaj μ (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ q ∂μ ≤
      (B ^ 2 * hlMaximalConst (finrank ℝ E) (ENNReal.ofReal q.conjExponent)) ^ q *
        ∫⁻ x, (∑' k, a k x ^ 2) ^ q ∂μ := by
  refine lintegral_sqFun_convMaj_le μ (fun k => ENNReal.measurable_ofReal.comp
    ((hψm k).comp measurable_norm)) ha (fun k x => ?_) (fun k h hh y => ?_) hq
  · calc ∫⁻ y, ENNReal.ofReal (ψ k ‖x - y‖) ∂μ = ∫⁻ y, ENNReal.ofReal (ψ k ‖y - x‖) ∂μ :=
          lintegral_congr fun y => by rw [norm_sub_rev]
      _ = ∫⁻ z, ENNReal.ofReal (ψ k ‖z‖) ∂μ :=
          lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (ψ k ‖z‖)) x
      _ ≤ B := hB k
  · calc ∫⁻ x, ENNReal.ofReal (ψ k ‖x - y‖) * ‖h x‖ₑ ∂μ =
          ∫⁻ x, ENNReal.ofReal (ψ k ‖y - x‖) * ‖h x‖ₑ ∂μ :=
          lintegral_congr fun x => by rw [norm_sub_rev]
      _ ≤ _ := (lintegral_radial_mul_le_hlMaximal μ (hψ k) (hnn k) hh.aestronglyMeasurable
          y).trans (by gcongr; exact hB k)

end VectorConvolution

end VacuumTransport
