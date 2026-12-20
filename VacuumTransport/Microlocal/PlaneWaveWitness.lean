module

public import VacuumTransport.Microlocal.TwoVariationsM8
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# A nonzero oscillatory plane-wave witness for the gauge-free stress identity

On Minkowski space `(ℝ⁴, η)` with null covector `ξ₀ = (1, 1, 0, 0)` and transverse-traceless
polarization `E_TT = e₂ ⊗ e₂ − e₃ ⊗ e₃`, the perturbations

  `h_k(x) = (k + 1)⁻¹ χ(x) cos((k + 1)⟨ξ₀, x⟩) E_TT`,  `χ ∈ 𝓢(ℝ⁴)`,

give a `GaugeFreeData 4` (`planeWaveData χ`) whose Gérard matrix defect measure is computed
in closed form; with the concrete bump `χ = θ ∈ C_c^∞` (`pwBump`) every statement is nonvacuous.

## Main results

* `tendstoUniformly_pwH`, `tendsto_inner_dS_pwH`: `h_k → 0` uniformly and `∂h_k ⇀ 0` in `L²`.
* `tendsto_sf_dS_planeWave`, `tendsto_sf_lam_planeWave`: the microlocal limits
  `⟨∂_βh^Q_k, ψ σ(D) ∂_αh^{Q'}_k⟩ → e_Q e_{Q'} (ξ₀_αξ₀_β/4)(σ(ω₀) + σ(−ω₀)) ∫ ψ|χ|²`
  (modulation + Riemann–Lebesgue through the asymptotic two-mode decomposition `AsymEq`).
* `pw_MD_box`, `integral_mul_eq_of_boxTest`: the `Classical.choice` defect measure agrees with the
  explicit reference `pwRef = (½|χ|² dx) ⊗ (δ_{ω₀} + δ_{−ω₀})` on all box tests, hence on all
  bounded measurable tests (Radon–Nikodym comparison).
* `muPhys_planeWave`: **`μ_phys = ½ · pwRef`**, i.e. `dμ_phys = ¼|χ|² dx ⊗ (δ_{ω₀} + δ_{−ω₀})`,
  `ω₀ = ξ₀/|ξ₀|`; `muPhys_planeWave_univ`: total mass `½ ∫|χ|²`
  (`= ¼ · j_η · ⟨E_TT, E_TT⟩_η · ∫|χ|²` with `j_η = 1`, `⟨E_TT, E_TT⟩_η = 2`);
  `muPhys_planeWave_ne_zero`, `muPhys_planeWave_box` (evenness), `muPhys_planeWave_compl_cone`
  (support on the null cone), `planeWave_P_mul_D` (`P_η M = 0`; `Pform_xi0_ETT`).
* `planeWave_stress`: the exact null-dust stress `∫ ξ^aξ^b v_{ab} dμ_phys = ½ ∫ φ|χ|²` for
  `v = φ · 1`, equal to `∫ G^{ab}(η) v_{ab}` by `stress_identity`; nonnegative for `φ ≥ 0`
  (`planeWave_einstein_nonneg`).
* `planeWave_transport_of_null_invariant`: `∫ {q_η, a} dμ_phys = 0` for symbols constant along
  the null generators `±ω₀`; `planeWaveTransport` / `planeWaveTransport_vacuum`: a
  `GaugeFreeVacuumTransport 4` with `μ_phys ≠ 0` (trivial transport symbol `𝒜 = 0`).
* `exists_nontrivial_planeWave_defect`: the packaged existence statement.

## Caveat

`h_k` is compactly supported and not an exact vacuum perturbation, so transport of a general
symbol along the null bicharacteristics is not asserted; only null-invariant symbols (and the
trivial `𝒜 = 0` commutator package, `witnessExp`) are instantiated.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### Modulated bumps -/

section Asymptotics

/-- `‖b_k w‖ → 0` when the multipliers `b_k` are uniformly bounded and tend to `0` a.e.
(dominated convergence on `∫ |b_k|² |w|²`). -/
theorem tendsto_norm_mulOp_zero {b : ℕ → Rm m → ℂ} (hb : ∀ k, Bdd (b k)) {B : ℝ}
    (hB : ∀ k ξ, ‖b k ξ‖ ≤ B) (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun k => b k ξ) atTop (𝓝 0))
    (w : L2 m) : Tendsto (fun k => ‖mulOp (b k) w‖) atTop (𝓝 0) := by
  have e : ∀ k, ‖mulOp (b k) w‖ ^ 2 = ∫ ξ, ‖b k ξ‖ ^ 2 * ‖w ξ‖ ^ 2 := fun k => by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp (hb k).memLp w] with ξ hξ
    rw [hξ, norm_mul, mul_pow]
  have hw2 : Integrable (fun ξ => ‖w ξ‖ ^ 2) volume := by
    have := (Lp.memLp w).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
  have hsq : Tendsto (fun k => ‖mulOp (b k) w‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [e]
    have h0 : (0 : ℝ) = ∫ ξ, (0 : ℝ) * ‖w ξ‖ ^ 2 := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ξ => B ^ 2 * ‖w ξ‖ ^ 2) (fun k => ?_)
      (hw2.const_mul _) (fun k => Eventually.of_forall fun ξ => ?_) ?_
    · exact ((hb k).1.norm.pow 2).mul ((Lp.aestronglyMeasurable w).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hB k ξ
    · filter_upwards [hlim] with ξ hξ
      have := ((continuous_norm.tendsto 0).comp hξ).pow 2
      simp only [norm_zero, Function.comp_def] at this
      simpa using this.mul_const (‖w ξ‖ ^ 2)
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at this
  exact this

/-- The normalized shifts `(ξ + tξ₀)/|ξ + tξ₀|` tend to `ξ₀/|ξ₀|` as `t → ∞`. -/
theorem tendsto_normalize_shift {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) (ξ : Rm m) :
    (∀ᶠ t : ℝ in atTop, ξ + t • ξ₀ ≠ 0) ∧
      Tendsto (fun t : ℝ => ‖ξ + t • ξ₀‖⁻¹ • (ξ + t • ξ₀)) atTop (𝓝 (‖ξ₀‖⁻¹ • ξ₀)) := by
  have hv : Tendsto (fun t : ℝ => t⁻¹ • ξ + ξ₀) atTop (𝓝 ξ₀) := by
    have := ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).smul_const
      ξ).add_const ξ₀
    simpa only [zero_smul, zero_add] using this
  have hne : ∀ᶠ t : ℝ in atTop, t⁻¹ • ξ + ξ₀ ≠ 0 := hv.eventually_ne hξ₀
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hrw : ∀ t : ℝ, 0 < t → ξ + t • ξ₀ = t • (t⁻¹ • ξ + ξ₀) := fun t ht => by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  refine ⟨?_, ?_⟩
  · filter_upwards [hne, hpos] with t h1 h2
    rw [hrw t h2]
    exact smul_ne_zero h2.ne' h1
  · have hcont : ContinuousAt (fun v : Rm m => ‖v‖⁻¹ • v) ξ₀ :=
      ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hξ₀)).smul continuousAt_id
    refine (hcont.tendsto.comp hv).congr' ?_
    filter_upwards [hpos] with t ht
    simp only [Function.comp_apply]
    rw [hrw t ht, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv, mul_assoc,
      mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one]

/-- `σ((ξ + tξ₀)/|ξ + tξ₀|) → σ(ξ₀/|ξ₀|)`. -/
theorem tendsto_homExt_shift {σ : Rm m → ℂ} (hσ : Continuous σ) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0)
    (ξ : Rm m) :
    Tendsto (fun t : ℝ => homExt σ (ξ + t • ξ₀)) atTop (𝓝 (σ (‖ξ₀‖⁻¹ • ξ₀))) := by
  obtain ⟨hne, hlim⟩ := tendsto_normalize_shift hξ₀ ξ
  refine ((hσ.tendsto _).comp hlim).congr' ?_
  filter_upwards [hne] with t ht
  rw [Function.comp_apply, homExt_of_ne ht]

/-- **Modulation and homogeneous multipliers**: along frequencies `t_k ξ₀ → ∞`,
`σ(D)(e_{t_kξ₀} v) − σ(ξ₀/|ξ₀|) e_{t_kξ₀} v → 0` in `L²`. -/
theorem tendsto_fmult_modulated {σ : Rm m → ℂ} (hσ : Continuous σ) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (v : L2 m) :
    Tendsto (fun k => ‖fmult (homExt σ) (mulOp (ewave (t k • ξ₀)) v) -
      σ (‖ξ₀‖⁻¹ • ξ₀) • mulOp (ewave (t k • ξ₀)) v‖) atTop (𝓝 0) := by
  set c := σ (‖ξ₀‖⁻¹ • ξ₀)
  have hσb := bdd_homExt hσ
  set b : ℕ → Rm m → ℂ := fun k ξ => homExt σ (ξ + t k • ξ₀) - c with hbdef
  have hbound : ∀ k ξ, ‖b k ξ‖ ≤ 2 * supS σ := fun k ξ => by
    have h1 := norm_homExt_le hσ (ξ + t k • ξ₀)
    have h2 : ‖c‖ ≤ supS σ := norm_le_supS hσ (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ₀)])
    calc ‖b k ξ‖ ≤ ‖homExt σ (ξ + t k • ξ₀)‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ 2 * supS σ := by linarith
  have hbB : ∀ k, Bdd (b k) := fun k =>
    ⟨((measurable_homExt hσ).comp (measurable_add_const _)).aestronglyMeasurable.sub
      aestronglyMeasurable_const, 2 * supS σ, hbound k⟩
  have key : ∀ k, fmult (homExt σ) (mulOp (ewave (t k • ξ₀)) v) -
      c • mulOp (ewave (t k • ξ₀)) v = mulOp (ewave (t k • ξ₀)) (fmult (b k) v) := fun k => by
    have h1 := congrArg (fun T : L2 m →L[ℂ] L2 m => T v) (fmult_comp_mulOp_ewave hσb (t k • ξ₀))
    simp only [ContinuousLinearMap.comp_apply] at h1
    have hshift : Bdd fun ξ => homExt σ (ξ + t k • ξ₀) :=
      ⟨hσb.1.comp_measurePreserving (measurePreserving_add_right volume _), supS σ,
        fun ξ => norm_homExt_le hσ _⟩
    have h2 : fmult (b k) v = fmult (fun ξ => homExt σ (ξ + t k • ξ₀)) v - c • v := by
      rw [hbdef, fmult_sub hshift (Bdd.const c), fmult_const]
      rfl
    rw [h1, h2, map_sub, map_smul]
  have hlim : Tendsto (fun k => ‖fmult (b k) v‖) atTop (𝓝 0) := by
    have e : ∀ k, ‖fmult (b k) v‖ = ‖mulOp (b k) (FTL m v)‖ := fun k => by
      rw [fmult_apply, norm_FTiL]
    simp_rw [e]
    refine tendsto_norm_mulOp_zero hbB hbound (Eventually.of_forall fun ξ => ?_) _
    have := ((tendsto_homExt_shift hσ hξ₀ ξ).comp ht).sub_const c
    have h0 : σ (‖ξ₀‖⁻¹ • ξ₀) - c = 0 := sub_self c
    rw [h0] at this
    exact this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  rw [key]
  simpa using norm_mulOp_apply_le (bdd_ewave _) (fun x => (norm_ewave _ x).le) (fmult (b k) v)

/-- `ē_ζ e_{ζ'} = e_{ζ' − ζ}`. -/
lemma conj_ewave_mul (ζ ζ' x : Rm m) : conj (ewave ζ x) * ewave ζ' x = ewave (ζ' - ζ) x := by
  rw [ewave_eq_exp, ewave_eq_exp, ewave_eq_exp, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_right]
  push_cast
  ring

/-- `⟨e_ζ u, ψ e_{ζ'} v⟩ = ∫ e_{ζ'−ζ} ψ ū v`. -/
lemma inner_mulOp_ewave (ζ ζ' : Rm m) (u v : L2 m) {ψ : Rm m → ℂ} (hψ : Bdd ψ) :
    inner ℂ (mulOp (ewave ζ) u) (mulOp ψ (mulOp (ewave ζ') v)) =
      ∫ x, ewave (ζ' - ζ) x * (ψ x * (conj (u x) * v x)) := by
  rw [inner_mulOp_left (bdd_ewave ζ).memLp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hψ.memLp (mulOp (ewave ζ') v),
    coeFn_mulOp (bdd_ewave ζ').memLp v] with x h1 h2
  rw [h1, h2, ← conj_ewave_mul, map_mul]
  ring

/-- **Riemann–Lebesgue along a ray**: `∫ e_{t_k ζ} φ → 0` for integrable `φ`, `ζ ≠ 0`,
`|t_k| → ∞` (Mathlib's Riemann–Lebesgue lemma; trivially true if `φ ∉ L¹`). -/
theorem tendsto_integral_ewave (φ : Rm m → ℂ) {ζ : Rm m} (hζ : ζ ≠ 0)
    {t : ℕ → ℝ} (ht : Tendsto (fun k => |t k|) atTop atTop) :
    Tendsto (fun k => ∫ x, ewave (t k • ζ) x * φ x) atTop (𝓝 0) := by
  have hRL := tendsto_integral_exp_inner_smul_cocompact (V := Rm m) φ
  have hw : Tendsto (fun k => -(t k • ζ)) atTop (cocompact (Rm m)) := by
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_neg, norm_smul, Real.norm_eq_abs]
    exact ht.atTop_mul_const (norm_pos_iff.2 hζ)
  refine (hRL.comp hw).congr fun k => ?_
  simp only [Function.comp_apply, inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, ewave]

end Asymptotics

/-! ### Asymptotic equivalence in `L²` -/

section AsymEq

/-- `x_k ≈ y_k`: `‖x_k − y_k‖ → 0`. -/
def AsymEq (x y : ℕ → L2 m) : Prop := Tendsto (fun k => ‖x k - y k‖) atTop (𝓝 0)

namespace AsymEq

lemma of_eq {x y : ℕ → L2 m} (h : ∀ k, x k = y k) : AsymEq x y := by
  simp only [AsymEq, h, sub_self, norm_zero]; exact tendsto_const_nhds

lemma symm {x y : ℕ → L2 m} (h : AsymEq x y) : AsymEq y x := by
  simpa only [AsymEq, norm_sub_rev] using h

lemma trans {x y z : ℕ → L2 m} (h₁ : AsymEq x y) (h₂ : AsymEq y z) : AsymEq x z :=
  squeeze_zero (g := fun k => ‖x k - y k‖ + ‖y k - z k‖) (fun k => norm_nonneg _) (fun k => by
    rw [show x k - z k = (x k - y k) + (y k - z k) by abel]; exact norm_add_le _ _)
    (by simpa using h₁.add h₂)

lemma add {x y x' y' : ℕ → L2 m} (h₁ : AsymEq x y) (h₂ : AsymEq x' y') :
    AsymEq (fun k => x k + x' k) (fun k => y k + y' k) :=
  squeeze_zero (g := fun k => ‖x k - y k‖ + ‖x' k - y' k‖) (fun k => norm_nonneg _) (fun k => by
    rw [show x k + x' k - (y k + y' k) = (x k - y k) + (x' k - y' k) by abel]
    exact norm_add_le _ _) (by simpa using Filter.Tendsto.add h₁ h₂)

lemma sub {x y x' y' : ℕ → L2 m} (h₁ : AsymEq x y) (h₂ : AsymEq x' y') :
    AsymEq (fun k => x k - x' k) (fun k => y k - y' k) :=
  squeeze_zero (g := fun k => ‖x k - y k‖ + ‖x' k - y' k‖) (fun k => norm_nonneg _) (fun k => by
    rw [show x k - x' k - (y k - y' k) = (x k - y k) - (x' k - y' k) by abel]
    exact norm_sub_le _ _) (by simpa using Filter.Tendsto.add h₁ h₂)

lemma smul {x y : ℕ → L2 m} (h : AsymEq x y) (c : ℂ) :
    AsymEq (fun k => c • x k) (fun k => c • y k) := by
  have := h.const_mul ‖c‖
  simp only [mul_zero] at this
  refine this.congr fun k => ?_
  rw [← smul_sub, norm_smul]

lemma map {x y : ℕ → L2 m} (h : AsymEq x y) (T : L2 m →L[ℂ] L2 m) :
    AsymEq (fun k => T (x k)) (fun k => T (y k)) := by
  have := h.const_mul ‖T‖
  simp only [mul_zero] at this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) this
  rw [← map_sub]; exact T.le_opNorm _

lemma sum {ι : Type*} (s : Finset ι) {x y : ι → ℕ → L2 m} (h : ∀ i ∈ s, AsymEq (x i) (y i)) :
    AsymEq (fun k => ∑ i ∈ s, x i k) (fun k => ∑ i ∈ s, y i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_eq fun k => rfl
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine (of_eq fun k => ?_).trans (h1.trans (of_eq fun k => ?_))
    · exact Finset.sum_insert ha
    · exact (Finset.sum_insert ha).symm

lemma bounded {x y : ℕ → L2 m} (h : AsymEq x y) {C : ℝ} (hy : ∀ k, ‖y k‖ ≤ C) :
    ∃ C', ∀ k, ‖x k‖ ≤ C' := by
  obtain ⟨D, hD⟩ := h.bddAbove_range
  refine ⟨C + D, fun k => ?_⟩
  have h1 : ‖x k - y k‖ ≤ D := hD ⟨k, rfl⟩
  calc ‖x k‖ = ‖(x k - y k) + y k‖ := by rw [sub_add_cancel]
    _ ≤ ‖x k - y k‖ + ‖y k‖ := norm_add_le _ _
    _ ≤ C + D := by linarith [hy k]

end AsymEq

/-- `sf` is sesquilinear. -/
lemma sf_add_smul (a a' b b' : ℂ) (x x' y y' : L2 m) (ψ σ : Rm m → ℂ) :
    sf (a • x + a' • x') (b • y + b' • y') ψ σ = conj a * b * sf x y ψ σ +
      conj a * b' * sf x y' ψ σ + conj a' * b * sf x' y ψ σ + conj a' * b' * sf x' y' ψ σ := by
  simp only [sf, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  ring

/-- **Stability of `sf` under asymptotic equivalence** of bounded sequences. -/
theorem tendsto_sf_sub_of_asymEq {x x' y y' : ℕ → L2 m} (hx : AsymEq x x') (hy : AsymEq y y')
    {C : ℝ} (hx' : ∀ k, ‖x' k‖ ≤ C) (hy' : ∀ k, ‖y' k‖ ≤ C) {ψ : Rm m → ℂ} (hψ : Bdd ψ)
    {σ : Rm m → ℂ} (hσ : Continuous σ) :
    Tendsto (fun k => sf (x k) (y k) ψ σ - sf (x' k) (y' k) ψ σ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hψ.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set K := B * supS σ
  have hsplit : ∀ k, sf (x k) (y k) ψ σ - sf (x' k) (y' k) ψ σ =
      sf (x k - x' k) (y k) ψ σ + sf (x' k) (y k - y' k) ψ σ := fun k => by
    simp only [sf, map_sub, inner_sub_left, inner_sub_right]; ring
  have hyb : ∀ k, ‖y k‖ ≤ C + ‖y k - y' k‖ := fun k => by
    calc ‖y k‖ = ‖y' k + (y k - y' k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y' k‖ + ‖y k - y' k‖ := norm_add_le _ _
      _ ≤ C + ‖y k - y' k‖ := by linarith [hy' k]
  have hlim : Tendsto (fun k => ‖x k - x' k‖ * (C + ‖y k - y' k‖) * K +
      C * ‖y k - y' k‖ * K) atTop (𝓝 0) := by
    have := ((hx.mul (hy.const_add C)).mul_const K).add ((hy.const_mul C).mul_const K)
    simpa using this
  refine squeeze_zero_norm (fun k => ?_) hlim
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sf_le _ _ hψ hB0 hB hσ).trans ?_
    gcongr
    · exact mul_nonneg hB0 (supS_nonneg σ)
    · exact hyb k
  · refine (norm_sf_le _ _ hψ hB0 hB hσ).trans ?_
    gcongr
    · exact mul_nonneg hB0 (supS_nonneg σ)
    · exact hx' k

end AsymEq

/-! ### The two-mode defect computation -/

section TwoMode

/-- The modulated bump `e_ζ χ ∈ L²`. -/
def modBump (χ : 𝓢(Rm m, ℂ)) (ζ : Rm m) : L2 m := mulOp (ewave ζ) (χ.toLp 2)

lemma norm_modBump_le (χ : 𝓢(Rm m, ℂ)) (ζ : Rm m) :
    ‖modBump χ ζ‖ ≤ ‖(χ.toLp 2 : L2 m)‖ := by
  have := norm_mulOp_apply_le (bdd_ewave ζ) (fun x => (norm_ewave ζ x).le) (χ.toLp 2)
  rwa [one_mul] at this

/-- `⟨e_ζ χ, ψ e_{ζ'} χ⟩ = ∫ e_{ζ'−ζ} ψ |χ|²`. -/
lemma inner_modBump (χ : 𝓢(Rm m, ℂ)) (ζ ζ' : Rm m) {ψ : Rm m → ℂ} (hψ : Bdd ψ) :
    inner ℂ (modBump χ ζ) (mulOp ψ (modBump χ ζ')) =
      ∫ x, ewave (ζ' - ζ) x * (ψ x * ((‖χ x‖ ^ 2 : ℝ) : ℂ)) := by
  rw [modBump, modBump, inner_mulOp_ewave ζ ζ' _ _ hψ]
  refine integral_congr_ae ?_
  filter_upwards [χ.coeFn_toLp 2 (volume : Measure (Rm m))] with x hx
  rw [hx, Complex.conj_mul']
  push_cast; ring

/-- The weight `∫ ψ |χ|²`. -/
def bumpMass (χ : 𝓢(Rm m, ℂ)) (ψ : Rm m → ℂ) : ℂ := ∫ x, ψ x * ((‖χ x‖ ^ 2 : ℝ) : ℂ)

/-- **One pair of modes**: for signs `s' = ±1` and `s ∈ ℝ`,
`⟨e_{st_kξ₀}χ, ψ σ(D) e_{s't_kξ₀}χ⟩ → [s = s'] σ(s'ξ₀/|ξ₀|) ∫ ψ|χ|²`
(modulation for the multiplier, Riemann–Lebesgue for the cross terms). -/
theorem tendsto_sf_modBump {σ : Rm m → ℂ} (hσ : Continuous σ) {ψ : Rm m → ℂ} (hψ : Bdd ψ)
    {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (χ : 𝓢(Rm m, ℂ))
    (s : ℝ) {s' : ℝ} (hs' : s' = 1 ∨ s' = -1) :
    Tendsto (fun k => sf (modBump χ (t k • (s • ξ₀))) (modBump χ (t k • (s' • ξ₀))) ψ σ)
      atTop (𝓝 (if s = s' then σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) * bumpMass χ ψ else 0)) := by
  have hs'0 : s' ≠ 0 := by rcases hs' with rfl | rfl <;> norm_num
  have habs : |s'| = 1 := by rcases hs' with rfl | rfl <;> norm_num
  have hξ₁ : s' • ξ₀ ≠ 0 := smul_ne_zero hs'0 hξ₀
  have hc : ‖s' • ξ₀‖⁻¹ • (s' • ξ₀) = s' • (‖ξ₀‖⁻¹ • ξ₀) := by
    rw [norm_smul, Real.norm_eq_abs, habs, one_mul, smul_comm]
  obtain ⟨B, hB⟩ := hψ.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- the multiplier acts by the constant `σ(s'ω₀)` asymptotically
  have hF : Tendsto (fun k => ‖fmult (homExt σ) (modBump χ (t k • (s' • ξ₀))) -
      σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) • modBump χ (t k • (s' • ξ₀))‖) atTop (𝓝 0) := by
    have := tendsto_fmult_modulated hσ hξ₁ ht (χ.toLp 2)
    rw [hc] at this
    exact this
  have hsplit : ∀ k, sf (modBump χ (t k • (s • ξ₀))) (modBump χ (t k • (s' • ξ₀))) ψ σ =
      σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) * inner ℂ (modBump χ (t k • (s • ξ₀)))
        (mulOp ψ (modBump χ (t k • (s' • ξ₀)))) +
      inner ℂ (modBump χ (t k • (s • ξ₀))) (mulOp ψ (fmult (homExt σ)
        (modBump χ (t k • (s' • ξ₀))) - σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) •
          modBump χ (t k • (s' • ξ₀)))) := fun k => by
    simp only [sf, map_sub, map_smul, inner_sub_right, inner_smul_right]; ring
  have hrem : Tendsto (fun k => inner ℂ (modBump χ (t k • (s • ξ₀))) (mulOp ψ (fmult (homExt σ)
      (modBump χ (t k • (s' • ξ₀))) - σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) •
        modBump χ (t k • (s' • ξ₀))))) atTop (𝓝 0) := by
    have hl := hF.const_mul (‖(χ.toLp 2 : L2 m)‖ * B)
    simp only [mul_zero] at hl
    refine squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans ?_) hl
    refine (mul_le_mul (norm_modBump_le χ _) (norm_mulOp_apply_le hψ hB _) (norm_nonneg _)
      (norm_nonneg _)).trans_eq ?_
    ring
  have hmain : Tendsto (fun k => σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) * inner ℂ (modBump χ (t k • (s • ξ₀)))
      (mulOp ψ (modBump χ (t k • (s' • ξ₀))))) atTop
      (𝓝 (if s = s' then σ (s' • (‖ξ₀‖⁻¹ • ξ₀)) * bumpMass χ ψ else 0)) := by
    simp_rw [inner_modBump χ _ _ hψ]
    split_ifs with hss
    · subst hss
      simp only [sub_self, ewave, inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one,
        one_mul]
      exact tendsto_const_nhds
    · have e : ∀ k, t k • (s' • ξ₀) - t k • (s • ξ₀) = (t k * (s' - s)) • ξ₀ := fun k => by
        rw [smul_smul, smul_smul, ← sub_smul, mul_sub]
      simp_rw [e]
      have hts : Tendsto (fun k => |t k * (s' - s)|) atTop atTop := by
        have hd : 0 < |s' - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hss))
        simp only [abs_mul]
        exact (tendsto_abs_atTop_atTop.comp ht).atTop_mul_const hd
      have := (tendsto_integral_ewave (fun x => ψ x * ((‖χ x‖ ^ 2 : ℝ) : ℂ)) hξ₀ hts).const_mul
        (σ (s' • (‖ξ₀‖⁻¹ • ξ₀)))
      simpa only [mul_zero] using this
  have := hmain.add hrem
  rw [add_zero] at this
  refine (this.congr fun k => (hsplit k).symm).trans ?_
  split_ifs <;> exact le_rfl

/-- The two modes `B₊ = e_{t_kξ₀}χ`, `B₋ = e_{−t_kξ₀}χ`. -/
def modePlus (χ : 𝓢(Rm m, ℂ)) (t : ℕ → ℝ) (ξ₀ : Rm m) (k : ℕ) : L2 m := modBump χ (t k • ξ₀)

/-- `B₋ = e_{−t_kξ₀}χ`. -/
def modeMinus (χ : 𝓢(Rm m, ℂ)) (t : ℕ → ℝ) (ξ₀ : Rm m) (k : ℕ) : L2 m := modBump χ (t k • -ξ₀)

/-- **The two-mode limit**: for constants `a±, b±`,
`⟨ap B₊ + am B₋, ψ σ(D)(bp B₊ + bm B₋)⟩ → (conj(ap) bp σ(ω₀) + conj(am) bm σ(−ω₀)) ∫ ψ|χ|²`. -/
theorem tendsto_sf_twoMode {σ : Rm m → ℂ} (hσ : Continuous σ) {ψ : Rm m → ℂ} (hψ : Bdd ψ)
    {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (χ : 𝓢(Rm m, ℂ))
    (ap am bp bm : ℂ) :
    Tendsto (fun k => sf (ap • modePlus χ t ξ₀ k + am • modeMinus χ t ξ₀ k)
      (bp • modePlus χ t ξ₀ k + bm • modeMinus χ t ξ₀ k) ψ σ) atTop
      (𝓝 ((conj ap * bp * σ (‖ξ₀‖⁻¹ • ξ₀) + conj am * bm * σ (-(‖ξ₀‖⁻¹ • ξ₀))) *
        bumpMass χ ψ)) := by
  have hP : ∀ k, modePlus χ t ξ₀ k = modBump χ (t k • ((1 : ℝ) • ξ₀)) := fun k => by
    rw [one_smul]; rfl
  have hM : ∀ k, modeMinus χ t ξ₀ k = modBump χ (t k • ((-1 : ℝ) • ξ₀)) := fun k => by
    rw [neg_one_smul]; rfl
  have hpp := tendsto_sf_modBump hσ hψ hξ₀ ht χ 1 (Or.inl rfl) (s' := 1)
  have hpm := tendsto_sf_modBump hσ hψ hξ₀ ht χ 1 (Or.inr rfl) (s' := -1)
  have hmp := tendsto_sf_modBump hσ hψ hξ₀ ht χ (-1) (Or.inl rfl) (s' := 1)
  have hmm := tendsto_sf_modBump hσ hψ hξ₀ ht χ (-1) (Or.inr rfl) (s' := -1)
  norm_num at hpp hpm hmp hmm
  have := (((hpp.const_mul (conj ap * bp)).add (hpm.const_mul (conj ap * bm))).add
    (hmp.const_mul (conj am * bp))).add (hmm.const_mul (conj am * bm))
  refine (this.congr fun k => ?_).trans (le_of_eq ?_)
  · rw [sf_add_smul, hP, hM]; norm_num
  · congr 1; ring

end TwoMode

/-! ### The cosine wave packet and its derivatives -/

section CosWave

open SchwartzMap

variable [NeZero m]

lemma toLp_smul_schwartz (c : ℂ) (f : 𝓢(Rm m, ℂ)) :
    (c • f).toLp 2 volume = c • (f.toLp 2 volume : L2 m) := by
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (μ := volume), map_smul, SchwartzMap.toLpCLM_apply]

lemma toLp_add_schwartz (f g : 𝓢(Rm m, ℂ)) :
    (f + g).toLp 2 volume = (f.toLp 2 volume : L2 m) + g.toLp 2 volume := by
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (μ := volume), map_add, SchwartzMap.toLpCLM_apply,
    SchwartzMap.toLpCLM_apply]

lemma dS_smul (c : ℂ) (f : 𝓢(Rm m, ℂ)) (α : Fin m) : dS (c • f) α = c • dS f α :=
  LineDeriv.lineDerivOp_smul _ c f

lemma dS_add (f g : 𝓢(Rm m, ℂ)) (α : Fin m) : dS (f + g) α = dS f α + dS g α :=
  LineDeriv.lineDerivOp_add _ f g

lemma lam_smul (c : ℂ) (f : 𝓢(Rm m, ℂ)) : lam (c • f) = c • lam f := by
  simp only [lam, dS_smul, toLp_smul_schwartz, map_smul, Finset.smul_sum]

lemma modBump_eq_toLp (χ : 𝓢(Rm m, ℂ)) (ζ : Rm m) :
    modBump χ ζ = (smulLeftCLM ℂ (ewave ζ) χ).toLp 2 := mulOp_ewave_toLp ζ χ

/-- **Leibniz for a modulated bump**: `∂_α(e_ζ χ) = 2πi ζ_α e_ζ χ + e_ζ ∂_αχ`, by comparing
Fourier transforms (`𝓕(e_ζ χ) = (𝓕χ)(· − ζ)`). -/
lemma dS_smulLeft_ewave (χ : 𝓢(Rm m, ℂ)) (ζ : Rm m) (α : Fin m) :
    dS (smulLeftCLM ℂ (ewave ζ) χ) α =
      (2 * Real.pi * Complex.I * (ζ α : ℂ)) • smulLeftCLM ℂ (ewave ζ) χ +
        smulLeftCLM ℂ (ewave ζ) (dS χ α) := by
  have h : 𝓕 (dS (smulLeftCLM ℂ (ewave ζ) χ) α) = 𝓕 ((2 * Real.pi * Complex.I * (ζ α : ℂ)) •
      smulLeftCLM ℂ (ewave ζ) χ + smulLeftCLM ℂ (ewave ζ) (dS χ α)) := by
    ext ξ
    rw [FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply, fourier_dS,
      fourier_smulLeft_ewave, fourier_smulLeft_ewave, fourier_dS,
      smul_eq_mul, PiLp.sub_apply]
    push_cast
    ring
  have := congrArg (fun f : 𝓢(Rm m, ℂ) => 𝓕⁻ f) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using this

/-- **The cosine wave packet** `χ cos(2π⟨x, ζ⟩) = ½(e_ζ + e_{−ζ}) χ`. -/
def cosWave (χ : 𝓢(Rm m, ℂ)) (ζ : Rm m) : 𝓢(Rm m, ℂ) :=
  (1 / 2 : ℂ) • (smulLeftCLM ℂ (ewave ζ) χ + smulLeftCLM ℂ (ewave (-ζ)) χ)

lemma cosWave_apply (χ : 𝓢(Rm m, ℂ)) (ζ x : Rm m) :
    cosWave χ ζ x = (Real.cos (2 * Real.pi * inner ℝ x ζ) : ℂ) * χ x := by
  simp only [cosWave, smul_apply, add_apply,
    smulLeftCLM_apply_apply (hasTemperateGrowth_ewave _), smul_eq_mul, ewave_eq_exp,
    inner_neg_right, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- The derivative of the wave packet, exactly:
`∂_α(χ cos) = πiζ_α (e_ζχ − e_{−ζ}χ) + ½(e_ζ∂_αχ + e_{−ζ}∂_αχ)` in `L²`. -/
lemma toLp_dS_cosWave (χ : 𝓢(Rm m, ℂ)) (ζ : Rm m) (α : Fin m) :
    (dS (cosWave χ ζ) α).toLp 2 volume =
      (Real.pi * Complex.I * (ζ α : ℂ)) • (modBump χ ζ - modBump χ (-ζ)) +
        (1 / 2 : ℂ) • (modBump (dS χ α) ζ + modBump (dS χ α) (-ζ)) := by
  rw [cosWave, dS_smul, dS_add, dS_smulLeft_ewave, dS_smulLeft_ewave, modBump_eq_toLp,
    modBump_eq_toLp, modBump_eq_toLp, modBump_eq_toLp]
  simp only [toLp_smul_schwartz, toLp_add_schwartz, PiLp.neg_apply, Complex.ofReal_neg]
  module


/-- The exact remainder of the derivative asymptotics. -/
lemma cosWave_rem (χ : 𝓢(Rm m, ℂ)) (ξ₀ : Rm m) {t sc : ℕ → ℝ}
    (hts : ∀ k, 2 * Real.pi * t k * sc k = 1) (α : Fin m) (k : ℕ) :
    (sc k : ℂ) • (dS (cosWave χ (t k • ξ₀)) α).toLp 2 volume -
      ((Complex.I * (ξ₀ α : ℂ) / 2) • modePlus χ t ξ₀ k +
        (-(Complex.I * (ξ₀ α : ℂ) / 2)) • modeMinus χ t ξ₀ k) =
      ((sc k : ℂ) / 2) • (modBump (dS χ α) (t k • ξ₀) + modBump (dS χ α) (-(t k • ξ₀))) := by
  have hk : (sc k : ℂ) * (Real.pi * Complex.I * ((t k • ξ₀) α : ℂ)) =
      Complex.I * (ξ₀ α : ℂ) / 2 := by
    have h1 : ((2 * Real.pi * t k * sc k : ℝ) : ℂ) = 1 := by rw [hts k]; simp
    have h2 : ((t k • ξ₀) α : ℂ) = (t k : ℂ) * (ξ₀ α : ℂ) := by
      rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [h2]
    push_cast at h1
    linear_combination (Complex.I * (ξ₀ α : ℂ) / 2) * h1
  rw [toLp_dS_cosWave, modePlus, modeMinus, smul_neg, smul_add, smul_smul, smul_smul, hk,
    smul_sub, smul_add]
  set P := modBump χ (t k • ξ₀)
  set M := modBump χ (-(t k • ξ₀))
  set u := modBump (dS χ α) (t k • ξ₀)
  set v := modBump (dS χ α) (-(t k • ξ₀))
  have : (sc k : ℂ) * (1 / 2) = (sc k : ℂ) / 2 := by ring
  rw [this, smul_add, neg_smul]
  abel

/-- **Derivative asymptotics**: with `ζ_k = t_k ξ₀`, `2π t_k s_k = 1` and `s_k → 0`,
`s_k ∂_α(χ cos(2π⟨x, ζ_k⟩)) ≈ (iξ₀_α/2) B₊ − (iξ₀_α/2) B₋`. -/
theorem asymEq_dS_cosWave (χ : 𝓢(Rm m, ℂ)) (ξ₀ : Rm m) {t sc : ℕ → ℝ}
    (hts : ∀ k, 2 * Real.pi * t k * sc k = 1) (hs : Tendsto sc atTop (𝓝 0)) (α : Fin m) :
    AsymEq (fun k => (sc k : ℂ) • (dS (cosWave χ (t k • ξ₀)) α).toLp 2 volume)
      (fun k => (Complex.I * (ξ₀ α : ℂ) / 2) • modePlus χ t ξ₀ k +
        (-(Complex.I * (ξ₀ α : ℂ) / 2)) • modeMinus χ t ξ₀ k) := by
  have hrem := cosWave_rem χ ξ₀ hts α
  have hb : ∀ k, ‖((sc k : ℂ) / 2) • (modBump (dS χ α) (t k • ξ₀) +
      modBump (dS χ α) (-(t k • ξ₀)))‖ ≤ |sc k| * ‖((dS χ α).toLp 2 : L2 m)‖ := fun k => by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have := norm_add_le (modBump (dS χ α) (t k • ξ₀)) (modBump (dS χ α) (-(t k • ξ₀)))
    have h1 := norm_modBump_le (dS χ α) (t k • ξ₀)
    have h2 := norm_modBump_le (dS χ α) (-(t k • ξ₀))
    have : ‖modBump (dS χ α) (t k • ξ₀) + modBump (dS χ α) (-(t k • ξ₀))‖ ≤
        2 * ‖((dS χ α).toLp 2 : L2 m)‖ := by linarith
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ |sc k| / 2)
    linarith
  have hl : Tendsto (fun k => |sc k| * ‖((dS χ α).toLp 2 : L2 m)‖) atTop (𝓝 0) := by
    have := (hs.abs).mul_const ‖((dS χ α).toLp 2 : L2 m)‖
    simpa using this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hl
  rw [hrem]
  exact hb k

/-- `Σ_α ξ₀_α (ξ₀_α/|ξ₀|) = |ξ₀|`. -/
lemma sum_mul_normalize (ξ₀ : Rm m) :
    ∑ α, (ξ₀ α : ℂ) * (((‖ξ₀‖⁻¹ • ξ₀) α : ℝ) : ℂ) = (‖ξ₀‖ : ℂ) := by
  rcases eq_or_ne ξ₀ 0 with rfl | hξ
  · simp
  have hn : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hsum : ∑ α, ξ₀ α * ξ₀ α = ‖ξ₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq]
  have : ∑ α, ξ₀ α * (‖ξ₀‖⁻¹ * ξ₀ α) = ‖ξ₀‖ := by
    simp_rw [mul_left_comm _ ‖ξ₀‖⁻¹, ← Finset.mul_sum, hsum]
    field_simp
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact_mod_cast this

/-- **`Λ` asymptotics**: `s_k Λ(χ cos(2π⟨x, ζ_k⟩)) ≈ (|ξ₀|/2)(B₊ + B₋)`. -/
theorem asymEq_lam_cosWave (χ : 𝓢(Rm m, ℂ)) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) {t sc : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hts : ∀ k, 2 * Real.pi * t k * sc k = 1)
    (hs : Tendsto sc atTop (𝓝 0)) :
    AsymEq (fun k => (sc k : ℂ) • lam (cosWave χ (t k • ξ₀)))
      (fun k => ((‖ξ₀‖ : ℂ) / 2) • modePlus χ t ξ₀ k + ((‖ξ₀‖ : ℂ) / 2) • modeMinus χ t ξ₀ k) := by
  have hRc : ∀ α, Continuous fun ω : Rm m => conj (rzS α ω) := fun α =>
    Complex.continuous_conj.comp (continuous_rzS α)
  -- step 1: exact
  have e1 : ∀ k, (sc k : ℂ) • lam (cosWave χ (t k • ξ₀)) =
      ∑ α, fmult (homExt fun ω => conj (rzS α ω)) ((sc k : ℂ) • (dS (cosWave χ (t k • ξ₀)) α).toLp 2 volume) := fun k => by
    simp only [lam, Finset.smul_sum, map_smul]
  -- step 2: derivative asymptotics through the bounded `R α`
  have h2 : AsymEq (fun k => ∑ α, fmult (homExt fun ω => conj (rzS α ω)) ((sc k : ℂ) • (dS (cosWave χ (t k • ξ₀)) α).toLp 2 volume))
      (fun k => ∑ α, ((Complex.I * (ξ₀ α : ℂ) / 2) • fmult (homExt fun ω => conj (rzS α ω)) (modePlus χ t ξ₀ k) +
        (-(Complex.I * (ξ₀ α : ℂ) / 2)) • fmult (homExt fun ω => conj (rzS α ω)) (modeMinus χ t ξ₀ k))) :=
    AsymEq.sum _ fun α _ => ((asymEq_dS_cosWave χ ξ₀ hts hs α).map (fmult (homExt fun ω => conj (rzS α ω)))).trans
      (AsymEq.of_eq fun k => by simp only [map_add, map_smul])
  -- step 3: the multipliers act by their values at `±ω₀`
  have hP : ∀ α, AsymEq (fun k => fmult (homExt fun ω => conj (rzS α ω)) (modePlus χ t ξ₀ k))
      (fun k => conj (rzS α (‖ξ₀‖⁻¹ • ξ₀)) • modePlus χ t ξ₀ k) := fun α => by
    unfold AsymEq modePlus modBump
    have := tendsto_fmult_modulated (σ := fun ω => conj (rzS α ω)) (hRc α) hξ₀ ht (χ.toLp 2)
    exact this
  have hM : ∀ α, AsymEq (fun k => fmult (homExt fun ω => conj (rzS α ω)) (modeMinus χ t ξ₀ k))
      (fun k => conj (rzS α (-(‖ξ₀‖⁻¹ • ξ₀))) • modeMinus χ t ξ₀ k) := fun α => by
    unfold AsymEq modeMinus modBump
    have := tendsto_fmult_modulated (σ := fun ω => conj (rzS α ω)) (hRc α) (neg_ne_zero.2 hξ₀)
      ht (χ.toLp 2)
    simpa only [norm_neg, smul_neg] using this
  have h3 : AsymEq (fun k => ∑ α, ((Complex.I * (ξ₀ α : ℂ) / 2) • fmult (homExt fun ω => conj (rzS α ω)) (modePlus χ t ξ₀ k) +
        (-(Complex.I * (ξ₀ α : ℂ) / 2)) • fmult (homExt fun ω => conj (rzS α ω)) (modeMinus χ t ξ₀ k)))
      (fun k => ∑ α, ((Complex.I * (ξ₀ α : ℂ) / 2) • (conj (rzS α (‖ξ₀‖⁻¹ • ξ₀)) • modePlus χ t ξ₀ k) +
        (-(Complex.I * (ξ₀ α : ℂ) / 2)) • (conj (rzS α (-(‖ξ₀‖⁻¹ • ξ₀))) • modeMinus χ t ξ₀ k))) :=
    AsymEq.sum _ fun α _ => ((hP α).smul _).add ((hM α).smul _)
  -- step 4: the coefficients
  have hcoef : ∀ k, ∑ α, ((Complex.I * (ξ₀ α : ℂ) / 2) • (conj (rzS α (‖ξ₀‖⁻¹ • ξ₀)) • modePlus χ t ξ₀ k) +
        (-(Complex.I * (ξ₀ α : ℂ) / 2)) • (conj (rzS α (-(‖ξ₀‖⁻¹ • ξ₀))) • modeMinus χ t ξ₀ k)) =
      ((‖ξ₀‖ : ℂ) / 2) • modePlus χ t ξ₀ k + ((‖ξ₀‖ : ℂ) / 2) • modeMinus χ t ξ₀ k := fun k => by
    simp only [smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    have c1 : ∑ α, Complex.I * (ξ₀ α : ℂ) / 2 * conj (rzS α (‖ξ₀‖⁻¹ • ξ₀)) = (‖ξ₀‖ : ℂ) / 2 := by
      simp only [rzS, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← sum_mul_normalize ξ₀, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      linear_combination (-(ξ₀ α : ℂ) * (((‖ξ₀‖⁻¹ • ξ₀) α : ℝ) : ℂ) / 2) * Complex.I_sq
    have c2 : ∑ α, -(Complex.I * (ξ₀ α : ℂ) / 2) * conj (rzS α (-(‖ξ₀‖⁻¹ • ξ₀))) = (‖ξ₀‖ : ℂ) / 2 := by
      simp only [rzS, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, PiLp.neg_apply,
        Complex.ofReal_neg]
      rw [← sum_mul_normalize ξ₀, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      linear_combination (-(ξ₀ α : ℂ) * (((‖ξ₀‖⁻¹ • ξ₀) α : ℝ) : ℂ) / 2) * Complex.I_sq
    rw [c1, c2]
  exact (AsymEq.of_eq e1).trans (h2.trans (h3.trans (AsymEq.of_eq hcoef)))

end CosWave

/-! ### The plane-wave sequence -/

section PlaneWave

variable [NeZero m]

/-- The frequency scale `t_k = (k + 1)/(2π)`. -/
def tk (k : ℕ) : ℝ := ((k : ℝ) + 1) / (2 * Real.pi)

/-- The amplitude `s_k = (k + 1)⁻¹`. -/
def sk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma tk_mul_sk (k : ℕ) : 2 * Real.pi * tk k * sk k = 1 := by
  unfold tk sk
  field_simp

lemma tendsto_tk : Tendsto tk atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
    (by positivity)

lemma tendsto_sk : Tendsto sk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The plane-wave sequence** `h_k^P(x) = (k + 1)⁻¹ e_P χ(x) cos((k + 1)⟨ξ₀, x⟩)` with
polarization coefficients `e : FI m → ℝ`. -/
def planeWave (χ : 𝓢(Rm m, ℂ)) (ξ₀ : Rm m) (e : FI m → ℝ) (k : ℕ) (P : FI m) :
    𝓢(Rm m, ℂ) :=
  ((e P : ℂ) * (sk k : ℂ)) • cosWave χ (tk k • ξ₀)

lemma planeWave_apply (χ : 𝓢(Rm m, ℂ)) (ξ₀ : Rm m) (e : FI m → ℝ) (k : ℕ) (P : FI m)
    (x : Rm m) : planeWave χ ξ₀ e k P x =
      (((k : ℝ) + 1)⁻¹ * e P * Real.cos (((k : ℝ) + 1) * inner ℝ x ξ₀) : ℝ) * χ x := by
  rw [planeWave, smul_apply, smul_eq_mul, cosWave_apply, inner_smul_right]
  have : 2 * Real.pi * (tk k * inner ℝ x ξ₀) = ((k : ℝ) + 1) * inner ℝ x ξ₀ := by
    unfold tk; field_simp
  rw [this, sk]
  push_cast
  ring

/-- The bound `‖a B₊ + b B₋‖ ≤ (|a| + |b|) ‖χ‖₂`. -/
lemma norm_twoMode_le (χ : 𝓢(Rm m, ℂ)) (t : ℕ → ℝ) (ξ₀ : Rm m) (a b : ℂ) (k : ℕ) :
    ‖a • modePlus χ t ξ₀ k + b • modeMinus χ t ξ₀ k‖ ≤ (‖a‖ + ‖b‖) * ‖(χ.toLp 2 : L2 m)‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_modBump_le χ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_modBump_le χ _) (norm_nonneg _))

/-- **Limits through two-mode approximants.** -/
theorem tendsto_sf_of_asymEq_twoMode {σ : Rm m → ℂ} (hσ : Continuous σ) {ψ : Rm m → ℂ}
    (hψ : Bdd ψ) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (χ : 𝓢(Rm m, ℂ)) {x y : ℕ → L2 m} {ap am bp bm : ℂ}
    (hx : AsymEq x fun k => ap • modePlus χ t ξ₀ k + am • modeMinus χ t ξ₀ k)
    (hy : AsymEq y fun k => bp • modePlus χ t ξ₀ k + bm • modeMinus χ t ξ₀ k) :
    Tendsto (fun k => sf (x k) (y k) ψ σ) atTop
      (𝓝 ((conj ap * bp * σ (‖ξ₀‖⁻¹ • ξ₀) + conj am * bm * σ (-(‖ξ₀‖⁻¹ • ξ₀))) *
        bumpMass χ ψ)) := by
  set C := (‖ap‖ + ‖am‖ + ‖bp‖ + ‖bm‖) * ‖(χ.toLp 2 : L2 m)‖
  have hC1 : ∀ k, ‖ap • modePlus χ t ξ₀ k + am • modeMinus χ t ξ₀ k‖ ≤ C := fun k =>
    (norm_twoMode_le χ t ξ₀ ap am k).trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg bp, norm_nonneg bm]) (norm_nonneg _))
  have hC2 : ∀ k, ‖bp • modePlus χ t ξ₀ k + bm • modeMinus χ t ξ₀ k‖ ≤ C := fun k =>
    (norm_twoMode_le χ t ξ₀ bp bm k).trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg ap, norm_nonneg am]) (norm_nonneg _))
  have h1 := tendsto_sf_sub_of_asymEq hx hy hC1 hC2 hψ hσ
  have h2 := tendsto_sf_twoMode hσ hψ hξ₀ ht χ ap am bp bm
  have := h1.add h2
  simp only [zero_add, sub_add_cancel] at this
  exact this

/-- `∂_β h^P_k ≈ e_P (iξ₀_β/2)(B₊ − B₋)`. -/
theorem asymEq_dS_planeWave (χ : 𝓢(Rm m, ℂ)) (ξ₀ : Rm m) (e : FI m → ℝ) (P : FI m)
    (β : Fin m) :
    AsymEq (fun k => (dS (planeWave χ ξ₀ e k P) β).toLp 2 volume)
      (fun k => ((e P : ℂ) * (Complex.I * (ξ₀ β : ℂ) / 2)) • modePlus χ tk ξ₀ k +
        (-((e P : ℂ) * (Complex.I * (ξ₀ β : ℂ) / 2))) • modeMinus χ tk ξ₀ k) := by
  have h := (asymEq_dS_cosWave χ ξ₀ tk_mul_sk tendsto_sk β).smul (e P : ℂ)
  refine (AsymEq.of_eq fun k => ?_).trans (h.trans (AsymEq.of_eq fun k => ?_))
  · rw [planeWave, dS_smul, toLp_smul_schwartz, smul_smul]
  · simp only [smul_add, smul_smul, mul_neg]

/-- `Λ h^P_k ≈ e_P (|ξ₀|/2)(B₊ + B₋)`. -/
theorem asymEq_lam_planeWave (χ : 𝓢(Rm m, ℂ)) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) (e : FI m → ℝ)
    (P : FI m) :
    AsymEq (fun k => lam (planeWave χ ξ₀ e k P))
      (fun k => ((e P : ℂ) * ((‖ξ₀‖ : ℂ) / 2)) • modePlus χ tk ξ₀ k +
        ((e P : ℂ) * ((‖ξ₀‖ : ℂ) / 2)) • modeMinus χ tk ξ₀ k) := by
  have h := (asymEq_lam_cosWave χ hξ₀ tendsto_tk tk_mul_sk tendsto_sk).smul (e P : ℂ)
  refine (AsymEq.of_eq fun k => ?_).trans (h.trans (AsymEq.of_eq fun k => ?_))
  · rw [planeWave, lam_smul, smul_smul]
  · simp only [smul_add, smul_smul]

/-- **`sf` limit for the derivatives**:
`⟨∂_βh^Q_k, ψ σ(D) ∂_αh^{Q'}_k⟩ → e_Q e_{Q'} (ξ₀_αξ₀_β/4)(σ(ω₀) + σ(−ω₀)) ∫ ψ|χ|²`. -/
theorem tendsto_sf_dS_planeWave {σ : Rm m → ℂ} (hσ : Continuous σ) {ψ : Rm m → ℂ}
    (hψ : Bdd ψ) (χ : 𝓢(Rm m, ℂ)) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) (e : FI m → ℝ)
    (Q Q' : FI m) (α β : Fin m) :
    Tendsto (fun k => sf ((dS (planeWave χ ξ₀ e k Q) β).toLp 2)
      ((dS (planeWave χ ξ₀ e k Q') α).toLp 2) ψ σ) atTop
      (𝓝 (((e Q * e Q' * (ξ₀ α * ξ₀ β) / 4 : ℝ) : ℂ) *
        (σ (‖ξ₀‖⁻¹ • ξ₀) + σ (-(‖ξ₀‖⁻¹ • ξ₀))) * bumpMass χ ψ)) := by
  refine (tendsto_sf_of_asymEq_twoMode hσ hψ hξ₀ tendsto_tk χ
    (asymEq_dS_planeWave χ ξ₀ e Q β) (asymEq_dS_planeWave χ ξ₀ e Q' α)).trans (le_of_eq ?_)
  congr 1
  simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  linear_combination (-((e Q : ℂ) * e Q' * ξ₀ β * ξ₀ α / 4 *
    (σ (‖ξ₀‖⁻¹ • ξ₀) + σ (-(‖ξ₀‖⁻¹ • ξ₀))) * bumpMass χ ψ)) * Complex.I_sq

/-- **`sf` limit for `Λh`**:
`⟨Λh^P_k, ψ σ(D) Λh^Q_k⟩ → e_P e_Q (|ξ₀|²/4)(σ(ω₀) + σ(−ω₀)) ∫ ψ|χ|²`. -/
theorem tendsto_sf_lam_planeWave {σ : Rm m → ℂ} (hσ : Continuous σ) {ψ : Rm m → ℂ}
    (hψ : Bdd ψ) (χ : 𝓢(Rm m, ℂ)) {ξ₀ : Rm m} (hξ₀ : ξ₀ ≠ 0) (e : FI m → ℝ) (P Q : FI m) :
    Tendsto (fun k => sf (lam (planeWave χ ξ₀ e k P)) (lam (planeWave χ ξ₀ e k Q)) ψ σ) atTop
      (𝓝 (((e P * e Q * ‖ξ₀‖ ^ 2 / 4 : ℝ) : ℂ) *
        (σ (‖ξ₀‖⁻¹ • ξ₀) + σ (-(‖ξ₀‖⁻¹ • ξ₀))) * bumpMass χ ψ)) := by
  refine (tendsto_sf_of_asymEq_twoMode hσ hψ hξ₀ tendsto_tk χ
    (asymEq_lam_planeWave χ hξ₀ e P) (asymEq_lam_planeWave χ hξ₀ e Q)).trans (le_of_eq ?_)
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

end PlaneWave

/-! ### Box tests determine the matrix measure -/

section Uniqueness

variable [NeZero m]

/-- **Box tests determine the complex measure `G dτ`**: if `G dτ` and `G' dτ'` agree on all box
tests, then `∫ F G dτ = ∫ F G' dτ'` for every `F`: the Radon–Nikodym densities with respect to
`τ + τ'` satisfy `(dτ/dρ) G = (dτ'/dρ) G'` `ρ`-a.e. -/
theorem integral_mul_eq_of_boxTest {τ τ' : Measure (Xs m)} [IsFiniteMeasure τ]
    [IsFiniteMeasure τ'] {G G' : Xs m → ℂ} (hGm : Measurable G) (hG'm : Measurable G')
    (hG : Integrable G τ) (hG' : Integrable G' τ')
    (h : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ →
      ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ = ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G' z ∂τ')
    (F : Xs m → ℂ) : ∫ z, F z * G z ∂τ = ∫ z, F z * G' z ∂τ' := by
  have h1 : τ ≪ τ + τ' := Measure.AbsolutelyContinuous.rfl.add_right τ'
  have h2 : τ' ≪ τ + τ' := Measure.AbsolutelyContinuous.rfl.add_right' τ
  have key : ∀ f : Xs m → ℂ, ∫ z, f z ∂τ =
      ∫ z, (((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * f z ∂(τ + τ') := fun f => by
    rw [← integral_rnDeriv_smul h1]
    simp only [Complex.real_smul]
  have key' : ∀ f : Xs m → ℂ, ∫ z, f z ∂τ' =
      ∫ z, (((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * f z ∂(τ + τ') := fun f => by
    rw [← integral_rnDeriv_smul h2]
    simp only [Complex.real_smul]
  have hRG : Integrable (fun z => (((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G z) (τ + τ') := by
    have := (integrable_rnDeriv_smul_iff h1).2 hG
    simpa only [Complex.real_smul] using this
  have hRG' : Integrable (fun z => (((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G' z)
      (τ + τ') := by
    have := (integrable_rnDeriv_smul_iff h2).2 hG'
    simpa only [Complex.real_smul] using this
  set K : Xs m → ℂ := fun z => (((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G z -
    (((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G' z with hK
  have hKm : Measurable K :=
    ((Complex.measurable_ofReal.comp (Measure.measurable_rnDeriv τ _).ennreal_toReal).mul hGm).sub
      ((Complex.measurable_ofReal.comp (Measure.measurable_rnDeriv τ' _).ennreal_toReal).mul hG'm)
  have hK0 : K =ᵐ[τ + τ'] 0 := by
    refine ae_eq_zero_of_boxTest hKm (hRG.sub hRG') fun ψ σ hψσ => ?_
    have hb : ∀ {g : Xs m → ℂ}, Integrable g (τ + τ') →
        Integrable (fun z => ((ψ z.1 * σ z.2 : ℝ) : ℂ) * g z) (τ + τ') := fun hg =>
      hg.bdd_mul (c := 1) (measurable_boxTest hψσ).complex_ofReal.aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (boxTest_nonneg hψσ z)]
          exact boxTest_le_one hψσ z)
    have e : ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * K z ∂(τ + τ') =
        ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * ((((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G z)
          ∂(τ + τ') -
        ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * ((((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G' z)
          ∂(τ + τ') := by
      rw [← integral_sub (hb hRG) (hb hRG')]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hK]; ring
    rw [e]
    have e1 := key fun z => ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z
    have e2 := key' fun z => ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G' z
    rw [show (∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * ((((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G z)
        ∂(τ + τ')) = ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ by
          rw [e1]; refine integral_congr_ae (Eventually.of_forall fun z => ?_); ring,
      show (∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * ((((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G' z)
        ∂(τ + τ')) = ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G' z ∂τ' by
          rw [e2]; refine integral_congr_ae (Eventually.of_forall fun z => ?_); ring,
      h ψ σ hψσ, sub_self]
  rw [key, key']
  refine integral_congr_ae ?_
  filter_upwards [hK0] with z hz
  have : (((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G z =
      (((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G' z := sub_eq_zero.1 hz
  calc (((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * (F z * G z)
      = F z * ((((τ.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G z) := by ring
    _ = F z * ((((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * G' z) := by rw [this]
    _ = (((τ'.rnDeriv (τ + τ') z).toReal : ℝ) : ℂ) * (F z * G' z) := by ring

end Uniqueness

/-! ### Minkowski algebra: a null direction and a transverse-traceless polarization -/

section Minkowski

/-- The null covector `ξ₀ = (1, 1, 0, 0)`. -/
def xi0 : Rm 4 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

lemma xi0_apply (a : Fin 4) : xi0 a = if a = 0 ∨ a = 1 then 1 else 0 := by
  fin_cases a <;> simp [xi0]

lemma xi0_ne_zero : xi0 ≠ 0 := fun h => by
  have := xi0_apply 0
  rw [h] at this
  simp at this

lemma norm_xi0_sq : ‖xi0‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_four]
  simp only [xi0_apply, Real.norm_eq_abs]
  norm_num

/-- The polarization entries of `E_TT = e₂ ⊗ e₂ − e₃ ⊗ e₃`. -/
def ettE (P : FI 4) : ℝ :=
  if P.1 = P.2 then (if P.1 = 2 then 1 else if P.1 = 3 then -1 else 0) else 0

/-- The transverse-traceless polarization `E_TT = e₂ ⊗ e₂ − e₃ ⊗ e₃`. -/
def ETT : Mat 4 := Matrix.of fun a c => ettE (a, c)

lemma ETT_apply (a c : Fin 4) : ETT a c = ettE (a, c) := rfl

lemma ettE_symm (a c : Fin 4) : ettE (a, c) = ettE (c, a) := by
  unfold ettE
  by_cases h : a = c
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma ettE_ne_zero : ETT ≠ 0 := fun h => by
  have := congrFun (congrFun h 2) 2
  simp [ETT_apply, ettE] at this

/-- `E_TT(x♯, ·) = 0` for `x` supported in the `(t, x¹)`-plane. -/
lemma contrI_ETT {x : Cov 4} (h2 : x 2 = 0) (h3 : x 3 = 0) :
    contrI (bmat : Mat 4) ETT x = 0 := by
  funext c
  simp only [contrI, Fin.sum_univ_four, bmat, Matrix.of_apply, ETT_apply, ettE, h2, h3,
    Pi.zero_apply]
  fin_cases c <;> simp

lemma trbI_ETT : trbI (bmat : Mat 4) ETT = 0 := by
  simp only [trbI, Fin.sum_univ_four, bmat, Matrix.of_apply, ETT_apply, ettE, η]
  norm_num

lemma ipbI_ETT : ipbI (bmat : Mat 4) ETT ETT = 2 := by
  simp only [ipbI, Fin.sum_univ_four, bmat, Matrix.of_apply, ETT_apply, ettE, η]
  norm_num

lemma cv_xi0_apply (a : Fin 4) : cv xi0 a = xi0 a := rfl

lemma qbI_xi0 : qbI (bmat : Mat 4) (cv xi0) = 0 := by
  simp only [qbI, bdotI, Fin.sum_univ_four, bmat, Matrix.of_apply, cv_xi0_apply, xi0_apply, η]
  norm_num

lemma bdotI_zero_right' (G : Mat 4) (x : Cov 4) : bdotI G x 0 = 0 := by
  simp [bdotI]

lemma bdotI_zero_left' (G : Mat 4) (x : Cov 4) : bdotI G 0 x = 0 := by
  simp [bdotI]

/-- **`E_TT ∈ ker P_η(ξ₀)`**: `P_η(ξ₀)(U, E_TT) = 0` for every `U`. -/
theorem Pform_xi0_ETT (U : Mat 4) : Pform_g minkowskiMetric (cv xi0) U ETT = 0 := by
  have hc : contrI (bmat : Mat 4) ETT (cv xi0) = 0 :=
    contrI_ETT (by simp [cv_xi0_apply, xi0_apply]) (by simp [cv_xi0_apply, xi0_apply])
  simp only [Pform_g, PformI, PcoreI, minkowskiMetric_inv, hc, qbI_xi0, trbI_ETT,
    bdotI_zero_right', zero_mul, zero_div, sub_zero, mul_zero]
  ring

/-- `b⁻¹(ω, ηω) = |ω|²` for the Minkowski metric. -/
lemma bdotI_bmat_mulVec (ω : Cov 4) :
    bdotI (bmat : Mat 4) ω ((bmat : Mat 4) *ᵥ ω) = ∑ a, ω a ^ 2 := by
  simp only [bdotI, Fin.sum_univ_four, bmat, Matrix.mulVec, dotProduct, Matrix.of_apply, η]
  norm_num
  ring_nf

/-- **The physical pairing** `(ηω)·∂_ξP_η(ω)(E_TT, E_TT) = −2|ω|²` for `ω` in the
`(t, x¹)`-plane. -/
theorem dP_ETT {ω : Cov 4} (h2 : ω 2 = 0) (h3 : ω 3 = 0) :
    dP_g minkowskiMetric ω ((bmat : Mat 4) *ᵥ ω) ETT ETT = -2 * ∑ a, ω a ^ 2 := by
  have hz2 : ((bmat : Mat 4) *ᵥ ω) 2 = 0 := by
    simp [Matrix.mulVec, dotProduct, bmat, h2]
  have hz3 : ((bmat : Mat 4) *ᵥ ω) 3 = 0 := by
    simp [Matrix.mulVec, dotProduct, bmat, h3]
  have hc1 := contrI_ETT h2 h3
  have hc2 := contrI_ETT hz2 hz3
  simp only [dP_g, dPformI, dPcoreI, minkowskiMetric_inv, hc1, hc2, trbI_ETT, ipbI_ETT,
    bdotI_zero_right', bdotI_bmat_mulVec, jb_minkowski]
  ring

end Minkowski

/-! ### The gauge-free data of the plane wave -/

section Data

variable (χ : 𝓢(Rm 4, ℂ))

/-- **The plane-wave perturbations** `h_k = (k + 1)⁻¹ χ(x) cos((k + 1)⟨ξ₀, x⟩) E_TT`. -/
def pwH : ℕ → FI 4 → 𝓢(Rm 4, ℂ) := planeWave χ xi0 ettE

lemma toLp_cosWave (ζ : Rm 4) :
    (cosWave χ ζ).toLp 2 volume = (1 / 2 : ℂ) • (modBump χ ζ + modBump χ (-ζ)) := by
  rw [cosWave, toLp_smul_schwartz, toLp_add_schwartz, modBump_eq_toLp, modBump_eq_toLp]

lemma toLp_pwH (k : ℕ) (P : FI 4) : (pwH χ k P).toLp 2 volume =
    ((ettE P : ℂ) * (sk k : ℂ) * (1 / 2 : ℂ)) •
      (modBump χ (tk k • xi0) + modBump χ (-(tk k • xi0))) := by
  rw [pwH, planeWave, toLp_smul_schwartz, toLp_cosWave, smul_smul]

lemma norm_toLp_pwH_le (k : ℕ) (P : FI 4) :
    ‖((pwH χ k P).toLp 2 volume : L2 4)‖ ≤ |ettE P| * sk k * ‖(χ.toLp 2 : L2 4)‖ := by
  rw [toLp_pwH]
  have hsk : 0 ≤ sk k := by unfold sk; positivity
  have hc : ‖(ettE P : ℂ) * (sk k : ℂ) * (1 / 2 : ℂ)‖ = |ettE P| * sk k * (1 / 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hsk]
    norm_num
  have h1 := norm_modBump_le χ (tk k • xi0)
  have h2 := norm_modBump_le χ (-(tk k • xi0))
  have h3 := norm_add_le (modBump χ (tk k • xi0)) (modBump χ (-(tk k • xi0)))
  have h4 : ‖modBump χ (tk k • xi0) + modBump χ (-(tk k • xi0))‖ ≤
      2 * ‖(χ.toLp 2 : L2 4)‖ := by linarith
  rw [norm_smul, hc]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ |ettE P| * sk k * (1 / 2))
  linarith

/-- The constant `(M6)` coefficients of `η`. -/
def pwCk : ℕ → Rm 4 → Fin 4 → Fin 4 → FI 4 → FI 4 → ℝ := fun _ _ α β P Q =>
  coefB (minkowskiMetric : LorentzMetric 4).inv (minkowskiMetric : LorentzMetric 4).jb α β P Q

/-- `bumpMass` of a real multiple. -/
lemma bumpMass_ofReal_mul (c : ℝ) (f : Rm 4 → ℝ) :
    bumpMass χ (fun x => ((f x * c : ℝ) : ℂ)) = (c : ℂ) * bumpMass χ (fun x => (f x : ℂ)) := by
  rw [bumpMass, bumpMass, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  push_cast; ring

/-- **`(M6)` for the plane wave**: since `E_TT ∈ ker P_η(ξ₀)`, the limit
`Σ_{Q,α,β} C^{αβ}_{PQ} e_Q e_{Q'} ξ₀_αξ₀_β/4 (σ(ω₀) + σ(−ω₀)) ∫ χ_test |χ|²` vanishes. -/
theorem pw_m6 (χt σ : Rm 4 → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χt)
    (hχs : HasCompactSupport χt) (hσ : Continuous σ) (P Q' : FI 4) :
    Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf ((dS (pwH χ k Q) β).toLp 2)
      ((dS (pwH χ k Q') α).toLp 2) (fun x => ((χt x * pwCk k x α β P Q : ℝ) : ℂ))
        (fun ω => (σ ω : ℂ))) atTop (𝓝 0) := by
  have hσc : Continuous fun ω : Rm 4 => (σ ω : ℂ) := Complex.continuous_ofReal.comp hσ
  have hψ : ∀ α β Q, Bdd fun x => ((χt x * pwCk 0 x α β P Q : ℝ) : ℂ) := fun α β Q =>
    bdd_of_compactSupport (Complex.continuous_ofReal.comp (hχ.continuous.mul continuous_const))
      ((hχs.mul_right).comp_left Complex.ofReal_zero)
  have hlim := tendsto_finsetSum Finset.univ fun Q _ => tendsto_finsetSum Finset.univ
    fun α _ => tendsto_finsetSum Finset.univ fun β _ =>
      tendsto_sf_dS_planeWave hσc (hψ α β Q) χ xi0_ne_zero ettE Q Q' α β
  refine hlim.congr' (Eventually.of_forall fun k => rfl) |>.trans (le_of_eq ?_)
  congr 1
  simp only [pwCk, bumpMass_ofReal_mul]
  set I := bumpMass χ (fun x => (χt x : ℂ))
  set S := (σ (‖xi0‖⁻¹ • xi0) : ℂ) + σ (-(‖xi0‖⁻¹ • xi0))
  have hker : ∑ Q, ettE Q * ∑ α, ∑ β, cv xi0 α * cv xi0 β *
      coefB (minkowskiMetric : LorentzMetric 4).inv (minkowskiMetric : LorentzMetric 4).jb
        α β P Q = 0 := by
    have h := (isBilinArr_Pform (minkowskiMetric : LorentzMetric 4) (cv xi0)).expand_right
      (Eu P) ETT
    rw [Pform_xi0_ETT] at h
    rw [h]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Pform_g_Eu]
    rfl
  have e : ∀ Q α β, (((ettE Q * ettE Q' * (xi0 α * xi0 β) / 4 : ℝ) : ℂ) * S *
      (((coefB (minkowskiMetric : LorentzMetric 4).inv (minkowskiMetric : LorentzMetric 4).jb
        α β P Q : ℝ) : ℂ) * I)) = ((ettE Q' / 4 : ℝ) : ℂ) * S * I *
      ((ettE Q * (cv xi0 α * cv xi0 β * coefB (minkowskiMetric : LorentzMetric 4).inv
        (minkowskiMetric : LorentzMetric 4).jb α β P Q) : ℝ) : ℂ) := fun Q α β => by
    simp only [cv]; push_cast; ring
  simp_rw [e, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, hker]
  simp

/-- **The Einstein functional of the plane wave**:
`v ↦ Σ_{P,Q,α,β} e_P e_Q ξ₀_αξ₀_β/4 ∫ d_ηC[v(x)]^{αβ}_{PQ} |χ(x)|² dx`. -/
def pwEinstein (v : Rm 4 → Mat 4) : ℝ :=
  ∑ P : FI 4, ∑ Q : FI 4, ∑ α : Fin 4, ∑ β : Fin 4, ettE Q * ettE P * (xi0 α * xi0 β) / 4 *
    ∫ x, dBformI (minkowskiMetric : LorentzMetric 4).inv (minkowskiMetric : LorentzMetric 4).jb
      (v x) (Pi.single α 1) (Eu P) (Pi.single β 1) (Eu Q) * ‖χ x‖ ^ 2

/-- **The first variation of the plane wave** converges to `pwEinstein`. -/
theorem pw_first_var (v : Rm 4 → Mat 4) (hv : Continuous v) (hvs : HasCompactSupport v) :
    Tendsto (fun k => (1 / 2 : ℂ) * ∑ P, ∑ Q, ∑ α, ∑ β,
      sf ((dS (pwH χ k Q) β).toLp 2) ((dS (pwH χ k P) α).toLp 2)
        (fun x => ((dBformI (minkowskiMetric : LorentzMetric 4).inv
          (minkowskiMetric : LorentzMetric 4).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1)
            (Eu Q) : ℝ) : ℂ)) 1) atTop (𝓝 (pwEinstein χ v : ℂ)) := by
  have hG : Continuous fun _ : Rm 4 => (minkowskiMetric : LorentzMetric 4).inv := continuous_const
  have hj : Continuous fun _ : Rm 4 => (minkowskiMetric : LorentzMetric 4).jb := continuous_const
  have hcont : ∀ α β P Q, Continuous fun x => dBformI (minkowskiMetric : LorentzMetric 4).inv
      (minkowskiMetric : LorentzMetric 4).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1)
        (Eu Q) := fun α β P Q => by
    simp only [dBformI, dBcoreI, BcoreI, BcoreVarI, ipb2I, bdotI, contrI, ipbI, trbI]
    fun_prop
  have hψ : ∀ α β P Q, Bdd fun x => ((dBformI (minkowskiMetric : LorentzMetric 4).inv
      (minkowskiMetric : LorentzMetric 4).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1)
        (Eu Q) : ℝ) : ℂ) := fun α β P Q =>
    bdd_of_compactSupport (Complex.continuous_ofReal.comp (hcont α β P Q))
      ((hvs.comp_left (g := fun H : Mat 4 => dBformI (minkowskiMetric : LorentzMetric 4).inv
        (minkowskiMetric : LorentzMetric 4).jb H (Pi.single α 1) (Eu P) (Pi.single β 1) (Eu Q))
        (GaugeFreeData.dBformI_zero_H _ _ _ _ _ _)).comp_left Complex.ofReal_zero)
  have h1 : Continuous fun _ : Rm 4 => (1 : ℂ) := continuous_const
  have hlim := (tendsto_finsetSum Finset.univ fun P _ => tendsto_finsetSum Finset.univ
    fun Q _ => tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ
      fun β _ => tendsto_sf_dS_planeWave h1 (hψ α β P Q) χ xi0_ne_zero ettE Q P α β).const_mul
        (1 / 2 : ℂ)
  refine hlim.trans (le_of_eq ?_)
  congr 1
  simp only [pwEinstein, bumpMass]
  push_cast
  simp_rw [← integral_complex_ofReal]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- **The gauge-free data of the plane wave** on Minkowski space: `g = η`,
`h_k = (k + 1)⁻¹ χ cos((k + 1)⟨ξ₀, x⟩) E_TT`. -/
def planeWaveData : GaugeFreeData 4 where
  g := fun _ => minkowskiMetric
  inv_cont := continuous_const
  mat_cont := continuous_const
  jb_cont := continuous_const
  dim := by norm_num
  h := pwH χ
  h_symm := fun k a c => by simp only [pwH, planeWave, ettE_symm a c]
  h_L2 := fun P => by
    have hl : Tendsto (fun k => |ettE P| * sk k * ‖(χ.toLp 2 : L2 4)‖) atTop (𝓝 0) := by
      have := (tendsto_sk.const_mul |ettE P|).mul_const ‖(χ.toLp 2 : L2 4)‖
      simpa using this
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_toLp_pwH_le χ k P) hl
  dh_bdd := fun P α => (asymEq_dS_planeWave χ xi0 ettE P α).bounded
    (fun k => norm_twoMode_le χ tk xi0 _ _ k)
  Ck := pwCk
  Ck_cont := fun _ _ _ _ _ => continuous_const
  Ck_unif := ⟨fun _ => 0, tendsto_const_nhds, fun _ _ _ _ _ _ => by simp [pwCk]⟩
  m6 := fun χt σ hχ hχs hσ _ P Q' => pw_m6 χ χt σ hχ hχs hσ P Q'
  einstein := pwEinstein χ
  first_var := fun v hv hvs _ => pw_first_var χ v hv hvs

end Data

/-! ### The defect measure and the physical measure of the plane wave -/

section Measure

variable (χ : 𝓢(Rm 4, ℂ))

lemma norm_om0 : ‖‖xi0‖⁻¹ • xi0‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 xi0_ne_zero)]

/-- The null direction `ω₀ = ξ₀/|ξ₀| = (1, 1, 0, 0)/√2` on the unit sphere. -/
def om0 : Sph 4 := ⟨‖xi0‖⁻¹ • xi0, mem_sphere_zero_iff_norm.2 norm_om0⟩

/-- The antipodal direction `−ω₀`. -/
def om0' : Sph 4 := ⟨-(‖xi0‖⁻¹ • xi0), mem_sphere_zero_iff_norm.2 (by rw [norm_neg]; exact norm_om0)⟩

lemma integrable_normSq : Integrable (fun x => ‖χ x‖ ^ 2) (volume : Measure (Rm 4)) := by
  have := (χ.memLp 2 volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this

/-- The spatial weight `dν = ½|χ|² dx`. -/
def pwSpatial : Measure (Rm 4) :=
  volume.withDensity fun x => ENNReal.ofReal (1 / 2 * ‖χ x‖ ^ 2)

instance : IsFiniteMeasure (pwSpatial χ) :=
  isFiniteMeasure_withDensity_ofReal ((integrable_normSq χ).const_mul (1 / 2)).2

/-- **The reference measure** `ν ⊗ (δ_{ω₀} + δ_{−ω₀})` on `ℝ⁴ × 𝕊³`. -/
def pwRef : Measure (Xs 4) := (pwSpatial χ).prod (Measure.dirac om0 + Measure.dirac om0')

instance : IsFiniteMeasure (pwRef χ) := by unfold pwRef; infer_instance

lemma integral_pwSpatial (f : Rm 4 → ℂ) :
    ∫ x, f x ∂pwSpatial χ = ∫ x, ((1 / 2 * ‖χ x‖ ^ 2 : ℝ) : ℂ) * f x := by
  rw [pwSpatial, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖χ x‖ ^ 2),
    Complex.real_smul]

/-- Product integrals against the reference measure. -/
lemma integral_pwRef_prod (f : Rm 4 → ℂ) (g : Sph 4 → ℂ) :
    ∫ z, f z.1 * g z.2 ∂pwRef χ = (∫ x, f x ∂pwSpatial χ) * (g om0 + g om0') := by
  rw [pwRef, integral_prod_mul, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]

/-- `pwRef` is carried by `{z : z₂ = ±ω₀}`. -/
lemma ae_pwRef : ∀ᵐ z ∂pwRef χ, z.2 = om0 ∨ z.2 = om0' := by
  have hS : {z : Xs 4 | ¬(z.2 = om0 ∨ z.2 = om0')} =
      (Set.univ : Set (Rm 4)) ×ˢ ({om0, om0'} : Set (Sph 4))ᶜ := by
    ext z; simp
  rw [ae_iff, hS, pwRef, Measure.prod_prod]
  have hm : MeasurableSet (({om0, om0'} : Set (Sph 4))ᶜ) :=
    ((measurableSet_singleton _).insert _).compl
  rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

/-- **Gérard's measure of `Λh` on box tests**: `∫ ψ σ D_{PQ} dτ = e_P e_Q ∫ ψ σ dν⊗(δ₊ + δ₋)`. -/
theorem pw_MD_box (P Q : FI 4) (ψ σ : Rm 4 → ℝ) (h : IsBoxTest ψ σ) :
    ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * (planeWaveData χ).MD.D z P Q ∂(planeWaveData χ).MD.τ =
      ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * ((ettE P * ettE Q : ℝ) : ℂ) ∂pwRef χ := by
  set H := planeWaveData χ
  have hψc : Continuous fun x => (ψ x : ℂ) := Complex.continuous_ofReal.comp h.1
  have hψs : HasCompactSupport fun x => (ψ x : ℂ) := h.2.1.comp_left Complex.ofReal_zero
  have hσc : Continuous fun ω => (σ ω : ℂ) := Complex.continuous_ofReal.comp h.2.2.1
  have hlim := H.MD.lim P Q _ _ hψc hψs hσc
  have hours := (tendsto_sf_lam_planeWave hσc (bdd_of_compactSupport hψc hψs) χ xi0_ne_zero
    ettE P Q).comp H.MD.mono.tendsto_atTop
  have heq := tendsto_nhds_unique hlim hours
  have e1 : ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * H.MD.D z P Q ∂H.MD.τ =
      ∫ z, (ψ z.1 : ℂ) * (σ z.2 : ℂ) * H.MD.D z P Q ∂H.MD.τ :=
    integral_congr_ae (Eventually.of_forall fun z => by push_cast; ring)
  rw [e1, heq]
  have e2 : ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * ((ettE P * ettE Q : ℝ) : ℂ) ∂pwRef χ =
      ((ettE P * ettE Q : ℝ) : ℂ) * ∫ z, (ψ z.1 : ℂ) * (σ z.2 : ℂ) ∂pwRef χ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by push_cast; ring)
  rw [e2, integral_pwRef_prod χ (fun x => (ψ x : ℂ)) (fun ω => (σ (ω : Rm 4) : ℂ)),
    integral_pwSpatial, bumpMass, norm_xi0_sq]
  have e3 : ∫ x, ((1 / 2 * ‖χ x‖ ^ 2 : ℝ) : ℂ) * (ψ x : ℂ) =
      (1 / 2 : ℂ) * ∫ x, (ψ x : ℂ) * ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by push_cast; ring)
  rw [e3]
  simp only [om0, om0']
  push_cast
  ring

/-- `|dP_η(ω, ηω)(E_P, E_Q)|` is bounded on the unit sphere. -/
lemma exists_bound_dP : ∃ C, ∀ (P Q : FI 4) (ω : Sph 4),
    |dP_g minkowskiMetric (cv (ω : Rm 4)) ((bmat : Mat 4) *ᵥ cv (ω : Rm 4)) (Eu P) (Eu Q)| ≤ C := by
  have hc : ∀ P Q : FI 4, Continuous fun ω : Rm 4 =>
      dP_g minkowskiMetric (cv ω) ((bmat : Mat 4) *ᵥ cv ω) (Eu P) (Eu Q) := fun P Q => by
    have hcv : Continuous fun ω : Rm 4 => cv ω :=
      continuous_pi fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).continuous
    simp only [dP_g, dPformI, dPcoreI, bdotI, contrI, ipbI, trbI, Matrix.mulVec, dotProduct]
    fun_prop
  choose C hC using fun P Q : FI 4 => (isCompact_sphere (0 : Rm 4) 1).exists_bound_of_continuousOn
    (hc P Q).continuousOn
  refine ⟨∑ P, ∑ Q, |C P Q|, fun P Q ω => ?_⟩
  have h1 : |dP_g minkowskiMetric (cv (ω : Rm 4)) ((bmat : Mat 4) *ᵥ cv (ω : Rm 4)) (Eu P) (Eu Q)|
      ≤ |C P Q| := by
    have := hC P Q ω ω.2
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  refine h1.trans ?_
  calc |C P Q| ≤ ∑ Q', |C P Q'| :=
        Finset.single_le_sum (f := fun Q' => |C P Q'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Q)
    _ ≤ ∑ P', ∑ Q', |C P' Q'| :=
        Finset.single_le_sum (f := fun P' => ∑ Q', |C P' Q'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ P)

/-- The pointwise integrands of the physical density. -/
def pwF (S : Set (Xs 4)) (P Q : FI 4) (z : Xs 4) : ℂ :=
  (S ∩ (planeWaveData χ).cone).indicator (fun z => ((-(1 / 4) * dP_g minkowskiMetric
    (cv (z.2 : Rm 4)) ((bmat : Mat 4) *ᵥ cv (z.2 : Rm 4)) (Eu P) (Eu Q) : ℝ) : ℂ)) z

lemma measurable_pwF {S : Set (Xs 4)} (hS : MeasurableSet S) (P Q : FI 4) :
    Measurable (pwF χ S P Q) := by
  refine Measurable.indicator ?_ (hS.inter (planeWaveData χ).measurableSet_cone)
  have hcv : Continuous fun z : Xs 4 => cv (z.2 : Rm 4) := GaugeFreeData.continuous_cv
  refine (Complex.continuous_ofReal.comp ?_).measurable
  simp only [dP_g, dPformI, dPcoreI, bdotI, contrI, ipbI, trbI, Matrix.mulVec, dotProduct]
  fun_prop

lemma norm_pwF_le {C : ℝ} (hC : ∀ (P Q : FI 4) (ω : Sph 4), |dP_g minkowskiMetric (cv (ω : Rm 4))
    ((bmat : Mat 4) *ᵥ cv (ω : Rm 4)) (Eu P) (Eu Q)| ≤ C) (S : Set (Xs 4)) (P Q : FI 4)
    (z : Xs 4) : ‖pwF χ S P Q z‖ ≤ 1 / 4 * |C| := by
  unfold pwF
  by_cases hz : z ∈ S ∩ (planeWaveData χ).cone
  · rw [Set.indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
    exact (hC P Q z.2).trans (le_abs_self _)
  · rw [Set.indicator_of_notMem hz, norm_zero]; positivity

/-- `1_S ρ = Re Σ_{P,Q} F_{PQ} D_{QP}` for the physical density `ρ`. -/
lemma indicator_physDensity (S : Set (Xs 4)) (z : Xs 4) :
    S.indicator (planeWaveData χ).physDensity z =
      (∑ P, ∑ Q, pwF χ S P Q z * (planeWaveData χ).MD.D z Q P).re := by
  by_cases hz : z ∈ S ∩ (planeWaveData χ).cone
  · rw [Set.indicator_of_mem hz.1, GaugeFreeData.physDensity, Set.indicator_of_mem hz.2,
      GaugeFreeData.trace_physMat]
    simp only [pwF, Set.indicator_of_mem hz, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp only [planeWaveData, minkowskiMetric_mat]
    ring
  · have h0 : ∀ P Q, pwF χ S P Q z = 0 := fun P Q => by
      simp only [pwF, Set.indicator_of_notMem hz]
    simp only [h0, zero_mul, Finset.sum_const_zero, Complex.zero_re]
    by_cases hS : z ∈ S
    · rw [Set.indicator_of_mem hS, GaugeFreeData.physDensity,
        Set.indicator_of_notMem (fun h => hz ⟨hS, h⟩)]
    · rw [Set.indicator_of_notMem hS]

/-- `Re Σ_{P,Q} F_{PQ} e_Q e_P = ½` at `±ω₀`. -/
lemma pwF_contract {S : Set (Xs 4)} {z : Xs 4} (hS : z ∈ S) (hz : z.2 = om0 ∨ z.2 = om0') :
    (∑ P, ∑ Q, pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ)).re = 1 / 2 := by
  set ω := (z.2 : Rm 4)
  have hω : ω = ‖xi0‖⁻¹ • xi0 ∨ ω = -(‖xi0‖⁻¹ • xi0) := by
    rcases hz with h | h
    · left; simp only [ω, h, om0]
    · right; simp only [ω, h, om0']
  have hcv2 : cv ω 2 = 0 := by
    rcases hω with h | h <;> simp [h, cv, xi0_apply]
  have hcv3 : cv ω 3 = 0 := by
    rcases hω with h | h <;> simp [h, cv, xi0_apply]
  have hcone : z ∈ (planeWaveData χ).cone := by
    show qb_g minkowskiMetric (cv ω) = 0
    have e : cv ω = (if ω = ‖xi0‖⁻¹ • xi0 then ‖xi0‖⁻¹ else -‖xi0‖⁻¹) • cv xi0 := by
      funext a
      rcases hω with h | h
      · simp [h, cv]
      · have hne : -(‖xi0‖⁻¹ • xi0) ≠ ‖xi0‖⁻¹ • xi0 := fun h' => by
          have := congrArg (fun v : Rm 4 => v 0) h'
          simp [xi0_apply] at this
          exact (inv_ne_zero (norm_ne_zero_iff.2 xi0_ne_zero)) (by linarith)
        simp [h, cv, hne]
    rw [e, qb_g, minkowskiMetric_inv]
    simp only [qbI, bdotI, Pi.smul_apply, smul_eq_mul]
    have := qbI_xi0
    simp only [qbI, bdotI] at this
    calc ∑ a, ∑ c, (bmat : Mat 4) a c * (_ * cv xi0 a) * (_ * cv xi0 c)
        = (if ω = ‖xi0‖⁻¹ • xi0 then ‖xi0‖⁻¹ else -‖xi0‖⁻¹) ^ 2 *
          ∑ a, ∑ c, (bmat : Mat 4) a c * cv xi0 a * cv xi0 c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have hmem : z ∈ S ∩ (planeWaveData χ).cone := ⟨hS, hcone⟩
  have hsum1 : ∑ a, cv ω a ^ 2 = 1 := by
    have h1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.2
    have h2 := EuclideanSpace.norm_eq ω
    rw [h1] at h2
    have h3 := congrArg (· ^ 2) h2
    simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_eq_abs, sq_abs] at h3
    exact h3.symm
  have hexp := (isBilinArr_dP minkowskiMetric (cv ω) ((bmat : Mat 4) *ᵥ cv ω)).expand ETT ETT
  rw [dP_ETT hcv2 hcv3, hsum1] at hexp
  simp only [pwF, Set.indicator_of_mem hmem, Complex.re_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have : ∑ P : FI 4, ∑ Q : FI 4, -(1 / 4) * dP_g minkowskiMetric (cv ω) ((bmat : Mat 4) *ᵥ cv ω)
      (Eu P) (Eu Q) * (ettE Q * ettE P) = -(1 / 4) * ∑ P : FI 4, ∑ Q : FI 4,
        ETT P.1 P.2 * ETT Q.1 Q.2 * dP_g minkowskiMetric (cv ω) ((bmat : Mat 4) *ᵥ cv ω)
          (Eu P) (Eu Q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [ETT_apply]
    ring
  rw [this, ← hexp]
  norm_num

/-- **The physical measure of the plane wave**: `μ_phys = ½ ν ⊗ (δ_{ω₀} + δ_{−ω₀})`, i.e.
`dμ_phys = ¼|χ(x)|² dx ⊗ (δ_{ω₀} + δ_{−ω₀})`. -/
theorem muPhys_planeWave : (planeWaveData χ).muPhys = (1 / 2 : ℝ≥0∞) • pwRef χ := by
  set H := planeWaveData χ
  obtain ⟨C, hC⟩ := exists_bound_dP
  ext S hS
  have hint : ∀ P Q, Integrable (fun z => pwF χ S P Q z * H.MD.D z Q P) H.MD.τ := fun P Q =>
    (H.MD.integrable Q P).bdd_mul (measurable_pwF χ hS P Q).aestronglyMeasurable
      (Eventually.of_forall (norm_pwF_le χ hC S P Q))
  have hint' : ∀ P Q, Integrable (fun z => pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ))
      (pwRef χ) := fun P Q =>
    (integrable_const _).bdd_mul (measurable_pwF χ hS P Q).aestronglyMeasurable
      (Eventually.of_forall (norm_pwF_le χ hC S P Q))
  have hQ : ∀ P, Integrable (fun z => ∑ Q : FI 4, pwF χ S P Q z * H.MD.D z Q P) H.MD.τ :=
    fun P => integrable_finsetSum Finset.univ fun Q _ => hint P Q
  have hPQ : Integrable (fun z => ∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * H.MD.D z Q P)
      H.MD.τ := integrable_finsetSum Finset.univ fun P _ => hQ P
  have hQ' : ∀ P, Integrable (fun z => ∑ Q : FI 4, pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ))
      (pwRef χ) := fun P => integrable_finsetSum Finset.univ fun Q _ => hint' P Q
  have hPQ' : Integrable (fun z => ∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z *
      ((ettE Q * ettE P : ℝ) : ℂ)) (pwRef χ) := integrable_finsetSum Finset.univ fun P _ => hQ' P
  have hind : ∀ z, S.indicator H.physDensity z =
      (∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * H.MD.D z Q P).re := indicator_physDensity χ S
  have hρint : Integrable (S.indicator H.physDensity) H.MD.τ :=
    hPQ.re.congr (Eventually.of_forall fun z => (hind z).symm)
  have hswap : ∫ z, ∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * H.MD.D z Q P ∂H.MD.τ =
      ∑ P : FI 4, ∑ Q : FI 4, ∫ z, pwF χ S P Q z * H.MD.D z Q P ∂H.MD.τ := by
    rw [integral_finsetSum _ fun P _ => hQ P]
    exact Finset.sum_congr rfl fun P _ => integral_finsetSum _ fun Q _ => hint P Q
  have hswap' : ∫ z, ∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ)
      ∂pwRef χ = ∑ P : FI 4, ∑ Q : FI 4, ∫ z, pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ)
        ∂pwRef χ := by
    rw [integral_finsetSum _ fun P _ => hQ' P]
    exact Finset.sum_congr rfl fun P _ => integral_finsetSum _ fun Q _ => hint' P Q
  -- the integral of the density over `S`
  have hval : ∫ z, S.indicator H.physDensity z ∂H.MD.τ = 1 / 2 * (pwRef χ S).toReal := by
    calc ∫ z, S.indicator H.physDensity z ∂H.MD.τ
        = ∫ z, (∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * H.MD.D z Q P).re ∂H.MD.τ :=
          integral_congr_ae (Eventually.of_forall hind)
      _ = (∫ z, ∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * H.MD.D z Q P ∂H.MD.τ).re :=
          integral_re hPQ
      _ = (∑ P : FI 4, ∑ Q : FI 4, ∫ z, pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ)
            ∂pwRef χ).re := by
          rw [hswap]
          congr 1
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
          exact integral_mul_eq_of_boxTest (H.MD.meas Q P) measurable_const
            (H.MD.integrable Q P) (integrable_const _) (pw_MD_box χ Q P) _
      _ = ∫ z, (∑ P : FI 4, ∑ Q : FI 4, pwF χ S P Q z * ((ettE Q * ettE P : ℝ) : ℂ)).re
            ∂pwRef χ := by
          rw [← hswap']
          exact (integral_re hPQ').symm
      _ = ∫ z, S.indicator (fun _ => (1 / 2 : ℝ)) z ∂pwRef χ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_pwRef χ] with z hz
          by_cases hzS : z ∈ S
          · rw [Set.indicator_of_mem hzS, pwF_contract χ hzS hz]
          · rw [Set.indicator_of_notMem hzS]
            have h0 : ∀ P Q, pwF χ S P Q z = 0 := fun P Q => by
              rw [pwF, Set.indicator_of_notMem
                (fun h : z ∈ S ∩ (planeWaveData χ).cone => hzS h.1)]
            simp only [h0, zero_mul, Finset.sum_const_zero, Complex.zero_re]
      _ = 1 / 2 * (pwRef χ S).toReal := by
          rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm, measureReal_def]
  have hnn : 0 ≤ᵐ[H.MD.τ] S.indicator H.physDensity := by
    filter_upwards [H.ae_physDensity_nonneg] with z hz
    simp only [Pi.zero_apply]
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]; exact hz
    · rw [Set.indicator_of_notMem hzS]
  rw [GaugeFreeData.muPhys, withDensity_apply _ hS, smul_apply, smul_eq_mul]
  have e : ∫⁻ z in S, ENNReal.ofReal (H.physDensity z) ∂H.MD.τ =
      ∫⁻ z, ENNReal.ofReal (S.indicator H.physDensity z) ∂H.MD.τ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun z => ?_
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS]
    · simp only [Set.indicator_of_notMem hzS, ENNReal.ofReal_zero]
  have h12 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hρint hnn, hval, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (measure_ne_top _ _), h12]

end Measure

/-! ### Consequences: mass, symmetry, null-dust stress and transport -/

section Consequences

variable (χ : 𝓢(Rm 4, ℂ))

/-- `|h_k^P(x)| ≤ (k + 1)⁻¹ |χ(x)|`. -/
lemma norm_pwH_apply_le (k : ℕ) (P : FI 4) (x : Rm 4) :
    ‖pwH χ k P x‖ ≤ ((k : ℝ) + 1)⁻¹ * ‖χ x‖ := by
  rw [pwH, planeWave_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
  have he : |ettE P| ≤ 1 := by unfold ettE; split_ifs <;> norm_num
  have hc := Real.abs_cos_le_one (((k : ℝ) + 1) * inner ℝ x xi0)
  calc ((k : ℝ) + 1)⁻¹ * |ettE P| * |Real.cos (((k : ℝ) + 1) * inner ℝ x xi0)| * ‖χ x‖
      ≤ ((k : ℝ) + 1)⁻¹ * 1 * 1 * ‖χ x‖ := by gcongr
    _ = ((k : ℝ) + 1)⁻¹ * ‖χ x‖ := by ring

/-- **`h_k → 0` uniformly**: `‖h_k‖_∞ ≤ (k + 1)⁻¹ ‖χ‖_∞`. -/
theorem tendstoUniformly_pwH (P : FI 4) :
    TendstoUniformly (fun k x => pwH χ k P x) (fun _ => 0) atTop := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖χ x‖ ≤ C :=
    ⟨‖χ.toBoundedContinuousFunction‖, fun x => by
      simpa using χ.toBoundedContinuousFunction.norm_coe_le_norm x⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * C) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C
  filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk x
  rw [dist_zero_left]
  exact (norm_pwH_apply_le χ k P x).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x) (by positivity)) hk)

lemma tendsto_inner_modBump (φ : L2 4) {t : ℕ → ℝ} (ht : Tendsto (fun k => |t k|) atTop atTop)
    {ζ : Rm 4} (hζ : ζ ≠ 0) :
    Tendsto (fun k => inner ℂ φ (modBump χ (t k • ζ))) atTop (𝓝 0) := by
  refine (tendsto_integral_ewave (fun x => conj (φ x) * χ x) hζ ht).congr fun k => ?_
  rw [modBump, inner_mulOp_right (bdd_ewave _).memLp]
  refine integral_congr_ae ?_
  filter_upwards [χ.coeFn_toLp 2 (volume : Measure (Rm 4))] with x hx
  rw [hx]
  ring

/-- **`∂h_k ⇀ 0` weakly in `L²`.** -/
theorem tendsto_inner_dS_pwH (φ : L2 4) (P : FI 4) (β : Fin 4) :
    Tendsto (fun k => inner ℂ φ ((dS (pwH χ k P) β).toLp 2 volume)) atTop (𝓝 0) := by
  have hA := asymEq_dS_planeWave χ xi0 ettE P β
  unfold AsymEq at hA
  have htk : Tendsto (fun k => |tk k|) atTop atTop := tendsto_abs_atTop_atTop.comp tendsto_tk
  have h1 := ((tendsto_inner_modBump χ φ htk xi0_ne_zero).const_mul
    ((ettE P : ℂ) * (Complex.I * (xi0 β : ℂ) / 2))).add
    ((tendsto_inner_modBump χ φ htk (neg_ne_zero.2 xi0_ne_zero)).const_mul
      (-((ettE P : ℂ) * (Complex.I * (xi0 β : ℂ) / 2))))
  simp only [mul_zero, add_zero] at h1
  have h2 := Filter.Tendsto.const_mul ‖φ‖ hA
  rw [mul_zero] at h2
  set c : ℂ := (ettE P : ℂ) * (Complex.I * (xi0 β : ℂ) / 2)
  have h3 : Tendsto (fun k => inner ℂ φ ((dS (pwH χ k P) β).toLp 2 volume) -
      inner ℂ φ (c • modePlus χ tk xi0 k + (-c) • modeMinus χ tk xi0 k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [← inner_sub_right]
    exact norm_inner_le_norm _ _
  have h4 := h3.add h1
  simp only [zero_add] at h4
  refine h4.congr fun k => ?_
  simp only [modePlus, modeMinus, inner_add_right, inner_smul_right]
  ring

lemma pwSpatial_apply (U : Set (Rm 4)) (hU : MeasurableSet U) :
    pwSpatial χ U = ENNReal.ofReal (∫ x in U, 1 / 2 * ‖χ x‖ ^ 2) := by
  rw [pwSpatial, withDensity_apply _ hU, ofReal_integral_eq_lintegral_ofReal
    ((integrable_normSq χ).const_mul (1 / 2)).integrableOn
    (Eventually.of_forall fun x => by positivity)]

lemma pwRef_univ : pwRef χ Set.univ = 2 * pwSpatial χ Set.univ := by
  rw [pwRef, ← Set.univ_prod_univ, Measure.prod_prod, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, mul_comm]

/-- **The total mass** `μ_phys(ℝ⁴ × 𝕊³) = ½ ∫ |χ|² = ¼ · j_η · tr_phys(E_TT ⊗ E_TT) · ∫ |χ|²`
(with `j_η = 1`, `tr_phys(E_TT ⊗ E_TT) = ⟨E_TT, E_TT⟩_η = 2`). -/
theorem muPhys_planeWave_univ :
    (planeWaveData χ).muPhys Set.univ = ENNReal.ofReal (1 / 2 * ∫ x, ‖χ x‖ ^ 2) := by
  rw [muPhys_planeWave, smul_apply, smul_eq_mul, pwRef_univ, pwSpatial_apply χ _ MeasurableSet.univ,
    Measure.restrict_univ, integral_const_mul, ← mul_assoc]
  norm_num
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
    ← ENNReal.ofReal_mul (by norm_num)]

lemma integral_normSq_pos (hχ : χ ≠ 0) : 0 < ∫ x, ‖χ x‖ ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun x => by positivity) (integrable_normSq χ)]
  have hopen : IsOpen (Function.support fun x => ‖χ x‖ ^ 2) :=
    isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨x, hx⟩ : ∃ x, χ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hχ (SchwartzMap.ext h)
  exact hopen.measure_pos volume ⟨x, by simpa using hx⟩

/-- **`μ_phys ≠ 0`** for every nonzero profile `χ`. -/
theorem muPhys_planeWave_ne_zero (hχ : χ ≠ 0) : (planeWaveData χ).muPhys Set.univ ≠ 0 := by
  rw [muPhys_planeWave_univ]
  exact (ENNReal.ofReal_pos.2 (mul_pos (by norm_num) (integral_normSq_pos χ hχ))).ne'

/-- **Evenness**: the null directions `ω₀` and `−ω₀` carry the same mass
`μ_phys(U × {±ω₀}) = ¼ ∫_U |χ|²`. -/
theorem muPhys_planeWave_box (U : Set (Rm 4)) (hU : MeasurableSet U) :
    (planeWaveData χ).muPhys (U ×ˢ {om0}) = ENNReal.ofReal (1 / 4 * ∫ x in U, ‖χ x‖ ^ 2) ∧
      (planeWaveData χ).muPhys (U ×ˢ {om0'}) = ENNReal.ofReal (1 / 4 * ∫ x in U, ‖χ x‖ ^ 2) := by
  have hne : om0 ≠ om0' := fun h => by
    have := congrArg (fun ω : Sph 4 => (ω : Rm 4) 0) h
    simp only [om0, om0', PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, xi0_apply] at this
    norm_num at this
    exact (inv_ne_zero (norm_ne_zero_iff.2 xi0_ne_zero)) (by linarith)
  have key : ∀ ω ∈ ({om0, om0'} : Set (Sph 4)), (planeWaveData χ).muPhys (U ×ˢ {ω}) =
      ENNReal.ofReal (1 / 4 * ∫ x in U, ‖χ x‖ ^ 2) := fun ω hω => by
    rw [muPhys_planeWave, smul_apply, smul_eq_mul, pwRef, Measure.prod_prod, FunLike.coe_add,
      Pi.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), pwSpatial_apply χ U hU,
      integral_const_mul]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rcases hω with rfl | rfl
    · simp only [Set.indicator_of_mem (Set.mem_singleton _),
        Set.indicator_of_notMem (show om0' ∉ ({om0} : Set (Sph 4)) from fun h => hne h.symm),
        Pi.one_apply, add_zero, mul_one]
      rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      norm_num
    · simp only [Set.indicator_of_mem (Set.mem_singleton _),
        Set.indicator_of_notMem (show om0 ∉ ({om0'} : Set (Sph 4)) from hne), Pi.one_apply,
        zero_add, mul_one]
      rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      norm_num
  exact ⟨key om0 (by simp), key om0' (by simp)⟩

/-- `μ_phys` is carried by the null cone `{q_η = 0}`. -/
theorem muPhys_planeWave_compl_cone :
    (planeWaveData χ).muPhys (planeWaveData χ).coneᶜ = 0 :=
  (planeWaveData χ).muPhys_compl_cone

/-- **`P_η M = M P_η = 0`** for the plane-wave defect density. -/
theorem planeWave_P_mul_D :
    ∀ᵐ z ∂(planeWaveData χ).MD.τ, (planeWaveData χ).Psym z * (planeWaveData χ).MD.D z = 0 :=
  (planeWaveData χ).ae_P_mul_D

/-- `ξ^aξ^b (φ η)_{ab} = φ |ξ|²` for the trace test tensor `φ · 1` on Minkowski space. -/
lemma neg_dqMetric_smul_one (φ : ℝ) (ξ : Cov 4) :
    -dqMetric_g (minkowskiMetric : LorentzMetric 4) (φ • (1 : Mat 4)) ξ = φ * ∑ a, ξ a ^ 2 := by
  simp only [dqMetric_g, neg_neg, bdot_g, contr_g, bdotI, contrI, minkowskiMetric_inv, bmat,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four, η]
  norm_num
  ring

/-- **The null-dust stress of the plane wave**: for `v = φ · 1`,
`∫ ξ^aξ^b v_{ab} dμ_phys = ½ ∫ φ |χ|²`, and by the stress identity this is
`∫ G^{ab}(η) v_{ab} dV`. -/
theorem planeWave_stress (φ : Rm 4 → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    (planeWaveData χ).einstein (fun x => φ x • (1 : Mat 4)) =
      ∫ z, -dqMetric_g ((planeWaveData χ).g z.1) (φ z.1 • (1 : Mat 4)) (cv (z.2 : Rm 4))
        ∂(planeWaveData χ).muPhys ∧
    ∫ z, -dqMetric_g ((planeWaveData χ).g z.1) (φ z.1 • (1 : Mat 4)) (cv (z.2 : Rm 4))
        ∂(planeWaveData χ).muPhys = 1 / 2 * ∫ x, φ x * ‖χ x‖ ^ 2 := by
  have hv : Continuous fun x => φ x • (1 : Mat 4) := hφ.smul continuous_const
  have hvs : HasCompactSupport fun x => φ x • (1 : Mat 4) := hφs.smul_right
  have hsym : ∀ x, IsSymmM (φ x • (1 : Mat 4)) := fun x a c => by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : a = c
    · subst h; rfl
    · simp [h, Ne.symm h]
  refine ⟨(planeWaveData χ).stress_identity hv hvs hsym, ?_⟩
  have hpt : ∀ z : Xs 4, -dqMetric_g ((planeWaveData χ).g z.1) (φ z.1 • (1 : Mat 4))
      (cv (z.2 : Rm 4)) = φ z.1 * 1 := fun z => by
    have h1 : ‖(z.2 : Rm 4)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.2
    have h2 := EuclideanSpace.norm_eq (z.2 : Rm 4)
    rw [h1] at h2
    have h3 := congrArg (· ^ 2) h2
    simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.norm_eq_abs, sq_abs] at h3
    show -dqMetric_g (minkowskiMetric : LorentzMetric 4) (φ z.1 • (1 : Mat 4)) (cv (z.2 : Rm 4))
      = φ z.1 * 1
    rw [neg_dqMetric_smul_one]
    simp only [cv]
    rw [← h3]
  simp_rw [hpt, mul_one]
  rw [muPhys_planeWave, integral_smul_measure]
  have e := integral_pwRef_prod χ (fun x => (φ x : ℂ)) (fun _ => 1)
  simp only [mul_one] at e
  have e' : ∫ z, φ z.1 ∂pwRef χ = 2 * ∫ x, φ x ∂pwSpatial χ := by
    have h1 : ∫ z, φ z.1 ∂pwRef χ = (∫ z, ((φ z.1 : ℝ) : ℂ) ∂pwRef χ).re := by
      rw [integral_complex_ofReal]; rfl
    have h2 : ∫ x, φ x ∂pwSpatial χ = (∫ x, ((φ x : ℝ) : ℂ) ∂pwSpatial χ).re := by
      rw [integral_complex_ofReal]; rfl
    rw [h1, h2, e]
    simp only [Complex.mul_re]
    norm_num
    ring
  rw [e', pwSpatial, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h3 : ∫ x, (ENNReal.ofReal (1 / 2 * ‖χ x‖ ^ 2)).toReal • φ x =
      1 / 2 * ∫ x, φ x * ‖χ x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖χ x‖ ^ 2), smul_eq_mul]
    ring
  rw [h3, smul_eq_mul]
  have h12 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [h12]
  ring

/-- The plane-wave Einstein pairing is nonnegative on nonnegative trace tests. -/
theorem planeWave_einstein_nonneg (φ : Rm 4 → ℝ) (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ (planeWaveData χ).einstein (fun x => φ x • (1 : Mat 4)) := by
  rw [(planeWave_stress χ φ hφ hφs).1, (planeWave_stress χ φ hφ hφs).2]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => mul_nonneg (hφ0 x) (by positivity))

/-- **Transport along null rays**: if the `x`-gradient of the transport symbol is
`η`-orthogonal to `±ω₀` on the support `{±ω₀}` (`a` constant along the null generators), then
`∫ {q_η, a} dμ_phys = 0` (with `∂_x g = 0`). -/
theorem planeWave_transport_of_null_invariant (ax aξ : Xs 4 → Cov 4)
    (hax : ∀ z : Xs 4, (z.2 = om0 ∨ z.2 = om0') →
      bdot_g (minkowskiMetric : LorentzMetric 4) (cv (z.2 : Rm 4)) (ax z) = 0) :
    ∫ z, bracketQ ((planeWaveData χ).g z.1) (cv (z.2 : Rm 4)) (ax z) (aξ z) (fun _ => 0)
      ∂(planeWaveData χ).muPhys = 0 := by
  rw [muPhys_planeWave, integral_smul_measure]
  have h0 : ∫ z, bracketQ ((planeWaveData χ).g z.1) (cv (z.2 : Rm 4)) (ax z) (aξ z) (fun _ => 0)
      ∂pwRef χ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_pwRef χ] with z hz
    simp only [bracketQ, Pi.zero_apply]
    have hd : ∀ k : Fin 4, dqMetric_g (minkowskiMetric : LorentzMetric 4) 0 (cv (z.2 : Rm 4)) = 0 :=
      fun k => by simp [dqMetric_g, bdot_g, contr_g, bdotI, contrI]
    show 2 * bdot_g (minkowskiMetric : LorentzMetric 4) (cv (z.2 : Rm 4)) (ax z) -
      ∑ k, aξ z k * dqMetric_g (minkowskiMetric : LorentzMetric 4) 0 (cv (z.2 : Rm 4)) = 0
    rw [hax z hz, Finset.sum_eq_zero fun k _ => by rw [hd k, mul_zero]]
    ring
  rw [h0, smul_zero]

/-! #### The full transport package -/

lemma bracketForm_zero4 (b : LorentzMetric 4) (ξ : Cov 4) (U W : Mat 4) :
    bracketForm b ξ 0 0 0 U W = 0 := bracketForm_zero b ξ U W

/-- **Gauge-free vacuum transport with a nonzero physical measure**: the plane-wave data with
the trivial transport symbol (`𝒜 = 0`), so `vacuum_transport` applies with `μ_phys ≠ 0`. -/
def planeWaveTransport : GaugeFreeVacuumTransport 4 where
  data := planeWaveData χ
  gx := fun _ _ => 0
  gx_symm := fun _ _ _ _ => rfl
  ax := fun _ => 0
  aξ := fun _ => 0
  N := 1
  exp := witnessExp
  comm_limit := by
    have : ∀ z : Xs 4, coefMat (bracketForm ((planeWaveData χ).g z.1) (cv (z.2 : Rm 4)) 0 0 0) =
        0 := fun z => by ext P Q; simp [coefMat, bracketForm_zero4]
    show Tendsto (fun _ => (0 : ℝ)) atTop (𝓝 (∫ z, (coefMat (bracketForm
      ((planeWaveData χ).g z.1) (cv (z.2 : Rm 4)) 0 0 0) * (planeWaveData χ).MD.D z).trace.re
        ∂(planeWaveData χ).MD.τ))
    simp only [this, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, integral_zero]
    exact tendsto_const_nhds

/-- Both identities of `(M2)` hold for the plane-wave package, whose `μ_phys` is nonzero. -/
theorem planeWaveTransport_vacuum (hχ : χ ≠ 0) :
    (planeWaveTransport χ).data.muPhys Set.univ ≠ 0 ∧
      ∫ z, (planeWaveTransport χ).bracket z ∂(planeWaveTransport χ).data.muPhys = 0 :=
  ⟨muPhys_planeWave_ne_zero χ hχ,
    ((planeWaveTransport χ).vacuum_transport tendsto_const_nhds).2⟩

end Consequences

/-! ### A concrete compactly supported profile -/

section Bump

/-- The bump `θ` with `θ = 1` on `B(0, 1)` and support in `B(0, 2)`. -/
def pwTheta : ContDiffBump (0 : Rm 4) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The profile `x ↦ θ(x) ∈ ℂ`. -/
def pwBumpFun (x : Rm 4) : ℂ := ((pwTheta x : ℝ) : ℂ)

lemma pwBumpFun_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pwBumpFun :=
  Complex.ofRealCLM.contDiff.comp pwTheta.contDiff

lemma pwBumpFun_hasCompactSupport : HasCompactSupport pwBumpFun :=
  pwTheta.hasCompactSupport.comp_left Complex.ofReal_zero

/-- **The profile** `χ = θ ∈ C_c^∞(ℝ⁴)` as a Schwartz function. -/
def pwBump : 𝓢(Rm 4, ℂ) := pwBumpFun_hasCompactSupport.toSchwartzMap pwBumpFun_contDiff

lemma pwBump_apply (x : Rm 4) : pwBump x = pwBumpFun x := rfl

lemma pwBump_ne_zero : pwBump ≠ 0 := fun h => by
  have h0 : pwBump 0 = 0 := by rw [h]; rfl
  rw [pwBump_apply, pwBumpFun,
    pwTheta.one_of_mem_closedBall (Metric.mem_closedBall_self pwTheta.rIn_pos.le)] at h0
  simp at h0

/-- **A nontrivial plane-wave defect**: there is gauge-free data on Minkowski space, with
`h_k = (k + 1)⁻¹ θ(x) cos((k + 1)(x⁰ + x¹)) (e₂ ⊗ e₂ − e₃ ⊗ e₃)`, whose physical measure is
`dμ_phys = ¼ θ² dx ⊗ (δ_{ω₀} + δ_{−ω₀})`: nonzero, carried by the null cone, even, and satisfying
both identities of `(M2)` with the trivial transport symbol. -/
theorem exists_nontrivial_planeWave_defect :
    ∃ H : GaugeFreeData 4,
      H.muPhys = (1 / 2 : ℝ≥0∞) • pwRef pwBump ∧ H.muPhys Set.univ ≠ 0 ∧ H.muPhys H.coneᶜ = 0 ∧
      (∀ U : Set (Rm 4), MeasurableSet U → H.muPhys (U ×ˢ {om0}) = H.muPhys (U ×ˢ {om0'})) ∧
      ∃ V : GaugeFreeVacuumTransport 4, V.data = H ∧
        ∫ z, V.bracket z ∂V.data.muPhys = 0 :=
  ⟨planeWaveData pwBump, muPhys_planeWave pwBump, muPhys_planeWave_ne_zero pwBump pwBump_ne_zero,
    muPhys_planeWave_compl_cone pwBump, fun U hU => by
      rw [(muPhys_planeWave_box pwBump U hU).1, (muPhys_planeWave_box pwBump U hU).2],
    planeWaveTransport pwBump, rfl, (planeWaveTransport_vacuum pwBump pwBump_ne_zero).2⟩

end Bump

end VacuumTransport.Microlocal
