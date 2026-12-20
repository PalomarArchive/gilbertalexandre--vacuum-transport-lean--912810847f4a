module

public import VacuumTransport.Microlocal.Modulation

/-!
# Compactness of localized multipliers and of commutators

* **Rellich-type compactness** (`isCC_mulOp_fmult_schwartz`): for `φ ∈ L² ∩ L^∞` and a Schwartz
  frequency cutoff `χ`, `φ χ(D)` is completely continuous. For Schwartz `u`,
  `(χ(D)u)(x) = ⟨κ_x, 𝓕u⟩` with `‖κ_x‖ = ‖χ‖₂`, so weak convergence gives pointwise convergence
  and dominated convergence gives `‖φ χ(D) u_k‖ → 0`; general weakly null sequences are reduced to
  Schwartz ones by density.
* **The high-frequency commutator tail** (`norm_highPass_commutator_le`): with `ψ = 𝓕φ`,
  `‖b(D)[φ, a(D)]‖ ≤ ε ‖ψ‖₁ + 2M ∫_{|ζ|>ρ} |ψ|` whenever
  `|b(ξ + ζ)(a(ξ) − a(ξ + ζ))| ≤ ε` for `|ζ| ≤ ρ`. Proved from the Fourier superposition of `φ` and
  the exact plane-wave commutator `b(D)[e_ζ, a(D)] = e_ζ (b(·+ζ)(a − a(·+ζ)))(D)`.
* **Slowly varying symbols** (`SlowlyVarying`): `|a(ξ + ζ) − a(ξ)| → 0` as `|ξ| → ∞`, uniformly for
  bounded `ζ`. Every `0`-homogeneous extension `σ(ξ/|ξ|)` of a continuous `σ` is slowly varying
  (`slowlyVarying_homExt`).
* **Commutator compactness** (`isCC_commutator_schwartz`, `isCC_commutator`): `[φ, a(D)]` is
  completely continuous for every slowly varying bounded `a` and every `φ` that is a uniform limit
  of Schwartz functions, in particular every continuous compactly supported `φ`
  (`exists_schwartz_near`, by mollification).
* **Symbols vanishing at infinity** (`isCC_mulOp_fmult_of_tendsto`): `φ a(D)` is completely
  continuous when `a(ξ) → 0` as `|ξ| → ∞`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology FourierTransform ComplexConjugate Real Metric
open scoped ENNReal SchwartzMap

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### Generalities -/

lemma norm_sq_eq_integral (g : L2 m) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have h : ∀ x, inner ℂ (g x) (g x) = ((‖g x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp_rw [h, integral_complex_ofReal]
  rfl

lemma norm_FTL (u : L2 m) : ‖FTL m u‖ = ‖u‖ := (FT m).norm_map u

lemma norm_FTiL (u : L2 m) : ‖FTiL m u‖ = ‖u‖ := (FT m).symm.norm_map u

/-- An operator bound from a bound on matrix coefficients. -/
lemma opNorm_le_of_inner_le (T : L2 m →L[ℂ] L2 m) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u v : L2 m, ‖inner ℂ v (T u)‖ ≤ c * ‖u‖ * ‖v‖) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u => ?_
  have h1 : ‖T u‖ ^ 2 ≤ c * ‖u‖ * ‖T u‖ := by simpa using h u (T u)
  rcases (norm_nonneg (T u)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

lemma bdd_ofReal {g : Rm m → ℝ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : Bdd (fun x => (g x : ℂ)) :=
  ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hg, C, fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC x⟩

lemma mulOp_toLp_schwartz {g : Rm m → ℂ} (hg : g.HasTemperateGrowth) (hgB : Bdd g)
    (s : 𝓢(Rm m, ℂ)) : mulOp g (s.toLp 2) = (SchwartzMap.smulLeftCLM ℂ g s).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp hgB.memLp (s.toLp 2), SchwartzMap.coeFn_toLp s 2 volume,
    SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ g s) 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

/-! ### Rellich-type compactness -/

section Rellich

variable (χ : 𝓢(Rm m, ℂ))

lemma memLp_kap (x : Rm m) : MemLp (fun ξ => conj (χ ξ * ewave x ξ)) 2 volume :=
  (χ.memLp 2 volume).of_le
    ((Complex.continuous_conj.comp (χ.continuous.mul (continuous_ewave x))).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => by rw [Complex.norm_conj, norm_mul, norm_ewave, mul_one])

/-- The kernel vector `κ_x(ξ) = conj(χ(ξ) e^{2πi⟨ξ, x⟩})`, so that `(χ(D)u)(x) = ⟨κ_x, 𝓕u⟩`. -/
def kap (x : Rm m) : L2 m := (memLp_kap χ x).toLp _

lemma norm_kap_le (x : Rm m) : ‖kap χ x‖ ≤ ‖(χ.toLp 2 : L2 m)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(memLp_kap χ x).coeFn_toLp, SchwartzMap.coeFn_toLp χ 2 volume] with ξ h1 h2
  rw [kap, h1, h2, Complex.norm_conj, norm_mul, norm_ewave, mul_one]

/-- For Schwartz `s`, `(χ(D)s)(x) = ⟨κ_x, 𝓕s⟩` almost everywhere. -/
lemma fmult_schwartz_ae (s : 𝓢(Rm m, ℂ)) :
    (fmult χ (s.toLp 2) : Rm m → ℂ) =ᵐ[volume] fun x => inner ℂ (kap χ x) (FTL m (s.toLp 2)) := by
  have hχ : (χ : Rm m → ℂ).HasTemperateGrowth := χ.hasTemperateGrowth
  have e1 : fmult χ (s.toLp 2) = (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (χ : Rm m → ℂ) (𝓕 s))).toLp 2 := by
    rw [fmult_apply, FTL_toLp, mulOp_toLp_schwartz hχ (bdd_schwartz χ), FTiL_toLp]
  rw [e1, FTL_toLp]
  filter_upwards [SchwartzMap.coeFn_toLp
    (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (χ : Rm m → ℂ) (𝓕 s))) 2 volume] with x hx
  rw [hx, L2.inner_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_kap χ x).coeFn_toLp, SchwartzMap.coeFn_toLp (𝓕 s) 2 volume] with ξ h1 h2
  rw [kap, h1, h2, RCLike.inner_apply, Complex.conj_conj,
    SchwartzMap.smulLeftCLM_apply_apply hχ, Circle.smul_def, smul_eq_mul, smul_eq_mul, ewave]
  ring

lemma tendsto_mulOp_fmult_schwartz {φ : Rm m → ℂ} (hφ : Bdd φ) (hφ2 : MemLp φ 2 volume)
    {s : ℕ → 𝓢(Rm m, ℂ)} (hs : WeaklyNull fun k => ((s k).toLp 2 : L2 m)) :
    Tendsto (fun k => mulOp φ (fmult χ ((s k).toLp 2))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hs.norm_le
  have hw := hs.map (FTL m)
  set W : ℕ → L2 m := fun k => FTL m ((s k).toLp 2) with hWdef
  have hWC : ∀ k, ‖W k‖ ≤ C := fun k => by
    simp only [hWdef, norm_FTL]
    exact hC k
  set K := ‖(χ.toLp 2 : L2 m)‖
  set F : ℕ → Rm m → ℝ := fun k x => ‖(mulOp φ (fmult χ ((s k).toLp 2)) : L2 m) x‖ ^ 2
  have hFae : ∀ k, ∀ᵐ x, F k x = ‖φ x‖ ^ 2 * ‖inner ℂ (kap χ x) (W k)‖ ^ 2 := fun k => by
    filter_upwards [coeFn_mulOp hφ.memLp (fmult χ ((s k).toLp 2)), fmult_schwartz_ae χ (s k)]
      with x h1 h2
    simp only [F, h1, h2, norm_mul, mul_pow, hWdef]
  have hφi : Integrable (fun x => ‖φ x‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hφ.1).mp hφ2
  have hlim : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 (∫ _ : Rm m, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ ^ 2 * (K * C) ^ 2)
      (fun k => ?_) (hφi.mul_const _) (fun k => ?_) ?_
    · exact ((Lp.aestronglyMeasurable _).norm.pow 2)
    · filter_upwards [hFae k] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hx]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (norm_kap_le χ x) (hWC k) (norm_nonneg _) (norm_nonneg _))
    · rw [← ae_all_iff] at hFae
      filter_upwards [hFae] with x hx
      simp only [hx]
      have h1 := (tendsto_norm_zero.comp (hw.2 (kap χ x))).pow 2
      have h2 := h1.const_mul (‖φ x‖ ^ 2)
      simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at h2
      exact h2
  rw [integral_zero] at hlim
  have hsq : Tendsto (fun k => ‖mulOp φ (fmult χ ((s k).toLp 2))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_sq_eq_integral] using hlim
  have hs2 := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hs2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hs2.congr fun k => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Rellich-type compactness**: for `φ ∈ L² ∩ L^∞` and a Schwartz cutoff `χ`, `φ χ(D)` is
completely continuous. -/
theorem isCC_mulOp_fmult_schwartz {φ : Rm m → ℂ} (hφ : Bdd φ) (hφ2 : MemLp φ 2 volume) :
    IsCC (mulOp φ ∘L fmult χ) := by
  intro u hu
  have hd := SchwartzMap.denseRange_toLpCLM (E := Rm m) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
    (μ := volume)
  have hex : ∀ k : ℕ, ∃ s : 𝓢(Rm m, ℂ), dist (u k) ((s.toLp 2 : L2 m)) < 1 / ((k : ℝ) + 1) :=
    fun k => by
      obtain ⟨s, hs⟩ := hd.exists_dist_lt (u k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      exact ⟨s, by simpa [SchwartzMap.toLpCLM_apply] using hs⟩
  choose s hs using hex
  have hdiff : Tendsto (fun k => u k - ((s k).toLp 2 : L2 m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← dist_eq_norm]; exact (hs k).le
  have hwn : WeaklyNull fun k => ((s k).toLp 2 : L2 m) := hu.sub_of_tendsto hdiff
  have h1 := tendsto_mulOp_fmult_schwartz χ hφ hφ2 hwn
  have h2 : Tendsto (fun k => (mulOp φ ∘L fmult χ) (u k - ((s k).toLp 2 : L2 m))) atTop (𝓝 0) := by
    have := ((mulOp φ ∘L fmult χ).continuous.tendsto 0).comp hdiff
    rw [map_zero] at this
    exact this
  have := h2.add h1
  simp only [map_sub, ContinuousLinearMap.comp_apply, sub_add_cancel, add_zero] at this
  exact this

end Rellich

/-! ### Adjoint form of the Rellich lemma -/

lemma memLp_conj {φ : Rm m → ℂ} (hφ : Bdd φ) (hφ2 : MemLp φ 2 volume) :
    MemLp (fun x => conj (φ x)) 2 volume :=
  hφ2.of_le hφ.cconj.1 (Eventually.of_forall fun x => by rw [Complex.norm_conj])

/-- `χ(D) φ` is completely continuous for real Schwartz `χ` and `φ ∈ L² ∩ L^∞`. -/
theorem isCC_fmult_mulOp_schwartz (χ : 𝓢(Rm m, ℂ)) (hχ : ∀ ξ, conj (χ ξ) = χ ξ) {φ : Rm m → ℂ}
    (hφ : Bdd φ) (hφ2 : MemLp φ 2 volume) : IsCC (fmult χ ∘L mulOp φ) := by
  have h := (isCC_mulOp_fmult_schwartz χ hφ.cconj (memLp_conj hφ hφ2)).adjoint
  rw [ContinuousLinearMap.adjoint_comp, adjoint_fmult (bdd_schwartz χ), adjoint_mulOp hφ.cconj]
    at h
  have e1 : (fun x => conj (χ x)) = (χ : Rm m → ℂ) := funext hχ
  have e2 : (fun x => conj (conj (φ x))) = φ := funext fun x => Complex.conj_conj _
  rwa [e1, e2] at h

/-! ### The high-frequency commutator tail -/

/-- The frequency region `{|ζ| > ρ}`. -/
def tailSet (ρ : ℝ) : Set (Rm m) := {ζ | ρ < ‖ζ‖}

lemma mem_tailSet {ρ : ℝ} {ζ : Rm m} : ζ ∈ tailSet ρ ↔ ρ < ‖ζ‖ := Iff.rfl

/-- The tail mass `∫_{|ζ| > ρ} |ψ|`. -/
def tailMass (ψ : Rm m → ℂ) (ρ : ℝ) : ℝ :=
  ∫ ζ, Set.indicator (tailSet ρ) (fun ζ => ‖ψ ζ‖) ζ

lemma measurableSet_tail (ρ : ℝ) : MeasurableSet (tailSet (m := m) ρ) :=
  measurableSet_lt measurable_const measurable_norm

lemma integrable_tail {ψ : Rm m → ℂ} (hψ : Integrable ψ) (ρ : ℝ) :
    Integrable (Set.indicator (tailSet (m := m) ρ) (fun ζ => ‖ψ ζ‖)) :=
  hψ.norm.indicator (measurableSet_tail ρ)

lemma tailMass_nonneg (ψ : Rm m → ℂ) (ρ : ℝ) : 0 ≤ tailMass ψ ρ :=
  integral_nonneg fun ζ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) ζ

lemma tendsto_tailMass {ψ : Rm m → ℂ} (hψ : Integrable ψ) :
    Tendsto (fun n : ℕ => tailMass ψ n) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (fun ζ => ‖ψ ζ‖)
    (F := fun (n : ℕ) ζ => Set.indicator (tailSet (n : ℝ)) (fun ζ => ‖ψ ζ‖) ζ)
    (f := fun _ => (0 : ℝ)) (fun n => (integrable_tail hψ n).1) hψ.norm
    (fun n => Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) ζ)]
      exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) ζ)
    (Eventually.of_forall fun ζ => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖ζ‖] with n hn
      rw [Set.indicator_of_notMem (by rw [mem_tailSet, not_lt]; exact hn.le)])
  simpa [tailMass] using h

/-- **The high-frequency commutator tail.** If `|b| ≤ 1` and
`|b(ξ + ζ)(a(ξ) − a(ξ + ζ))| ≤ ε` for `|ζ| ≤ ρ`, then
`‖b(D)[φ, a(D)]‖ ≤ ε ‖𝓕φ‖₁ + 2M ∫_{|ζ|>ρ} |𝓕φ|` (the integrals are taken separately). -/
theorem norm_highPass_commutator_le (φ : 𝓢(Rm m, ℂ)) {a : Rm m → ℂ} (ha : Bdd a) {M : ℝ}
    (hM : ∀ ξ, ‖a ξ‖ ≤ M) {b : Rm m → ℝ} (hb : AEStronglyMeasurable b volume)
    (hb1 : ∀ ξ, |b ξ| ≤ 1) {ρ ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ ζ : Rm m, ‖ζ‖ ≤ ρ → ∀ ξ, ‖(b (ξ + ζ) : ℂ) * (a ξ - a (ξ + ζ))‖ ≤ ε) :
    ‖fmult (fun ξ => (b ξ : ℂ)) ∘L (mulOp φ ∘L fmult a - fmult a ∘L mulOp φ)‖ ≤
      ε * (∫ ζ, ‖𝓕 φ ζ‖) + 2 * M * tailMass (fun ζ => 𝓕 φ ζ) ρ := by
  set B : Rm m → ℂ := fun ξ => (b ξ : ℂ) with hBdef
  have hB : Bdd B := bdd_ofReal hb hb1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set ψ : Rm m → ℂ := fun ζ => 𝓕 φ ζ with hψdef
  have hψ : Integrable ψ := (𝓕 φ).integrable
  have hBadj : ContinuousLinearMap.adjoint (fmult B) = fmult B := by
    rw [adjoint_fmult hB]; simp only [hBdef, Complex.conj_ofReal]
  have htr : ∀ ζ : Rm m, Bdd (fun ξ => a (ξ + ζ)) := fun ζ =>
    ⟨ha.1.comp_measurePreserving (measurePreserving_add_right volume ζ), ha.2.choose,
      fun x => ha.2.choose_spec _⟩
  have htrB : ∀ ζ : Rm m, Bdd (fun ξ => B (ξ + ζ)) := fun ζ =>
    ⟨hB.1.comp_measurePreserving (measurePreserving_add_right volume ζ), 1,
      fun x => by simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]; exact hb1 _⟩
  set K : Rm m → L2 m →L[ℂ] L2 m := fun ζ =>
    mulOp (ewave ζ) ∘L fmult (fun ξ => B (ξ + ζ) * (a ξ - a (ξ + ζ))) with hKdef
  have hKeq : ∀ ζ, fmult B ∘L (mulOp (ewave ζ) ∘L fmult a - fmult a ∘L mulOp (ewave ζ)) =
      K ζ := by
    intro ζ
    rw [commutator_ewave ha, ← ContinuousLinearMap.comp_assoc, fmult_comp_mulOp_ewave hB,
      ContinuousLinearMap.comp_assoc, ← fmult_mul (htrB ζ) (ha.sub (htr ζ))]
  have hKnorm : ∀ ζ, ‖K ζ‖ ≤
      ε + 2 * M * Set.indicator (tailSet ρ) (fun _ => (1 : ℝ)) ζ := by
    intro ζ
    have he : ‖mulOp (ewave ζ)‖ ≤ 1 := norm_mulOp_le (bdd_ewave ζ) zero_le_one
      fun x => (norm_ewave ζ x).le
    have hdiff : Bdd (fun ξ => B (ξ + ζ) * (a ξ - a (ξ + ζ))) := (htrB ζ).mul (ha.sub (htr ζ))
    have hf : ‖fmult (fun ξ => B (ξ + ζ) * (a ξ - a (ξ + ζ)))‖ ≤
        ε + 2 * M * Set.indicator (tailSet ρ) (fun _ => (1 : ℝ)) ζ := by
      by_cases hζ : ‖ζ‖ ≤ ρ
      · rw [Set.indicator_of_notMem (by rw [mem_tailSet, not_lt]; exact hζ),
          mul_zero, add_zero]
        exact norm_fmult_le hdiff hε (hsmall ζ hζ)
      · rw [Set.indicator_of_mem (mem_tailSet.mpr (not_le.mp hζ)), mul_one]
        refine norm_fmult_le hdiff (by positivity) fun ξ => ?_
        rw [norm_mul]
        have h1 : ‖B (ξ + ζ)‖ ≤ 1 := by
          simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]; exact hb1 _
        have h2 : ‖a ξ - a (ξ + ζ)‖ ≤ 2 * M := by
          have h3 := hM ξ
          have h4 := hM (ξ + ζ)
          linarith [norm_sub_le (a ξ) (a (ξ + ζ))]
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by linarith)
    calc ‖K ζ‖ ≤ ‖mulOp (ewave ζ)‖ * ‖fmult (fun ξ => B (ξ + ζ) * (a ξ - a (ξ + ζ)))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (ε + 2 * M * Set.indicator (tailSet ρ) (fun _ => (1 : ℝ)) ζ) :=
          mul_le_mul he hf (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  set T := fmult B ∘L (mulOp φ ∘L fmult a - fmult a ∘L mulOp φ) with hTdef
  have hident : ∀ u v : L2 m, inner ℂ v (T u) = ∫ ζ, ψ ζ * inner ℂ v (K ζ u) := by
    intro u v
    set w := fmult B v
    have e1 : inner ℂ v (T u) = inner ℂ w (mulOp φ (fmult a u)) -
        inner ℂ (fmult (fun x => conj (a x)) w) (mulOp φ u) := by
      simp only [hTdef, ContinuousLinearMap.comp_apply, sub_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left (fmult B), hBadj, inner_sub_right,
        ← ContinuousLinearMap.adjoint_inner_left (fmult a) (mulOp φ u), adjoint_fmult ha]
    obtain ⟨hi1, e2⟩ := inner_mulOp_schwartz φ (fmult a u) w
    obtain ⟨hi2, e3⟩ := inner_mulOp_schwartz φ u (fmult (fun x => conj (a x)) w)
    rw [e1, e2, e3, ← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only
    rw [← mul_sub, ← hKeq ζ]
    congr 1
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (fmult B), hBadj, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left (fmult a) (mulOp (ewave ζ) u), adjoint_fmult ha]
  refine opNorm_le_of_inner_le T (by positivity [tailMass_nonneg ψ ρ]) fun u v => ?_
  set G : Rm m → ℝ := fun ζ => (ε * ‖ψ ζ‖ +
    2 * M * Set.indicator (tailSet ρ) (fun ζ => ‖ψ ζ‖) ζ) * (‖u‖ * ‖v‖) with hGdef
  have hGi : Integrable G :=
    ((hψ.norm.const_mul ε).add ((integrable_tail hψ ρ).const_mul (2 * M))).mul_const _
  rw [hident]
  refine (norm_integral_le_of_norm_le hGi (Eventually.of_forall fun ζ => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul]
    have h1 : ‖inner ℂ v (K ζ u)‖ ≤ ‖v‖ * (‖K ζ‖ * ‖u‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((K ζ).le_opNorm u)
        (norm_nonneg _))
    have h2 : ‖ψ ζ‖ * ‖K ζ‖ ≤ ε * ‖ψ ζ‖ +
        2 * M * Set.indicator (tailSet ρ) (fun ζ => ‖ψ ζ‖) ζ := by
      have := mul_le_mul_of_nonneg_left (hKnorm ζ) (norm_nonneg (ψ ζ))
      refine this.trans (le_of_eq ?_)
      by_cases hζ : ζ ∈ tailSet ρ
      · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]; ring
      · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ]; ring
    calc ‖ψ ζ‖ * ‖inner ℂ v (K ζ u)‖ ≤ ‖ψ ζ‖ * (‖v‖ * (‖K ζ‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖ψ ζ‖ * ‖K ζ‖) * (‖u‖ * ‖v‖) := by ring
      _ ≤ G ζ := mul_le_mul_of_nonneg_right h2 (by positivity)
  · have e1 : ∫ ζ, G ζ = (∫ ζ, (ε * ‖ψ ζ‖ +
        2 * M * Set.indicator (tailSet ρ) (fun ζ => ‖ψ ζ‖) ζ)) * (‖u‖ * ‖v‖) :=
      integral_mul_const _ _
    have e2 : ∫ ζ, (ε * ‖ψ ζ‖ +
        2 * M * Set.indicator (tailSet ρ) (fun ζ => ‖ψ ζ‖) ζ) =
        ε * (∫ ζ, ‖ψ ζ‖) + 2 * M * tailMass ψ ρ := by
      rw [integral_add (hψ.norm.const_mul ε) ((integrable_tail hψ ρ).const_mul (2 * M)),
        integral_const_mul, integral_const_mul, tailMass]
    rw [e1, e2]
    ring

/-! ### Slowly varying symbols and commutator compactness -/

/-- `a` is **slowly varying at infinity**: `|a(ξ + ζ) − a(ξ)| → 0` as `|ξ| → ∞`, uniformly for
`|ζ| ≤ ρ`. Order-zero symbols (`|∇a| ≲ |ξ|⁻¹`) and `0`-homogeneous continuous symbols are slowly
varying. -/
def SlowlyVarying (a : Rm m → ℂ) : Prop :=
  ∀ ε > 0, ∀ ρ : ℝ, ∃ R : ℝ, ∀ ξ ζ : Rm m, R ≤ ‖ξ‖ → ‖ζ‖ ≤ ρ → ‖a (ξ + ζ) - a ξ‖ ≤ ε

/-- The smooth bump `= 1` on `B(0, max R 1)`, supported in `B(0, max R 1 + 1)`. -/
def bumpR (R : ℝ) : ContDiffBump (0 : Rm m) where
  rIn := max R 1
  rOut := max R 1 + 1
  rIn_pos := lt_max_of_lt_right one_pos
  rIn_lt_rOut := by linarith

/-- The Schwartz low-pass cutoff `χ_R`, real-valued with values in `[0, 1]`. -/
def lowPass (R : ℝ) : 𝓢(Rm m, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun ξ => (((bumpR R : ContDiffBump (0 : Rm m)) ξ : ℝ) : ℂ))
    ((bumpR R).hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (bumpR R).contDiff)

lemma lowPass_apply (R : ℝ) (ξ : Rm m) :
    lowPass R ξ = (((bumpR R : ContDiffBump (0 : Rm m)) ξ : ℝ) : ℂ) := rfl

lemma lowPass_conj (R : ℝ) (ξ : Rm m) : conj (lowPass R ξ) = lowPass R ξ := by
  rw [lowPass_apply, Complex.conj_ofReal]

lemma bump_eq_one {R : ℝ} {ξ : Rm m} (h : ‖ξ‖ ≤ max R 1) :
    (bumpR R : ContDiffBump (0 : Rm m)) ξ = 1 :=
  (bumpR R).one_of_mem_closedBall (by simpa [bumpR] using h)

/-- **Commutator compactness** for Schwartz `φ`: `[φ, a(D)]` is completely continuous for every
bounded slowly varying symbol `a`. -/
theorem isCC_commutator_schwartz (φ : 𝓢(Rm m, ℂ)) {a : Rm m → ℂ} (ha : Bdd a)
    (hsv : SlowlyVarying a) : IsCC (mulOp φ ∘L fmult a - fmult a ∘L mulOp φ) := by
  obtain ⟨M₀, hM₀⟩ := ha.2
  set M := max M₀ 0 with hMdef
  have hM : ∀ ξ, ‖a ξ‖ ≤ M := fun ξ => (hM₀ ξ).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  have hψ : Integrable (fun ζ => 𝓕 φ ζ) := (𝓕 φ).integrable
  have hIψ0 : 0 ≤ ∫ ζ, ‖𝓕 φ ζ‖ := integral_nonneg fun _ => norm_nonneg _
  refine IsCC.of_approx fun ε' hε' => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * M * tailMass (fun ζ => 𝓕 φ ζ) n ≤ ε' / 2 := by
    have h := (tendsto_tailMass hψ).const_mul (2 * M)
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε' / 2))).exists
  set ε := ε' / (2 * ((∫ ζ, ‖𝓕 φ ζ‖) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨R₀, hR₀⟩ := hsv ε hε n
  set R := |R₀| + n with hRdef
  set χ := lowPass (m := m) R
  set b : Rm m → ℝ := fun ξ => 1 - (bumpR R : ContDiffBump (0 : Rm m)) ξ with hbdef
  have hb1 : ∀ ξ, |b ξ| ≤ 1 := fun ξ => by
    have h0 := (bumpR R : ContDiffBump (0 : Rm m)).nonneg (x := ξ)
    have h1 := (bumpR R : ContDiffBump (0 : Rm m)).le_one (x := ξ)
    rw [abs_le]; constructor <;> simp only [hbdef] <;> linarith
  have hbm : AEStronglyMeasurable b volume :=
    (continuous_const.sub (bumpR R : ContDiffBump (0 : Rm m)).continuous).aestronglyMeasurable
  have hsmall : ∀ ζ : Rm m, ‖ζ‖ ≤ (n : ℝ) → ∀ ξ,
      ‖(b (ξ + ζ) : ℂ) * (a ξ - a (ξ + ζ))‖ ≤ ε := by
    intro ζ hζ ξ
    by_cases hξ : ‖ξ + ζ‖ ≤ max R 1
    · rw [show b (ξ + ζ) = 0 by simp only [hbdef, bump_eq_one hξ, sub_self]]
      simp [hε.le]
    · push Not at hξ
      have hR : R₀ ≤ ‖ξ‖ := by
        have h1 : ‖ξ + ζ‖ ≤ ‖ξ‖ + ‖ζ‖ := norm_add_le _ _
        have h2 : R ≤ max R 1 := le_max_left _ _
        linarith [le_abs_self R₀]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb1 _)).trans (hR₀ ξ ζ hR hζ)
  have htail := norm_highPass_commutator_le φ ha hM hbm hb1 hε.le hsmall
  have hχB : Bdd (χ : Rm m → ℂ) := bdd_schwartz χ
  have hbB : Bdd (fun ξ => (b ξ : ℂ)) := bdd_ofReal hbm hb1
  have hsplit : fmult (χ : Rm m → ℂ) + fmult (fun ξ => (b ξ : ℂ)) =
      ContinuousLinearMap.id ℂ (L2 m) := by
    rw [← fmult_add hχB hbB, ← fmult_one]
    congr 1; funext ξ
    simp only [χ, lowPass_apply, hbdef]; push_cast; ring
  set Cm := mulOp φ ∘L fmult a - fmult a ∘L mulOp φ with hCm
  have hcomm : fmult (χ : Rm m → ℂ) ∘L fmult a = fmult a ∘L fmult (χ : Rm m → ℂ) := by
    rw [← fmult_mul hχB ha, ← fmult_mul ha hχB]; congr 1; funext ξ; ring
  refine ⟨fmult (χ : Rm m → ℂ) ∘L Cm, ?_, ?_⟩
  · have hK := isCC_fmult_mulOp_schwartz χ (lowPass_conj R) (bdd_schwartz φ) (φ.memLp 2 volume)
    have e : fmult (χ : Rm m → ℂ) ∘L Cm = (fmult (χ : Rm m → ℂ) ∘L mulOp φ) ∘L fmult a -
        fmult a ∘L (fmult (χ : Rm m → ℂ) ∘L mulOp φ) := by
      ext1 u
      have h1 := congrArg (fun T : L2 m →L[ℂ] L2 m => T (mulOp φ u)) hcomm
      simp only [ContinuousLinearMap.comp_apply] at h1
      simp only [hCm, ContinuousLinearMap.comp_apply, sub_apply, map_sub, h1]
    rw [e]
    exact (hK.comp_right _).sub (hK.comp_left _)
  · have hsum : fmult (χ : Rm m → ℂ) ∘L Cm + fmult (fun ξ => (b ξ : ℂ)) ∘L Cm = Cm := by
      rw [← ContinuousLinearMap.add_comp, hsplit, ContinuousLinearMap.id_comp]
    have e : Cm - fmult (χ : Rm m → ℂ) ∘L Cm = fmult (fun ξ => (b ξ : ℂ)) ∘L Cm := by
      rw [sub_eq_iff_eq_add', hsum]
    rw [e]
    refine htail.trans ?_
    have h1 : ε * ∫ ζ, ‖𝓕 φ ζ‖ ≤ ε' / 2 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- **Commutator compactness**: `[φ, a(D)]` is completely continuous for every bounded slowly
varying symbol `a` and every bounded `φ` that is a uniform limit of Schwartz functions. -/
theorem isCC_commutator {φ : Rm m → ℂ} (hφ : Bdd φ)
    (happrox : ∀ ε > 0, ∃ s : 𝓢(Rm m, ℂ), ∀ x, ‖φ x - s x‖ ≤ ε)
    {a : Rm m → ℂ} (ha : Bdd a) (hsv : SlowlyVarying a) :
    IsCC (mulOp φ ∘L fmult a - fmult a ∘L mulOp φ) := by
  obtain ⟨M₀, hM₀⟩ := ha.2
  set M := max M₀ 0
  have hM : ∀ ξ, ‖a ξ‖ ≤ M := fun ξ => (hM₀ ξ).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  refine IsCC.of_approx fun ε hε => ?_
  obtain ⟨s, hs⟩ := happrox (ε / (2 * (M + 1))) (by positivity)
  refine ⟨_, isCC_commutator_schwartz s ha hsv, ?_⟩
  have hsB := bdd_schwartz s
  have hd : Bdd (fun x => φ x - s x) := hφ.sub hsB
  have hdn : ‖mulOp (fun x => φ x - s x)‖ ≤ ε / (2 * (M + 1)) :=
    norm_mulOp_le hd (by positivity) hs
  have han : ‖fmult a‖ ≤ M := norm_fmult_le ha hM0 hM
  have e : mulOp φ ∘L fmult a - fmult a ∘L mulOp φ -
      (mulOp s ∘L fmult a - fmult a ∘L mulOp s) =
      mulOp (fun x => φ x - s x) ∘L fmult a - fmult a ∘L mulOp (fun x => φ x - s x) := by
    rw [mulOp_sub hφ hsB, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
  rw [e]
  calc _ ≤ ‖mulOp (fun x => φ x - s x) ∘L fmult a‖ + ‖fmult a ∘L mulOp (fun x => φ x - s x)‖ :=
        norm_sub_le _ _
    _ ≤ ‖mulOp (fun x => φ x - s x)‖ * ‖fmult a‖ + ‖fmult a‖ * ‖mulOp (fun x => φ x - s x)‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ε / (2 * (M + 1)) * M + M * (ε / (2 * (M + 1))) :=
        add_le_add (mul_le_mul hdn han (norm_nonneg _) (by positivity))
          (mul_le_mul han hdn (norm_nonneg _) hM0)
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, mul_div_assoc', ← add_div, div_le_iff₀ (by positivity)]
        nlinarith

/-! ### Mollification -/

/-- Every continuous compactly supported function is a uniform limit of Schwartz functions. -/
theorem exists_schwartz_near {φ : Rm m → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) : ∃ s : 𝓢(Rm m, ℂ), ∀ x, ‖φ x - s x‖ ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) ε hε
  let β : ContDiffBump (0 : Rm m) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set f := β.normed volume
  set c := convolution f φ (ContinuousLinearMap.lsmul ℝ ℝ) volume with hcdef
  have hcs : ContDiff ℝ (⊤ : ℕ∞) c :=
    β.hasCompactSupport_normed.contDiff_convolution_left _ β.contDiff_normed hc.locallyIntegrable
  have hcc : HasCompactSupport c := β.hasCompactSupport_normed.convolution _ hs
  refine ⟨hcc.toSchwartzMap hcs, fun x => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact β.dist_normed_convolution_le hc.aestronglyMeasurable fun y hy =>
    (hδε (by simpa [dist_comm] using hy)).le

/-- **Commutator compactness for continuous compactly supported `φ`.** -/
theorem isCC_commutator_of_compactSupport {φ : Rm m → ℂ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) {a : Rm m → ℂ} (ha : Bdd a) (hsv : SlowlyVarying a) :
    IsCC (mulOp φ ∘L fmult a - fmult a ∘L mulOp φ) := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  have hφ : Bdd φ := ⟨hc.aestronglyMeasurable, max C 0, fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _⟩
  exact isCC_commutator hφ (fun ε hε => exists_schwartz_near hc hs hε) ha hsv

lemma bdd_of_compactSupport {φ : Rm m → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Bdd φ := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.aestronglyMeasurable, max C 0, fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _⟩

lemma memLp_two_of_compactSupport {φ : Rm m → ℂ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) : MemLp φ 2 volume :=
  hc.memLp_of_hasCompactSupport hs

/-! ### Symbols vanishing at infinity -/

/-- **`φ a(D)` is completely continuous when `a(ξ) → 0` as `|ξ| → ∞`** (`φ ∈ L² ∩ L^∞`). -/
theorem isCC_mulOp_fmult_of_tendsto {φ : Rm m → ℂ} (hφ : Bdd φ) (hφ2 : MemLp φ 2 volume)
    {a : Rm m → ℂ} (ha : Bdd a) (h0 : ∀ ε > 0, ∃ R, ∀ ξ : Rm m, R ≤ ‖ξ‖ → ‖a ξ‖ ≤ ε) :
    IsCC (mulOp φ ∘L fmult a) := by
  obtain ⟨C₀, hC₀⟩ := hφ.2
  set C := max C₀ 0
  have hC : ∀ x, ‖φ x‖ ≤ C := fun x => (hC₀ x).trans (le_max_left _ _)
  refine IsCC.of_approx fun ε hε => ?_
  obtain ⟨R, hR⟩ := h0 (ε / (C + 1)) (by positivity)
  set χ := lowPass (m := m) R
  have hχB : Bdd (χ : Rm m → ℂ) := bdd_schwartz χ
  refine ⟨(mulOp φ ∘L fmult (χ : Rm m → ℂ)) ∘L fmult a,
    (isCC_mulOp_fmult_schwartz χ hφ hφ2).comp_right _, ?_⟩
  have hd : Bdd (fun ξ => a ξ - χ ξ * a ξ) := ha.sub (hχB.mul ha)
  have e : mulOp φ ∘L fmult a - (mulOp φ ∘L fmult (χ : Rm m → ℂ)) ∘L fmult a =
      mulOp φ ∘L fmult (fun ξ => a ξ - χ ξ * a ξ) := by
    rw [fmult_sub ha (hχB.mul ha), fmult_mul hχB ha, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
  rw [e]
  have hb : ∀ ξ, ‖a ξ - χ ξ * a ξ‖ ≤ ε / (C + 1) := by
    intro ξ
    by_cases hξ : ‖ξ‖ ≤ max R 1
    · rw [show χ ξ = 1 by simp only [χ, lowPass_apply, bump_eq_one hξ, Complex.ofReal_one],
        one_mul, sub_self, norm_zero]
      positivity
    · push Not at hξ
      have h1 := hR ξ (by linarith [le_max_left R 1])
      rw [show a ξ - χ ξ * a ξ = (1 - χ ξ) * a ξ by ring, norm_mul]
      have h0 := (bumpR R : ContDiffBump (0 : Rm m)).nonneg (x := ξ)
      have h2 := (bumpR R : ContDiffBump (0 : Rm m)).le_one (x := ξ)
      have h3 : ‖1 - χ ξ‖ ≤ 1 := by
        rw [show (1 : ℂ) - χ ξ = ((1 - (bumpR R : ContDiffBump (0 : Rm m)) ξ : ℝ) : ℂ) by
          simp only [χ, lowPass_apply]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> linarith
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h1
  calc ‖mulOp φ ∘L fmult (fun ξ => a ξ - χ ξ * a ξ)‖ ≤
        ‖mulOp φ‖ * ‖fmult (fun ξ => a ξ - χ ξ * a ξ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * (ε / (C + 1)) := mul_le_mul (norm_mulOp_le hφ (le_max_right _ _) hC)
        (norm_fmult_le hd (by positivity) hb) (norm_nonneg _) (le_max_right _ _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [le_max_right C₀ 0]

end VacuumTransport.Microlocal
