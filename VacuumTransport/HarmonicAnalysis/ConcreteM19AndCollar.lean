module

public import VacuumTransport.HarmonicAnalysis.ConcreteM12M19

/-!
# Concrete cap multipliers and the vector bound (M13)

* **The cap operator of Proposition 19** (`sumSpace`, `capRaw`, `capOperator`,
  `capOperator_isCapLinear`): the cap convolutions `f ↦ ((𝓕⁻¹χ_γ) ∗ f)_γ` are exactly linear on
  `L² + L^q` (every convolution integral converges absolutely by Hölder,
  `integrable_schwartz_translate_mul`) and are extended linearly to all functions.
* **The two endpoints** (`eLpNorm_capRaw_le`, `capRaw_schwartz_sq_le`, `eLpNorm_capRaw_two_le`):
  Young gives `‖𝒯f‖_{L^r(Y)} ≤ C_k N^{1/r} ‖f‖_r` from `‖𝓕⁻¹χ_γ‖₁ ≤ C_k`; Plancherel with bounded
  overlap `Σ_γ |χ_γ|² ≤ A` gives `‖𝒯f‖_{L²(Y)} ≤ √A ‖f‖₂`, first on Schwartz inputs and then on all
  of `L²` by density and Young.
* **`(M13)` derived** (`M13_capSum_concrete`, `M13_capSum_concrete_finset`, `M13_family_bound`):
  Riesz–Thorin (`M13_capSum_le_rieszThorin`) with these endpoints gives
  `Σ_γ ‖χ_γ(D)u‖₃³ ≤ √A^{3(1−θ)} C_k^{3θ} N^{1/(q−2)} ‖u‖₃³` for `q ≥ 3`, and with
  `N_δ ≤ N₀ δ^{−(m−1)}` the cap-count exponent in Proposition 19.
  Homogeneous multipliers and their use in the collar are treated in
  `HomogeneousCapM13` and `HomogeneousCollar`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

/-! ### The concrete cap operator on `L² + L^q` -/

section CapOperator

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A Schwartz kernel times an `L^p` function (`p ≥ 1`) is integrable after every translation. -/
lemma integrable_schwartz_translate_mul (K : 𝓢(E, ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℂ}
    (hf : MemLp f p volume) (x : E) : Integrable (fun y => K (x - y) * f y) volume := by
  have : ENNReal.HolderTriple (1 - p⁻¹)⁻¹ p 1 := ⟨by
    rw [inv_inv, inv_one]
    exact tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hp)⟩
  have hK : MemLp (fun y => K (x - y)) (1 - p⁻¹)⁻¹ volume :=
    (K.memLp _ volume).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  exact hK.integrable_mul hf

/-- The domain `L² + L^q` on which every cap convolution converges absolutely at every point. -/
def sumSpace (q : ℝ) : Submodule ℂ (E → ℂ) where
  carrier := {f | ∃ g h : E → ℂ, MemLp g 2 volume ∧ MemLp h (ENNReal.ofReal q) volume ∧ f = g + h}
  add_mem' := by
    rintro _ _ ⟨g₁, h₁, hg₁, hh₁, rfl⟩ ⟨g₂, h₂, hg₂, hh₂, rfl⟩
    exact ⟨g₁ + g₂, h₁ + h₂, hg₁.add hg₂, hh₁.add hh₂, by abel⟩
  zero_mem' := ⟨0, 0, MemLp.zero, MemLp.zero, by simp⟩
  smul_mem' := by
    rintro c _ ⟨g, h, hg, hh, rfl⟩
    exact ⟨c • g, c • h, hg.const_smul c, hh.const_smul c, smul_add c g h⟩

lemma mem_sumSpace_of_two {q : ℝ} {f : E → ℂ} (hf : MemLp f 2 volume) : f ∈ sumSpace q :=
  ⟨f, 0, hf, MemLp.zero, by simp⟩

lemma mem_sumSpace_of_q {q : ℝ} {f : E → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    f ∈ sumSpace q :=
  ⟨0, f, MemLp.zero, hf, by simp⟩

lemma integrable_of_mem_sumSpace (K : 𝓢(E, ℂ)) {q : ℝ} (hq : 1 ≤ q) {f : E → ℂ}
    (hf : f ∈ sumSpace q) (x : E) : Integrable (fun y => K (x - y) * f y) volume := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  have h1 := integrable_schwartz_translate_mul K one_le_two hg x
  have h2 := integrable_schwartz_translate_mul K
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq) hh x
  refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]; ring

variable {Γ : Type*}

/-- The cap kernels `𝓕⁻¹χ_γ`. -/
def capKer (χ : Γ → 𝓢(E, ℂ)) (γ : Γ) : 𝓢(E, ℂ) := 𝓕⁻ (χ γ)

lemma capKer_coe (χ : Γ → 𝓢(E, ℂ)) (γ : Γ) : ⇑(capKer χ γ) = 𝓕⁻ (⇑(χ γ)) :=
  SchwartzMap.fourierInv_coe _

/-- The vector of cap convolutions `(γ, x) ↦ ((𝓕⁻¹χ_γ) ∗ f)(x)`. -/
def capRaw (χ : Γ → 𝓢(E, ℂ)) (f : E → ℂ) (z : Γ × E) : ℂ := kconv (capKer χ z.1) f z.2

lemma capRaw_add (χ : Γ → 𝓢(E, ℂ)) {q : ℝ} (hq : 1 ≤ q) {f g : E → ℂ} (hf : f ∈ sumSpace q)
    (hg : g ∈ sumSpace q) : capRaw χ (f + g) = capRaw χ f + capRaw χ g := by
  funext z
  simp only [capRaw, Pi.add_apply, kconv_apply]
  rw [← integral_add (integrable_of_mem_sumSpace _ hq hf z.2)
    (integrable_of_mem_sumSpace _ hq hg z.2)]
  congr 1; funext y; ring

lemma capRaw_smul (χ : Γ → 𝓢(E, ℂ)) (c : ℂ) (f : E → ℂ) :
    capRaw χ (c • f) = c • capRaw χ f := by
  funext z
  simp only [capRaw, Pi.smul_apply, smul_eq_mul, kconv_apply]
  rw [← integral_const_mul]; congr 1; funext y; ring

/-- The cap convolutions as a `ℂ`-linear map on `L² + L^q` (exactly linear: the integrals converge
absolutely at every point). -/
def capLin (q : ℝ) (hq : 1 ≤ q) (χ : Γ → 𝓢(E, ℂ)) : sumSpace (m := m) q →ₗ[ℂ] (Γ × E → ℂ) where
  toFun f := capRaw χ f
  map_add' f g := capRaw_add χ hq f.2 g.2
  map_smul' c f := capRaw_smul χ c f

/-- **The cap operator `𝒯f = (χ_γ(D)f)_γ`** of Proposition 19: a linear extension to all functions
of the cap convolutions on `L² + L^q` (the values off `L² + L^q` never enter the interpolation). -/
def capOperator (q : ℝ) (hq : 1 ≤ q) (χ : Γ → 𝓢(E, ℂ)) : (E → ℂ) →ₗ[ℂ] (Γ × E → ℂ) :=
  Classical.choose (LinearMap.exists_extend (capLin q hq χ))

lemma capOperator_eq {q : ℝ} (hq : 1 ≤ q) (χ : Γ → 𝓢(E, ℂ)) {f : E → ℂ} (hf : f ∈ sumSpace q) :
    capOperator q hq χ f = capRaw χ f := by
  have h := LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (capLin q hq χ)))
    ⟨f, hf⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
  exact h

lemma capOperator_isCapLinear [MeasurableSpace Γ] {q : ℝ} (hq : 1 ≤ q) (χ : Γ → 𝓢(E, ℂ)) :
    IsCapLinear (fun f => capOperator q hq χ f) volume where
  add f g _ _ := Filter.EventuallyEq.of_eq (map_add _ f g)
  smul c f _ := Filter.EventuallyEq.of_eq (map_smul _ c f)

variable [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

lemma aestronglyMeasurable_capRaw (χ : Γ → 𝓢(E, ℂ)) {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (capRaw χ f) ((Measure.count : Measure Γ).prod volume) := by
  classical
  have h : capRaw χ f = ∑ γ, fun z : Γ × E =>
      (if z.1 = γ then (1 : ℂ) else 0) * kconv (capKer χ γ) f z.2 := by
    funext z
    simp [capRaw, Finset.sum_apply, ite_mul]
  rw [h]
  refine Finset.aestronglyMeasurable_sum _ fun γ _ => ?_
  refine AEStronglyMeasurable.mul ?_ ?_
  · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
    exact measurable_fst (measurableSet_singleton γ)
  · exact (aestronglyMeasurable_kconv (capKer χ γ).continuous.aestronglyMeasurable hf).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd

lemma capRaw_section (χ : Γ → 𝓢(E, ℂ)) (f : E → ℂ) (γ : Γ) :
    (fun x => capRaw χ f (γ, x)) = kconv (capKer χ γ) f := rfl

/-- **The `L^r` endpoint (Young)**: if every cap kernel has `‖𝓕⁻¹χ_γ‖₁ ≤ C_k`, then
`‖𝒯f‖_{L^r(Y)} ≤ C_k N^{1/r} ‖f‖_r` for `r ≥ 1`. -/
theorem eLpNorm_capRaw_le (χ : Γ → 𝓢(E, ℂ)) {Ck r : ℝ} (hr : 1 ≤ r) (hCk0 : 0 ≤ Ck)
    (hCk : ∀ γ, eLpNorm (⇑(capKer χ γ)) 1 volume ≤ ENNReal.ofReal Ck) {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (capRaw χ f) (ENNReal.ofReal r) ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (Ck * (Fintype.card Γ : ℝ) ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) volume := by
  have hr0 : 0 < r := by linarith
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  rw [← ENNReal.rpow_le_rpow_iff hr0, eLpNorm_count_prod_rpow (aestronglyMeasurable_capRaw χ hf) hr0]
  have hterm : ∀ γ, eLpNorm (fun x => capRaw χ f (γ, x)) (ENNReal.ofReal r) volume ^ r
      ≤ (ENNReal.ofReal Ck * eLpNorm f (ENNReal.ofReal r) volume) ^ r := fun γ => by
    rw [capRaw_section]
    refine ENNReal.rpow_le_rpow ?_ hr0.le
    refine (eLpNorm_kconv_le (capKer χ γ).integrable hf hr1).trans ?_
    gcongr
    exact hCk γ
  refine (Finset.sum_le_sum fun γ _ => hterm γ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.ofReal_mul hCk0,
    ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  have hN : ENNReal.ofReal ((Fintype.card Γ : ℝ) ^ (1 / r)) ^ r = (Fintype.card Γ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hr0.ne', Real.rpow_one, ENNReal.ofReal_natCast]
  rw [hN]; ring

/-- **Plancherel and bounded overlap on Schwartz inputs**: if `Σ_γ |χ_γ(ξ)|² ≤ A` for every `ξ`, then
`Σ_γ ‖(𝓕⁻¹χ_γ) ∗ g‖₂² ≤ A ‖g‖₂²`. -/
theorem capRaw_schwartz_sq_le (χ : Γ → 𝓢(E, ℂ)) {A : ℝ}
    (hA : ∀ ξ, ∑ γ, ‖χ γ ξ‖ ^ 2 ≤ A) (g : 𝓢(E, ℂ)) :
    ∑ γ, eLpNorm (kconv (capKer χ γ) g) (ENNReal.ofReal 2) volume ^ (2 : ℝ)
      ≤ ENNReal.ofReal A * eLpNorm (⇑g) (ENNReal.ofReal 2) volume ^ (2 : ℝ) := by
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hF : ∀ γ, eLpNorm (kconv (capKer χ γ) g) (ENNReal.ofReal 2) volume ^ (2 : ℝ)
      = ∫⁻ ξ, ‖χ γ ξ‖ₑ ^ (2 : ℝ) * ‖𝓕 (⇑g) ξ‖ₑ ^ (2 : ℝ) := fun γ => by
    set c := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g (capKer χ γ) with hc
    have hl := eLpNorm_rpow_eq_lintegral (𝓕 c : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
      (ν := volume) two_pos
    rw [h2] at hl
    rw [kconv_schwartz_eq, h2, ← eLpNorm_fourier_two c, hl]
    refine lintegral_congr fun ξ => ?_
    rw [fourier_kconv_schwartz, capKer, ← SchwartzMap.fourier_coe (𝓕⁻ (χ γ) : 𝓢(E, ℂ)),
      FourierTransform.fourier_fourierInv_eq, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hg : eLpNorm (⇑g) (ENNReal.ofReal 2) volume ^ (2 : ℝ) = ∫⁻ ξ, ‖𝓕 (⇑g) ξ‖ₑ ^ (2 : ℝ) := by
    have hl := eLpNorm_rpow_eq_lintegral (𝓕 g : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
      (ν := volume) two_pos
    rw [h2] at hl
    rw [h2, ← eLpNorm_fourier_two g, hl]
    rfl
  have hcont : ∀ γ, AEMeasurable (fun ξ => ‖χ γ ξ‖ₑ ^ (2 : ℝ) * ‖𝓕 (⇑g) ξ‖ₑ ^ (2 : ℝ)) volume :=
    fun γ => by
    have h1 : Continuous (𝓕 (⇑g)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).continuous
    have h0 : Continuous (χ γ) := (χ γ).continuous
    exact ((h0.eNorm.measurable.pow_const _).mul (h1.eNorm.measurable.pow_const _)).aemeasurable
  simp_rw [hF, hg]
  rw [← lintegral_finsetSum' _ fun γ _ => hcont γ, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← Finset.sum_mul]
  gcongr
  have hsum : ∑ γ, ‖χ γ ξ‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∑ γ, ‖χ γ ξ‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun γ _ => by positivity]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hsum]
  exact ENNReal.ofReal_le_ofReal (hA ξ)

/-- `‖𝒯g‖_{L²(Y)} ≤ √A ‖g‖₂` on Schwartz inputs (Plancherel and bounded overlap). -/
theorem eLpNorm_capRaw_schwartz_two_le (χ : Γ → 𝓢(E, ℂ)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ ξ, ∑ γ, ‖χ γ ξ‖ ^ 2 ≤ A) (g : 𝓢(E, ℂ)) :
    eLpNorm (capRaw χ g) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm (⇑g) (ENNReal.ofReal 2) volume := by
  rw [← ENNReal.rpow_le_rpow_iff (two_pos : (0 : ℝ) < 2),
    eLpNorm_count_prod_rpow (aestronglyMeasurable_capRaw χ g.continuous.aestronglyMeasurable)
      two_pos]
  refine (capRaw_schwartz_sq_le χ hA g).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
    Real.sq_sqrt hA0]

/-- **The `L²` endpoint of Proposition 19 on all of `L²`**: if `Σ_γ |χ_γ(ξ)|² ≤ A`, then
`‖𝒯f‖_{L²(Y)} ≤ √A ‖f‖₂` for every `f ∈ L²` (the Schwartz bound extended by density of smooth
compactly supported functions and Young's inequality for the error). -/
theorem eLpNorm_capRaw_two_le (χ : Γ → 𝓢(E, ℂ)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ ξ, ∑ γ, ‖χ γ ξ‖ ^ 2 ≤ A) {f : E → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (capRaw χ f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm f (ENNReal.ofReal 2) volume := by
  set Ck : ℝ := ∑ γ, (eLpNorm (⇑(capKer χ γ)) 1 volume).toReal with hCkdef
  have hCk0 : 0 ≤ Ck := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hCk : ∀ γ, eLpNorm (⇑(capKer χ γ)) 1 volume ≤ ENNReal.ofReal Ck := fun γ => by
    rw [← ENNReal.ofReal_toReal ((capKer χ γ).memLp 1 volume).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
      (f := fun γ => (eLpNorm (⇑(capKer χ γ)) 1 volume).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ γ))
  set B : ℝ := Ck * (Fintype.card Γ : ℝ) ^ (1 / (2 : ℝ)) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hsA := Real.sqrt_nonneg A
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ := ε / (Real.sqrt A + B + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g₀, hg1, hg2, hg3⟩ := hf.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two hδ0
  set g : 𝓢(E, ℂ) := hg1.toSchwartzMap hg2 with hgdef
  have hgc : (⇑g : E → ℂ) = g₀ := rfl
  have hfg : MemLp (f - ⇑g) 2 volume := hf.sub (g.memLp 2 volume)
  have hsplit : capRaw χ f = capRaw χ g + capRaw χ (f - ⇑g) := by
    rw [← capRaw_add χ (q := 2) one_le_two (mem_sumSpace_of_two (g.memLp 2 volume))
      (mem_sumSpace_of_two hfg)]
    congr 1; abel
  have hgh : eLpNorm (⇑g) (ENNReal.ofReal 2) volume
      ≤ eLpNorm f (ENNReal.ofReal 2) volume + ENNReal.ofReal δ := by
    have : (⇑g : E → ℂ) = f - (f - ⇑g) := by abel
    rw [this, h2]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [← hgc] at hg3
    gcongr
  have hfg3 : eLpNorm (f - ⇑g) (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal δ := by
    rw [h2, hgc]; exact hg3
  calc eLpNorm (capRaw χ f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod volume)
      = eLpNorm (capRaw χ g + capRaw χ (f - ⇑g)) (ENNReal.ofReal 2)
          ((Measure.count : Measure Γ).prod volume) := by rw [hsplit]
    _ ≤ eLpNorm (capRaw χ g) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod volume)
          + eLpNorm (capRaw χ (f - ⇑g)) (ENNReal.ofReal 2)
            ((Measure.count : Measure Γ).prod volume) := by
        rw [h2]; exact eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm (⇑g) (ENNReal.ofReal 2) volume
          + ENNReal.ofReal B * eLpNorm (f - ⇑g) (ENNReal.ofReal 2) volume :=
        add_le_add (eLpNorm_capRaw_schwartz_two_le χ hA0 hA g)
          (eLpNorm_capRaw_le χ one_le_two hCk0 hCk hfg.aestronglyMeasurable)
    _ ≤ ENNReal.ofReal (Real.sqrt A) * (eLpNorm f (ENNReal.ofReal 2) volume + ENNReal.ofReal δ)
          + ENNReal.ofReal B * ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (Real.sqrt A) * eLpNorm f (ENNReal.ofReal 2) volume
          + ENNReal.ofReal ((Real.sqrt A + B) * δ) := by
        rw [mul_add, add_assoc, ← ENNReal.ofReal_mul hsA, ← ENNReal.ofReal_mul hB0,
          ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm f (ENNReal.ofReal 2) volume + ε := by
        gcongr
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal, hδ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hε]

/-- **Proposition 19 `(M13)` for concrete cap multipliers, with both endpoints derived**: if the cap
symbols overlap boundedly in frequency, `Σ_γ |χ_γ(ξ)|² ≤ A`, and their kernels are uniformly in
`L¹`, `‖𝓕⁻¹χ_γ‖₁ ≤ C_k`, then for every `q ≥ 3` and Schwartz `u`,
`Σ_γ ‖χ_γ(D)u‖₃³ ≤ √A^{3(1−θ)} C_k^{3θ} N^{1/(q−2)} ‖u‖₃³`, `θ = q/(3(q−2))`, `N = #Γ`. The `L²`
endpoint is Plancherel with bounded overlap, the `L^q` endpoint is Young, and the interpolation is
`M13_capSum_le_rieszThorin`. -/
theorem M13_capSum_concrete (χ : Γ → 𝓢(E, ℂ)) {q A Ck : ℝ} (hq : 3 ≤ q) (hA : 0 < A)
    (hover : ∀ ξ, ∑ γ, ‖χ γ ξ‖ ^ 2 ≤ A) (hCk : 0 < Ck)
    (hker : ∀ γ, eLpNorm (⇑(capKer χ γ)) 1 volume ≤ ENNReal.ofReal Ck) (u : 𝓢(E, ℂ)) :
    ∑ γ, eLpNorm (symbolOp (χ γ) u) 3 volume ^ (3 : ℝ)
      ≤ ENNReal.ofReal (Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2))) * eLpNorm (⇑u) 3 volume ^ (3 : ℝ) := by
  have hq1 : 1 ≤ q := by linarith
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have h₂ : ∀ f, AEStronglyMeasurable f volume →
      eLpNorm (capOperator q hq1 χ f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod volume)
        ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm f (ENNReal.ofReal 2) volume := by
    intro f _
    by_cases hf : MemLp f (ENNReal.ofReal 2) volume
    · have hf2 : MemLp f 2 volume := by rwa [ENNReal.ofReal_ofNat] at hf
      rw [capOperator_eq hq1 χ (mem_sumSpace_of_two hf2)]
      exact eLpNorm_capRaw_two_le χ hA.le hover hf2
    · rw [not_lt_top_iff.1 hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hsqrt).ne']
      exact le_top
  have h_q : ∀ f, AEStronglyMeasurable f volume →
      eLpNorm (capOperator q hq1 χ f) (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod volume)
        ≤ ENNReal.ofReal (Ck * (Fintype.card Γ : ℝ) ^ (1 / q))
          * eLpNorm f (ENNReal.ofReal q) volume := by
    intro f hfm
    by_cases hf : MemLp f (ENNReal.ofReal q) volume
    · rw [capOperator_eq hq1 χ (mem_sumSpace_of_q hf)]
      exact eLpNorm_capRaw_le χ hq1 hCk.le hker hfm
    · rcases isEmpty_or_nonempty Γ with hΓ | hΓ
      · rw [Measure.eq_zero_of_isEmpty (Measure.count : Measure Γ), Measure.zero_prod,
          eLpNorm_measure_zero]
        exact bot_le
      · have hpos : 0 < Ck * (Fintype.card Γ : ℝ) ^ (1 / q) :=
          mul_pos hCk (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
        rw [not_lt_top_iff.1 hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
        exact le_top
  have h := M13_capSum_le_rieszThorin (capOperator_isCapLinear hq1 χ) hq hsqrt.le hCk.le h₂ h_q
    (u.memLp 3 volume)
  have hSu : ∀ γ, (fun x => capOperator q hq1 χ u (γ, x)) = symbolOp (χ γ) u := fun γ => by
    rw [capOperator_eq hq1 χ (mem_sumSpace_of_two (u.memLp 2 volume)), capRaw_section, capKer_coe,
      symbolOp_schwartz_eq_kconv]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun γ _ => ?_)) h
  exact congrArg (fun F => eLpNorm F 3 volume ^ (3 : ℝ)) (hSu γ).symm

end CapOperator

/-! ### `(M13)` for finite cap families -/

section CapFinset

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma rpow_three_eq (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma eLpNorm_symbolOp_schwartz_ne_top (χ u : 𝓢(E, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (symbolOp χ u) p volume ≠ ⊤ := by
  rw [← capOp_eq_symbolOp]; exact ((capOp χ u).memLp p volume).eLpNorm_ne_top

/-- **`(M13)` over a finite cap set, real form**: under the bounded-overlap and uniform-kernel
hypotheses, `Σ_{γ∈s} ‖χ_γ(D)u‖₃³ ≤ √A^{3(1−θ)} C_k^{3θ} (#s)^{1/(q−2)} ‖u‖₃³`. -/
theorem M13_capSum_concrete_finset {ι : Type*} (s : Finset ι) (χ : ι → 𝓢(E, ℂ)) {q A Ck : ℝ}
    (hq : 3 ≤ q) (hA : 0 < A) (hover : ∀ ξ, ∑ γ ∈ s, ‖χ γ ξ‖ ^ 2 ≤ A) (hCk : 0 < Ck)
    (hker : ∀ γ ∈ s, eLpNorm (𝓕⁻ (⇑(χ γ))) 1 volume ≤ ENNReal.ofReal Ck) (u : 𝓢(E, ℂ)) :
    ∑ γ ∈ s, (eLpNorm (symbolOp (χ γ) u) 3 volume).toReal ^ 3
      ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q)
        * (s.card : ℝ) ^ (1 / (q - 2)) * (eLpNorm (⇑u) 3 volume).toReal ^ 3 := by
  let _ : MeasurableSpace s := ⊤
  have _ : MeasurableSingletonClass s := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h := M13_capSum_concrete (Γ := s) (fun γ => χ γ) hq hA
    (fun ξ => by rw [Finset.sum_coe_sort s (fun γ => ‖χ γ ξ‖ ^ 2)]; exact hover ξ) hCk
    (fun γ => by rw [capKer_coe]; exact hker γ γ.2) u
  have hK : 0 ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q)
      * (Fintype.card s : ℝ) ^ (1 / (q - 2)) := by positivity
  have hfin : ∀ γ : s, eLpNorm (symbolOp (χ γ) u) 3 volume ^ (3 : ℝ) ≠ ⊤ := fun γ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (eLpNorm_symbolOp_schwartz_ne_top _ _ _)
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (u.memLp 3 volume).eLpNorm_ne_top)) h
  rw [ENNReal.toReal_sum fun γ _ => hfin γ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_rpow] at hR
  simp_rw [← ENNReal.toReal_rpow, rpow_three_eq, Fintype.card_coe] at hR
  rwa [Finset.sum_coe_sort s (fun γ => (eLpNorm (symbolOp (χ γ) u) 3 volume).toReal ^ 3)] at hR

/-- The cap count `N_δ ≤ N₀ δ^{−(m−1)}` turns `N_δ^{1/(q−2)}` into `N₀^{1/(q−2)} δ^{−(m−1)/(q−2)}`. -/
lemma card_rpow_le {N : ℕ} {Nc δ q a : ℝ} (hNc : 0 ≤ Nc) (hδ : 0 < δ) (hq : 2 < q)
    (hN : (N : ℝ) ≤ Nc * δ ^ (-a)) :
    (N : ℝ) ^ (1 / (q - 2)) ≤ Nc ^ (1 / (q - 2)) * δ ^ (-a / (q - 2)) := by
  have hq2 : 0 < q - 2 := by linarith
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hNc (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
  congr 2; ring

/-- **`(M13)` with a prescribed upper bound on the cap count**. -/
theorem M13_family_bound {ι : Type*} (s : Finset ι) (χ : ι → 𝓢(E, ℂ)) {q A Ck Nc U δ : ℝ}
    (hq : 3 ≤ q) (hA : 0 < A) (hover : ∀ ξ, ∑ γ ∈ s, ‖χ γ ξ‖ ^ 2 ≤ A) (hCk : 0 < Ck)
    (hker : ∀ γ ∈ s, eLpNorm (𝓕⁻ (⇑(χ γ))) 1 volume ≤ ENNReal.ofReal Ck) (hNc : 0 ≤ Nc)
    (hδ : 0 < δ) (hcard : (s.card : ℝ) ≤ Nc * δ ^ (-((m : ℝ) - 1))) (u : 𝓢(E, ℂ)) (hU : 0 ≤ U)
    (hu : eLpNorm (⇑u) 3 volume ≤ ENNReal.ofReal U) :
    ∑ γ ∈ s, (eLpNorm (symbolOp (χ γ) u) 3 volume).toReal ^ 3
      ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q) * Nc ^ (1 / (q - 2))
        * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3 := by
  refine (M13_capSum_concrete_finset s χ hq hA hover hCk hker u).trans ?_
  have hc := card_rpow_le (q := q) hNc hδ (by linarith) hcard
  have hu' : (eLpNorm (⇑u) 3 volume).toReal ^ 3 ≤ U ^ 3 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hU hu) 3
  have hK : 0 ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q) := by positivity
  calc Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q) * (s.card : ℝ) ^ (1 / (q - 2))
        * (eLpNorm (⇑u) 3 volume).toReal ^ 3
      ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * Ck ^ (3 * capTheta q)
        * (Nc ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2))) * U ^ 3 := by
        gcongr
    _ = _ := by ring

end CapFinset

section SmoothCutoffs

/-- The complexified bump `f ∈ C_c^∞` as a Schwartz function. -/
def bumpSchwartz {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : ContDiffBump (0 : F)) : 𝓢(F, ℂ) :=
  (f.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.contDiff)

lemma bumpSchwartz_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : ContDiffBump (0 : F)) (x : F) :
    bumpSchwartz f x = ((f x : ℝ) : ℂ) := rfl

lemma norm_bumpSchwartz_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : ContDiffBump (0 : F)) (x : F) : ‖bumpSchwartz f x‖ ≤ 1 := by
  rw [bumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg f.nonneg]; exact f.le_one

lemma support_bumpSchwartz_subset {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : ContDiffBump (0 : F)) :
    Function.support (bumpSchwartz f) ⊆ ball 0 f.rOut := by
  intro x hx
  rw [← f.support_eq]
  rw [Function.mem_support, bumpSchwartz_apply] at hx
  exact Function.mem_support.2 fun h => hx (by rw [h]; simp)

variable (m : ℕ)

/-- The cap cutoff: one on `B(0, 4)`, supported in `B(0, 5)`. -/
def capBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := ⟨4, 5, by norm_num, by norm_num⟩

/-- `χ₀ = capBump` as a Schwartz function. -/
def capW : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := bumpSchwartz (capBump m)

lemma capW_eq_one {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ‖ξ‖ ≤ 4) : capW m ξ = 1 := by
  rw [capW, bumpSchwartz_apply, (capBump m).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]; exact hξ)]
  simp

lemma eLpNorm_fourierInv_capW_ne_top :
    eLpNorm (𝓕⁻ (⇑(capW m))) 1 volume ≠ ⊤ := by
  rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ (capW m)).memLp 1 volume).eLpNorm_ne_top

end SmoothCutoffs

end VacuumTransport

end
