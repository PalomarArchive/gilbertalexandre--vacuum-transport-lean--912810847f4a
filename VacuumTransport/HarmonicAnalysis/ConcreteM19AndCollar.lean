module

public import VacuumTransport.HarmonicAnalysis.ConcreteM12M19

/-!
# Concrete `(M13)`, Theorem 32 with both inputs derived, and concrete Proposition 28 `(M19)`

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
  `N_δ ≤ N₀ δ^{−(m−1)}` the exact `M13_*` fields of `CollarCaplocData`.
* **Theorem 32 with Lemma 20 and `(M13)` derived** (`ConcreteCollarData`,
  `ConcreteCollarData.toCollarCaplocData`, `ConcreteCollarData.collar_bound`), with a compiled
  non-degenerate witness on `ℝ⁴`, `q = 6` (`concreteCollarWitness`, `exists_concreteCollar_witness`):
  one cap, bump cutoffs, the joint symbol `δ Φ₀` with `Φ₀` a bump in `B(0, 2) ⊂ ℝ⁸`.
* **Proposition 28 `(M19)` from concrete operators** (`ConcreteMixedData`,
  `ConcreteMixedData.toMixedTestInputs`, `M19_concrete_tendsto_zero`): the square-function and
  maximal pieces are moduli of genuine operators on Schwartz inputs (angular multiplier, band-dilated
  Mikhlin multipliers, the band commutator of Lemma 27), and every `L^r` bound and both vanishing
  limits of `MixedTestInputs` are proved from `mikhlin_multiplier_Lp`, `mikhlin_dilate_Lp` and
  `M20_band`. Compiled witness on `ℝ⁴`, `p = 4`, with Riesz transforms (degree-zero homogeneity via
  `mikhlinSymbol_of_homogeneous_zero`) and a Lipschitz bump coefficient (`mixedWitness`,
  `exists_concreteMixed_witness`).

Still hypotheses: in `ConcreteCollarData`, the geometric facts of the caps (bounded frequency
overlap, uniform kernel `L¹` bound, the cap count, the rescaled symbol bound `𝔅 ≤ C_σ δ` and the
insertion identity); in `ConcreteMixedData`, the testing identity `split` and the pointwise
dominations `dom₁`–`dom₃`, `comm` (Cauchy–Schwarz in `k`, maximal and Hajłasz kernel bounds), with
the square functions modelled by a single band per term.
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

/-! ### `(M13)` in the real form of `CollarCaplocData` -/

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

/-- **`(M13)` in the exact form of the `M13_*` fields of `CollarCaplocData`**, derived. -/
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

/-! ### Theorem 32 with `caploc` and `(M13)` both derived -/

section ConcreteCollar

/-- **Concrete collar data with `(M13)` derived.** The fields of `CollarCaplocData` except the three
`(M13)` cap-sum bounds, which are replaced by checkable properties of the concrete cap symbols:
bounded overlap `Σ_γ |χ_γ(ξ)|² ≤ A_ov` (the `L²` endpoint, via Plancherel), uniform kernel bounds
`‖𝓕⁻¹χ_γ‖₁ ≤ C_k` (the `L^q` endpoint, via Young; for anisotropic box cuts this is
`eLpNorm_fourierInv_boxCut`), the cap count `N_δ ≤ N₀ δ^{−(m−1)}`, and `sup_i ‖u_i‖₃ ≤ U`. -/
structure ConcreteCollarData (m : ℕ) (q : ℝ) (ι : Type*) [DecidableEq ι] where
  hq : 3 ≤ q
  u : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  caps : ℝ → Finset ι
  pairs : ℝ → Finset (ι × ι)
  pairs_sub : ∀ δ, pairs δ ⊆ caps δ ×ˢ caps δ
  Mov : ℕ
  partners_fst : ∀ δ γ, ((pairs δ).filter fun pr => pr.1 = γ).card ≤ Mov
  partners_snd : ∀ δ γ, ((pairs δ).filter fun pr => pr.2 = γ).card ≤ Mov
  Φt : ℕ → ℝ → ι → ι → EuclideanSpace ℝ (Fin (m + m)) → ℂ
  smooth : ∀ K δ γ γ', ContDiff ℝ ∞ (Φt K δ γ γ')
  supp : ∀ K δ γ γ', Function.support (Φt K δ γ γ') ⊆ closedBall 0 2
  Bnorm : ℝ → ι → ι → ℝ
  deriv_le : ∀ K δ γ γ', ∀ b ≤ m + m + 1, ∀ v, ‖iteratedFDeriv ℝ b (Φt K δ γ γ') v‖ ≤ Bnorm δ γ γ'
  Cσ : ℝ
  Cσ_nonneg : 0 ≤ Cσ
  Bnorm_le : ∀ δ γ γ', 0 < δ → δ ≤ 1 → Bnorm δ γ γ' ≤ Cσ * δ
  L₁ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  L₂ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)
  L₁_sa : ∀ δ γ γ' x y, ⟪L₁ δ γ γ' x, y⟫ = ⟪x, L₁ δ γ γ' y⟫
  L₂_sa : ∀ δ γ γ' x y, ⟪L₂ δ γ γ' x, y⟫ = ⟪x, L₂ δ γ γ' y⟫
  c₁ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m)
  c₂ : ℝ → ι → ι → EuclideanSpace ℝ (Fin m)
  φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  φ_one : ∀ ξ, ‖ξ‖ ≤ 2 → φ ξ = 1
  χa : ℝ → ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  χb : ℝ → ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  χc : ℝ → ι → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  insert : ∀ K δ γ γ' ξ₁ ξ₂,
    Φt K δ γ γ' (jn (L₁ δ γ γ' (ξ₁ - c₁ δ γ γ')) (L₂ δ γ γ' (ξ₂ - c₂ δ γ γ')))
      * (χa δ γ ξ₁ * χb δ γ' ξ₂ * χc δ γ' (-(ξ₁ + ξ₂)))
    = Φt K δ γ γ' (jn (L₁ δ γ γ' (ξ₁ - c₁ δ γ γ')) (L₂ δ γ γ' (ξ₂ - c₂ δ γ γ')))
  /-- Bounded overlap of the three cap families in frequency (the `L²` endpoint). -/
  Aov : ℝ
  Aov_pos : 0 < Aov
  overlap_a : ∀ δ ξ, ∑ γ ∈ caps δ, ‖χa δ γ ξ‖ ^ 2 ≤ Aov
  overlap_b : ∀ δ ξ, ∑ γ ∈ caps δ, ‖χb δ γ ξ‖ ^ 2 ≤ Aov
  overlap_c : ∀ δ ξ, ∑ γ ∈ caps δ, ‖χc δ γ ξ‖ ^ 2 ≤ Aov
  /-- Uniform `L¹` bounds on the cap kernels (the `L^q` endpoint). -/
  Ck : ℝ
  Ck_pos : 0 < Ck
  ker_a : ∀ δ γ, eLpNorm (𝓕⁻ (⇑(χa δ γ))) 1 volume ≤ ENNReal.ofReal Ck
  ker_b : ∀ δ γ, eLpNorm (𝓕⁻ (⇑(χb δ γ))) 1 volume ≤ ENNReal.ofReal Ck
  ker_c : ∀ δ γ, eLpNorm (𝓕⁻ (⇑(χc δ γ))) 1 volume ≤ ENNReal.ofReal Ck
  /-- The cap count `N_δ ≤ N₀ δ^{−(m−1)}`. -/
  Ncount : ℝ
  Ncount_nonneg : 0 ≤ Ncount
  caps_card : ∀ δ, 0 < δ → δ ≤ 1 → ((caps δ).card : ℝ) ≤ Ncount * δ ^ (-((m : ℝ) - 1))
  U : ℝ
  U_nonneg : 0 ≤ U
  u_le : ∀ i, eLpNorm (⇑(u i)) 3 volume ≤ ENNReal.ofReal U

namespace ConcreteCollarData

variable {m : ℕ} {q : ℝ} {ι : Type*} [DecidableEq ι] (D : ConcreteCollarData m q ι)

/-- The `(M13)` constant `√A_ov^{3(1−θ)} C_k^{3θ} N₀^{1/(q−2)}`. -/
def Cq : ℝ :=
  Real.sqrt D.Aov ^ (3 * (1 - capTheta q)) * D.Ck ^ (3 * capTheta q) * D.Ncount ^ (1 / (q - 2))

lemma Cq_nonneg : 0 ≤ D.Cq := by
  have := D.Ncount_nonneg; have := D.Ck_pos
  unfold Cq; positivity

/-- **`CollarCaplocData` with every `(M13)` field derived** from `M13_family_bound` (Riesz–Thorin
with Plancherel and Young endpoints); `caploc` is then Lemma 20 through `CollarCaplocData.toInputs`. -/
def toCollarCaplocData : CollarCaplocData m q ι where
  u := D.u
  caps := D.caps
  pairs := D.pairs
  pairs_sub := D.pairs_sub
  Mov := D.Mov
  partners_fst := D.partners_fst
  partners_snd := D.partners_snd
  Φt := D.Φt
  smooth := D.smooth
  supp := D.supp
  Bnorm := D.Bnorm
  deriv_le := D.deriv_le
  Cσ := D.Cσ
  Cσ_nonneg := D.Cσ_nonneg
  Bnorm_le := D.Bnorm_le
  L₁ := D.L₁
  L₂ := D.L₂
  L₁_sa := D.L₁_sa
  L₂_sa := D.L₂_sa
  c₁ := D.c₁
  c₂ := D.c₂
  φ := D.φ
  φ_one := D.φ_one
  χa := D.χa
  χb := D.χb
  χc := D.χc
  insert := D.insert
  Cq := D.Cq
  Cq_nonneg := D.Cq_nonneg
  U := D.U
  M13_a i δ hδ0 _ := M13_family_bound (D.caps δ) (D.χa δ) D.hq D.Aov_pos (D.overlap_a δ) D.Ck_pos
    (fun γ _ => D.ker_a δ γ) D.Ncount_nonneg hδ0 (D.caps_card δ hδ0 ‹_›) (D.u i) D.U_nonneg (D.u_le i)
  M13_b i δ hδ0 _ := M13_family_bound (D.caps δ) (D.χb δ) D.hq D.Aov_pos (D.overlap_b δ) D.Ck_pos
    (fun γ _ => D.ker_b δ γ) D.Ncount_nonneg hδ0 (D.caps_card δ hδ0 ‹_›) (D.u i) D.U_nonneg (D.u_le i)
  M13_c i δ hδ0 _ := M13_family_bound (D.caps δ) (D.χc δ) D.hq D.Aov_pos (D.overlap_c δ) D.Ck_pos
    (fun γ _ => D.ker_c δ γ) D.Ncount_nonneg hδ0 (D.caps_card δ hδ0 ‹_›) (D.u i) D.U_nonneg (D.u_le i)

/-- **Theorem 32 (`thm:diag`) with Lemma 20 and `(M13)` both derived**: whenever
`2^{3−K} ≤ δ ≤ 1`, `|Σ_{(γ,γ')} Re Λ_{Φ_{γγ'}}(u_i, u_i, u_i)| ≤ C_diag δ^{1−(m−1)/(q−2)}`. -/
theorem collar_bound (i K : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 8 * (1 / 2 : ℝ) ^ K ≤ δ) :
    |∑ pr ∈ D.pairs δ, D.toCollarCaplocData.pairing i K δ pr.1 pr.2|
      ≤ D.toCollarCaplocData.toInputs.Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2)) :=
  D.toCollarCaplocData.collar_bound i K hδ0 hδ1 hK

end ConcreteCollarData

end ConcreteCollar

/-! ### A compiled witness for `ConcreteCollarData` -/

section CollarWitness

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

/-- The joint symbol profile on `ℝ^{2m}`: one on `B(0, 1)`, supported in `B(0, 2)`. -/
def symBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + m))) := ⟨1, 2, by norm_num, by norm_num⟩

/-- `χ₀ = capBump` as a Schwartz function. -/
def capW : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := bumpSchwartz (capBump m)

/-- `Φ₀ = symBump` as a Schwartz function. -/
def symW : 𝓢(EuclideanSpace ℝ (Fin (m + m)), ℂ) := bumpSchwartz (symBump m)

/-- The `C^{2m+1}` bound of `Φ₀`. -/
def symWBound : ℝ := ∑ b ∈ Finset.range (m + m + 2), SchwartzMap.seminorm ℝ 0 b (symW m)

lemma symWBound_nonneg : 0 ≤ symWBound m := Finset.sum_nonneg fun _ _ => apply_nonneg _ _

lemma norm_iteratedFDeriv_symW_le {b : ℕ} (hb : b ≤ m + m + 1) (v) :
    ‖iteratedFDeriv ℝ b (⇑(symW m)) v‖ ≤ symWBound m :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (symW m) b v).trans
    (Finset.single_le_sum (f := fun b => SchwartzMap.seminorm ℝ 0 b (symW m))
      (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))

lemma capW_eq_one {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ‖ξ‖ ≤ 4) : capW m ξ = 1 := by
  rw [capW, bumpSchwartz_apply, (capBump m).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]; exact hξ)]
  simp

lemma eLpNorm_fourierInv_capW_ne_top :
    eLpNorm (𝓕⁻ (⇑(capW m))) 1 volume ≠ ⊤ := by
  rw [← SchwartzMap.fourierInv_coe]; exact ((𝓕⁻ (capW m)).memLp 1 volume).eLpNorm_ne_top

/-- **A compiled `ConcreteCollarData` witness** on `ℝ^m` (`1 ≤ m`, `q = 6`): one cap, the bump
cutoff `χ₀ = 1` on `B(0, 4)` for the three families and for `φ`, the joint symbol
`Φ̃ = δ Φ₀` with `Φ₀` a bump supported in `B(0, 2)` (so `𝔅 = δ ‖Φ₀‖_{C^{2m+1}}`), identity box maps
and zero centres, and the constant input `u_i = χ₀`. -/
def concreteCollarWitness (hm : 1 ≤ m) : ConcreteCollarData m 6 ℕ where
  hq := by norm_num
  u _ := capW m
  caps _ := {0}
  pairs _ := {(0, 0)}
  pairs_sub _ := by simp
  Mov := 1
  partners_fst _ _ := (Finset.card_filter_le _ _).trans (by simp)
  partners_snd _ _ := (Finset.card_filter_le _ _).trans (by simp)
  Φt _ δ _ _ := (δ : ℂ) • ⇑(symW m)
  smooth _ δ _ _ := ((symW m).smooth ⊤).const_smul (δ : ℂ)
  supp _ δ _ _ := (Function.support_const_smul_subset _ _).trans
    ((support_bumpSchwartz_subset _).trans ball_subset_closedBall)
  Bnorm δ _ _ := |δ| * symWBound m
  deriv_le _ δ _ _ b hb v := by
    rw [iteratedFDeriv_const_smul_apply
      ((((symW m).smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt)]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_symW_le m hb v) (abs_nonneg _)
  Cσ := symWBound m
  Cσ_nonneg := symWBound_nonneg m
  Bnorm_le δ _ _ hδ0 _ := by rw [abs_of_pos hδ0, mul_comm]
  L₁ _ _ _ := ContinuousLinearEquiv.refl ℝ _
  L₂ _ _ _ := ContinuousLinearEquiv.refl ℝ _
  L₁_sa _ _ _ _ _ := rfl
  L₂_sa _ _ _ _ _ := rfl
  c₁ _ _ _ := 0
  c₂ _ _ _ := 0
  φ := capW m
  φ_one ξ hξ := capW_eq_one m (by linarith)
  χa _ _ := capW m
  χb _ _ := capW m
  χc _ _ := capW m
  insert _ δ _ _ ξ₁ ξ₂ := by
    simp only [ContinuousLinearEquiv.coe_refl', id, sub_zero, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : symW m (jn ξ₁ ξ₂) = 0
    · rw [h0]; ring
    · have hmem := support_bumpSchwartz_subset (symBump m) (Function.mem_support.2 h0)
      rw [mem_ball, dist_zero_right] at hmem
      have h1 : ‖ξ₁‖ ≤ 2 := (norm_le_norm_jn_left _ _).trans hmem.le
      have h2 : ‖ξ₂‖ ≤ 2 := (norm_le_norm_jn_right _ _).trans hmem.le
      have h3 : ‖-(ξ₁ + ξ₂)‖ ≤ 4 := by
        rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith)
      rw [capW_eq_one m (by linarith), capW_eq_one m (by linarith), capW_eq_one m h3]
      ring
  Aov := 1
  Aov_pos := one_pos
  overlap_a _ ξ := by
    rw [Finset.sum_singleton]; exact pow_le_one₀ (norm_nonneg _) (norm_bumpSchwartz_le _ ξ)
  overlap_b _ ξ := by
    rw [Finset.sum_singleton]; exact pow_le_one₀ (norm_nonneg _) (norm_bumpSchwartz_le _ ξ)
  overlap_c _ ξ := by
    rw [Finset.sum_singleton]; exact pow_le_one₀ (norm_nonneg _) (norm_bumpSchwartz_le _ ξ)
  Ck := (eLpNorm (𝓕⁻ (⇑(capW m))) 1 volume).toReal + 1
  Ck_pos := by positivity
  ker_a _ _ := (ENNReal.le_ofReal_iff_toReal_le (eLpNorm_fourierInv_capW_ne_top m)
    (by positivity)).2 (by linarith)
  ker_b _ _ := (ENNReal.le_ofReal_iff_toReal_le (eLpNorm_fourierInv_capW_ne_top m)
    (by positivity)).2 (by linarith)
  ker_c _ _ := (ENNReal.le_ofReal_iff_toReal_le (eLpNorm_fourierInv_capW_ne_top m)
    (by positivity)).2 (by linarith)
  Ncount := 1
  Ncount_nonneg := zero_le_one
  caps_card δ hδ0 hδ1 := by
    rw [Finset.card_singleton, Nat.cast_one, one_mul]
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  U := (eLpNorm (⇑(capW m)) 3 volume).toReal
  U_nonneg := ENNReal.toReal_nonneg
  u_le _ := (ENNReal.ofReal_toReal ((capW m).memLp 3 volume).eLpNorm_ne_top).ge

/-- **Theorem 32 has a compiled, non-degenerate witness with `(M13)` derived**: on `ℝ⁴` with
`q = 6`, the concrete data has a nonzero joint symbol (`Φ̃(0) = δ`), a nonzero input (`u_i(0) = 1`),
a nonempty cap set, and the collar bound holds for every `i`, `K` with `2^{3−K} ≤ δ ≤ 1`. -/
theorem exists_concreteCollar_witness :
    ∃ D : ConcreteCollarData 4 6 ℕ, D.Φt 0 (1 / 2) 0 0 0 = 1 / 2 ∧ D.u 0 0 = 1 ∧
      (D.caps (1 / 2)).Nonempty ∧ ∀ (i K : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → 8 * (1 / 2 : ℝ) ^ K ≤ δ →
        |∑ pr ∈ D.pairs δ, D.toCollarCaplocData.pairing i K δ pr.1 pr.2|
          ≤ D.toCollarCaplocData.toInputs.Cdiag * δ ^ (1 - (((4 : ℕ) : ℝ) - 1) / (6 - 2)) := by
  refine ⟨concreteCollarWitness 4 (by norm_num), ?_, ?_, Finset.singleton_nonempty 0,
    fun i K δ hδ0 hδ1 hK => (concreteCollarWitness 4 (by norm_num)).collar_bound i K hδ0 hδ1 hK⟩
  · show ((1 / 2 : ℝ) : ℂ) • symW 4 0 = 1 / 2
    rw [symW, bumpSchwartz_apply, (symBump 4).one_of_mem_closedBall (by simp [symBump])]
    simp
  · exact capW_eq_one 4 (by simp)

end CollarWitness

/-! ### Proposition 28 `(M19)` with every operator estimate discharged -/

section ConcreteMixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The modulus of a Fourier multiplier, `|σ(D)f|`. -/
def angOp (σ : E → ℂ) (f : 𝓢(E, ℂ)) (x : E) : ℝ := ‖symbolOp σ f x‖

/-- The modulus of a band-`k` multiplier, `|σ(2^{−k}D)f|`. -/
def bandOp (σ : E → ℂ) (k : ℤ) (f : 𝓢(E, ℂ)) (x : E) : ℝ :=
  ‖symbolOp (fun ξ => σ ((2 : ℝ) ^ (-k) • ξ)) f x‖

/-- The modulus of the band commutator `|2^k [Δ_k, B] v|`. -/
def commOp (k : ℤ) (B : E → ℂ) (v : 𝓢(E, ℂ)) (x : E) : ℝ :=
  ‖(2 : ℂ) ^ k * (B x * lpDelta k v x - lpDelta k (fun y => B y * v y) x)‖

lemma eLpNorm_norm_le_of_le {g : E → ℂ} {r B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : eLpNorm g r volume ≤ B) : eLpNorm (fun x => ‖g x‖) r volume ≤ B := by
  have hm : MemLp g r volume := h.trans_lt hB.lt_top
  rw [eLpNorm_norm g hm.aestronglyMeasurable]; exact h

lemma mikhlinConst_nonneg' {r : ℝ} (hr : 1 < r) : 0 ≤ mikhlinConst m r :=
  czLpConst_nonneg two_pos (mul_nonneg mikhlinSmoothConst_nonneg czSmoothConst_nonneg) hr

/-- `‖|σ(D)f|‖_r ≤ C(m, r) A ‖f‖_r` (Mikhlin). -/
lemma eLpNorm_angOp_le (hm : 1 ≤ m) {σ : E → ℂ} {A : ℝ} (hA : 0 < A)
    (hσ : MikhlinSymbol σ (m + 2) A) {r : ℝ} (hr : 1 < r) (f : 𝓢(E, ℂ)) :
    eLpNorm (angOp σ f) (ENNReal.ofReal r) volume
      ≤ ENNReal.ofReal (mikhlinConst m r * A) * eLpNorm (⇑f) (ENNReal.ofReal r) volume :=
  eLpNorm_norm_le_of_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp _ volume).ne)
    (mikhlin_multiplier_Lp hm hA hσ hr f)

/-- `‖|σ(2^{−k}D)f|‖_r ≤ C(m, r) A ‖f‖_r`, uniformly in the band `k` (dilation invariance). -/
lemma eLpNorm_bandOp_le (hm : 1 ≤ m) {σ : E → ℂ} {A : ℝ} (hA : 0 < A)
    (hσ : MikhlinSymbol σ (m + 2) A) (k : ℤ) {r : ℝ} (hr : 1 < r) (f : 𝓢(E, ℂ)) :
    eLpNorm (bandOp σ k f) (ENNReal.ofReal r) volume
      ≤ ENNReal.ofReal (mikhlinConst m r * A) * eLpNorm (⇑f) (ENNReal.ofReal r) volume :=
  eLpNorm_norm_le_of_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp _ volume).ne)
    (mikhlin_dilate_Lp hm hA hσ k hr f)

/-- `‖|2^k[Δ_k, B]v|‖_P ≤ C(m) L ‖v‖_P` (Lemma 27, `(M20)`, one band). -/
lemma eLpNorm_commOp_le (k : ℤ) {B : E → ℂ} {L : ℝ≥0} (hB : LipschitzWith L B) {M : ℝ}
    (hBM : ∀ x, ‖B x‖ ≤ M) {P : ℝ} (hP : 1 ≤ P) (v : 𝓢(E, ℂ)) :
    eLpNorm (commOp k B v) (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal (commConst m * L) * eLpNorm (⇑v) (ENNReal.ofReal P) volume :=
  eLpNorm_norm_le_of_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (v.memLp _ volume).ne)
    (M20_band k hB hBM hP (v.memLp _ volume))

lemma ofReal_mul_le_ofReal {X : ℝ≥0∞} {C K₀ K : ℝ} (hC : 0 ≤ C) (hX : X ≤ ENNReal.ofReal K₀)
    (hK : C * K₀ ≤ K) : ENNReal.ofReal C * X ≤ ENNReal.ofReal K :=
  (mul_le_mul_right hX _).trans (by rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal hK)

/-- **Concrete data of Proposition 28 `(M19)` on `ℝ^m`.** The square-function and maximal
pieces of the proof are realized by genuine operators on Schwartz inputs: the low weight
`m* = |f(D̂)w_A|` and `M♯ = |f(D̂)𝔠'|` and `|∂m| = |f(D̂)∂w_A|` (angular multiplier), the band
pieces `|d(2^{−k}D)F|`, `|(r₁d)(2^{−k}D)u|`, `|(∂d)(2^{−k}D)u|`, `|Ξ(2^{−k}D)u|` (Mikhlin profiles
dilated to the band `k_i`), and `|2^k[Δ_k, B_i]v|` (the band commutator). Their `L^r` bounds are
proved (Mikhlin with dilation invariance, Lemma 27); the inputs are only assumed bounded (or
vanishing) in the corresponding `L^r`. The testing identity `split` and the pointwise dominations
`dom₁`–`dom₃`, `comm` (Cauchy–Schwarz in `k`, Hajłasz) are kept as hypotheses. -/
structure ConcreteMixedData (m : ℕ) (p : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  hm : 1 ≤ m
  hp : 3 < p
  /-- Mikhlin profiles: angular weight, forcing band, `𝒜_r` band, gradient band, `Ξ` band. -/
  σang : EuclideanSpace ℝ (Fin m) → ℂ
  σd : EuclideanSpace ℝ (Fin m) → ℂ
  σA : EuclideanSpace ℝ (Fin m) → ℂ
  σX : EuclideanSpace ℝ (Fin m) → ℂ
  σXi : EuclideanSpace ℝ (Fin m) → ℂ
  Amik : ℝ
  Amik_pos : 0 < Amik
  σang_mik : MikhlinSymbol σang (m + 2) Amik
  σd_mik : MikhlinSymbol σd (m + 2) Amik
  σA_mik : MikhlinSymbol σA (m + 2) Amik
  σX_mik : MikhlinSymbol σX (m + 2) Amik
  σXi_mik : MikhlinSymbol σXi (m + 2) Amik
  /-- The band of each term. -/
  band : ℕ → ℤ
  /-- Inputs: the metric amplitude `w_A`, its gradient `∂w_A`, the forcing `F_i`, the high field
  `u_i`, the commutator input `v_i` and the frozen-coefficient gradient `𝔠'_i`. -/
  wA : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  dwA : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  F : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  u : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  v : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  cfrz : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
  /-- The commutator coefficient `B_i` (Lipschitz uniformly in `i`, bounded). -/
  B : ℕ → EuclideanSpace ℝ (Fin m) → ℂ
  L : ℝ≥0
  B_lip : ∀ i, LipschitzWith L (B i)
  Bmax : ℝ
  B_bdd : ∀ i x, ‖B i x‖ ≤ Bmax
  /-- `‖B_i‖_∞ → 0`. -/
  Bsup : ℕ → ℝ
  Bsup_lim : Tendsto Bsup atTop (𝓝 0)
  K₀ : ℝ
  K₀_nonneg : 0 ≤ K₀
  wA_lim : Tendsto (fun i => eLpNorm (⇑(wA i)) (ENNReal.ofReal (p / (p - 3))) volume) atTop (𝓝 0)
  cfrz_lim :
    Tendsto (fun i => eLpNorm (⇑(cfrz i)) (ENNReal.ofReal (p / (p - 2))) volume) atTop (𝓝 0)
  dwA_le : ∀ i, eLpNorm (⇑(dwA i)) (ENNReal.ofReal (p / (p - 2))) volume ≤ ENNReal.ofReal K₀
  F_le : ∀ i, eLpNorm (⇑(F i)) (ENNReal.ofReal (p / 2)) volume ≤ ENNReal.ofReal K₀
  u_le : ∀ i, eLpNorm (⇑(u i)) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K₀
  v_le : ∀ i, eLpNorm (⇑(v i)) (ENNReal.ofReal (p / 2)) volume ≤ ENNReal.ofReal K₀
  /-- The testing identity and its four pieces. -/
  mix : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  e₁ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  e₂ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  e₃ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  X : ℕ → H
  c : ℕ → H →L[ℝ] H
  A : ℕ → H →L[ℝ] H
  c_symm : ∀ i x y, inner ℝ (c i x) y = inner ℝ x (c i y)
  A_skew : ∀ i x y, inner ℝ (A i x) y = -inner ℝ x (A i y)
  split : ∀ i, ∫ x, mix i x = -(∫ x, e₁ i x) - (∫ x, e₂ i x) - (∫ x, e₃ i x)
    - inner ℝ (X i) (c i (A i (X i)))
  /-- The pointwise dominations by the concrete operators. -/
  dom₁ : ∀ i, ∀ᵐ x ∂volume, |e₁ i x|
    ≤ |angOp σang (wA i) x * bandOp σd (band i) (F i) x * bandOp σA (band i) (u i) x|
  dom₂ : ∀ i, ∀ᵐ x ∂volume, |e₂ i x|
    ≤ |commOp (band i) (B i) (v i) x * angOp σang (wA i) x * bandOp σA (band i) (u i) x|
  dom₃ : ∀ i, ∀ᵐ x ∂volume, |e₃ i x|
    ≤ |Bsup i * angOp σang (dwA i) x * bandOp σX (band i) (u i) x * bandOp σA (band i) (u i) x|
  comm : ∀ i, |inner ℝ (X i) (c i (A i (X i)) - A i (c i (X i)))|
    ≤ ∫ x, |angOp σang (cfrz i) x * bandOp σX (band i) (u i) x * bandOp σXi (band i) (u i) x|

namespace ConcreteMixedData

variable {p : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (D : ConcreteMixedData m p H)

lemma exps (D : ConcreteMixedData m p H) : 1 < p / (p - 3) ∧ 1 < p / 2 ∧ 1 < p / (p - 2) ∧ 1 < p := by
  have hp := D.hp
  refine ⟨?_, by linarith, ?_, by linarith⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith

/-- The uniform bound `K` of the concrete square functions (all proved). -/
def K : ℝ :=
  (mikhlinConst m p + mikhlinConst m (p / 2) + mikhlinConst m (p / (p - 2))) * D.Amik * D.K₀
    + commConst m * D.L * D.K₀

lemma consts_nonneg (D : ConcreteMixedData m p H) : 0 ≤ mikhlinConst m p ∧ 0 ≤ mikhlinConst m (p / 2) ∧
    0 ≤ mikhlinConst m (p / (p - 2)) := by
  obtain ⟨-, h2, ht, hp⟩ := D.exps
  exact ⟨mikhlinConst_nonneg' hp, mikhlinConst_nonneg' h2, mikhlinConst_nonneg' ht⟩

lemma K_nonneg : 0 ≤ D.K := by
  obtain ⟨h1, h2, h3⟩ := D.consts_nonneg
  have := D.Amik_pos; have := D.K₀_nonneg; have := commConst_nonneg (m := m)
  unfold K; positivity

lemma K_ge (D : ConcreteMixedData m p H) :
    mikhlinConst m p * D.Amik * D.K₀ ≤ D.K ∧ mikhlinConst m (p / 2) * D.Amik * D.K₀ ≤ D.K ∧
      mikhlinConst m (p / (p - 2)) * D.Amik * D.K₀ ≤ D.K ∧ commConst m * D.L * D.K₀ ≤ D.K := by
  obtain ⟨h1, h2, h3⟩ := D.consts_nonneg
  have hA := D.Amik_pos.le; have hK := D.K₀_nonneg; have hc := commConst_nonneg (m := m)
  have hL : (0 : ℝ) ≤ D.L := D.L.2
  have e : D.K = mikhlinConst m p * D.Amik * D.K₀ + mikhlinConst m (p / 2) * D.Amik * D.K₀
      + mikhlinConst m (p / (p - 2)) * D.Amik * D.K₀ + commConst m * D.L * D.K₀ := by
    unfold K; ring
  have n1 : 0 ≤ mikhlinConst m p * D.Amik * D.K₀ := by positivity
  have n2 : 0 ≤ mikhlinConst m (p / 2) * D.Amik * D.K₀ := by positivity
  have n3 : 0 ≤ mikhlinConst m (p / (p - 2)) * D.Amik * D.K₀ := by positivity
  have n4 : 0 ≤ commConst m * D.L * D.K₀ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **`MixedTestInputs` from concrete operators**: every `L^r` bound and both vanishing limits are
proved from Mikhlin's theorem (`mikhlin_multiplier_Lp`, `mikhlin_dilate_Lp`) and Lemma 27
(`M20_band`). -/
def toMixedTestInputs : MixedTestInputs (volume : Measure (EuclideanSpace ℝ (Fin m))) p H where
  hp := D.hp
  mix := D.mix
  e₁ := D.e₁
  e₂ := D.e₂
  e₃ := D.e₃
  X := D.X
  c := D.c
  A := D.A
  c_symm := D.c_symm
  A_skew := D.A_skew
  split := D.split
  mStar i := angOp D.σang (D.wA i)
  sqF i := bandOp D.σd (D.band i) (D.F i)
  sqA i := bandOp D.σA (D.band i) (D.u i)
  sqComm i := commOp (D.band i) (D.B i) (D.v i)
  dm i := angOp D.σang (D.dwA i)
  sqX i := bandOp D.σX (D.band i) (D.u i)
  sqXi i := bandOp D.σXi (D.band i) (D.u i)
  Msharp i := angOp D.σang (D.cfrz i)
  Bsup := D.Bsup
  dom₁ := D.dom₁
  dom₂ := D.dom₂
  dom₃ := D.dom₃
  comm := D.comm
  K := D.K
  K_nonneg := D.K_nonneg
  mStar_lim := by
    have h := ENNReal.Tendsto.const_mul D.wA_lim
      (Or.inr (ENNReal.ofReal_ne_top (r := mikhlinConst m (p / (p - 3)) * D.Amik)))
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun i => eLpNorm_angOp_le D.hm D.Amik_pos D.σang_mik D.exps.1 (D.wA i)
  Msharp_lim := by
    have h := ENNReal.Tendsto.const_mul D.cfrz_lim
      (Or.inr (ENNReal.ofReal_ne_top (r := mikhlinConst m (p / (p - 2)) * D.Amik)))
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun i => eLpNorm_angOp_le D.hm D.Amik_pos D.σang_mik D.exps.2.2.1 (D.cfrz i)
  Bsup_lim := D.Bsup_lim
  mStar_mem i := (eLpNorm_angOp_le D.hm D.Amik_pos D.σang_mik D.exps.1 (D.wA i)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((D.wA i).memLp _ volume))
  Msharp_mem i := (eLpNorm_angOp_le D.hm D.Amik_pos D.σang_mik D.exps.2.2.1 (D.cfrz i)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((D.cfrz i).memLp _ volume))
  sqF_le i := (eLpNorm_bandOp_le D.hm D.Amik_pos D.σd_mik (D.band i) D.exps.2.1 (D.F i)).trans
    (ofReal_mul_le_ofReal (mul_nonneg (mikhlinConst_nonneg' D.exps.2.1) D.Amik_pos.le) (D.F_le i)
      D.K_ge.2.1)
  sqA_le i := (eLpNorm_bandOp_le D.hm D.Amik_pos D.σA_mik (D.band i) D.exps.2.2.2 (D.u i)).trans
    (ofReal_mul_le_ofReal (mul_nonneg (mikhlinConst_nonneg' D.exps.2.2.2) D.Amik_pos.le) (D.u_le i)
      D.K_ge.1)
  sqComm_le i := (eLpNorm_commOp_le (D.band i) (D.B_lip i) (D.B_bdd i) D.exps.2.1.le (D.v i)).trans
    (ofReal_mul_le_ofReal (mul_nonneg commConst_nonneg D.L.2) (D.v_le i) D.K_ge.2.2.2)
  dm_le i := (eLpNorm_angOp_le D.hm D.Amik_pos D.σang_mik D.exps.2.2.1 (D.dwA i)).trans
    (ofReal_mul_le_ofReal (mul_nonneg (mikhlinConst_nonneg' D.exps.2.2.1) D.Amik_pos.le)
      (D.dwA_le i) D.K_ge.2.2.1)
  sqX_le i := (eLpNorm_bandOp_le D.hm D.Amik_pos D.σX_mik (D.band i) D.exps.2.2.2 (D.u i)).trans
    (ofReal_mul_le_ofReal (mul_nonneg (mikhlinConst_nonneg' D.exps.2.2.2) D.Amik_pos.le) (D.u_le i)
      D.K_ge.1)
  sqXi_le i := (eLpNorm_bandOp_le D.hm D.Amik_pos D.σXi_mik (D.band i) D.exps.2.2.2 (D.u i)).trans
    (ofReal_mul_le_ofReal (mul_nonneg (mikhlinConst_nonneg' D.exps.2.2.2) D.Amik_pos.le) (D.u_le i)
      D.K_ge.1)

end ConcreteMixedData

/-- **Proposition 28 (`eq:M19`) for concrete operators**: `Σ_k ∫ C_b ∂w_k · ∂V_k → 0`, with every
`L^r` estimate of the proof (Mikhlin, dilation invariance, Lemma 27) proved for the genuine
operators and only the testing identity and the pointwise dominations assumed. -/
theorem M19_concrete_tendsto_zero {p : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (D : ConcreteMixedData m p H) :
    Tendsto (fun i => ∫ x, D.mix i x) atTop (𝓝 0) :=
  M19_tendsto_zero D.toMixedTestInputs

end ConcreteMixed

/-! ### A compiled witness for the concrete Proposition 28 -/

section MixedWitness

variable (m : ℕ)

/-- The first Riesz transform `ξ₀/|ξ|` is a Mikhlin symbol with a positive constant (degree-zero
homogeneity, `mikhlinSymbol_of_homogeneous_zero`). -/
lemma exists_riesz_mikhlin (hm : 1 ≤ m) :
    ∃ A, 0 < A ∧ MikhlinSymbol (rieszSym (m := m) ⟨0, hm⟩) (m + 2) A := by
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero (contDiffOn_rieszSym ⟨0, hm⟩)
    (rieszSym_homogeneous ⟨0, hm⟩) (m + 2)
  exact ⟨A + 1, by linarith [hA.nonneg], ⟨by linarith [hA.nonneg], hA.smooth,
    fun k hk ξ hξ => (hA.bound k hk ξ hξ).trans (by linarith)⟩⟩

/-- The Mikhlin constant of the first Riesz transform. -/
def rieszA (hm : 1 ≤ m) : ℝ := Classical.choose (exists_riesz_mikhlin m hm)

/-- The vanishing Schwartz sequence `(i + 1)⁻¹ χ₀`. -/
def vanW (i : ℕ) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := ((1 / ((i : ℝ) + 1) : ℝ) : ℂ) • capW m

lemma tendsto_eLpNorm_vanW (r : ℝ≥0∞) :
    Tendsto (fun i => eLpNorm (⇑(vanW m i)) r volume) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr ((capW m).memLp r volume).eLpNorm_ne_top)
  rw [zero_mul] at h2
  refine h2.congr fun i => ?_
  have hc : (⇑(vanW m i) : EuclideanSpace ℝ (Fin m) → ℂ)
      = (((1 / ((i : ℝ) + 1) : ℝ) : ℂ)) • ⇑(capW m) := rfl
  rw [hc, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma hasCompactSupport_capW : HasCompactSupport (⇑(capW m)) :=
  (capBump m).hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)

/-- The bump coefficient is Lipschitz (smooth with compact support). -/
lemma exists_lipschitz_capW : ∃ L : ℝ≥0, LipschitzWith L (⇑(capW m)) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hasCompactSupport_capW m)
    ((capW m).smooth ⊤) (by simp)

/-- A Lipschitz constant of the bump coefficient. -/
def lipW : ℝ≥0 := Classical.choose (exists_lipschitz_capW m)

/-- The uniform input bound of the witness. -/
def K₀W : ℝ :=
  (eLpNorm (⇑(capW m)) (ENNReal.ofReal (4 / (4 - 2))) volume).toReal
    + (eLpNorm (⇑(capW m)) (ENNReal.ofReal (4 / 2)) volume).toReal
    + (eLpNorm (⇑(capW m)) (ENNReal.ofReal 4) volume).toReal

lemma le_K₀W (r : ℝ) (hr : r = 4 / (4 - 2) ∨ r = 4 / 2 ∨ r = 4) :
    eLpNorm (⇑(capW m)) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (K₀W m) := by
  have h1 := ENNReal.toReal_nonneg (a := eLpNorm (⇑(capW m)) (ENNReal.ofReal (4 / (4 - 2))) volume)
  have h2 := ENNReal.toReal_nonneg (a := eLpNorm (⇑(capW m)) (ENNReal.ofReal (4 / 2)) volume)
  have h3 := ENNReal.toReal_nonneg (a := eLpNorm (⇑(capW m)) (ENNReal.ofReal 4) volume)
  refine (ENNReal.le_ofReal_iff_toReal_le ((capW m).memLp _ volume).eLpNorm_ne_top
    (by unfold K₀W; positivity)).2 ?_
  unfold K₀W
  rcases hr with rfl | rfl | rfl <;> linarith

/-- **A compiled `ConcreteMixedData` witness** on `ℝ^m` with `p = 4`: all five profiles are the
first Riesz transform, the inputs are the bump `χ₀` (bounded) and `(i + 1)⁻¹ χ₀` (vanishing), the
commutator coefficient is the bump itself, `‖B_i‖_∞ = (i + 1)⁻¹`, and the forcing term is
`E₁ = ∫ m* |R₀F| |R₀u|` (`E₂ = E₃ = 0`, `𝒜 = 0`). -/
def mixedWitness (hm : 1 ≤ m) : ConcreteMixedData m 4 ℝ where
  hm := hm
  hp := by norm_num
  σang := rieszSym ⟨0, hm⟩
  σd := rieszSym ⟨0, hm⟩
  σA := rieszSym ⟨0, hm⟩
  σX := rieszSym ⟨0, hm⟩
  σXi := rieszSym ⟨0, hm⟩
  Amik := rieszA m hm
  Amik_pos := (Classical.choose_spec (exists_riesz_mikhlin m hm)).1
  σang_mik := (Classical.choose_spec (exists_riesz_mikhlin m hm)).2
  σd_mik := (Classical.choose_spec (exists_riesz_mikhlin m hm)).2
  σA_mik := (Classical.choose_spec (exists_riesz_mikhlin m hm)).2
  σX_mik := (Classical.choose_spec (exists_riesz_mikhlin m hm)).2
  σXi_mik := (Classical.choose_spec (exists_riesz_mikhlin m hm)).2
  band _ := 0
  wA := vanW m
  dwA _ := capW m
  F _ := capW m
  u _ := capW m
  v _ := capW m
  cfrz := vanW m
  B _ := ⇑(capW m)
  L := lipW m
  B_lip _ := Classical.choose_spec (exists_lipschitz_capW m)
  Bmax := 1
  B_bdd _ x := norm_bumpSchwartz_le _ x
  Bsup i := 1 / ((i : ℝ) + 1)
  Bsup_lim := tendsto_one_div_add_atTop_nhds_zero_nat
  K₀ := K₀W m
  K₀_nonneg := by unfold K₀W; positivity
  wA_lim := tendsto_eLpNorm_vanW m _
  cfrz_lim := tendsto_eLpNorm_vanW m _
  dwA_le _ := le_K₀W m _ (Or.inl rfl)
  F_le _ := le_K₀W m _ (Or.inr (Or.inl rfl))
  u_le _ := le_K₀W m _ (Or.inr (Or.inr rfl))
  v_le _ := le_K₀W m _ (Or.inr (Or.inl rfl))
  mix i x := -(angOp (rieszSym ⟨0, hm⟩) (vanW m i) x * bandOp (rieszSym ⟨0, hm⟩) 0 (capW m) x
    * bandOp (rieszSym ⟨0, hm⟩) 0 (capW m) x)
  e₁ i x := angOp (rieszSym ⟨0, hm⟩) (vanW m i) x * bandOp (rieszSym ⟨0, hm⟩) 0 (capW m) x
    * bandOp (rieszSym ⟨0, hm⟩) 0 (capW m) x
  e₂ _ _ := 0
  e₃ _ _ := 0
  X _ := 1
  c _ := ContinuousLinearMap.id ℝ ℝ
  A _ := 0
  c_symm _ _ _ := rfl
  A_skew _ _ _ := by simp
  split _ := by simp [integral_neg]
  dom₁ _ := Eventually.of_forall fun _ => le_rfl
  dom₂ _ := Eventually.of_forall fun _ => by rw [abs_zero]; exact abs_nonneg _
  dom₃ _ := Eventually.of_forall fun _ => by rw [abs_zero]; exact abs_nonneg _
  comm _ := by
    simp only [zero_apply, ContinuousLinearMap.id_apply, map_zero, sub_self,
      inner_zero_right, abs_zero]
    exact integral_nonneg fun _ => abs_nonneg _

/-- **Proposition 28 has a compiled witness with every operator estimate proved**: on `ℝ⁴` with
`p = 4`, nonzero inputs (`w_A` at `i = 0` and `u_i` equal one at the origin, `‖B_0‖_∞ = 1`), and
the conclusion `Σ_k ∫ C_b ∂w_k · ∂V_k → 0` of `M19_concrete_tendsto_zero`. -/
theorem exists_concreteMixed_witness :
    ∃ D : ConcreteMixedData 4 4 ℝ, D.wA 0 0 = 1 ∧ D.u 0 0 = 1 ∧ D.Bsup 0 = 1 ∧
      Tendsto (fun i => ∫ x, D.mix i x) atTop (𝓝 0) := by
  refine ⟨mixedWitness 4 (by norm_num), ?_, capW_eq_one 4 (by simp), by simp [mixedWitness],
    M19_concrete_tendsto_zero _⟩
  show ((1 / (((0 : ℕ) : ℝ) + 1) : ℝ) : ℂ) • capW 4 0 = 1
  rw [capW_eq_one 4 (by simp)]
  simp

end MixedWitness

end VacuumTransport

end
