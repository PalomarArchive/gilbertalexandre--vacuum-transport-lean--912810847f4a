module

public import VacuumTransport.Microlocal.Operators

/-!
# Plane waves, translations and Fourier superposition on `L²(ℝ^m)`

* **Plane waves** `ewave ζ x = e^{2πi⟨x, ζ⟩}` (unimodular, jointly continuous, temperate growth).
* **Translations** `transL c f = f(· + c)` as isometries of `L²`.
* **`FTL_mulOp_ewave`**: `𝓕(e_ζ u) = (𝓕u)(· − ζ)` on all of `L²`, from the Schwartz computation and
  density of `𝓢` in `L²`.
* **`fmult_comp_mulOp_ewave`**: `a(D) ∘ e_ζ = e_ζ ∘ a(D + ζ)`, hence the plane-wave commutator
  `[e_ζ, a(D)] = e_ζ (a − a(· + ζ))(D)` (`commutator_ewave`).
* **`inner_mulOp_schwartz`** (Fourier superposition): for Schwartz `φ` with `ψ = 𝓕φ`,
  `⟨h, φ f⟩ = ∫ ψ(ζ) ⟨h, e_ζ f⟩ dζ`, the integrand being integrable. Multiplication by `φ` is thus
  an average of plane-wave modulations, which reduces commutator estimates to the exact
  conjugation identity above.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology FourierTransform ComplexConjugate Real
open scoped ENNReal SchwartzMap

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### Plane waves -/

/-- The plane wave `e_ζ(x) = e^{2πi⟨x, ζ⟩}`. -/
def ewave (ζ x : Rm m) : ℂ := (𝐞 (inner ℝ x ζ) : ℂ)

lemma norm_ewave (ζ x : Rm m) : ‖ewave ζ x‖ = 1 := Circle.norm_coe _

lemma continuous_ewave₂ : Continuous fun p : Rm m × Rm m => ewave p.1 p.2 := by
  unfold ewave
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_snd.inner continuous_fst))

lemma continuous_ewave (ζ : Rm m) : Continuous (ewave ζ) :=
  continuous_ewave₂.comp (continuous_const.prodMk continuous_id)

lemma bdd_ewave (ζ : Rm m) : Bdd (ewave ζ) :=
  ⟨(continuous_ewave ζ).aestronglyMeasurable, 1, fun x => (norm_ewave ζ x).le⟩

lemma ewave_eq_exp (ζ x : Rm m) :
    ewave ζ x = Complex.exp (↑(2 * π * inner ℝ x ζ) * Complex.I) :=
  Real.fourierChar_apply _

lemma hasTemperateGrowth_ewave (ζ : Rm m) : (ewave ζ).HasTemperateGrowth := by
  have h : ewave ζ = (fun t : ℝ => Complex.exp (t * Complex.I)) ∘
      (fun x : Rm m => 2 * π * inner ℝ x ζ) := by
    funext x; rw [ewave_eq_exp]; rfl
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

lemma ewave_add_left (ζ ζ' x : Rm m) : ewave (ζ + ζ') x = ewave ζ x * ewave ζ' x := by
  simp only [ewave, inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul]

/-! ### Translations -/

/-- Translation `f ↦ f(· + c)` on `L²(ℝ^m)`. -/
def transL (c : Rm m) : L2 m →L[ℂ] L2 m :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Rm m => x + c)
    (measurePreserving_add_right volume c)).toContinuousLinearMap

lemma coeFn_transL (c : Rm m) (f : L2 m) :
    (transL c f : Rm m → ℂ) =ᵐ[volume] fun x => f (x + c) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume c)

lemma transL_toLp {g : Rm m → ℂ} (hg : MemLp g 2 volume) (c : Rm m) :
    transL c (hg.toLp g) = (hg.comp_measurePreserving (measurePreserving_add_right volume c)).toLp
      (fun x => g (x + c)) :=
  rfl

/-- `τ_c (g w) = g(· + c) τ_c w`. -/
lemma transL_mulOp {g : Rm m → ℂ} (hg : Bdd g) (c : Rm m) :
    transL c ∘L mulOp g = mulOp (fun x => g (x + c)) ∘L transL c := by
  have hgc : Bdd (fun x => g (x + c)) :=
    ⟨hg.1.comp_measurePreserving (measurePreserving_add_right volume c), hg.2.choose,
      fun x => hg.2.choose_spec _⟩
  ext1 w
  refine Lp.ext ?_
  have h1 := coeFn_transL c (mulOp g w)
  have h2 := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae_eq_comp
    (coeFn_mulOp hg.memLp w)
  have h3 := coeFn_mulOp hgc.memLp (transL c w)
  have h4 := coeFn_transL c w
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at hx1 hx2 hx3 hx4 ⊢
  rw [hx1, hx2, hx3, hx4]

/-! ### Modulation is translation in frequency -/

lemma fourier_smulLeft_ewave (ζ : Rm m) (s : 𝓢(Rm m, ℂ)) (ξ : Rm m) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (ewave ζ) s) ξ = 𝓕 s (ξ - ζ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ewave ζ), ewave,
    smul_eq_mul]
  rw [show -inner ℝ v (ξ - ζ) = -inner ℝ v ξ + inner ℝ v ζ by rw [inner_sub_right]; ring,
    AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, Circle.coe_mul]
  simp only [smul_eq_mul]
  ring

lemma mulOp_ewave_toLp (ζ : Rm m) (s : 𝓢(Rm m, ℂ)) :
    mulOp (ewave ζ) (s.toLp 2) = (SchwartzMap.smulLeftCLM ℂ (ewave ζ) s).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp (bdd_ewave ζ).memLp (s.toLp 2), SchwartzMap.coeFn_toLp s 2 volume,
    SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ (ewave ζ) s) 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ewave ζ), smul_eq_mul]

lemma FTL_toLp (s : 𝓢(Rm m, ℂ)) : FTL m (s.toLp 2) = (𝓕 s).toLp 2 :=
  SchwartzMap.toLp_fourier_eq s

lemma FTiL_toLp (s : 𝓢(Rm m, ℂ)) : FTiL m (s.toLp 2) = (𝓕⁻ s).toLp 2 :=
  SchwartzMap.toLp_fourierInv_eq s

/-- **Modulation is translation in frequency**: `𝓕(e_ζ u) = (𝓕u)(· − ζ)` on `L²`. -/
theorem FTL_mulOp_ewave (ζ : Rm m) (u : L2 m) :
    FTL m (mulOp (ewave ζ) u) = transL (-ζ) (FTL m u) := by
  refine DenseRange.induction_on (p := fun u : L2 m =>
      FTL m (mulOp (ewave ζ) u) = transL (-ζ) (FTL m u))
    (SchwartzMap.denseRange_toLpCLM (E := Rm m) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      (μ := volume)) u
    (isClosed_eq (FTL m ∘L mulOp (ewave ζ)).continuous (transL (-ζ) ∘L FTL m).continuous) ?_
  intro s
  simp only [SchwartzMap.toLpCLM_apply]
  rw [mulOp_ewave_toLp, FTL_toLp, FTL_toLp]
  refine Lp.ext ?_
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (SchwartzMap.smulLeftCLM ℂ (ewave ζ) s)) 2 volume,
    coeFn_transL (-ζ) ((𝓕 s).toLp 2),
    (measurePreserving_add_right volume (-ζ)).quasiMeasurePreserving.ae_eq_comp
      (SchwartzMap.coeFn_toLp (𝓕 s) 2 volume)] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, fourier_smulLeft_ewave, sub_eq_add_neg]

lemma FTL_injective : Function.Injective (FTL m) := (FT m).injective

/-- **Conjugation by a plane wave**: `a(D) ∘ e_ζ = e_ζ ∘ a(D + ζ)`. -/
theorem fmult_comp_mulOp_ewave {a : Rm m → ℂ} (ha : Bdd a) (ζ : Rm m) :
    fmult a ∘L mulOp (ewave ζ) = mulOp (ewave ζ) ∘L fmult (fun ξ => a (ξ + ζ)) := by
  have ha' : Bdd (fun ξ => a (ξ + ζ)) :=
    ⟨ha.1.comp_measurePreserving (measurePreserving_add_right volume ζ), ha.2.choose,
      fun x => ha.2.choose_spec _⟩
  ext1 u
  apply FTL_injective
  simp only [ContinuousLinearMap.comp_apply, FTL_fmult, FTL_mulOp_ewave]
  have h := congrArg (fun T : L2 m →L[ℂ] L2 m => T (FTL m u)) (transL_mulOp ha' (-ζ))
  simp only [ContinuousLinearMap.comp_apply, neg_add_cancel_right] at h
  rw [h]

/-- **The plane-wave commutator**: `e_ζ a(D) − a(D) e_ζ = e_ζ (a − a(· + ζ))(D)`. -/
theorem commutator_ewave {a : Rm m → ℂ} (ha : Bdd a) (ζ : Rm m) :
    mulOp (ewave ζ) ∘L fmult a - fmult a ∘L mulOp (ewave ζ) =
      mulOp (ewave ζ) ∘L fmult (fun ξ => a ξ - a (ξ + ζ)) := by
  have ha' : Bdd (fun ξ => a (ξ + ζ)) :=
    ⟨ha.1.comp_measurePreserving (measurePreserving_add_right volume ζ), ha.2.choose,
      fun x => ha.2.choose_spec _⟩
  rw [fmult_comp_mulOp_ewave ha, fmult_sub ha ha', ContinuousLinearMap.comp_sub]

/-! ### Fourier superposition of multiplication operators -/

lemma bdd_schwartz (φ : 𝓢(Rm m, ℂ)) : Bdd (φ : Rm m → ℂ) :=
  ⟨φ.continuous.aestronglyMeasurable, _, fun x => SchwartzMap.norm_le_seminorm ℂ φ x⟩

/-- Fourier inversion for a Schwartz function, written with plane waves:
`φ(x) = ∫ ψ(ζ) e_ζ(x) dζ`, `ψ = 𝓕φ`. -/
lemma schwartz_eq_integral_ewave (φ : 𝓢(Rm m, ℂ)) (x : Rm m) :
    φ x = ∫ ζ, 𝓕 φ ζ * ewave ζ x := by
  have h : (𝓕⁻ (𝓕 φ) : 𝓢(Rm m, ℂ)) x = φ x := by
    rw [FourierTransform.fourierInv_fourier_eq (E := 𝓢(Rm m, ℂ)) (F := 𝓢(Rm m, ℂ))]
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [ewave, Circle.smul_def, smul_eq_mul, real_inner_comm x ζ, SchwartzMap.fourier_coe]
  ring

/-- **Fourier superposition**: for Schwartz `φ` with `ψ = 𝓕φ`, `ζ ↦ ψ(ζ)⟨h, e_ζ f⟩` is integrable
and `⟨h, φ f⟩ = ∫ ψ(ζ) ⟨h, e_ζ f⟩ dζ`. -/
theorem inner_mulOp_schwartz (φ : 𝓢(Rm m, ℂ)) (f h : L2 m) :
    Integrable (fun ζ => 𝓕 φ ζ * inner ℂ h (mulOp (ewave ζ) f)) ∧
      inner ℂ h (mulOp φ f) = ∫ ζ, 𝓕 φ ζ * inner ℂ h (mulOp (ewave ζ) f) := by
  set ψ : Rm m → ℂ := fun ζ => 𝓕 φ ζ with hψdef
  have hψ : Integrable ψ := (𝓕 φ).integrable
  set g : Rm m → ℂ := fun x => conj (h x) * f x with hgdef
  have hg : Integrable g := by
    have := L2.integrable_inner (𝕜 := ℂ) h f
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [hgdef, RCLike.inner_apply]
    ring
  set F : Rm m × Rm m → ℂ := fun p => ψ p.2 * (ewave p.2 p.1 * g p.1) with hF
  have hFi : Integrable F (volume.prod volume) := by
    refine Integrable.mono' (hg.norm.mul_prod hψ.norm) ?_ (Eventually.of_forall fun p => ?_)
    · exact (hψ.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((continuous_ewave₂.comp continuous_swap).aestronglyMeasurable.mul
          (hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
    · simp only [hF, norm_mul, norm_ewave, one_mul]
      exact le_of_eq (mul_comm _ _)
  have hint : Integrable (fun ζ => ∫ x, F (x, ζ)) := hFi.integral_prod_right
  have hfun : (fun ζ => 𝓕 φ ζ * inner ℂ h (mulOp (ewave ζ) f)) = fun ζ => ∫ x, F (x, ζ) := by
    funext ζ
    rw [inner_mulOp_right (bdd_ewave ζ).memLp, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, hgdef, hψdef]
    ring
  refine ⟨by rw [hfun]; exact hint, ?_⟩
  rw [hfun, inner_mulOp_right (bdd_schwartz φ).memLp]
  have hx : ∀ x, conj (h x) * (φ x * f x) = ∫ ζ, F (x, ζ) := fun x => by
    rw [schwartz_eq_integral_ewave φ x,
      show conj (h x) * ((∫ ζ, 𝓕 φ ζ * ewave ζ x) * f x) = (∫ ζ, 𝓕 φ ζ * ewave ζ x) * g x by
        simp only [hgdef]; ring, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [hF, hψdef]
    ring
  rw [integral_congr_ae (Eventually.of_forall hx)]
  exact integral_integral_swap (f := fun x ζ => F (x, ζ)) hFi

/-- **`L²` boundedness via Fourier expansion in `x`**: for a symbol
`a(x, ξ) = Σ_j e^{2πi⟨x, ζ_j⟩} b_j(ξ)` with `Σ_j sup |b_j| < ∞`, the quantization
`Σ_j e_{ζ_j}(x) b_j(D)` converges in operator norm and `‖Op(a)‖ ≤ Σ_j sup |b_j|`. -/
theorem summable_fourierExpansion {ι : Type*} (ζ : ι → Rm m) {b : ι → Rm m → ℂ}
    (hb : ∀ j, Bdd (b j)) {B : ι → ℝ} (hB : ∀ j ξ, ‖b j ξ‖ ≤ B j) (hsum : Summable B) :
    Summable (fun j => mulOp (ewave (ζ j)) ∘L fmult (b j)) ∧
      ‖∑' j, mulOp (ewave (ζ j)) ∘L fmult (b j)‖ ≤ ∑' j, B j := by
  have hB0 : ∀ j, 0 ≤ B j := fun j => (norm_nonneg _).trans (hB j 0)
  have hn : ∀ j, ‖mulOp (ewave (ζ j)) ∘L fmult (b j)‖ ≤ B j := fun j =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa using mul_le_mul (norm_mulOp_le (bdd_ewave (ζ j)) zero_le_one
        fun x => (norm_ewave (ζ j) x).le) (norm_fmult_le (hb j) (hB0 j) (hB j))
        (norm_nonneg _) zero_le_one
  exact ⟨Summable.of_norm_bounded hsum hn, tsum_of_norm_bounded hsum.hasSum hn⟩

end VacuumTransport.Microlocal
