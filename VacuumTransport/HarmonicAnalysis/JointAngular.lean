module

public import VacuumTransport.HarmonicAnalysis.DyadicShells
public import VacuumTransport.HarmonicAnalysis.TrilinearInsertion

/-!
# Two-variable angular Fourier inversion

The normalized test needs exactly two single-mode losses and one integrable tail
in dimension `2m`. Fubini applies against a general bounded symbol on the
zero-sum plane. The constants are independent of the extra cutoffs on the inputs.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Full ordinary derivative count in the ambient two-slot variable. -/
lemma triOrder_eq (m : ℕ) : triOrder m = m + m + 1 + 2 * (m / 2 + 1) := by
  unfold triOrder
  omega

lemma JointProfile.weighted_decay {Ψ : E2 → ℂ} {B : ℝ} {L : ℕ}
    (hΨ : JointProfile Ψ (m + m + 1 + L) B) (x : E2) :
    ‖𝓕⁻ Ψ x‖ₑ * ENNReal.ofReal ((1 + ‖x‖) ^ L) ≤
      ENNReal.ofReal (jointDecay m (m + m + 1 + L) * B) *
        ENNReal.ofReal ((1 + ‖x‖) ^ (-((m + m + 1 : ℕ) : ℝ))) := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  have h := hΨ.decay x
  rw [pow_add] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (jointDecay_nonneg _ _) hΨ.nonneg),
    Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  exact (show ‖𝓕⁻ Ψ x‖ * (1 + ‖x‖) ^ L * (1 + ‖x‖) ^ (m + m + 1) =
    (1 + ‖x‖) ^ (m + m + 1) * (1 + ‖x‖) ^ L * ‖𝓕⁻ Ψ x‖ by ring).le.trans h

/-- Absolute summation with the precise polynomial loss in both angular modes.
In dimension `2m`, the last `2m+1` derivatives make the weighted integral finite. -/
theorem JointProfile.weighted_L1 {Ψ : E2 → ℂ} {B : ℝ} {L : ℕ}
    (hΨ : JointProfile Ψ (m + m + 1 + L) B) :
    (∫⁻ x : E2, ‖𝓕⁻ Ψ x‖ₑ * ENNReal.ofReal ((1 + ‖x‖) ^ L)) ≤
      ENNReal.ofReal (jointDecay m (m + m + 1 + L) * B * capJ m) := by
  have h := mul_nonneg (jointDecay_nonneg m (m + m + 1 + L)) hΨ.nonneg
  rw [ENNReal.ofReal_mul h, capJ, ofReal_integral_eq_lintegral_ofReal integrable_capJ
    (Eventually.of_forall fun x => by dsimp; positivity), ← lintegral_const_mul'
      _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun x => hΨ.weighted_decay x)

/-- The pullback of a Fourier character along a joint coordinate map. -/
def planeMode (T : E → E → E2) (x : E2) (ξ η : E) : ℂ := (𝐞 (-⟪x, T ξ η⟫) : ℂ)

lemma planeMode_measurable {T : E → E → E2}
    (hT : Measurable fun p : E × E => T p.1 p.2) :
    Measurable fun p : (E × E) × E2 => planeMode T p.2 p.1.1 p.1.2 := by
  have he : Continuous fun t : ℝ => (𝐞 t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  exact he.measurable.comp (measurable_snd.inner (𝕜 := ℝ) (hT.comp measurable_fst)).neg

lemma JointProfile.pullback {Ψ : E2 → ℂ} {N : ℕ} {B : ℝ} (hΨ : JointProfile Ψ N B)
    {T : E → E → E2} (hT : Measurable fun p : E × E => T p.1 p.2) :
    TriSymbol (fun ξ η => Ψ (T ξ η)) B where
  meas := hΨ.smooth.continuous.measurable.comp hT
  bound := fun _ _ => hΨ.norm_le _

/-- Fubini for a jointly pulled-back Fourier expansion against any bounded
measurable symbol on the zero-sum plane. -/
theorem JointProfile.superposition {Ψ : E2 → ℂ} {N : ℕ} {B : ℝ}
    (hΨ : JointProfile Ψ N B) {σ : E → E → ℂ} {A : ℝ} (hσ : TriSymbol σ A)
    {T : E → E → E2} (hT : Measurable fun p : E × E => T p.1 p.2)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    triForm (fun ξ η => σ ξ η * Ψ (T ξ η)) f₁ f₂ f₃ =
      ∫ x, 𝓕⁻ Ψ x * triForm (fun ξ η => σ ξ η * planeMode T x ξ η) f₁ f₂ f₃ := by
  let G := fun (p : E × E) (x : E2) =>
    𝓕⁻ Ψ x * (σ p.1 p.2 * planeMode T x p.1 p.2 * triDens (⇑f₁) (⇑f₂) (⇑f₃) p)
  have hG : Integrable (Function.uncurry G) := by
    have hdom := (hσ.integrable f₁ f₂ f₃).mul_prod hΨ.int
    have hm : Measurable (Function.uncurry G) :=
      (hΨ.cts.measurable.comp measurable_snd).mul
        (((hσ.meas.comp measurable_fst).mul (planeMode_measurable hT)).mul
          ((continuous_triDens f₁ f₂ f₃).measurable.comp measurable_fst))
    refine hdom.norm.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [G, Function.uncurry, planeMode, norm_mul, Circle.norm_coe, mul_one]
    exact le_of_eq (mul_comm _ _)
  have he : triForm (fun ξ η => σ ξ η * Ψ (T ξ η)) f₁ f₂ f₃ = ∫ p, ∫ x, G p x := by
    rw [triForm_eq]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hΨ.inversion, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [G, planeMode]
    ring
  rw [he, integral_integral_swap (f := G) hG]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [G]
  rw [integral_const_mul, triForm_eq]

theorem JointProfile.oscillatory {Ψ : E2 → ℂ} {B : ℝ} {L : ℕ}
    (hΨ : JointProfile Ψ (m + m + 1 + L) B) {σ : E → E → ℂ} {A : ℝ} (hσ : TriSymbol σ A)
    {T : E → E → E2} (hT : Measurable fun p : E × E => T p.1 p.2)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) {R : ℝ≥0∞}
    (hR : ∀ x : E2, ‖triForm (fun ξ η => σ ξ η * planeMode T x ξ η) f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal ((1 + ‖x‖) ^ L) * R) :
    ‖triForm (fun ξ η => σ ξ η * Ψ (T ξ η)) f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal (jointDecay m (m + m + 1 + L) * B * capJ m) * R := by
  rw [hΨ.superposition hσ hT]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_trans ?_ (mul_le_mul_left hΨ.weighted_L1 R)
  have hm : Measurable (fun x : E2 => ‖𝓕⁻ Ψ x‖ₑ * ENNReal.ofReal ((1 + ‖x‖) ^ L)) :=
    hΨ.cts.measurable.eNorm.mul (by fun_prop)
  rw [← lintegral_mul_const R hm]
  refine lintegral_mono (fun x => ?_)
  rw [eNorm_mul, mul_assoc]
  exact mul_le_mul_right (hR x) _

/-- Modulations of an angular variable with a fixed cutoff. The cutoff is
incorporated here so that a local chart may have a singular equator. -/
def chartMode (T : E → E) (a : E → ℂ) (u ξ : E) : ℂ := a ξ * (𝐞 (-⟪u, T ξ⟫) : ℂ)

/-- Properties used for a single system of angular coordinates. The two
systems needed below, full directions and rescaled cap charts, are constructed
from their multiplier estimates. -/
structure PhaseChart (T : E → E) (a : E → ℂ) (C : ℝ) : Prop where
  meas : Measurable T
  mask : SlotSymbol a
  nonneg : 0 ≤ C
  mode : ∀ u, SlotSymbol (chartMode T a u)
  bound : ∀ (u : E) (g : E → ℂ), Integrable g →
    eLpNorm (𝓕⁻ (fun ξ => chartMode T a u ξ * g ξ)) 3 volume ≤
      ENNReal.ofReal (C * (1 + ‖u‖) ^ (m / 2 + 1)) * eLpNorm (𝓕⁻ g) 3 volume

lemma PhaseChart.insert {T : E → E} {a : E → ℂ} {C : ℝ} (hT : PhaseChart T a C)
    {b : E → ℂ} (hb : SlotSymbol b) (u : E) (x : E2) (hu : ‖u‖ ≤ ‖x‖) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (fun ξ => chartMode T a u ξ * b ξ) f) 3 volume ≤
      ENNReal.ofReal C * ENNReal.ofReal ((1 + ‖x‖) ^ (m / 2 + 1)) *
        eLpNorm (symbolOp b f) 3 volume := by
  unfold symbolOp
  simp only [mul_assoc]
  refine (hT.bound u _ (hb.integrable f)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hT.nonneg]
  have := hT.nonneg
  gcongr

/-- Express the joint angular coordinate as two separate modes on the
frequency plane. -/
def pairChart (T U : E → E) (ξ η : E) := jn (T ξ) (U η)

lemma pairChart_measurable {T U : E → E} (hT : Measurable T) (hU : Measurable U) :
    Measurable fun p : E × E => pairChart T U p.1 p.2 :=
  continuous_jn.measurable.comp ((hT.comp measurable_fst).prodMk (hU.comp measurable_snd))

lemma planeMode_pairChart (T U : E → E) (a b χ₁ χ₂ χ₃ : E → ℂ) (x : E2) (ξ η : E) :
    triFactors (fun ζ => a ζ * χ₁ ζ) (fun ζ => b ζ * χ₂ ζ) χ₃ ξ η *
        planeMode (pairChart T U) x ξ η =
      triFactors (fun ζ => chartMode T a (pr₁ x) ζ * χ₁ ζ)
        (fun ζ => chartMode U b (pr₂ x) ζ * χ₂ ζ) χ₃ ξ η := by
  simp only [triFactors, planeMode, pairChart, chartMode, inner_jn, neg_add, ← fourierChar_mul]
  ring

/-- An arbitrary profile evaluated on the two angular coordinates and
multiplied by the two fixed chart masks. -/
def chartTest (T U : E → E) (a b : E → ℂ) (Ψ : E2 → ℂ) (ξ η : E) : ℂ :=
  a ξ * b η * Ψ (pairChart T U ξ η)

lemma JointProfile.chartTest_sym {Ψ : E2 → ℂ} {N : ℕ} {B : ℝ} (hΨ : JointProfile Ψ N B)
    {T U : E → E} {a b : E → ℂ} {C D : ℝ} (hT : PhaseChart T a C) (hU : PhaseChart U b D) :
    ∃ A : ℝ, TriSymbol (chartTest T U a b Ψ) A := by
  obtain ⟨A, hA⟩ := triFactors_slot hT.mask hU.mask SlotSymbol.one
  have h := hA.mul (hΨ.pullback (pairChart_measurable hT.meas hU.meas))
  refine ⟨A * B, ?_⟩
  unfold chartTest
  simpa only [triFactors, mul_one] using h

/-- Trilinear action of any joint angular test in the two coordinate systems.
The factor in front of the product of output norms is uniform over all bounded
auxiliary cutoffs. -/
theorem joint_chart_trilinear (hm : 1 ≤ m) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {σ : E → E → ℂ} {A V : ℝ}, TriSymbol σ A → 0 ≤ V →
      (∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm σ f₁ f₂ f₃‖ₑ ≤ ENNReal.ofReal V *
        eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume * eLpNorm (⇑f₃) 3 volume) →
      ∀ {T U : E → E} {a b : E → ℂ} {C D : ℝ}, PhaseChart T a C → PhaseChart U b D →
      ∀ {Ψ : E2 → ℂ} {B : ℝ}, JointProfile Ψ (triOrder m) B →
      ∀ {χ₁ χ₂ χ₃ : E → ℂ}, SlotSymbol χ₁ → SlotSymbol χ₂ → SlotSymbol χ₃ →
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ),
        ‖triForm (fun ξ η => σ ξ η * chartTest T U a b Ψ ξ η * triFactors χ₁ χ₂ χ₃ ξ η)
          f₁ f₂ f₃‖ₑ ≤ ENNReal.ofReal (J * V * C * D * B) *
          eLpNorm (symbolOp χ₁ f₁) 3 volume * eLpNorm (symbolOp χ₂ f₂) 3 volume *
            eLpNorm (symbolOp χ₃ f₃) 3 volume := by
  obtain ⟨R, hR, hr⟩ := trilinear_insert hm
  let W := jointDecay m (triOrder m) * capJ m
  have hW : 0 ≤ W := mul_nonneg (jointDecay_nonneg _ _) capJ_nonneg
  refine ⟨W * R, mul_nonneg hW hR,
    fun {σ A V} hσ hV hv {T U a b C D} hT hU {Ψ B} hΨ {χ₁ χ₂ χ₃} h₁ h₂ h₃ f₁ f₂ f₃ => ?_⟩
  let τ := triFactors (fun ξ => a ξ * χ₁ ξ) (fun ξ => b ξ * χ₂ ξ) χ₃
  obtain ⟨F, hF⟩ := triFactors_slot (hT.mask.mul h₁) (hU.mask.mul h₂) h₃
  have he : (fun ξ η => σ ξ η * chartTest T U a b Ψ ξ η * triFactors χ₁ χ₂ χ₃ ξ η) =
      fun ξ η => σ ξ η * τ ξ η * Ψ (pairChart T U ξ η) := by
    funext ξ η
    dsimp only [chartTest, triFactors, τ]
    ring
  have hC := hT.nonneg
  have hD := hU.nonneg
  have hB := hΨ.nonneg
  rw [he, show W * R * V * C * D * B = (W * B) * (R * V * C * D) by ring,
    ENNReal.ofReal_mul (mul_nonneg hW hB), mul_assoc, mul_assoc, mul_assoc]
  have hw : W * B = jointDecay m (triOrder m) * B * capJ m := by unfold W; ring
  rw [hw, triOrder_eq]
  rw [triOrder_eq] at hΨ
  refine hΨ.oscillatory (hσ.mul hF) (pairChart_measurable hT.meas hU.meas) f₁ f₂ f₃ (fun x => ?_)
  have he' : (fun ξ η => σ ξ η * τ ξ η * planeMode (pairChart T U) x ξ η) =
      fun ξ η => σ ξ η * triFactors (fun ζ => chartMode T a (pr₁ x) ζ * χ₁ ζ)
        (fun ζ => chartMode U b (pr₂ x) ζ * χ₂ ζ) χ₃ ξ η := by
    funext ξ η
    rw [mul_assoc, ← planeMode_pairChart]
  rw [he']
  refine (hr hσ hv ((hT.mode _).mul h₁) ((hU.mode _).mul h₂) h₃ f₁ f₂ f₃).trans ?_
  have h₁' := hT.insert h₁ _ x (pr₁_norm_le x) f₁
  have h₂' := hU.insert h₂ _ x (pr₂_norm_le x) f₂
  refine (mul_le_mul_left (mul_le_mul' (mul_le_mul_right h₁' (ENNReal.ofReal (R * V))) h₂')
    (eLpNorm (symbolOp χ₃ f₃) 3 volume)).trans ?_
  rw [two_mul, pow_add _ (m / 2 + 1) (m / 2 + 1), ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + ‖x‖) ^ (m / 2 + 1)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ R * V * C),
    ENNReal.ofReal_mul (by positivity : 0 ≤ R * V)]
  exact le_of_eq (by ring)

end VacuumTransport
end
