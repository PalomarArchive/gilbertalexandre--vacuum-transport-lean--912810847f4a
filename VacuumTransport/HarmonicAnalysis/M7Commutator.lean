module

public import VacuumTransport.HarmonicAnalysis.Interpolation
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The commutator estimate `(M7)` and its `(3, 3, 3/2)` pairing (Section 2, `prop:M7`)

* `setLIntegral_ball_le_hlMaximal`: `∫_{B(x,r)} ‖f‖ ≤ |B(x,r)| M f(x)`, the ball step of
  Lemma `lem:maj`(1).
* `CommutatorEstimate`: the statement of `(M7)`, `‖[𝒜, c] v‖_{p₃} ≤ C ‖∂c‖_{p₁} ‖v‖_{p₂}` for an
  operator `𝒜` on a class of test functions, with `[𝒜, c] v = 𝒜(c v) − c 𝒜 v` (`commut`).
* `CommutatorEstimate.sandwich`: the localized form `[χ𝒜χ, c] = χ[𝒜, c]χ` with constant
  `‖χ‖_∞² C` (`commut_sandwich`).
* `pairing_le` and `tendsto_pairing_zero`: Hölder at `(3, 3/2)` turns `(M7)` at
  `(p₁, p₂, p₃) = (3, 3, 3/2)` into `|∫ X · [𝔠, 𝒜] X| ≤ C Σ ‖X_i‖₃ ‖∂𝔠_{ij}‖₃ ‖X_j‖₃`, which is
  `o(1)` when `‖∂(χ̂𝔠)‖₃ → 0` and `X = ∂h` is bounded in `L³` (Proposition `prop:M8`).

The Littlewood–Paley proof of `(M7)` itself (Bony split `I + II + III`, Lemmas `lem:maj`(2)–(4),
`lem:sq`, `lem:vec`, `lem:hajlasz`) is not formalized here: `(M7)` enters as the hypothesis
`CommutatorEstimate` of the corollaries.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace VacuumTransport

/-! ### Ball averages against the maximal function -/

section MaximalBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F]

/-- **`∫_{B(x,r)} ‖f‖ ≤ |B(x,r)| M f(x)`**, the ball step of Lemma `lem:maj`(1). -/
theorem setLIntegral_ball_le_hlMaximal (f : E → F) (x : E) (r : ℝ) :
    ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ μ (ball x r) * hlMaximal μ f x := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  · have h1 : ballAvg μ f x r ≤ hlMaximal μ f x :=
      le_iSup₂ (f := fun r (_ : 0 < r) => ballAvg μ f x r) r hr
    calc ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ = μ (ball x r) * ballAvg μ f x r := by
          rw [ballAvg, ← mul_assoc, ENNReal.mul_inv_cancel (measure_ball_ne_zero μ x hr)
            (measure_ball_ne_top μ x r), one_mul]
      _ ≤ μ (ball x r) * hlMaximal μ f x := mul_le_mul_right h1 _

end MaximalBall

/-! ### The commutator and its estimate -/

section Commutator

variable {E : Type*}

/-- The commutator `[𝒜, c] v = 𝒜(c v) − c 𝒜 v` of an operator with multiplication by `c`. -/
def commut (A : (E → ℝ) → E → ℝ) (c v : E → ℝ) : E → ℝ :=
  fun x => A (fun y => c y * v y) x - c x * A v x

variable [MeasurableSpace E] (μ : Measure E)

/-- **`(M7)`**: `‖[𝒜, c] v‖_{p₃} ≤ C ‖∂c‖_{p₁} ‖v‖_{p₂}` for all `c, v` in a class `S` of test
functions, where `G c` is the gradient size `|∂c|`. -/
def CommutatorEstimate (A : (E → ℝ) → E → ℝ) (G : (E → ℝ) → E → ℝ) (p₁ p₂ p₃ C : ℝ≥0∞)
    (S : Set (E → ℝ)) : Prop :=
  ∀ c ∈ S, ∀ v ∈ S, eLpNorm (commut A c v) p₃ μ ≤ C * eLpNorm (G c) p₁ μ * eLpNorm v p₂ μ

omit [MeasurableSpace E] in
/-- The localized operator `χ 𝒜 χ`. -/
def sandwich (χ : E → ℝ) (A : (E → ℝ) → E → ℝ) : (E → ℝ) → E → ℝ :=
  fun f x => χ x * A (fun y => χ y * f y) x

omit [MeasurableSpace E] in
/-- **`[χ𝒜χ, c] = χ [𝒜, c] χ`** (multiplication by `χ` commutes with multiplication by `c`). -/
lemma commut_sandwich (χ : E → ℝ) (A : (E → ℝ) → E → ℝ) (c v : E → ℝ) :
    commut (sandwich χ A) c v = fun x => χ x * commut A c (fun y => χ y * v y) x := by
  funext x
  simp only [commut, sandwich]
  have : (fun y => χ y * (c y * v y)) = fun y => c y * (χ y * v y) := funext fun y => by ring
  rw [this]
  ring

lemma eLpNorm_mul_le_of_bound {χ w : E → ℝ} (hm : AEStronglyMeasurable (fun x => χ x * w x) μ)
    {B : ℝ≥0} (hB : ∀ x, ‖χ x‖₊ ≤ B) (p : ℝ≥0∞) :
    eLpNorm (fun x => χ x * w x) p μ ≤ B * eLpNorm w p μ := by
  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := B) (g := w) hm
    (Eventually.of_forall fun x => (show ‖χ x * w x‖₊ ≤ B * ‖w x‖₊ by
      rw [nnNorm_mul]; gcongr; exact hB x)) p
  rwa [ENNReal.smul_def, smul_eq_mul] at this

/-- **Localized `(M7)`**: `[χ𝒜χ, c]` obeys `(M7)` with constant `‖χ‖_∞² C`. -/
theorem CommutatorEstimate.sandwich {A G : (E → ℝ) → E → ℝ} {p₁ p₂ p₃ C : ℝ≥0∞}
    {S : Set (E → ℝ)} (h : CommutatorEstimate μ A G p₁ p₂ p₃ C S) {χ : E → ℝ}
    (hχm : AEStronglyMeasurable χ μ) {B : ℝ≥0} (hB : ∀ x, ‖χ x‖₊ ≤ B)
    (hS : ∀ v ∈ S, (fun y => χ y * v y) ∈ S)
    (hmeas : ∀ c ∈ S, ∀ v ∈ S, AEStronglyMeasurable (commut A c v) μ)
    (hvm : ∀ v ∈ S, AEStronglyMeasurable v μ) :
    CommutatorEstimate μ (VacuumTransport.sandwich χ A) G p₁ p₂ p₃ (B * B * C) S := by
  intro c hc v hv
  rw [commut_sandwich]
  calc eLpNorm (fun x => χ x * commut A c (fun y => χ y * v y) x) p₃ μ
      ≤ B * eLpNorm (commut A c fun y => χ y * v y) p₃ μ :=
        eLpNorm_mul_le_of_bound μ (hχm.mul (hmeas c hc _ (hS v hv))) hB p₃
    _ ≤ B * (C * eLpNorm (G c) p₁ μ * eLpNorm (fun y => χ y * v y) p₂ μ) :=
        mul_le_mul_right (h c hc _ (hS v hv)) _
    _ ≤ B * (C * eLpNorm (G c) p₁ μ * (B * eLpNorm v p₂ μ)) :=
        mul_le_mul_right (mul_le_mul_right
          (eLpNorm_mul_le_of_bound μ (hχm.mul (hvm v hv)) hB p₂) _) _
    _ = B * B * C * eLpNorm (G c) p₁ μ * eLpNorm v p₂ μ := by ring

/-! ### Hölder at `(3, 3/2)` and the pairing bound -/

/-- `1/3 + 2/3 = 1`. -/
instance holderTriple_three : ENNReal.HolderTriple 3 (3 / 2) 1 := by
  refine ⟨?_⟩
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  have h32 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h32, h3, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), inv_one]
  norm_num

/-- **Hölder for the pairing**: `∫ ‖f g‖ ≤ ‖f‖_p ‖g‖_q` for Hölder-conjugate `p, q`. -/
theorem lintegral_mul_le_eLpNorm {f g : E → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] :
    ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hf hg
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hg)] at this
  simpa only [Pi.smul_apply', smul_eq_mul] using this

/-- **The `(3, 3, 3/2)` pairing bound** of Proposition `prop:M8`: with `(M7)` at
`(p₁, p₂, p₃) = (3, 3, 3/2)`,
`Σ_{ij} ∫ |X_i [𝒜, 𝔠_{ij}] X_j| ≤ Σ_{ij} ‖X_i‖₃ C ‖∂𝔠_{ij}‖₃ ‖X_j‖₃`. -/
theorem pairing_le {ι : Type*} [Fintype ι] {A G : (E → ℝ) → E → ℝ} {C : ℝ≥0∞}
    {S : Set (E → ℝ)} (h : CommutatorEstimate μ A G 3 3 (3 / 2) C S) (X : ι → E → ℝ)
    (hX : ∀ i, X i ∈ S) (c : ι → ι → E → ℝ) (hc : ∀ i j, c i j ∈ S)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ)
    (hm : ∀ i j, AEStronglyMeasurable (commut A (c i j) (X j)) μ) :
    ∑ i, ∑ j, ∫⁻ x, ‖X i x * commut A (c i j) (X j) x‖ₑ ∂μ ≤
      ∑ i, ∑ j, eLpNorm (X i) 3 μ * (C * eLpNorm (G (c i j)) 3 μ * eLpNorm (X j) 3 μ) :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (lintegral_mul_le_eLpNorm μ (hXm i) (hm i j)).trans
      (mul_le_mul_right (h _ (hc i j) _ (hX j)) _)

/-- **The `𝔠`-term is `o(1)`**: if `‖∂(χ̂𝔠_k)‖₃ → 0` and `X_k = ∂h_k` is bounded in `L³`, the
`(3, 3, 3/2)` pairing tends to zero. -/
theorem tendsto_pairing_zero {ι : Type*} [Fintype ι] {A G : (E → ℝ) → E → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {S : Set (E → ℝ)} (h : CommutatorEstimate μ A G 3 3 (3 / 2) C S)
    (X : ℕ → ι → E → ℝ) (hX : ∀ k i, X k i ∈ S) (c : ℕ → ι → ι → E → ℝ)
    (hc : ∀ k i j, c k i j ∈ S) (hXm : ∀ k i, AEStronglyMeasurable (X k i) μ)
    (hm : ∀ k i j, AEStronglyMeasurable (commut A (c k i j) (X k j)) μ) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hXb : ∀ k i, eLpNorm (X k i) 3 μ ≤ M)
    (hc0 : ∀ i j, Tendsto (fun k => eLpNorm (G (c k i j)) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i, ∑ j, ∫⁻ x, ‖X k i x * commut A (c k i j) (X k j) x‖ₑ ∂μ) atTop
      (𝓝 0) := by
  have hup : Tendsto (fun k => ∑ i : ι, ∑ j : ι, M * (C * eLpNorm (G (c k i j)) 3 μ * M)) atTop
      (𝓝 (∑ i : ι, ∑ j : ι, M * (C * 0 * M))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul (hc0 i j) (Or.inr hC)) (Or.inr hM))
        (Or.inr (by simpa using hM))
  simp only [mul_zero, zero_mul, Finset.sum_const_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => bot_le)
    fun k => (pairing_le μ h (X k) (hX k) (c k) (hc k) (hXm k) (hm k)).trans ?_
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul (hXb k i) (mul_le_mul_right (hXb k j) _) bot_le bot_le

end Commutator

end VacuumTransport
