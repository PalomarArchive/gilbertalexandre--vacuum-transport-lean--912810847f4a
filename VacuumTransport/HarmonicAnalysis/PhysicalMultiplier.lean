module

public import VacuumTransport.HarmonicAnalysis.LorentzianRicci
public import VacuumTransport.HarmonicAnalysis.SquareVecComplete
public import VacuumTransport.Microlocal.FourierNormalization

/-!
# Physical-frequency operators

For a degree-one symbol, replacing Mathlib's cyclic frequency by angular frequency
gives `i a₁(D) = 2π opA a₁`. This is the angular multiplier `i a₁(D̂)` applied to
the actual `Λf` from the microlocal defect calculation. The same normalization
places the true Fourier density of `Λw` in the projected Ricci estimate.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

open Microlocal SchwartzPDE

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


/-- The degree-one multiplier in angular-frequency units, for `D = −i∂`. -/
def physicalA (a₁ : E → ℝ) (f : E → ℂ) : E → ℂ :=
  opA (fun ξ => a₁ ((2 * Real.pi) • ξ)) f

lemma physicalA_eq_smul {a₁ : E → ℝ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f : E → ℂ) :
    physicalA a₁ f = (2 * Real.pi : ℂ) • opA a₁ f := by
  funext x
  simp only [physicalA, opA, symbolOp, Real.fourierInv_eq, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [hhom _ (by positivity : 0 < 2 * Real.pi), Complex.ofReal_mul, Complex.ofReal_ofNat,
    Circle.smul_def, smul_eq_mul]
  ring

lemma continuous_homogeneous_one {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) : Continuous a₁ := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · obtain ⟨C, _, hC⟩ := exists_bound_a₁ ha hhom
    rw [ContinuousAt, a₁_zero hhom]
    refine squeeze_zero_norm (a := fun x => C * ‖x‖)
      (fun x => by rw [Real.norm_eq_abs]; exact hC x) ?_
    have ht : ContinuousAt (fun x : E => C * ‖x‖) 0 := by fun_prop
    simpa [ContinuousAt] using ht
  · exact ha.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hξ)

lemma physicalA_eq_direction {a₁ : E → ℝ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f : 𝓢(E, ℂ)) :
    physicalA a₁ f = 𝓕⁻ (fun ξ =>
      homExt (fun η : E => Complex.I * (a₁ η : ℂ)) ξ * lamDensity f ξ) := by
  refine congrArg (fun G : E → ℂ => 𝓕⁻ G) (funext fun ξ => ?_)
  change Complex.I * (a₁ ((2 * Real.pi) • ξ) : ℂ) * 𝓕 (⇑f) ξ = _
  rw [hhom _ (by positivity)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [a₁_zero hhom, lamDensity]
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  rw [homExt_of_ne hξ, hhom _ (inv_pos.2 (norm_pos_iff.2 hξ)), lamDensity]
  push_cast
  field_simp

/-- In particular the normalized operator on the microlocal variable is `2π` times
the cyclic-frequency operator used in the commutator inequalities. -/
theorem fmult_lam_eq_opA [NeZero m] {a₁ : E → ℝ}
    (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f : 𝓢(E, ℂ)) :
    (⇑(fmult (homExt fun η : E => Complex.I * (a₁ η : ℂ)) (lam f))) =ᵐ[volume]
      (2 * Real.pi : ℂ) • opA a₁ f := by
  rw [← physicalA_eq_smul hhom, physicalA_eq_direction hhom]
  exact fmult_lam_eq_fourierInv (bdd_homExt (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_homogeneous_one ha hhom)))) f

lemma physicalA_Lp (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, ℂ), eLpNorm (physicalA a₁ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * ∑ j, eLpNorm (⇑(dj j f)) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := opA_Lp hm ha hhom hp
  refine ⟨‖(2 * Real.pi : ℂ)‖ * C, by positivity, fun f => ?_⟩
  rw [physicalA_eq_smul hhom, eLpNorm_const_smul, ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f) zero_le

lemma physicalA_norm_eq_lamDensity (f : 𝓢(E, ℂ)) :
    physicalA (fun ξ => ‖ξ‖) f = Complex.I • 𝓕⁻ (lamDensity f) := by
  funext x
  simp only [physicalA, opA, symbolOp, Real.fourierInv_eq, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [lamDensity, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
    Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The upper bound on `Λw` by the actual first derivatives. -/
theorem lamDensity_Lp (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, ℂ), eLpNorm (𝓕⁻ (lamDensity f)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * ∑ j, eLpNorm (⇑(dj j f)) (ENNReal.ofReal p) volume := by
  have hsm : ContDiffOn ℝ ∞ (fun ξ : E => ‖ξ‖) {0}ᶜ :=
    fun ξ hξ => (contDiffAt_id.norm ℝ hξ).contDiffWithinAt
  obtain ⟨C, hC, h⟩ := physicalA_Lp hm hsm (fun c hc ξ => by
    rw [norm_smul, Real.norm_of_nonneg hc.le]) hp
  refine ⟨C, hC, fun f => ?_⟩
  have h' := h f
  rwa [physicalA_norm_eq_lamDensity, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I,
    ENNReal.ofReal_one, one_mul] at h'

lemma memLp_lamDensity_fourierInv (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    MemLp (𝓕⁻ (lamDensity f)) (ENNReal.ofReal p) volume := by
  obtain ⟨C, _, h⟩ := lamDensity_Lp hm hp
  exact lt_of_le_of_lt (h f) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.2 fun j _ => (dj j f).memLp _ _))

/-- Componentwise Fourier density of the normalized unknown `u = Λw`. -/
def lamArray (w : Fin m × Fin m → 𝓢(E, ℂ)) (c d : Fin m) : E → ℂ := lamDensity (w (c, d))

lemma integrable_lamArray (w : Fin m × Fin m → 𝓢(E, ℂ)) (c d : Fin m) :
    Integrable (lamArray w c d) := integrable_lamDensity _

variable [NeZero m]

lemma memLp_matInvOp_PopLin_lam (g : LorentzMetric m) {p : ℝ} (hp : 1 < p)
    (w : Fin m × Fin m → 𝓢(E, ℂ)) (a b : Fin m) :
    MemLp (matInvOp (PopLin g) (lamArray w) a b) (ENNReal.ofReal p) volume := by
  unfold matInvOp
  refine memLp_finsetSum _ fun c _ => memLp_finsetSum _ fun d _ => ?_
  obtain ⟨A, hA, hσ⟩ := mikhlinSymbol_PopLin g a b c d
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact lt_of_le_of_lt (mikhlin_fourierInv_Lp hm hA hσ hp (integrable_lamArray w c d))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_lamDensity_fourierInv hm hp _))

/-- The projected Ricci inequality on the same input `Λw` used in the principal equation,
including finiteness of both sides. -/
theorem projected_ricci_lam_Lp_g (g : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin m × Fin m → 𝓢(E, ℂ)) (a b : Fin m),
      MemLp (matInvOp (PopLin g) (lamArray w) a b) (ENNReal.ofReal p) volume ∧
      MemLp (matInvOp (qRL_g g) (lamArray w) a b) (ENNReal.ofReal p) volume ∧
      eLpNorm (matInvOp (qRL_g g) (lamArray w) a b) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * ∑ e, ∑ f,
          eLpNorm (matInvOp (PopLin g) (lamArray w) e f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := projected_ricci_fourierInv_Lp_g g hm2 hp
  refine ⟨C, hC, fun w a b =>
    ⟨memLp_matInvOp_PopLin_lam g hp w a b, ?_, h _ (integrable_lamArray w) a b⟩⟩
  exact lt_of_le_of_lt (h _ (integrable_lamArray w) a b)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.2 fun e _ => ENNReal.sum_lt_top.2 fun f _ =>
        memLp_matInvOp_PopLin_lam g hp w e f))

end VacuumTransport
