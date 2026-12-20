module

public import VacuumTransport.Microlocal.SpatialQuantization
public import VacuumTransport.Microlocal.FourierNormalization

/-!
# The Kohn–Nirenberg integral for integrable Fourier inputs

Absolute convergence of the inverse transform and of the spatial
superposition gives the pointwise formula before passing to L².
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace SpatialSymbol

variable (a : SpatialSymbol m) {g : Rm m → ℂ}

/-- Kohn–Nirenberg formula with Fourier input `g`. -/
def output (g : E → ℂ) (x : E) : ℂ := ∫ ξ : E, phase x ξ * (a.val x ξ * g ξ)

lemma phase_continuous (x : E) : Continuous (phase x) :=
  phase_cont.comp (f := fun y : E => (x,y)) (continuous_const.prodMk continuous_id)

lemma integrand_cont (x : E) : Continuous (a.val x) :=
  a.cont.comp (f := fun y : E => (x,y)) (continuous_const.prodMk continuous_id)

lemma output_integrable (hg : Integrable g) (x : E) :
    Integrable (fun ξ : E => phase x ξ * (a.val x ξ * g ξ)) := by
  refine (hg.norm.const_mul a.B).mono'
    ((phase_continuous x).aestronglyMeasurable.mul
      ((a.integrand_cont x).aestronglyMeasurable.mul hg.aestronglyMeasurable))
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul,phase_norm,one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((a.space ξ).norm_le _) (norm_nonneg _)

lemma output_cont (hg : Integrable g) : Continuous (a.output g) := by
  refine continuous_of_dominated (F := fun x ξ => phase x ξ * (a.val x ξ * g ξ))
    (fun x => (a.output_integrable hg x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun ξ => ?_) (hg.norm.const_mul a.B)
    (Eventually.of_forall fun ξ => ?_)
  · rw [norm_mul,phase_norm,one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((a.space ξ).norm_le _) (norm_nonneg _)
  · exact (phase_cont.comp (f := fun x : E => (x,ξ))
      (continuous_id.prodMk continuous_const)).mul
      ((a.space ξ).smooth.continuous.mul continuous_const)

lemma output_compact (g : E → ℂ) : HasCompactSupport (a.output g) := by
  refine hasCompactSupport_of_support_subset_closedBall (R := a.R) ?_
  intro x hx
  by_contra h
  exact hx (by simp [output,a.outside h])

lemma output_memLp (hg : Integrable g) : MemLp (a.output g) 2 volume :=
  (a.output_cont hg).memLp_of_hasCompactSupport (a.output_compact g)

def summandOutput (g : E → ℂ) (t x : E) : ℂ :=
  a.window t x * 𝓕⁻ (fun ξ => a.coeff t ξ * g ξ) x

lemma summandOutput_eq (g : E → ℂ) (t x : E) :
    a.summandOutput g t x = a.window t x * ∫ ξ, phase x ξ * (a.coeff t ξ * g ξ) := by
  rw [summandOutput,Real.fourierInv_eq]
  exact congrArg (a.window t x * ·)
    (integral_congr_ae (Eventually.of_forall fun ξ => Circle.smul_def _ _))

lemma summandOutput_bound (hg : Integrable g) (t x : E) :
    ‖a.summandOutput g t x‖ ≤ a.cutoff x * (a.majorant t * ∫ ξ, ‖g ξ‖) := by
  rw [summandOutput, norm_mul, window, norm_mul, phase_norm, mul_one,
    Complex.norm_real, Real.norm_of_nonneg a.cutoff.nonneg,Real.fourierInv_eq_fourier_neg]
  refine mul_le_mul_of_nonneg_left
    ((Real.norm_fourier_le_integral_norm _ _).trans ?_) a.cutoff.nonneg
  rw [← integral_const_mul]
  exact integral_mono ((a.coeff_bdd t).integrable_mul hg).norm (hg.norm.const_mul _)
    fun ξ => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right (a.coeff_le _ _) (norm_nonneg _)

lemma coeff_le_zero (t ξ : E) : ‖a.coeff t ξ‖ ≤ a.majorant 0 := by
  have hB := a.nonneg
  refine (a.coeff_le _ _).trans ?_
  simp only [majorant,norm_zero,add_zero,Real.one_rpow,mul_one]
  exact mul_le_of_le_one_right (mul_nonneg (Sharp.pointwiseConst_nonneg _ _ _) hB)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
      (neg_nonpos.mpr (by positivity)))

set_option maxHeartbeats 450000 in
lemma summandOutput_cont (hg : Integrable g) :
    Continuous (Function.uncurry (a.summandOutput g)) := by
  let F := fun p : E × E => fun ξ : E => phase p.2 ξ * (a.coeff p.1 ξ * g ξ)
  have h : Continuous (fun p => ∫ ξ, F p ξ) := by
    refine continuous_of_dominated (F := F)
      (fun p => (phase_continuous p.2).aestronglyMeasurable.mul
        ((a.coeff_bdd p.1).integrable_mul hg).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun ξ => ?_) (hg.norm.const_mul (a.majorant 0))
      (Eventually.of_forall fun ξ => ?_)
    · dsimp only [F]
      rw [norm_mul,phase_norm,one_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (a.coeff_le_zero _ _) (norm_nonneg _)
    · exact (phase_cont.comp (f := fun p : E × E => (p.2,ξ))
        (continuous_snd.prodMk continuous_const)).mul
        ((a.coeff_cont.comp (f := fun p : E × E => (p.1,ξ))
          (continuous_fst.prodMk continuous_const)).mul continuous_const)
  rw [show Function.uncurry (a.summandOutput g) =
    fun p => a.window p.1 p.2 * ∫ ξ, F p ξ by funext p; exact a.summandOutput_eq g _ _]
  exact a.window_cont.mul h

lemma summand_rep {u : L2 m} (hu : (⇑(FTL m u)) =ᵐ[volume] g) (hg : Integrable g) (t : E) :
    (⇑(a.summand t u)) =ᵐ[volume] a.summandOutput g t := by
  filter_upwards [coeFn_mulOp (a.window_bdd t).memLp (fmult (a.coeff t) u),
    fmult_eq_fourierInv_of_ae (a.coeff_bdd t) hu hg] with x hx hy
  rw [summand, ContinuousLinearMap.comp_apply, hx, hy]
  rfl


set_option maxHeartbeats 500000 in
lemma output_superposition (hg : Integrable g) (x : E) :
    a.output g x = ∫ t : E, a.summandOutput g t x := by
  let F := fun t ξ : E => a.window t x * (phase x ξ * (a.coeff t ξ * g ξ))
  have hi : Integrable (Function.uncurry F) := by
    have hw : Continuous (fun p : E × E => a.window p.1 x) :=
      a.window_cont.comp (f := fun p : E × E => (p.1,x)) (continuous_fst.prodMk continuous_const)
    refine (a.majorant_integrable.mul_prod hg.norm).mono'
      (hw.aestronglyMeasurable.mul (((phase_continuous x).comp continuous_snd).aestronglyMeasurable.mul
        (a.coeff_cont.aestronglyMeasurable.mul
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))))
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry,F,norm_mul,phase_norm,one_mul]
    exact (mul_le_of_le_one_left (by positivity) (a.window_norm _ _)).trans
      (mul_le_mul_of_nonneg_right (a.coeff_le _ _) (norm_nonneg _))
  calc
    _ = ∫ ξ : E, ∫ t : E, F t ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [a.inversion_window x ξ,← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only [F]; ring)
    _ = _ := by
      rw [← integral_integral_swap (f := F) hi]
      exact integral_congr_ae (Eventually.of_forall fun t => by
        dsimp only [F]
        rw [a.summandOutput_eq, integral_const_mul])

end SpatialSymbol

end VacuumTransport.Microlocal
