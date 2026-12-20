module

public import VacuumTransport.Microlocal.SpatialRealization
public import VacuumTransport.Microlocal.PrincipalCalculus

/-!
# Coordinate integration by parts for the quantized symbol

The adjoint-side Fourier moment allows the spatial derivative to be
moved without differentiating a representative of an L² operator.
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
variable (a : SpatialSymbol m)
local notation "S" => 𝓢(Rm m, ℂ)

def moment (f : S) (ξ : E) : ℂ := 𝓕 (fun x => conj (f x) * a.val x ξ) (-ξ)

lemma moment_eq (f : S) (ξ : E) :
    a.moment f ξ = ∫ x : E, conj (f x) * (phase x ξ * a.val x ξ) := by
  rw [moment,Real.fourier_eq]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [Circle.smul_def, phase,inner_neg_right,neg_neg,real_inner_comm x ξ]
    simp only [smul_eq_mul]
    ring)

def pairDensity (f g : S) (x ξ : E) : ℂ :=
  conj (f x) * (phase x ξ * (a.val x ξ * 𝓕 g ξ))

lemma pair_integrable (f g : S) : Integrable (Function.uncurry (a.pairDensity f g)) := by
  have hc : Continuous (Function.uncurry (a.pairDensity f g)) :=
    (Complex.continuous_conj.comp (f.continuous.comp continuous_fst)).mul
      (phase_cont.mul (a.cont.mul ((𝓕 g : S).continuous.comp continuous_snd)))
  refine (f.integrable.norm.mul_prod ((𝓕 g : S).integrable.norm.const_mul a.B)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  simp only [Function.uncurry,pairDensity,norm_mul,Complex.norm_conj,phase_norm,one_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((a.space p.2).norm_le _) (norm_nonneg _)) (norm_nonneg _)

lemma pair_moment (f g : S) (ξ : E) :
    (∫ x : E, a.pairDensity f g x ξ) = a.moment f ξ * 𝓕 g ξ := by
  rw [a.moment_eq,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [pairDensity]; ring)

lemma moment_integrable (f g : S) : Integrable (fun ξ : E => a.moment f ξ * 𝓕 g ξ) := by
  simp_rw [← a.pair_moment]
  exact (a.pair_integrable f g).integral_prod_right

lemma pair_formula (f g : S) :
    inner ℂ (f.toLp 2 volume) (a.op (g.toLp 2 volume)) =
      ∫ ξ : E, a.moment f ξ * 𝓕 g ξ := by
  rw [L2.inner_def]
  simp_rw [← a.pair_moment]
  rw [← integral_integral_swap (f := a.pairDensity f g) (a.pair_integrable f g)]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 (volume : Measure E), (a.op_schwartz g).2] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]
  simp only [pairDensity,phase,SchwartzMap.fourier_coe,integral_const_mul]

lemma moment_abs (f : S) (ξ : E) :
    Integrable (fun x : E => conj (f x) * (phase x ξ * a.val x ξ)) := by
  have hc : Continuous (fun x : E => phase x ξ) :=
    phase_cont.comp (f := fun x : E => (x,ξ)) (continuous_id.prodMk continuous_const)
  exact ((Complex.continuous_conj.comp f.continuous).mul
    (hc.mul (a.space ξ).smooth.continuous)).integrable_of_hasCompactSupport
      (a.space ξ).compact.mul_left.mul_left

variable [NeZero m]

set_option maxHeartbeats 600000 in
lemma moment_derivative (b : SpatialSymbol m) (j : Fin m)
    (hb : ∀ x ξ, b.val x ξ = fderiv ℝ (fun y => a.val y ξ) x (ev j)) (f : S) (ξ : E) :
    a.moment (dS f j) ξ + b.moment f ξ =
      -(2 * Real.pi * Complex.I) * (ξ j : ℂ) * a.moment f ξ := by
  let F := (Complex.conjCLE ∘ (⇑f)) * fun x => a.val x ξ
  have h₁ : ContDiff ℝ 1 (Complex.conjCLE ∘ (⇑f)) :=
    Complex.conjCLE.contDiff.comp (f.smooth 1)
  have h₂ : ContDiff ℝ 1 (fun x => a.val x ξ) := (a.space ξ).smooth.of_le (by simp)
  have hF : ContDiff ℝ 1 F := h₁.mul h₂
  have hK : HasCompactSupport F := (a.space ξ).compact.mul_left
  have hi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hK
  have hd : Integrable (fderiv ℝ F) := (hF.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hK.fderiv ℝ)
  have hD (x : E) : fderiv ℝ F x (ev j) =
      conj (dS f j x) * a.val x ξ + conj (f x) * b.val x ξ := by
    have hc := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      (f.differentiable x).hasFDerivAt).fderiv
    simp only [ContinuousLinearEquiv.coe_coe] at hc
    rw [fderiv_mul (h₁.differentiable one_ne_zero x) (h₂.differentiable one_ne_zero x),hc,hb,dS_apply]
    simp only [add_apply,smul_apply,smul_eq_mul,
      ContinuousLinearMap.comp_apply,Complex.conjCLE_apply,Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    ring
  calc
    _ = 𝓕 (fun x => fderiv ℝ F x (ev j)) (-ξ) := by
      rw [a.moment_eq,b.moment_eq,← integral_add (a.moment_abs _ _) (b.moment_abs _ _),
        Real.fourier_eq]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only
        rw [Circle.smul_def,phase,inner_neg_right,neg_neg,real_inner_comm x ξ,hD]
        simp only [smul_eq_mul]
        ring)
    _ = _ := by
      rw [← Real.fourier_continuousLinearMap_apply hd,
        Real.fourier_fderiv hi (hF.differentiable one_ne_zero) hd,
        VectorFourier.fourierSMulRight_apply]
      have he : (-innerSL ℝ) (-ξ) (ev j) = ξ j := by
        change -(inner ℝ (-ξ) (ev j)) = _
        simp only [ev,inner_neg_left,neg_neg,EuclideanSpace.inner_single_right,one_mul]
        rfl
      rw [he,Complex.real_smul,smul_eq_mul,← mul_assoc]
      rfl

lemma transfer (b : SpatialSymbol m) (j : Fin m)
    (hb : ∀ x ξ, b.val x ξ = fderiv ℝ (fun y => a.val y ξ) x (ev j)) (f g : S) :
    inner ℂ ((dS f j).toLp 2 volume) (a.op (g.toLp 2 volume)) +
      inner ℂ (f.toLp 2 volume) (b.op (g.toLp 2 volume)) =
      -inner ℂ (f.toLp 2 volume) (a.op ((dS g j).toLp 2 volume)) := by
  rw [a.pair_formula,b.pair_formula,a.pair_formula,
    ← integral_add (a.moment_integrable _ _) (b.moment_integrable _ _), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    dsimp only
    rw [← add_mul,a.moment_derivative b j hb,fourier_dS]
    ring)

def bessel (f : S) : S := f - ∑ j : Fin m, dS (dS f j) j

def weightTwo (ξ : E) : ℝ := 1 + (2 * Real.pi * ‖ξ‖)^2

lemma bessel_fourier (f : S) (ξ : E) :
    𝓕 (bessel f) ξ = (weightTwo ξ : ℂ) * 𝓕 f ξ := by
  simp only [bessel,FourierTransform.fourier_sub, FourierTransform.fourier_sum,
    sub_apply,sum_apply,fourier_dS]
  have hsum : ∑ β, (ξ β) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have he : ∑ j, ((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
      (2 * Real.pi * Complex.I * (ξ j : ℂ) * 𝓕 f ξ) =
      -(2 * Real.pi : ℂ)^2 * ((‖ξ‖^2 : ℝ) : ℂ) * 𝓕 f ξ := by
    rw [← hsum, Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow]
    linear_combination ((2 * Real.pi:ℂ)^2 * (ξ j:ℂ)^2 * 𝓕 f ξ) * Complex.I_sq
  rw [he,weightTwo]
  push_cast
  ring

omit [NeZero m] in
lemma bessel_toLp (f : S) :
    (bessel f).toLp 2 volume =
      f.toLp 2 volume - ∑ j : Fin m, (dS (dS f j) j).toLp 2 volume := by
  rw [bessel,← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),map_sub,map_sum]
  simp only [SchwartzMap.toLpCLM_apply]

end SpatialSymbol

end VacuumTransport.Microlocal
