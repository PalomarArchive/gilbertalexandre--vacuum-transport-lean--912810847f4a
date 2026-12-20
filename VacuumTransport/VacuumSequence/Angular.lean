module

public import VacuumTransport.VacuumSequence.Cubic
public import VacuumTransport.VacuumSequence.Defect

/-!
# The real odd degree-one probe

The multiplier uses angular frequency. Its exact Fourier density has all
moments on a smooth compact input even when the symbol is singular at
the origin. This gives actual smoothness and exact commutation with each
coordinate derivative.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open VectorFourier

/-- A scalar symbol of order one, homogeneous at every nonzero frequency. -/
structure Angular (m : ℕ) where
  fn : Rm m → ℝ
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fn {0}ᶜ
  hom : ∀ t : ℝ, 0 < t → ∀ ξ : Rm m, fn (t • ξ) = t * fn ξ
  odd : ∀ ξ, fn (-ξ) = -fn ξ

instance : CoeFun (Angular m) (fun _ => Rm m → ℝ) := ⟨Angular.fn⟩

namespace Angular

variable (a : Angular m)

lemma cont : Continuous a.fn := continuous_homogeneous_one a.smooth a.hom

def mult (ξ : Rm m) := Complex.I * (a ((2 * Real.pi) • ξ) : ℂ)

def density (u : Cut m) (ξ : Rm m) := a.mult ξ * 𝓕 u.sch ξ

lemma A_eq (u : Cut m) : physicalA a u.sch = 𝓕⁻ (a.density u) := rfl

lemma density_cont (u : Cut m) : Continuous (a.density u) :=
  ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp
    (a.cont.comp ((continuous_const (y := 2 * Real.pi)).smul continuous_id)))).mul
      (𝓕 u.sch).continuous

lemma linear_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖a.mult ξ‖ ≤ C * ‖ξ‖ := by
  obtain ⟨C,hC,h⟩ := exists_bound_a₁ a.smooth a.hom
  refine ⟨2 * Real.pi * C, by positivity, fun ξ => ?_⟩
  rw [mult, a.hom _ (by positivity : 0 < 2 * Real.pi),
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_assoc (2 * Real.pi) C]
  exact mul_le_mul_of_nonneg_left (h ξ) (by positivity : 0 ≤ 2 * Real.pi)

lemma moment (u : Cut m) (n : ℕ) :
    Integrable fun ξ => ‖ξ‖ ^ n * ‖a.density u ξ‖ := by
  obtain ⟨C,_,h⟩ := a.linear_growth
  refine Integrable.mono' (((𝓕 u.sch).integrable_pow_mul volume (n+1)).const_mul C)
    (((continuous_id.norm.pow n).mul (a.density_cont u).norm).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), density, norm_mul, pow_succ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

lemma density_int (u : Cut m) : Integrable (a.density u) :=
  (integrable_norm_iff (a.density_cont u).aestronglyMeasurable).mp (by simpa using a.moment u 0)

lemma smooth_physical (u : Cut m) : Smooth (physicalA a u.sch) := by
  rw [a.A_eq, show 𝓕⁻ (a.density u) = (𝓕 (a.density u)) ∘ Neg.neg
      from funext (Real.fourierInv_eq_fourier_neg _)]
  exact (Real.contDiff_fourier (fun n _ => a.moment u n)).comp contDiff_neg

lemma density_deriv_int (u : Cut m) :
    Integrable (fourierSMulRight (innerSL ℝ) (a.density u)) := by
  refine Integrable.mono' ((a.moment u 1).const_mul (2 * Real.pi * ‖innerSL ℝ (E := Rm m)‖))
    (a.density_int u).aestronglyMeasurable.fourierSMulRight (Eventually.of_forall fun ξ => ?_)
  simpa only [pow_one, mul_assoc] using norm_fourierSMulRight_le (innerSL ℝ) (a.density u) ξ

lemma fderiv_physical [NeZero m] (u : Cut m) (r : Fin m) (x : Rm m) :
    fderiv ℝ (physicalA a u.sch) x (ev r) = physicalA a (u.diff r).sch x := by
  have h1 : Integrable (fun ξ => ‖ξ‖ * ‖a.density u ξ‖) := by simpa using a.moment u 1
  have h := (Real.hasFDerivAt_fourier (a.density_int u) h1 (-x)).comp x
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  rw [a.A_eq, show 𝓕⁻ (a.density u) = (𝓕 (a.density u)) ∘ Neg.neg
      from funext (Real.fourierInv_eq_fourier_neg _), h.fderiv, ContinuousLinearMap.comp_apply,
    Real.fourier_continuousLinearMap_apply (a.density_deriv_int u), a.A_eq,
    Real.fourierInv_eq_fourier_neg]
  have he : (u.diff r).sch = dS u.sch r := by
    ext y; rw [Cut.dS_apply]; rfl
  apply congrArg (fun f : Rm m → ℂ => 𝓕 f (-x))
  funext ξ
  have hev : (innerSL ℝ) ξ (ev r) = ξ r := by
    change inner ℝ ξ (ev r) = _
    simp only [ev, EuclideanSpace.inner_single_right, one_mul]
    rfl
  simp only [fourierSMulRight_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg,
    hev, density, he, fourier_dS,
    Complex.real_smul, smul_eq_mul]
  ring

end Angular

namespace Cut

variable (u : Cut m) (a : Angular m)

lemma smooth_A : Smooth (u.A a) :=
  Complex.reCLM.contDiff.comp (a.smooth_physical u)

lemma A_diff [NeZero m] (r : Fin m) (x : Rm m) :
    D r (u.A a) x = (u.diff r).A a x := by
  change fderiv ℝ (Complex.reCLM ∘ physicalA a u.sch) x (ev r) = _
  rw [(Complex.reCLM.hasFDerivAt.comp x ((a.smooth_physical u).differentiable
    (by simp) x).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, a.fderiv_physical]
  rfl

end Cut
end VacuumTransport.Microlocal.VacuumSequence
