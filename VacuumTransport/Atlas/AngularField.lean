module

public import VacuumTransport.Atlas.Coordinates
public import VacuumTransport.Microlocal.FourierNormalization

/-!
# Real angular multipliers on the chart fields

We absorb the phase `i` into the order-one potential so that the
angular symbols of all its first derivatives are real. Smoothness of
the spatial output only uses Fourier moments, even for a symbol that
is merely continuous on the sphere.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

open FourierTransform VectorFourier

def ang (s : Rm m → ℝ) : L2 m →L[ℂ] L2 m :=
  fmult (homExt fun w => (s w : ℂ))

def lane (j : Fin m) (w : Rm m) : ℝ := w j

lemma lane_cont (j : Fin m) : Continuous (lane j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

abbrev R (j : Fin m) := ang (lane j)

variable {s t : Rm m → ℝ}

lemma ang_add (hs : Continuous s) (ht : Continuous t) :
    ang (fun w => s w + t w) = ang s + ang t := by
  simp only [ang, Complex.ofReal_add, homExt_add]
  exact fmult_add (bdd_homExt (Complex.continuous_ofReal.comp hs))
    (bdd_homExt (Complex.continuous_ofReal.comp ht))

lemma ang_mul (hs : Continuous s) (ht : Continuous t) :
    ang (fun w => s w * t w) = ang s ∘L ang t := by
  simp only [ang, Complex.ofReal_mul, homExt_mul]
  exact fmult_mul (bdd_homExt (Complex.continuous_ofReal.comp hs))
    (bdd_homExt (Complex.continuous_ofReal.comp ht))

lemma ang_scale (hs : Continuous s) (c : ℝ) :
    ang (fun w => c * s w) = (c : ℂ) • ang s := by
  simp only [ang, Complex.ofReal_mul, homExt_const_mul]
  exact fmult_smul (bdd_homExt (Complex.continuous_ofReal.comp hs)) _

lemma ang_adjoint (hs : Continuous s) : ContinuousLinearMap.adjoint (ang s) = ang s :=
  adjoint_fmult_homExt_real hs

lemma ang_comm (hs : Continuous s) (ht : Continuous t) (x : L2 m) :
    ang s (ang t x) = ang t (ang s x) := by
  change (ang s ∘L ang t) x = (ang t ∘L ang s) x
  rw [← ang_mul hs ht, ← ang_mul ht hs]
  simp_rw [mul_comm (s _) (t _)]


lemma ang_inner (hs : Continuous s) (u v : L2 m) :
    inner ℂ (ang s u) v = inner ℂ u (ang s v) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ang_adjoint hs]

lemma ang_sum {ι : Type*} (I : Finset ι) {σ : ι → Rm m → ℝ} (hσ : ∀ i, Continuous (σ i)) :
    ang (fun w => ∑ i ∈ I, σ i w) = ∑ i ∈ I, ang (σ i) := by
  simp only [ang, Complex.ofReal_sum, homExt_sum]
  exact fmult_sum I fun i _ => bdd_homExt (Complex.continuous_ofReal.comp (hσ i))


def angularDensity (s : Rm m → ℝ) (h : 𝓢(Rm m, ℂ)) (ξ : Rm m) : ℂ :=
  homExt (fun w => (s w : ℂ)) ξ * 𝓕 h ξ

def angularField (s : Rm m → ℝ) (h : 𝓢(Rm m, ℂ)) : Rm m → ℂ :=
  𝓕⁻ (angularDensity s h)

section

variable (hs : Continuous s) (h : 𝓢(Rm m, ℂ))

include hs

lemma angularDensity_int : Integrable (angularDensity s h) :=
  (bdd_homExt (Complex.continuous_ofReal.comp hs)).integrable_mul
    ((𝓕 h).integrable)

lemma angularDensity_moment (n : ℕ) :
    Integrable fun ξ => ‖ξ‖ ^ n * ‖angularDensity s h ξ‖ := by
  let σ := fun w => (s w : ℂ)
  refine Integrable.mono' (((𝓕 h).integrable_pow_mul volume n).const_mul (supS σ))
    ((continuous_id.norm.pow n).aestronglyMeasurable.mul
      (angularDensity_int hs h).aestronglyMeasurable.norm)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), angularDensity, norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (norm_homExt_le (Complex.continuous_ofReal.comp hs) ξ) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) _)).trans_eq (by dsimp [σ, Function.comp_def]; ring)

lemma angularField_smooth : Smooth (angularField s h) := by
  rw [angularField, show 𝓕⁻ (angularDensity s h) = (𝓕 (angularDensity s h)) ∘ Neg.neg
      from funext (Real.fourierInv_eq_fourier_neg _)]
  exact (Real.contDiff_fourier (fun n _ => angularDensity_moment hs h n)).comp contDiff_neg

lemma angularField_ae : ⇑(ang s (h.toLp 2)) =ᵐ[volume] angularField s h :=
  fmult_eq_fourierInv_of_ae (bdd_homExt (Complex.continuous_ofReal.comp hs))
    (by rw [FTL_toLp]; exact (𝓕 h).coeFn_toLp 2 volume) ((𝓕 h).integrable)

lemma angularDensity_deriv_int :
    Integrable (fourierSMulRight (innerSL ℝ) (angularDensity s h)) := by
  refine Integrable.mono' ((angularDensity_moment hs h 1).const_mul
    (2 * Real.pi * ‖innerSL ℝ (E := Rm m)‖))
    (angularDensity_int hs h).aestronglyMeasurable.fourierSMulRight
    (Eventually.of_forall fun ξ => ?_)
  simpa only [pow_one, mul_assoc] using
    norm_fourierSMulRight_le (innerSL ℝ) (angularDensity s h) ξ

lemma angularField_deriv [NeZero m] (j : Fin m) (x : Rm m) :
    fderiv ℝ (angularField s h) x (ev j) = angularField s (dS h j) x := by
  have h1 : Integrable (fun ξ => ‖ξ‖ * ‖angularDensity s h ξ‖) := by
    simpa using angularDensity_moment hs h 1
  have hd := (Real.hasFDerivAt_fourier (angularDensity_int hs h) h1 (-x)).comp x
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  rw [angularField, show 𝓕⁻ (angularDensity s h) = (𝓕 (angularDensity s h)) ∘ Neg.neg
      from funext (Real.fourierInv_eq_fourier_neg _), hd.fderiv, ContinuousLinearMap.comp_apply,
    Real.fourier_continuousLinearMap_apply (angularDensity_deriv_int hs h), angularField,
    Real.fourierInv_eq_fourier_neg]
  apply congrArg (fun f : Rm m → ℂ => 𝓕 f (-x))
  funext ξ
  have hev : (innerSL ℝ) ξ (ev j) = ξ j := by
    change inner ℝ ξ (ev j) = _
    simp only [ev, EuclideanSpace.inner_single_right, one_mul]
    rfl
  simp only [fourierSMulRight_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg,
    hev, angularDensity, fourier_dS, Complex.real_smul, smul_eq_mul]
  ring

end

variable [NeZero m]

lemma ang_one : ang (fun _ : Rm m => (1 : ℝ)) = ContinuousLinearMap.id ℂ (L2 m) := by
  simp only [ang, Complex.ofReal_one]
  refine (fmult_congr_ae (bdd_homExt continuous_const).memLp ?_).trans fmult_one
  have h0 : ∀ᵐ ξ ∂(volume : Measure (Rm m)), ξ ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  filter_upwards [h0] with ξ hξ
  exact homExt_of_ne hξ

lemma sum_R (x : L2 m) : (∑ i, R i (R i x)) = x := by
  have he : ang (fun w : Rm m => ∑ i, lane i w * lane i w) =
      ContinuousLinearMap.id ℂ (L2 m) := by
    simp only [ang, Complex.ofReal_sum, Complex.ofReal_mul, lane]
    exact (fmult_congr_ae (bdd_homExt (continuous_finsetSum _ fun i _ =>
      (continuous_coord i).mul (continuous_coord i))).memLp homExt_sum_sq_ae).trans fmult_one
  rw [ang_sum (σ := fun i w => lane i w * lane i w) _ (fun i =>
    (lane_cont i).mul (lane_cont i))] at he
  simp_rw [ang_mul (lane_cont _) (lane_cont _)] at he
  simpa using DFunLike.congr_fun he x

def potential (h : 𝓢(Rm m, ℂ)) : L2 m := Complex.I • lam h

lemma R_potential (h : 𝓢(Rm m, ℂ)) (j : Fin m) :
    R j (potential h) = (dS h j).toLp 2 := by
  rw [potential, map_smul, dS_eq_rz_lam]
  unfold rzS
  rw [homExt_const_mul, fmult_smul (bdd_homExt_coord j)]
  rfl

end Transition

end VacuumTransport.Atlas
