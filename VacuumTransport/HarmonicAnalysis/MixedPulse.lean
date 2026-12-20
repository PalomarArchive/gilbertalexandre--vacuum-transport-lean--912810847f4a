module

public import VacuumTransport.HarmonicAnalysis.MixedNormalized
public import VacuumTransport.HarmonicAnalysis.AngularVariation
public import VacuumTransport.AntipodalAndEL

/-!
# A real test pulse with nonnegative Fourier density

The square of the transform of the real radial bump is the transform of
its self-convolution. It is nonnegative and strictly positive around zero.
One coordinate derivative supplies a signed cubic interaction. A diagonal
symmetric tensor reduces the actual four-dimensional Minkowski Hessian
contraction to a multiple of the squared time frequency.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


open Microlocal
open scoped ComplexConjugate

namespace Pulse

def base : 𝓢(E, ℂ) := isCS_bumpC.toS

lemma base_apply (x : E) : base x = (lpBump m x : ℂ) := IsCS.toS_apply _ _

lemma base_even (x : E) : base (-x) = base x := by rw [base_apply, base_apply, ContDiffBump.neg]

lemma base_cpt : HasCompactSupport (⇑(base (m := m))) := by
  have h : ⇑(base (m := m)) = bumpC := funext (fun x => base_apply x)
  rw [h]
  exact isCS_bumpC.cpt

lemma base_fourier_real (ξ : E) : ((𝓕 (⇑base) ξ).re : ℂ) = 𝓕 (⇑base) ξ := by
  apply Complex.conj_eq_iff_re.mp
  have h := fourier_conj_antipode (base (m := m)) (fun x => by simp [base_apply]) ξ
  rw [SchwartzMap.fourier_coe] at h
  rw [← h, Real.fourier_eq, Real.fourier_eq]
  conv_lhs => rw [← integral_neg_eq_self]
  simp only [base_even, inner_neg_left, inner_neg_right, neg_neg]

/-- The nonnegative spectral profile. -/
def power (ξ : E) := (𝓕 (⇑base) ξ).re ^ 2

lemma power_nonneg (ξ : E) : 0 ≤ power ξ := sq_nonneg _

lemma power_continuous : Continuous (power (m := m)) := by
  have h : Continuous (𝓕 ⇑(base (m := m))) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 base : 𝓢(E, ℂ)).continuous
  exact (Complex.continuous_re.comp h).pow 2

lemma power_zero : 0 < power (0 : E) := by
  have hc : HasCompactSupport (⇑(lpBump m)) := (lpBump m).hasCompactSupport
  have hi : 0 < ∫ x : E, lpBump m x :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (lpBump m).continuous hc (fun x => (lpBump m).nonneg' x)
      (by rw [lpBump_eq_one (by simp)]; norm_num)
  have he : 𝓕 (⇑base) (0 : E) = ((∫ x : E, lpBump m x : ℝ) : ℂ) := by
    rw [Real.fourier_eq, ← integral_complex_ofReal]
    simp [base_apply]
  rw [power, he, Complex.ofReal_re]
  positivity

/-- The physical self-convolution. -/
def atom : 𝓢(E, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) base base

lemma atom_cpt : HasCompactSupport (⇑(atom (m := m))) := by
  have h : ⇑(atom (m := m)) =
      convolution (⇑(base (m := m))) (⇑base) (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext (fun x => SchwartzMap.convolution_apply _ _ _ x)
  rw [h]
  exact base_cpt.convolution _ base_cpt

lemma atom_real (x : E) : (atom x).im = 0 := by
  rw [atom, SchwartzMap.convolution_apply, convolution_def, ← Complex.conj_eq_iff_im,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [base_apply]

lemma atom_fourier (ξ : E) : 𝓕 (⇑atom) ξ = (power ξ : ℂ) := by
  rw [atom, ← SchwartzMap.fourier_coe, fourier_kconv_schwartz, power,
    Complex.ofReal_pow, base_fourier_real, sq]

lemma derivative_cpt (α : Fin m) : HasCompactSupport (⇑(dj α atom)) := by
  refine (atom_cpt.fderiv ℝ).mono fun x hx hz => hx ?_
  rw [dj, SchwartzMap.lineDerivOp_apply, atom.differentiableAt.lineDeriv_eq_fderiv, hz]
  rfl

lemma derivative_real (α : Fin m) (x : E) : (dj α atom x).im = 0 := by
  have h := (Complex.imCLM.hasFDerivAt.comp x
    (atom (m := m)).differentiableAt.hasFDerivAt).fderiv
  have e : (Complex.imCLM ∘ ⇑(atom (m := m))) = fun _ => 0 := funext atom_real
  rw [e, fderiv_fun_const] at h
  rw [dj, SchwartzMap.lineDerivOp_apply, atom.differentiableAt.lineDeriv_eq_fderiv]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (coordDir α)) h).symm

lemma derivative_fourier (α : Fin m) (ξ : E) :
    𝓕 (⇑(dj α atom)) ξ = (2 * Real.pi : ℂ) * I * (ξ α : ℂ) * (power ξ : ℂ) := by
  rw [fourier_lineDeriv_apply, atom_fourier]

open scoped Matrix

variable [NeZero m]
local notation "J" => (Fin m × FI m)

/-- Contract the actual frozen array against two copies of a symmetric
polarization. -/
lemma contract_frozen (b : LorentzMetric m) {U : Mat m} (hU : IsSymmM U) (ξ : E) :
    ∑ i : J, ∑ j : J, Principal.frozen b i j *
        ((U i.2.1 i.2.2 : ℂ) * (U j.2.1 j.2.2 : ℂ)) * ((ξ i.1 : ℂ) * (ξ j.1 : ℂ)) =
      (Pform_g b (toCov ξ) U U : ℂ) := by
  have he := (isBilinArr_Pform b (toCov ξ)).symForm.expand U U
  rw [symForm_of_isSymm _ hU hU] at he
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := Fin m) (α₂ := FI m), Complex.ofReal_sum,
    symForm, Pform_g_symPart_eq, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := FI m))]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => ?_
  simp only [Principal.frozen, toCov]
  ring

/-- Diagonal pulse polarization in four spacetime dimensions. -/
def tensor : Mat 4 := Matrix.diagonal (fun i => if i = 0 then 1 / 2 else 1)

lemma tensor_symmetric : IsSymmM tensor := fun i j => by
  by_cases h : i = j
  · rw [h]
  simp [tensor, h, Ne.symm h]

lemma tensor_symbol (ξ : Cov 4) :
    Pform_g minkowskiMetric ξ tensor tensor = -3 * ξ 0 ^ 2 := by
  rw [Pform_g_minkowski]
  norm_num [Pform, bdot, contr, qb, ipb, trb, η, tensor, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J4" => (Fin 4 × FI 4)

/-- The tensor-valued wave at amplitude `t`. -/
def wave (t : ℝ) (P : FI 4) : 𝓢(E4, ℂ) := (t : ℂ) • (tensor P.1 P.2 : ℂ) • dj 0 atom

lemma wave_real (t : ℝ) (P : FI 4) (x : E4) : (wave t P x).im = 0 := by
  simp [wave, derivative_real]

lemma wave_symm (t : ℝ) (a b : Fin 4) : wave t (a,b) = wave t (b,a) := by
  simp only [wave, tensor_symmetric a b]

lemma wave_cpt (t : ℝ) (P : FI 4) : HasCompactSupport (⇑(wave t P)) := by
  refine (derivative_cpt (0 : Fin 4)).mono fun x hx hz => hx ?_
  simp [wave, hz]

lemma wave_fourier (t : ℝ) (P : FI 4) (ξ : E4) :
    𝓕 (⇑(wave t P)) ξ =
      (t : ℂ) * ((tensor P.1 P.2 : ℂ) * ((2 * Real.pi : ℂ) * I * (ξ 0 : ℂ) * (power ξ : ℂ))) := by
  rw [wave, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul, FourierTransform.fourier_smul,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, SchwartzMap.fourier_coe, derivative_fourier]

/-- The odd multiplier is the temporal coordinate. -/
def temporal (ξ : E4) : ℝ := ξ 0

lemma temporal_smooth : ContDiffOn ℝ ∞ temporal {0}ᶜ :=
  (EuclideanSpace.proj (0 : Fin 4) (𝕜 := ℝ)).contDiff.contDiffOn

lemma temporal_hom (c : ℝ) (_ : 0 < c) (ξ : E4) : temporal (c • ξ) = c * temporal ξ := rfl

lemma temporal_odd (ξ : E4) : temporal (-ξ) = -temporal ξ := rfl

lemma tensor_one : tensor 1 1 = 1 := by norm_num [tensor]

def Q (ξ : E4) (i j : J4) :=
  Principal.frozen minkowskiMetric i j *
    ((tensor i.2.1 i.2.2 : ℂ) * (tensor j.2.1 j.2.2 : ℂ)) * ((ξ i.1 : ℂ) * (ξ j.1 : ℂ))

lemma sum_Q (ξ : E4) : ∑ i, ∑ j, Q ξ i j = -3 * (ξ 0 : ℂ) ^ 2 := by
  unfold Q
  rw [contract_frozen _ tensor_symmetric, tensor_symbol]
  push_cast
  rfl

def product (ξ η : E4) := ξ 0 * η 0 * (ξ+η) 0

lemma sum_variation (ξ η : E4) :
    ∑ i : J4, ∑ j : J4, (Q (ξ+η) i j * (η 0 : ℂ) - Q η i j * ((ξ+η) 0 : ℂ)) =
      -3 * (product ξ η : ℂ) := by
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_Q]
  simp only [product, PiLp.add_apply, Complex.ofReal_mul, Complex.ofReal_add]
  ring

def pairDensity (t : ℝ) (ξ η : E4) (i j : J4) :=
  Principal.frozen minkowskiMetric i j * symDensity temporal (lowSymbol (fun _ => 1)) i.1 j.1
    (wave t (1,1)) (wave t i.2) (wave t j.2) (ξ, η)

def common (t : ℝ) (ξ η : E4) :=
  (2 * Real.pi) ^ 5 * t ^ 3 * product ξ η * power ξ * power η * power (-(ξ+η))

set_option maxHeartbeats 800000 in
lemma pairDensity_eq (t : ℝ) (ξ η : E4) (i j : J4) :
    pairDensity t ξ η i j =
      -(Q (ξ+η) i j * (η 0 : ℂ) - Q η i j * ((ξ+η) 0 : ℂ)) * (common t ξ η : ℂ) := by
  rw [pairDensity, symDensity_eval temporal_odd]
  simp only [wave_fourier, tensor_one, Q, common, product, temporal, PiLp.neg_apply,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_one]
  have hi : (I : ℂ) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  have he (z : ℂ) : I ^ 4 * z = z := by rw [hi, one_mul]
  refine Eq.trans ?_ (he _)
  ring

/-- After contracting both spacetime derivatives and both field indices
the cubic density has a single sign. -/
def mass (t : ℝ) (ξ η : E4) :=
  3 * (2 * Real.pi) ^ 5 * t ^ 3 * (product ξ η) ^ 2 * power ξ * power η * power (-(ξ+η))

theorem sum_density (t : ℝ) (ξ η : E4) :
    (∑ i : J4, ∑ j : J4, pairDensity t ξ η i j) = (mass t ξ η : ℂ) := by
  simp only [pairDensity_eq, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_variation]
  unfold common mass
  push_cast
  ring

end Pulse

end VacuumTransport.Mixed
