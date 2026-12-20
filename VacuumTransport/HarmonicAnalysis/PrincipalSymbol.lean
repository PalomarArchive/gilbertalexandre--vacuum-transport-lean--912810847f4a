module

public import VacuumTransport.HarmonicAnalysis.PrincipalRadial
public import VacuumTransport.HarmonicAnalysis.MixedSystem
public import VacuumTransport.CoordinateEinsteinM6M8

/-!
# The principal equation in Fourier variables

The symmetrized coefficient tensor from the coordinate Einstein calculation acts on
symmetric fields by the Hessian matrix `PopLin`. The Fourier identity below uses
the divergence `Mixed.forcing` of (M9), including the same perturbation flux, and
gives the exact split of (M12) without inverting the Einstein symbol.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Principal

open Microlocal SchwartzPDE Mixed

variable {m : ℕ} [NeZero m]

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "J" => (Fin m × FI m)


/-- The symmetric Einstein Hessian, with paired derivative and component indices. -/
def frozen (b : LorentzMetric m) (i j : J) : ℂ := symCoefB b i.1 j.1 i.2 j.2

/-- Perturbation of the flux in (M9). -/
def errorFlux (B : J → J → 𝓢(E, ℂ)) (w : FI m → 𝓢(E, ℂ)) (i : J) : 𝓢(E, ℂ) :=
  ∑ j, smul2 (B i j) (slope w j)

/-- A component of `P_b(D̂) Λw` on the actual input from the localized sequence. -/
def residual (b : LorentzMetric m) (w : FI m → 𝓢(E, ℂ)) (P : FI m) :=
  matInvOp (PopLin b) (lamArray w) P.1 P.2

def density (b : LorentzMetric m) (w : FI m → 𝓢(E, ℂ)) (P : FI m) (ξ : E) : ℂ :=
  ∑ Q : FI m, matEntry (PopLin b) P.1 P.2 Q.1 Q.2 ξ * lamDensity (w Q) ξ

/-- Apply the symmetrized variational coefficients to a complex symmetric amplitude. -/
lemma symCoefMat_eq_matEntry (b : LorentzMetric m) (ξ : E) {x : FI m → ℂ}
    (hx : IsSymVec x) (P : FI m) :
    (symCoefMat (Pform_g b (dirCov ξ)) *ᵥ x) P =
      ∑ Q : FI m, matEntry (PopLin b) P.1 P.2 Q.1 Q.2 ξ * x Q := by
  rw [symCoefMat_Pform_mulVec b _ hx, Fintype.sum_prod_type]
  change (PopEnt b (dirCov ξ) (reArr x) P.1 P.2 : ℂ) +
    Complex.I * (PopEnt b (dirCov ξ) (imArr x) P.1 P.2 : ℂ) = _
  rw [Pop_g_eq_sum_single, Pop_g_eq_sum_single]
  simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change ((x (a, c)).re * PopEnt b (dirCov ξ) (Eu (a,c)) P.1 P.2 : ℝ) +
    Complex.I * (((x (a,c)).im * PopEnt b (dirCov ξ) (Eu (a,c)) P.1 P.2 : ℝ) : ℂ) =
      (PopEnt b (dirCov ξ) (Eu (a,c)) P.1 P.2 : ℂ) * x (a,c)
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  conv_rhs => rw [← Complex.re_add_im (x (a,c))]
  ring

omit [NeZero m] in
lemma Dmult_eq_radius_dir (α : Fin m) (ξ : E) :
    Dmult α ξ = Complex.I * radius ξ * (dirCov ξ α : ℂ) := by
  rw [Dmult_apply, radius, dirCov, toCov, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hn := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  field_simp

lemma frozen_symbol (b : LorentzMetric m) (P Q : FI m) (ξ : E) :
    ∑ α : Fin m, ∑ β : Fin m, Dmult α ξ * (frozen b (α, P) (β, Q) * Dmult β ξ) =
      - radius ξ * radius ξ * symCoefMat (Pform_g b (dirCov ξ)) P Q := by
  rw [symCoefMat_apply, Pform_g_symPart_eq]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [Dmult_eq_radius_dir, Dmult_eq_radius_dir, frozen]
  linear_combination radius ξ ^ 2 * (dirCov ξ α : ℂ) * (dirCov ξ β : ℂ) *
    (symCoefB b α β P Q : ℂ) * Complex.I_sq

lemma density_eq (b : LorentzMetric m) (w : FI m → 𝓢(E, ℂ))
    (hs : ∀ a c, w (a,c) = w (c,a)) (P : FI m) (ξ : E) :
    density b w P ξ = radius ξ *
      (symCoefMat (Pform_g b (dirCov ξ)) *ᵥ fun Q => 𝓕 (⇑(w Q)) ξ) P := by
  have hx : IsSymVec (fun Q => 𝓕 (⇑(w Q)) ξ) := fun a c => by simp only [hs a c]
  rw [symCoefMat_eq_matEntry b ξ hx P, Finset.mul_sum, density]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [lamDensity, radius]
  ring

lemma frozen_density (b : LorentzMetric m) (w : FI m → 𝓢(E, ℂ))
    (hs : ∀ a c, w (a,c) = w (c,a)) (P : FI m) (ξ : E) :
    ∑ α, Dmult α ξ * (∑ j : J, frozen b (α, P) j *
      (Dmult j.1 ξ * 𝓕 (⇑(w j.2)) ξ)) = - radius ξ * density b w P ξ := by
  rw [density_eq b w hs, ← mul_assoc, Matrix.mulVec, dotProduct, Finset.mul_sum]
  have he (α : Fin m) :
      Dmult α ξ * (∑ j : J, frozen b (α, P) j * (Dmult j.1 ξ * 𝓕 (⇑(w j.2)) ξ)) =
        ∑ Q : FI m, ∑ β : Fin m,
          Dmult α ξ * (frozen b (α, P) (β, Q) * Dmult β ξ) * 𝓕 (⇑(w Q)) ξ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only [← Finset.sum_mul]
  rw [frozen_symbol, mul_assoc]

/-- The physical divergence in (M9), evaluated in Fourier variables with the actual
symmetrized Einstein coefficients. Both derivative factors and the minus sign are explicit. -/
theorem forcing_fourier (b : LorentzMetric m) (B : J → J → 𝓢(E, ℂ))
    (w : FI m → 𝓢(E, ℂ)) (hs : ∀ a c, w (a,c) = w (c,a)) (P : FI m) (ξ : E) :
    𝓕 (⇑(forcing (frozen b) B w P)) ξ =
      - radius ξ * density b w P ξ +
        ∑ α, Dmult α ξ * 𝓕 (⇑(errorFlux B w (α,P))) ξ := by
  rw [← frozen_density b w hs, forcing, fourier_coe_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_add, fourier_lineDeriv_apply, ← Dmult_apply]
  congr 1
  simp only [fourier_coe_sum, flux, fourier_coe_add, fourier_coe_smul, errorFlux,
    Finset.sum_add_distrib, Mixed.slope, fourier_lineDeriv_apply, Dmult_apply]

omit [NeZero m] in
lemma high_factor {r : ℝ} (hr : 0 < r) (ξ : E) :
    (r : ℂ) * high (r • ξ) * radius ξ = 1 - lpBumpS m (r • ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [radius, lpBumpS_apply, lpBump_eq_one]
  rw [high, radius_smul hr, mul_inv]
  have hr' := Complex.ofReal_ne_zero.2 hr.ne'
  have hn := radius_ne_zero hξ
  field_simp

lemma low_factor (b : LorentzMetric m) (w : FI m → 𝓢(E, ℂ))
    (P : FI m) {r : ℝ} (hr : 0 < r) (ξ : E) :
    (r : ℂ)⁻¹ * (∑ Q, lowEntry b P Q (r • ξ) * 𝓕 (⇑(w Q)) ξ) =
      lpBumpS m (r • ξ) * density b w P ξ := by
  rw [density, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only [lowEntry, matEntry, dirCov_smul hr, low, radius_smul hr, lamDensity]
  have hr' := Complex.ofReal_ne_zero.2 hr.ne'
  unfold radius
  field_simp

/-- Exact frequency decomposition with arbitrary positive spatial scale `r`. -/
theorem density_split (b : LorentzMetric m) (B : J → J → 𝓢(E, ℂ))
    (w : FI m → 𝓢(E, ℂ)) (hs : ∀ a c, w (a,c) = w (c,a)) (P : FI m)
    {r : ℝ} (hr : 0 < r) (ξ : E) :
    density b w P ξ =
      (r : ℂ)⁻¹ * (∑ Q, lowEntry b P Q (r • ξ) * 𝓕 (⇑(w Q)) ξ) +
      (-(r : ℂ)) * (high (r • ξ) * 𝓕 (⇑(forcing (frozen b) B w P)) ξ) +
      ∑ α, fluxSym α (r • ξ) * 𝓕 (⇑(errorFlux B w (α,P))) ξ := by
  have he : ∑ α, fluxSym α (r • ξ) * 𝓕 (⇑(errorFlux B w (α,P))) ξ =
      (r : ℂ) * high (r • ξ) *
        (∑ α, Dmult α ξ * 𝓕 (⇑(errorFlux B w (α,P))) ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [fluxSym, Dmult_smul]
    ring
  rw [low_factor b w P hr, he, forcing_fourier b B w hs]
  linear_combination - density b w P ξ * high_factor hr ξ

section FourierIntegral

omit [NeZero m]

lemma inverse_sum {ι : Type*} [Fintype ι] (f : ι → E → ℂ)
    (hf : ∀ i, Integrable (f i)) :
    𝓕⁻ (fun ξ => ∑ i, f i ξ) = ∑ i, 𝓕⁻ (f i) := by
  funext x
  rw [Finset.sum_apply]
  simp_rw [Real.fourierInv_eq, Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => integrable_exp_smul (hf i) x)

lemma inverse_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (fun ξ => f ξ + g ξ) = 𝓕⁻ f + 𝓕⁻ g := by
  funext x
  simp only [Pi.add_apply, Real.fourierInv_eq, smul_add]
  exact integral_add (integrable_exp_smul hf x) (integrable_exp_smul hg x)

lemma inverse_smul (a : ℂ) (f : E → ℂ) :
    𝓕⁻ (fun ξ => a * f ξ) = a • 𝓕⁻ f := fourierInv_const_smul a f

end FourierIntegral

lemma residual_eq_inverse (b : LorentzMetric m) (w : FI m → 𝓢(E, ℂ)) (P : FI m) :
    residual b w P = 𝓕⁻ (density b w P) := by
  let f := fun (Q : FI m) ξ => matEntry (PopLin b) P.1 P.2 Q.1 Q.2 ξ * lamDensity (w Q) ξ
  have hi : ∀ Q, Integrable (f Q) := fun Q =>
    Admissible.integrable (mikhlinSymbol_PopLin b P.1 P.2 Q.1 Q.2) (integrable_lamDensity _)
  change _ = 𝓕⁻ (fun ξ => ∑ Q, f Q ξ)
  rw [inverse_sum f hi, Fintype.sum_prod_type]
  funext x
  simp only [residual, matInvOp, Finset.sum_apply, f, lamArray]

/-- Dilate the multiplier without changing the input. -/
def op (r : ℝ) (σ : E → ℂ) (f : 𝓢(E, ℂ)) := symbolOp (fun ξ => σ (r • ξ)) f

lemma integrable_dilated {r : ℝ} (hr : 0 < r) {σ : E → ℂ} (hσ : Admissible σ)
    (f : 𝓢(E, ℂ)) : Integrable (fun ξ => σ (r • ξ) * 𝓕 (⇑f) ξ) := by
  apply (hσ.comp_smul hr).integrable
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable

/-- The three terms of the principal equation (M12) as genuine Fourier operators.
Every Fourier integral in this identity is absolutely convergent. -/
theorem residual_split (b : LorentzMetric m) (B : J → J → 𝓢(E, ℂ))
    (w : FI m → 𝓢(E, ℂ)) (hs : ∀ a c, w (a,c) = w (c,a)) (P : FI m)
    {r : ℝ} (hr : 0 < r) :
    residual b w P =
      (r : ℂ)⁻¹ • (∑ Q, op r (lowEntry b P Q) (w Q)) +
      (-(r : ℂ)) • op r high (forcing (frozen b) B w P) +
      ∑ α, op r (fluxSym α) (errorFlux B w (α,P)) := by
  let l := fun Q ξ => lowEntry b P Q (r • ξ) * 𝓕 (⇑(w Q)) ξ
  let h := fun ξ => high (r • ξ) * 𝓕 (⇑(forcing (frozen b) B w P)) ξ
  let u := fun α ξ => fluxSym α (r • ξ) * 𝓕 (⇑(errorFlux B w (α,P))) ξ
  have hl : ∀ Q, Integrable (l Q) := fun Q =>
    integrable_dilated hr (admissible_lowEntry b P Q) _
  have hh : Integrable h := integrable_dilated hr admissible_high _
  have hu : ∀ α, Integrable (u α) := fun α =>
    integrable_dilated hr (admissible_fluxSym α) _
  have hl' : Integrable (fun ξ => ∑ Q, l Q ξ) := integrable_finsetSum _ (fun Q _ => hl Q)
  have hu' : Integrable (fun ξ => ∑ α, u α ξ) := integrable_finsetSum _ (fun α _ => hu α)
  have h1 := hl'.const_mul ((r : ℂ)⁻¹)
  have h2 := hh.const_mul (-(r : ℂ))
  have h12 : Integrable (fun ξ => (r : ℂ)⁻¹ * (∑ Q, l Q ξ) + (-(r : ℂ)) * h ξ) :=
    h1.add h2
  rw [residual_eq_inverse, show density b w P = fun ξ =>
    (r : ℂ)⁻¹ * (∑ Q, l Q ξ) + (-(r : ℂ)) * h ξ + ∑ α, u α ξ from
      funext (density_split b B w hs P hr)]
  rw [inverse_add h12 hu', inverse_add h1 h2, inverse_smul, inverse_smul,
    inverse_sum l hl, inverse_sum u hu]
  rfl

end VacuumTransport.Principal
