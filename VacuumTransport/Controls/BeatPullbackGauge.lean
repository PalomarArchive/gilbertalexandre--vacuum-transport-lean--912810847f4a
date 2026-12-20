module

public import VacuumTransport.Controls.BeatPullback
public import VacuumTransport.HarmonicAnalysis.PrincipalSymbol

/-!
# Exact cancellation of linear gauge perturbations

A derivative of a compactly supported displacement has Fourier
polarization `ξ ⊙ e₂`. The constant-coefficient Einstein Hessian kills
this polarization pointwise, for every frozen Lorentz form. Thus the
true divergence forcing of the pullback sees only the quadratic part.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open Mixed Principal SchwartzPDE
open scoped Matrix

local notation "J" => (Fin 4 × FI 4)
local notation "S" => 𝓢(E, ℂ)

def lie (u : Cut 4) (P : FI 4) : S := (linear u P).sch

def quad (u : Cut 4) (P : FI 4) : S := (quadratic u P).sch

lemma lie_symm (u : Cut 4) (a c : Fin 4) : lie u (a,c) = lie u (c,a) := by
  ext x
  simp [lie,Cut.sch_apply,linear,add_comm]

def pure (ξ : Cov 4) (P : FI 4) : ℂ := ((symI ξ (Endpoint.axis 2) P.1 P.2 : ℝ) : ℂ)

lemma lie_eq (u : Cut 4) (P : FI 4) :
    lie u P = (Endpoint.axis 2 P.1 : ℂ) • dj P.2 u.sch +
      (Endpoint.axis 2 P.2 : ℂ) • dj P.1 u.sch := by
  ext1 x
  change _ = _ * dS u.sch P.2 x + _ * dS u.sch P.1 x
  simp [u.dS_apply,lie,Cut.sch_apply,linear]

lemma gauge_fourier (u : Cut 4) (ξ : E) :
    (fun P => 𝓕 (⇑(lie u P)) ξ) =
      (Complex.I * radius ξ * 𝓕 (⇑u.sch) ξ) • pure (dirCov ξ) := by
  funext P
  rw [lie_eq,fourier_coe_add,fourier_coe_smul,fourier_coe_smul,
    fourier_lineDeriv_apply,fourier_lineDeriv_apply,← Dmult_apply,← Dmult_apply,
    Dmult_eq_radius_dir,Dmult_eq_radius_dir]
  simp only [Pi.smul_apply,smul_eq_mul,pure,symI,Matrix.of_apply,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring

lemma pure_kernel (b : LorentzMetric 4) (ξ : Cov 4) :
    symCoefMat (Pform_g b ξ) *ᵥ pure ξ = 0 := by
  have hs : IsSymVec (pure ξ) := by
    intro a c
    simp [pure,symI,mul_comm,add_comm]
  apply (symCoefMat_Pform_mulVec_eq_zero_iff b ξ hs).mpr
  constructor
  · have h : reArr (pure ξ) = symI ξ (Endpoint.axis 2) := by
      ext i j
      simp [reArr,pure]
    rw [h]
    exact PopI_gauge b.jb ξ _ b.inv_symM
  · have h : imArr (pure ξ) = symI ξ 0 := by
      ext i j
      simp [imArr,pure,symI]
    rw [h]
    exact PopI_gauge b.jb ξ _ b.inv_symM

lemma lie_density (b : LorentzMetric 4) (u : Cut 4) (P : FI 4) (ξ : E) :
    density b (lie u) P ξ = 0 := by
  rw [density_eq _ _ (lie_symm u),gauge_fourier,Matrix.mulVec_smul,pure_kernel,smul_zero,
    Pi.zero_apply,mul_zero]

lemma no_error (w : FI 4 → S) (i : J) : errorFlux 0 w i = 0 := by
  ext1 x
  simp [errorFlux]

theorem lie_forcing (b : LorentzMetric 4) (u : Cut 4) (P : FI 4) :
    forcing (frozen b) 0 (lie u) P = 0 := by
  have hz : 𝓕 (⇑(forcing (frozen b) 0 (lie u) P)) = 0 := by
    funext ξ
    rw [forcing_fourier b _ _ (lie_symm u),lie_density]
    simp [no_error,Real.fourier_eq]
  ext1 x
  rw [← fourierInv_fourier_schwartz,hz]
  simp [Real.fourierInv_eq]

open LineDeriv

lemma fixed_flux (D₀ : J → J → ℂ) (w : FI 4 → S) (i j : J) :
    flux D₀ 0 w i j = D₀ i j • dj j.1 (w j.2) := by
  ext1 x
  simp [Mixed.flux,Mixed.slope]

lemma fixed_forcing (D₀ : J → J → ℂ) (w : FI 4 → S) (P : FI 4) :
    forcing D₀ 0 w P = ∑ a : Fin 4, ∑ q : J, D₀ (a,P) q • dj a (dj q.1 (w q.2)) := by
  simp only [forcing,dj_sum,fixed_flux]
  simp only [dj,lineDerivOp_smul]

lemma forcing_add (D₀ : J → J → ℂ) (v w : FI 4 → S) (P : FI 4) :
    forcing D₀ 0 (fun Q => v Q + w Q) P = forcing D₀ 0 v P + forcing D₀ 0 w P := by
  simp only [fixed_forcing,dj,lineDerivOp_add,smul_add,Finset.sum_add_distrib]

theorem wave_forcing (b : LorentzMetric 4) (χ : Cut 4) (t : ℝ) (j : ℕ) (P : FI 4) :
    forcing (frozen b) 0 (wave χ t j) P =
      forcing (frozen b) 0 (quad (displacement χ t j)) P := by
  have he : wave χ t j = fun Q => lie (displacement χ t j) Q + quad (displacement χ t j) Q := by
    funext Q
    ext1 x
    simp [wave,difference,Cut.sch_apply,lie,quad]
  rw [he,forcing_add,lie_forcing,zero_add]

end VacuumTransport.Beats.Exchange
