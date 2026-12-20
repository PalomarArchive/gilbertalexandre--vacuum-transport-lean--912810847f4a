module

public import VacuumTransport.VacuumSequence.M6

/-!
# Physical defect of the vacuum metric sequence

The metric perturbations, principal coefficients and Einstein functional
are defined from the same metric fields. Matrix defect extraction thus
uses the tested vacuum equations proved above. Localization by χ gives
the stress formula with weight χ², hence the unweighted formula on an
arbitrary compact set on which χ is one.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable [NeZero m]

namespace Family

variable (S : Family m)

/-- Real localized perturbations, exact nonlinear coefficients and literal
coordinate Einstein stress. All asymptotic fields are theorems. -/
def toSym (χ : Cut m) : SymGaugeFreeData m where
  g := S.g
  mat_cont := S.continuous_g
  inv_cont := S.continuous_g_inv
  jb_cont := S.continuous_g_j
  dim := by
    have hm : (4 : ℝ) ≤ m := by exact_mod_cast S.dim
    linarith
  h := S.h χ
  h_symm := S.h_symm χ
  h_L2 := S.h_L2 χ
  dh_bdd := S.dh_bdd χ
  Ck k x := symCoefB (S.G k x)
  Ck_cont k a b P Q := (smooth_symCoefB (S.smooth_G k) a b P Q).continuous
  Ck_unif _ hK := S.coeff_uniform hK
  m6 ψ _ hψ hc hσ _ P Q := S.m6 χ ⟨ψ,hψ,hc⟩ hσ P Q
  defectStress v := coordEinsteinFunc (chart S.g) (localTest χ v)
  first_var _ hv hc hs := S.first_var χ hv hc hs

abbrev physical (χ : Cut m) := (S.toSym χ).muPhys

theorem kernel (χ : Cut m) :
    ∀ᵐ z ∂(S.toSym χ).MD.τ, (S.toSym χ).Psym z * (S.toSym χ).MD.D z = 0 :=
  (S.toSym χ).ae_Psym_mul_D

theorem null_support (χ : Cut m) : S.physical χ (S.toSym χ).coneᶜ = 0 :=
  (S.toSym χ).muPhys_compl_cone

theorem even_test (χ : Cut m) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hσ : Continuous σ) :
    ∫ z, ψ z.1 * σ (-(z.2 : Rm m)) ∂S.physical χ =
      ∫ z, ψ z.1 * σ z.2 ∂S.physical χ :=
  (S.toSym χ).physMeasure_even_of_real (S.h_real χ) hψ hc hσ

theorem physical_integrable (χ : Cut m) {f : Xs m → ℝ} (hf : Continuous f)
    {K : Set (Rm m)} (hK : IsCompact K) (h : ∀ z : Xs m, z.1 ∉ K → f z = 0) :
    Integrable f (S.physical χ) := (S.toSym χ).physical_integrable hf hK h

theorem integrable_contraction (χ : Cut m) {v : Rm m → Mat m} (hv : Continuous v)
    (hc : HasCompactSupport v) :
    Integrable (fun z => -dqMetric_g (S.g z.1) (v z.1) (cv (z.2 : Rm m))) (S.physical χ) :=
  (S.toSym χ).integrable_contraction hv hc

theorem stress_identity (χ : Cut m) {v : Rm m → Mat m} (hv : Continuous v)
    (hc : HasCompactSupport v) (hs : ∀ x, IsSymmM (v x)) :
    coordEinsteinFunc (chart S.g) (localTest χ v) =
      ∫ z, -dqMetric_g (S.g z.1) (v z.1) (cv (z.2 : Rm m)) ∂S.physical χ :=
  (S.toSym χ).defectStress_identity hv hc hs

/-- A local form of the Einstein identity with no cutoff in the integrand
and both sides certified integrable. -/
theorem interior_stress (χ : Cut m) {v : Rm m → Mat m} (hv : Continuous v)
    (hc : HasCompactSupport v) (hs : ∀ x, IsSymmM (v x))
    (hχ : ∀ x ∈ tsupport v, χ x = 1) :
    Integrable (fun y => (∑ a, ∑ b, EinUpF (chart S.g) y a b * v ((coord m).symm y) a b) *
      jF (chart S.g) y) ∧
    Integrable (fun z => -dqMetric_g (S.g z.1) (v z.1) (cv (z.2 : Rm m))) (S.physical χ) ∧
    coordEinsteinFunc (chart S.g) (fun y => v ((coord m).symm y)) =
      ∫ z, -dqMetric_g (S.g z.1) (v z.1) (cv (z.2 : Rm m)) ∂S.physical χ := by
  refine ⟨integrable_coordinate S.reg hv hc hs, S.integrable_contraction χ hv hc, ?_⟩
  rw [← S.stress_identity χ hv hc hs]
  congr 1
  funext y
  unfold localTest
  by_cases h : (coord m).symm y ∈ tsupport v
  · rw [hχ _ h, one_pow, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]

end Family
end VacuumTransport.Microlocal.VacuumSequence
