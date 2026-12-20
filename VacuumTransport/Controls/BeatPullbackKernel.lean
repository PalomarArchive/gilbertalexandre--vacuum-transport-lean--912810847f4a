module

public import VacuumTransport.Controls.BeatPullbackEnergy

/-!
# Gauge cancellation of the six-mode matrix defect

At each signed frequency the normalized polarization belongs to the
gauge space of its own direction. Consequently the defect annihilates
every continuous angular row vanishing on longitudinal polarizations.
This statement uses the full sequence and requires no extraction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open scoped Matrix ComplexConjugate
open Principal SchwartzPDE

namespace SquareModes

variable {χ : Cut 4} {t : ℝ}

def signedCoeff (t : ℝ) (i : Label) : ℂ :=
  (if i.2 then 1 else -1) * ((‖base t i.1‖ : ℂ) ^ 2 / 2)

lemma normalized_pure (ht : t ≠ 0) (i : Label) :
    (fun P => weightsL t P i) = signedCoeff t i • pure (dirCov (freq t i)) := by
  have hv : (‖base t i.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ne_zero ht (i.1,true)))
  funext P
  cases hi : i.2 <;>
    simp [weightsL,signedCoeff,coeffL,pure,polar,symI,dirCov,toCov,freq,hi] <;>
    field_simp <;> ring

lemma derivative_weight (ht : t ≠ 0) (P : FI 4) (a : Fin 4) (i : Label) :
    weightsD t P a i = Complex.I * (dirCov (freq t i) a : ℂ) * weightsL t P i := by
  have hv : (‖base t i.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ne_zero ht (i.1,true)))
  cases hi : i.2 <;>
    simp [weightsD,weightsL,coeffD,coeffL,dirCov,toCov,freq,hi] <;>
    field_simp

theorem annihilated (b : LorentzMetric 4) (ht : t ≠ 0) (i : Label) :
    symCoefMat (Pform_g b (dirCov (freq t i))) *ᵥ (fun P => weightsL t P i) = 0 := by
  rw [normalized_pure ht,Matrix.mulVec_smul,pure_kernel,smul_zero]


variable {ψ σ : E → ℂ}

/-- Any continuous row killing the longitudinal mode annihilates the whole
normalized matrix measure, on every bounded spatial test. -/
theorem longitudinal (χ : Cut 4) (ht : t ≠ 0) (P : FI 4) (hψ : Bdd ψ)
    {r : E → FI 4 → ℂ} (hc : ∀ Q, Continuous fun e => r e Q)
    (hk : ∀ e : E, ‖e‖ = 1 → (∑ Q, r e Q * pure (toCov e) Q) = 0) :
    Tendsto (fun j => ∑ Q, sf (lam (wave χ t j P)) (lam (wave χ t j Q)) ψ
      (fun e => r e Q)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ fun Q _ => normalized_defect χ ht P Q hψ (hc Q)
  convert h using 2
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  let e := ‖freq t i‖⁻¹ • freq t i
  have he : ‖e‖ = 1 := norm_smul_inv_norm (ne_zero ht i)
  rw [← mul_zero (conj (weightsL t P i) * signedCoeff t i * bumpMass χ.sch ψ),
    ← hk e he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hw : weightsL t Q i = signedCoeff t i * pure (toCov e) Q :=
    congrFun (normalized_pure ht i) Q
  rw [hw]
  dsimp only [e]
  ring

/-- Exact principal-symbol annihilation for the normalized metric sequence. -/
theorem principal (χ : Cut 4) (ht : t ≠ 0) (b : LorentzMetric 4) (P R : FI 4)
    (hψ : Bdd ψ) (hσ : Continuous σ) :
    Tendsto (fun j => ∑ Q, sf (lam (wave χ t j P)) (lam (wave χ t j Q)) ψ
      (fun e => σ e * symCoefMat (Pform_g b (toCov e)) R Q)) atTop (𝓝 0) := by
  refine longitudinal χ ht P hψ (r := fun e Q =>
    σ e * symCoefMat (Pform_g b (toCov e)) R Q) ?_ ?_
  · intro Q
    simp only [symCoefMat_apply,Pform_g_symPart_eq,toCov]
    fun_prop
  · intro e _
    simp only [mul_assoc,← Finset.mul_sum]
    change σ e * (symCoefMat (Pform_g b (toCov e)) *ᵥ pure (toCov e)) R = 0
    rw [pure_kernel,Pi.zero_apply,mul_zero]

end SquareModes

end VacuumTransport.Beats.Exchange
