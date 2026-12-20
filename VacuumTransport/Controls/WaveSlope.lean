module

public import VacuumTransport.Controls.WaveUniform

/-!
# Derivatives and bounded envelope errors of a moving carrier
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

open Principal SchwartzPDE

namespace Carrier

variable (T : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))

lemma derivative [NeZero m] (i : ℕ) (a : Fin m) :
    dS (T.wave χ i) a = Dmult a (T.p i) • T.wave χ i + T.wave (dS χ a) i := by
  rw [wave,dS_smul,dS_smulLeft_ewave,smul_add,smul_comm _ (2 * _ * _ * _ : ℂ),Dmult_apply]
  rfl

lemma bounded : Uniform (fun i => T.wave χ i) := by
  have h := ((Uniform.inverse T).const_mul (2 * Real.pi : ℂ)⁻¹).mul
    ((Uniform.modulation T).mul (Uniform.schwartz χ))
  simpa only [Uniform,wave_apply,mul_inv] using h

lemma uniform_principal (a : Fin m) :
    Uniform (fun i x => Dmult a (T.p i) * T.wave χ i x) := by
  have he (i : ℕ) (x : E) : Dmult a (T.p i) * T.wave χ i x =
      Complex.I * ((T.r i:ℂ)⁻¹ * (T.p i a:ℂ)) * (ewave (T.p i) x * χ x) := by
    rw [Dmult_apply,T.wave_apply]
    have := T.positive i
    field_simp
  simp only [he]
  exact ((Uniform.velocity T a).const_mul _).mul ((Uniform.modulation T).mul (Uniform.schwartz χ))

lemma bounded_first [NeZero m] (a : Fin m) : Uniform (fun i => dS (T.wave χ i) a) := by
  simp only [Uniform,T.derivative,add_apply,smul_apply,smul_eq_mul]
  exact (T.uniform_principal χ a).add (T.bounded (dS χ a))

lemma bounded_second [NeZero m] (a b : Fin m) :
    Uniform (fun i x => dS (dS (T.wave χ i) b) a x -
      Dmult b (T.p i) * (Dmult a (T.p i) * T.wave χ i x)) := by
  have he (i : ℕ) (x : E) : dS (dS (T.wave χ i) b) a x -
      Dmult b (T.p i) * (Dmult a (T.p i) * T.wave χ i x) =
      Dmult b (T.p i) * T.wave (dS χ a) i x + dS (T.wave (dS χ b) i) a x := by
    rw [T.derivative χ i b,dS_add,dS_smul,T.derivative χ i a]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  simp only [he]
  exact (T.uniform_principal (dS χ a) b).add (T.bounded_first (dS χ b) a)

end Carrier

end Beats

end VacuumTransport
