module

public import VacuumTransport.Controls.WaveLimit

/-!
# The real three-wave field in coordinates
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

open Principal

lemma exp_wave (y x : E) :
    ewave y x = Real.cos (2 * Real.pi * inner ℝ x y) +
      (Real.sin (2 * Real.pi * inner ℝ x y) : ℂ) * Complex.I := by
  rw [ewave_eq_exp,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

lemma exp_wave_neg (y x : E) :
    ewave (-y) x = (Real.cos (2 * Real.pi * inner ℝ x y) : ℂ) -
      (Real.sin (2 * Real.pi * inner ℝ x y) : ℂ) * Complex.I := by
  rw [exp_wave,inner_neg_right,mul_neg,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    neg_mul,sub_eq_add_neg]

namespace Mode

lemma sum_modes (f : Mode → ℂ) :
    (∑ i, f i) = f a + f na + f b + f nb + f c + f nc := by
  have hu : (Finset.univ : Finset Mode) = {a,na,b,nb,c,nc} := rfl
  rw [hu]
  simp [add_assoc]

variable (e n : EuclideanSpace ℝ (Fin m)) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))

lemma field_point (u v : ℂ) (r : ℕ) (x : E) :
    field e n χ u v r x = χ x *
      (u * (Real.sin (2 * Real.pi * inner ℝ x (low r • e)) : ℂ) / (2 * Real.pi * low r) +
      v * ((Real.cos (2 * Real.pi * inner ℝ x (high r • n)) : ℂ) +
        Real.cos (2 * Real.pi * inner ℝ x (low r • e + high r • n))) / (2 * Real.pi * high r)) := by
  have hi : (Complex.I:ℂ)⁻¹ = -Complex.I := Complex.inv_I
  simp only [field,sum_apply,sum_modes,smul_apply,smul_eq_mul,
    Carrier.wave_apply]
  simp [component,tone,h,l,slow,rapid,smul_neg,-neg_add_rev,← neg_add,exp_wave_neg,
    div_eq_mul_inv,mul_inv_rev,hi]
  simp only [exp_wave]
  ring_nf
  simp [Complex.I_sq]
  ring

end Mode

end Beats

end VacuumTransport
