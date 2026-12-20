module

public import VacuumTransport.Controls.EndpointProfile

/-!
# A one-dimensional formula for the center value

The spherical average cancels the dimension factor in the radial
Riesz identity. The coefficient is strictly positive in every dimension.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence

def scalarDensity (ε r : ℝ) := (cutoffR r * radius ε r - δ ε) / r^2

def radialIntegral (ε : ℝ) := ∫ r in Ioi (0:ℝ), scalarDensity ε r

def coefficient (a : Fin m) :=
  4 * π * volume.real (ball (0:E) 1) / mass a

lemma coefficient_pos [NeZero m] (a : Fin m) : 0 < coefficient a := by
  have hv : 0 < volume.real (ball (0:E) 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne
  exact div_pos (by positivity) (mass_pos _)

variable [NeZero m]

lemma profile_radial (ε : ℝ) :
    (∫ x : E, (displacement m ε 0 - displacement m ε x) / ‖x‖^(m+1)) =
      m * (volume.real (ball (0:E) 1) * (-ε * radialIntegral ε)) := by
  simp only [displacement_apply,norm_zero,profile_zero]
  rw [integral_fun_norm_addHaar volume (fun r => (ε * δ ε - profile ε r)/r^(m+1)),
    finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,radialIntegral]
  congr 2
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r^(m-1) * _ = _
  rw [radial_cancel (m := m) r _ hr]
  unfold profile scalarDensity
  ring

theorem riesz_center (a : Fin m) (ε : ℝ) :
    symbolOp (rieszSym a) (diagonal (displacement m ε) a) 0 =
      -Complex.I * (coefficient a * ε * radialIntegral ε : ℝ) := by
  let u := displacement m ε
  have hd : Function.IsRadial u.fn := displacement_radial _
  have hc : Function.IsRadial (⇑u.sch) := fun _ _ e => congrArg Complex.ofReal (hd e)
  have h := riesz_radial a u.sch hc
  have he : (∫ x : E, (u.sch 0 - u.sch x)/(‖x‖ : ℂ)^(m+1)) =
      ((m * (volume.real (ball (0:E) 1) * (-ε * radialIntegral ε)) : ℝ) : ℂ) := by
    rw [← profile_radial,← integral_complex_ofReal]
    simp only [u,Cut.sch_apply,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow]
  rw [he] at h
  rw [diagonal_odd_part _ hd]
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have ha : (mass a : ℂ) ≠ 0 := by exact_mod_cast (mass_pos a).ne'
  apply mul_left_cancel₀ (mul_ne_zero ha hm)
  rw [show ∀ z : ℂ, (mass a:ℂ) * m * (2*z) = 2 * ((mass a:ℂ) * m * z) from
    fun _ => by ring,h,coefficient]
  push_cast
  field_simp
  ring

end VacuumTransport.Endpoint
