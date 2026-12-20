module

public import VacuumTransport.VacuumSequence.ChartCoordinates

/-!
# Coordinate derivatives for independent changes of variables

The derivatives of each slope divided by that slope are supported on
the corresponding coordinate. Using logarithmic derivatives keeps
both the first and second transformation laws polynomial in those terms.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence
namespace Compression

variable {m : ℕ}
local notation "V" => (Fin m → ℝ)
local notation "E" => Rm m


variable {x : Fin m → ℝ} {f g : (Fin m → ℝ) → ℝ}

lemma pdv_line_at (hf : DifferentiableAt ℝ f x) (i : Fin m) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i 1)) (pdv i f x) 0 := by
  rw [pdv_eq_fderiv hf]
  exact hasDerivAt_line_of_differentiableAt hf _

lemma pdv_mul_at (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin m) :
    pdv i (fun z => f z * g z) x = pdv i f x * g x + f x * pdv i g x := by
  simpa [pdv] using ((pdv_line_at hf i).fun_mul (pdv_line_at hg i)).deriv

lemma pdv_add_at (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin m) :
    pdv i (fun z => f z + g z) x = pdv i f x + pdv i g x :=
  ((pdv_line_at hf i).fun_add (pdv_line_at hg i)).deriv

lemma pdv_div_at (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h0 : g x ≠ 0) (i : Fin m) :
    pdv i (fun z => f z / g z) x =
      (pdv i f x * g x - f x * pdv i g x) / (g x) ^ 2 := by
  simpa [pdv] using ((pdv_line_at hf i).fun_div (pdv_line_at hg i)
    (by simpa using h0)).deriv

lemma pdv_scalar_at {h : ℝ → ℝ} (i j : Fin m) (hh : DifferentiableAt ℝ h (x j)) :
    pdv i (fun z => h (z j)) x = if i = j then deriv h (x j) else 0 := by
  have h' := hh.hasDerivAt.comp_hasFDerivAt (f := fun y : V => y j) x
    (hasFDerivAt_apply (𝕜 := ℝ) j x)
  change pdv i (h ∘ (fun y : V => y j)) x = _
  rw [pdv_eq_fderiv h'.differentiableAt, h'.fderiv]
  change deriv h (x j) * ((Pi.single i (1 : ℝ) : V) j) = _
  by_cases hi : i = j
  · simp [hi]
  · simp [hi, Ne.symm hi]

lemma smoothAt_pdv (hf : ContDiffAt ℝ ∞ f x) (i : Fin m) : ContDiffAt ℝ ∞ (pdv i f) x := by
  refine ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := Pi.single i (1 : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with y hy
  exact pdv_eq_fderiv (hy.differentiableAt (by simp)) i

namespace Axes

variable (A : Axes m)

lemma map_deriv_basis (x : V) (i : Fin m) :
    fderiv ℝ A.map x (Pi.single i 1) = A.slope i x • Pi.single i 1 := by
  funext j
  rw [A.map_deriv_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · rw [h]
  · simp [h]

lemma pdv_comp_at (hf : DifferentiableAt ℝ f (A.map x)) (i : Fin m) :
    pdv i (fun y => f (A.map y)) x = A.slope i x * pdv i f (A.map x) := by
  have h := hf.hasFDerivAt.comp x (A.map_smooth.differentiable (by simp) x).hasFDerivAt
  change pdv i (f ∘ A.map) x = _
  rw [pdv_eq_fderiv h.differentiableAt, h.fderiv, ContinuousLinearMap.comp_apply,
    A.map_deriv_basis, map_smul, smul_eq_mul, pdv_eq_fderiv hf]

lemma pdv_slope (x : V) (i j : Fin m) :
    pdv i (A.slope j) x = A.slope j x * (if i = j then A.tilt j x else 0) := by
  have h := (contDiff_infty_iff_deriv.mp (A.smooth j)).2.differentiable (by simp) (x j)
  unfold slope
  rw [pdv_scalar_at i j h]
  split
  · rw [tilt, logarithmic, mul_div_cancel₀ _ (A.positive _ _).ne']
  · rw [mul_zero]

lemma pdv_tilt (x : V) (i j : Fin m) :
    pdv i (A.tilt j) x =
      if i = j then deriv (A.logarithmic j) (x j) else 0 :=
  pdv_scalar_at i j ((A.logarithmic_smooth j).differentiable (by simp) (x j))

/-- The product multiplying two lower indices. -/
def pair (i j : Fin m) (x : V) := A.slope i x * A.slope j x

lemma pair_smooth (i j : Fin m) : Smooth (A.pair i j) :=
  (A.slope_smooth i).mul (A.slope_smooth j)

lemma pdv_pair (x : V) (e i j : Fin m) :
    pdv e (A.pair i j) x = A.pair i j x *
      ((if e = i then A.tilt i x else 0) + (if e = j then A.tilt j x else 0)) := by
  unfold pair
  rw [pdv_mul_at ((A.slope_smooth i).differentiable (by simp) x)
    ((A.slope_smooth j).differentiable (by simp) x), A.pdv_slope, A.pdv_slope]
  ring

/-- The tensorial factor for one upper and two lower indices. -/
def factor (a i j : Fin m) (x : V) := A.pair i j x / A.slope a x

lemma factor_smooth (a i j : Fin m) : Smooth (A.factor a i j) :=
  (A.pair_smooth i j).div (A.slope_smooth a) (A.slope_ne a)

lemma pdv_factor (x : V) (e a i j : Fin m) :
    pdv e (A.factor a i j) x = A.factor a i j x *
      ((if e = i then A.tilt i x else 0) + (if e = j then A.tilt j x else 0)
        - (if e = a then A.tilt a x else 0)) := by
  unfold factor
  rw [pdv_div_at ((A.pair_smooth i j).differentiable (by simp) x)
    ((A.slope_smooth a).differentiable (by simp) x) (A.slope_ne a x),
    A.pdv_pair, A.pdv_slope]
  have ha := A.slope_ne a x
  field_simp

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
