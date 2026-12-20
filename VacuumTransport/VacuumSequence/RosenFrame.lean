module

public import VacuumTransport.VacuumSequence.OpenChart

/-!
# The transverse block of a four-dimensional Rosen wave

The leading two directions have signature `(-,+)`. The transverse
two-plane rotates at constant angular velocity. The construction
below keeps the Lorentzian frame and the inverse explicit.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


abbrev Ix := Fin 4
abbrev Pt := Ix → ℝ
abbrev E := Rm 4

/-- Parameters for the polarization amplitude and frequency. -/
structure Wave where
  b : ℝ
  k : ℝ

def transverse (p q r s : ℝ) : Mat 4 :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, p, q; 0, 0, r, s]

def block (p q r : ℝ) : Mat 4 :=
  !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, p, q; 0, 0, q, r]

def triangular (d h q : ℝ) : Mat 4 :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, d*h, d*q/h; 0, 0, 0, d/h]

lemma triangular_det (d h q : ℝ) (hh : h ≠ 0) : (triangular d h q).det = d ^ 2 := by
  simp [triangular, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  field_simp

lemma triangular_metric (d p q r : ℝ) (hp : 0 < p) (hd : p * r - q ^ 2 = 1) :
    (triangular d (√p) q)ᵀ * bmat * triangular d (√p) q =
      block (d ^ 2 * p) (d ^ 2 * q) (d ^ 2 * r) := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have he := Real.sq_sqrt hp.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, triangular, bmat, η, block]
  all_goals field_simp
  all_goals grind

lemma block_inverse (d p q r : ℝ) (hd : d ≠ 0) (hdet : p * r - q ^ 2 = 1) :
    (block (d ^ 2 * p) (d ^ 2 * q) (d ^ 2 * r))⁻¹ =
      block (r / d ^ 2) (-q / d ^ 2) (p / d ^ 2) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, block, Matrix.one_apply]
  all_goals field_simp
  all_goals grind

end VacuumTransport.Microlocal.VacuumSequence.Rosen
