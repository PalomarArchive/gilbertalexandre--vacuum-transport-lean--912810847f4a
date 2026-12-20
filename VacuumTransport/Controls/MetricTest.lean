module

public import VacuumTransport.Controls.NullPatch
public import VacuumTransport.GeneralLorentzian.MetricDerivative

/-!
# The actual metric derivative test on the null patch

An odd symbol of degree one and vanishing first jet at both high
directions gives the transverse quadratic. The metric derivative
of the unreduced symbol contributes the second quadratic.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open scoped ContDiff

namespace VacuumTransport.Control3

open Control1 (s s_sq η4)

def oddSymbol (x : Cov 4) :=
  (2 / s) * x 0 / (x ⬝ᵥ x) * (x 1 * x 1 - x 2 * x 2)

lemma norm2_pos {x : Cov 4} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg x) (fun h => hx (dotProduct_self_eq_zero.mp h.symm))

lemma s_ne : s ≠ 0 := by
  intro h
  have := s_sq
  rw [h] at this
  norm_num at this

theorem odd_homogeneous (x : Cov 4) (r : ℝ) : oddSymbol (r • x) = r * oddSymbol x := by
  by_cases hr : r = 0
  · simp [hr,oddSymbol]
  simp only [oddSymbol,smul_dotProduct,dotProduct_smul,Pi.smul_apply,smul_eq_mul,
    div_eq_mul_inv,mul_inv]
  field_simp

theorem smooth_odd {x : Cov 4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ oddSymbol x := by
  have hc : ContDiff ℝ ∞ (fun y : Cov 4 => y ⬝ᵥ y) := by
    unfold dotProduct
    fun_prop
  exact ((show ContDiffAt ℝ ∞ (fun y : Cov 4 => (2/s) * y 0) x by fun_prop).div
    hc.contDiffAt (norm2_pos hx).ne').mul (by fun_prop)

lemma first_jet {x : Cov 4} (hx : x ≠ 0) (h₁ : x 1 = 0) (h₂ : x 2 = 0) :
    fderiv ℝ oddSymbol x = 0 := by
  have hd : DifferentiableAt ℝ (fun y : Cov 4 => (2/s) * y 0 / (y ⬝ᵥ y)) x := by
    have : x ⬝ᵥ x ≠ 0 := (norm2_pos hx).ne'
    unfold dotProduct at *
    fun_prop
  have hj (i : Fin 4) : HasFDerivAt (fun y : Cov 4 => y i)
      (ContinuousLinearMap.proj (R := ℝ) i) x := (ContinuousLinearMap.proj i : Cov 4 →L[ℝ] ℝ).hasFDerivAt
  have h := hd.hasFDerivAt.mul (((hj 1).mul (hj 1)).sub ((hj 2).mul (hj 2)))
  exact (show fderiv ℝ oddSymbol x = _ from h.fderiv).trans (by simp [h₁,h₂])

lemma odd_low {z : Plane} (h : rho z < 1) : oddSymbol (low z) = anisotropy z := by
  rw [oddSymbol,low_unit h,div_one]
  have he : (2 / s) * low z 0 = 2 := div_mul_cancel₀ _ s_ne
  rw [he]
  simp [low,anisotropy]
  linear_combination 2 * (z.1^2 - z.2^2) * s_sq

def principalTest (e n : Cov 4) (U V W : Mat 4) :=
  (oddSymbol e - fderiv ℝ oddSymbol n e) * dMetricP_g minkowskiMetric U n V W

lemma plus_symmetric : IsSymmM plus := wave_symmetric 0

lemma metric_test {n : Cov 4} (h : Pop n plus = 0) (U : Mat 4) (hU : IsSymmM U) :
    dMetricP_g minkowskiMetric U n plus plus = -(1/2) * dP n (contr U n) plus plus := by
  let b : LorentzMetric 4 := minkowskiMetric
  have hh : Pop_g b n plus = 0 := (Pop_g_minkowski n plus).trans h
  have h₁ (V : Mat 4) (hs : IsSymmM V) : Pform_g b n plus V = 0 := by
    rw [Pform_g_eq_frob b n plus hs,hh]
    simp [frob]
  have h₂ : Pform_g b n (symVar_g b U plus) plus = 0 := by
    rw [Pform_g,PformI_symm b.jb n b.inv_symM]
    exact h₁ _ (symVar_g_isSymm b hU plus_symmetric)
  rw [cov1_g _ hU]
  erw [h₁ _ plus_symmetric,h₂,h₁ _ (symVar_g_isSymm b hU plus_symmetric)]
  rw [dP_g_minkowski,contr_g_minkowski]
  ring

lemma odd_antipode (x : Cov 4) : oddSymbol (-x) = -oddSymbol x := by
  simpa using odd_homogeneous x (-1)

lemma north_ne : north ≠ 0 := by
  intro h
  have h' := north_unit
  rw [h,zero_dotProduct] at h'
  exact zero_ne_one h'

lemma south_kernel : Pop (-north) plus = 0 := by
  have hq : qb (-north) = 0 := by simp [qb,show bdot north north = 0 from north_null]
  ext i j
  simp [Pop,high_transverse,high_trace,hq]

lemma minus_dir (n v : Cov 4) :
    dP n (-v) plus plus = -dP n v plus plus := by
  simpa using dP_smul_dir n v (-1) plus plus

theorem test_north (e : Cov 4) (z : Plane) :
    principalTest e north (wave z) plus plus = oddSymbol e * (anisotropy z / 2) := by
  rw [principalTest,first_jet north_ne rfl rfl,
    metric_test high_kernel _ (wave_symmetric z),high_derivative,crossing]
  simp

theorem test_south (e : Cov 4) (z : Plane) :
    principalTest e (-north) (wave z) plus plus = oddSymbol e * (anisotropy z / 2) := by
  have h₁ : (-north) 1 = 0 := by simp [north]
  have h₂ : (-north) 2 = 0 := by simp [north]
  rw [principalTest,first_jet (neg_ne_zero.mpr north_ne) h₁ h₂,
    metric_test south_kernel _ (wave_symmetric z),contr_neg_right,
    dP_neg_base,minus_dir,neg_neg,high_derivative,crossing]
  simp

end VacuumTransport.Control3

end
