module

public import VacuumTransport.Controls.HarmonicDistribution

/-!
# Physical polarizations on a smooth null patch

The two spatial columns below rotate the first two coordinate axes
onto the screen at the variable null direction. Their difference of
squares is trace-free and couples quadratically to the fixed high ray.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open scoped ContDiff

namespace VacuumTransport.Control3

open Control1 (s s_sq η4)

def height (z : Plane) := Real.sqrt (1 - rho z)
def d (z : Plane) := 1 / (1 + height z)
def low (z : Plane) : Cov 4 := ![s,s*z.1,s*z.2,s*height z]
def north : Cov 4 := ![s,0,0,s]
def colA (z : Plane) : Cov 4 :=
  ![0, 1 - d z * z.1^2, -d z * z.1 * z.2, -z.1]
def colB (z : Plane) : Cov 4 :=
  ![0, -d z * z.1 * z.2, 1 - d z * z.2^2, -z.2]

def wave (z : Plane) : Mat 4 :=
  Matrix.of fun i j => colA z i * colA z j - colB z i * colB z j

def plus : Mat 4 := wave 0

lemma wave_symmetric (z : Plane) : IsSymmM (wave z) := by
  intro i j
  simp only [wave,of_apply]
  ring

lemma height_zero : height 0 = 1 := by norm_num [height,rho]
lemma north_eq_low : low 0 = north := by simp [low,north,height_zero]

variable {z : Plane}

lemma inside : ∀ᶠ z : Plane in 𝓝 0, rho z < 1 := by
  have hc : Continuous rho := by unfold rho; fun_prop
  exact hc.continuousAt.eventually (gt_mem_nhds (by norm_num [rho]))

lemma height_sq (h : rho z < 1) : height z ^ 2 = 1 - rho z :=
  Real.sq_sqrt (sub_nonneg.mpr h.le)

lemma denom_ne (z : Plane) : 1 + height z ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'

lemma d_rho (h : rho z < 1) : d z * rho z = 1 - height z := by
  rw [d]
  field_simp [denom_ne]
  linarith [height_sq h]

lemma d_quadratic (h : rho z < 1) : d z^2 * rho z - 2 * d z + 1 = 0 := by
  have hh : d z * (1 + height z) = 1 := one_div_mul_cancel (denom_ne z)
  linear_combination d z * d_rho h - hh

lemma low_unit (h : rho z < 1) : low z ⬝ᵥ low z = 1 := by
  simp [low,dotProduct,Fin.sum_univ_four]
  have hc := height_sq h
  unfold rho at hc
  linear_combination s^2 * hc + 2 * s_sq

lemma low_null (h : rho z < 1) : qb (low z) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  simp [qb,bdot,Fin.sum_univ_four,low,h0,h1,h2,h3]
  have hc := height_sq h
  unfold rho at hc
  linear_combination s^2 * hc

lemma pair_north (z : Plane) : bdot (low z) north = (height z-1)/2 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  simp [bdot,Fin.sum_univ_four,low,north,h0,h1,h2,h3]
  linear_combination (height z - 1) * s_sq

lemma low_A (h : rho z < 1) : bdot (low z) (colA z) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  simp [bdot,Fin.sum_univ_four,low,colA,h0,h1,h2,h3]
  have hr := d_rho h
  unfold rho at hr
  linear_combination -s * z.1 * hr

lemma low_B (h : rho z < 1) : bdot (low z) (colB z) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  simp [bdot,Fin.sum_univ_four,low,colB,h0,h1,h2,h3]
  have hr := d_rho h
  unfold rho at hr
  linear_combination -s * z.2 * hr

theorem transverse (h : rho z < 1) : contr (wave z) (low z) = 0 := by
  funext i
  change (∑ j, η j * low z j * (colA z j * colA z i - colB z j * colB z i)) = 0
  simp_rw [mul_sub,← mul_assoc (η _ * low z _) _ _,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [show (∑ j, η j * low z j * colA z j) = 0 from low_A h,
    show (∑ j, η j * low z j * colB z j) = 0 from low_B h]
  ring

theorem trace_free (h : rho z < 1) : trb (wave z) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  simp [trb,wave,colA,colB,Fin.sum_univ_four,h0,h1,h2,h3]
  have hr := d_quadratic h
  unfold rho at hr
  linear_combination (z.1^2-z.2^2) * hr

theorem low_kernel (h : rho z < 1) : Pop (low z) (wave z) = 0 := by
  ext i j
  simp [Pop,transverse h,trace_free h,low_null h]

lemma crossing (z : Plane) :
    bdot north (contr (wave z) north) = anisotropy z / 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  simp [bdot,contr,wave,colA,colB,north,anisotropy,Fin.sum_univ_four,h0,h1,h2,h3]
  linear_combination (z.1^2-z.2^2) * s_sq

lemma north_unit : north ⬝ᵥ north = 1 := by
  rw [← north_eq_low]
  exact low_unit (by norm_num [rho])

lemma north_null : qb north = 0 := by
  rw [← north_eq_low]
  exact low_null (by norm_num [rho])

lemma high_transverse : contr plus north = 0 := by
  rw [← north_eq_low]
  exact transverse (by norm_num [rho])

lemma high_trace : trb plus = 0 :=
  trace_free (by norm_num [rho])

lemma high_kernel : Pop north plus = 0 := by
  rw [← north_eq_low]
  exact low_kernel (by norm_num [rho])

lemma high_norm : ipb plus plus = 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := η4
  norm_num [ipb,plus,wave,colA,colB,Fin.sum_univ_four,h0,h1,h2,h3]

theorem high_derivative (v : Cov 4) :
    dP north v plus plus = -2 * bdot north v := by
  simp only [dP,high_transverse,high_trace,bdot_zero_left,bdot_zero_right,high_norm]
  ring

theorem high_mixed (hz : rho z < 1) :
    dP north (low z) plus plus = d z * rho z := by
  rw [high_derivative,bdot_comm,pair_north,d_rho hz]
  ring

theorem reduced_pairing (z : Plane) :
    PsiRed north (anisotropy z) (wave z) plus plus = (anisotropy z)^2 / 2 := by
  rw [PsiRed,high_derivative,crossing]
  ring

theorem smooth_height (h : rho z < 1) : ContDiffAt ℝ ∞ height z := by
  have hr : ContDiff ℝ ∞ rho := by unfold rho; fun_prop
  exact (contDiffAt_const.sub hr.contDiffAt).sqrt (sub_pos.mpr h).ne'

theorem smooth_d (h : rho z < 1) : ContDiffAt ℝ ∞ d z :=
  contDiffAt_const.div (contDiffAt_const.add (smooth_height h)) (denom_ne z)

theorem smooth_low (h : rho z < 1) : ContDiffAt ℝ ∞ low z := by
  have hs := smooth_height h
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [low] <;> fun_prop

theorem smooth_wave (h : rho z < 1) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => wave y i j) z := by
  have hd := smooth_d h
  have ha : ContDiffAt ℝ ∞ colA z := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [colA] <;> fun_prop
  have hb : ContDiffAt ℝ ∞ colB z := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [colB] <;> fun_prop
  exact ((contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp ha j)).sub
    ((contDiffAt_pi.mp hb i).mul (contDiffAt_pi.mp hb j))

end VacuumTransport.Control3

end
