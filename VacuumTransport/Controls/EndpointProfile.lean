module

public import VacuumTransport.Controls.EndpointRiesz
public import VacuumTransport.VacuumSequence.Local

/-!
# Regularized radial Minkowski displacement

The smooth compact cutoff acts on squared radius. The first derivative
is odd and its square gives no Riesz contribution at the center.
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

def cutoffSqu : ContDiffBump (0 : ℝ) := ⟨1,4,one_pos,by norm_num⟩

def cutoffR (r : ℝ) : ℝ := cutoffSqu (r^2)

lemma cutoffR_one {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) : cutoffR r = 1 := by
  apply cutoffSqu.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  change r^2 ≤ 1
  nlinarith

lemma cutoffR_zero {r : ℝ} (hr : 2 ≤ r) : cutoffR r = 0 := by
  apply cutoffSqu.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  change 4 ≤ r^2
  nlinarith

lemma cutoffR_bound (r : ℝ) : cutoffR r ∈ Icc (0:ℝ) 1 :=
  ⟨cutoffSqu.nonneg,cutoffSqu.le_one⟩

def cutoff (x : E) := cutoffR ‖x‖

lemma cutoff_smooth : ContDiff ℝ ∞ (cutoff (m := m)) :=
  cutoffSqu.contDiff.comp (contDiff_id.norm_sq ℝ)

lemma cutoff_support : Function.support (cutoff (m := m)) ⊆ closedBall 0 2 := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (cutoffR_zero h.le)

lemma cutoff_compact : HasCompactSupport (cutoff (m := m)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) cutoff_support

def δ (ε : ℝ) := Real.exp (-(ε^3)⁻¹)

lemma δ_pos (ε : ℝ) : 0 < δ ε := Real.exp_pos _

lemma δ_le {ε : ℝ} (hε : 0 < ε) : δ ε ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

def radius (ε r : ℝ) := √(r ^ 2 + δ ε ^ 2)

def core (ε : ℝ) (x : E) := radius ε ‖x‖

lemma radius_pos (ε r : ℝ) : 0 < radius ε r := by
  have := δ_pos ε
  unfold radius
  positivity

lemma core_smooth (ε : ℝ) : ContDiff ℝ ∞ (core (m := m) ε) := by
  have := δ_pos ε
  unfold core radius
  apply ContDiff.sqrt _ (by intro; positivity)
  exact (contDiff_norm_sq ℝ).add contDiff_const

def profile (ε r : ℝ) := ε * cutoffR r * radius ε r

lemma profile_zero (ε : ℝ) : profile ε 0 = ε * δ ε := by
  rw [profile,radius,cutoffR_one le_rfl zero_le_one,mul_one,sq (0:ℝ),zero_mul,
    zero_add,Real.sqrt_sq (δ_pos ε).le]

def displacement (m : ℕ) (ε : ℝ) : Cut m where
  fn x := profile ε ‖x‖
  smooth := (contDiff_const.mul cutoff_smooth).mul (core_smooth ε)
  compact := cutoff_compact.mul_left.mul_right

lemma displacement_apply (ε : ℝ) (x : E) : displacement m ε x = profile ε ‖x‖ := rfl

lemma displacement_radial (ε : ℝ) : Function.IsRadial (displacement m ε).fn := by
  intro x y h
  exact congrArg (profile ε) h

lemma radial_derivative_odd (u : Cut m) (hu : Function.IsRadial u.fn) (a : Fin m)
    (x : E) : D a u (-x) = -D a u x := by
  have h := (u.smooth.differentiable (by simp) (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have he : u.fn ∘ Neg.neg = u.fn := funext fun y => hu (norm_neg y)
  rw [he] at h
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L (ev a)) h.fderiv
  simp only [ContinuousLinearMap.comp_apply,neg_apply,
    ContinuousLinearMap.id_apply,map_neg] at hd
  exact (neg_eq_iff_eq_neg.mp hd.symm)

def squareTerm (u : Cut m) (a : Fin m) : Cut m :=
  (u.diff a).mul (u.diff a).smooth

lemma square_even (u : Cut m) (hu : Function.IsRadial u.fn) (a : Fin m) (x : E) :
    (squareTerm u a).sch (-x) = (squareTerm u a).sch x := by
  simp only [squareTerm,Cut.sch_apply,Cut.mul,Cut.diff,radial_derivative_odd u hu,neg_mul_neg]

def diagonal (u : Cut m) (a : Fin m) : 𝓢(E, ℂ) :=
  dj a u.sch + dj a u.sch + (squareTerm u a).sch

lemma diagonal_apply (u : Cut m) (a : Fin m) (x : E) :
    diagonal u a x = ((2 * D a u x + (D a u x)^2 : ℝ) : ℂ) := by
  have hd : dj a u.sch x = (D a u x : ℂ) := u.dS_apply _ _
  simp only [diagonal,add_apply,hd,squareTerm,Cut.sch_apply,Cut.mul,Cut.diff]
  push_cast
  ring

lemma riesz_sum_at_zero (a : Fin m) (u v : 𝓢(E, ℂ)) :
    symbolOp (rieszSym a) (u+v : 𝓢(E, ℂ)) 0 =
      symbolOp (rieszSym a) u 0 + symbolOp (rieszSym a) v 0 := by
  rw [at_zero,at_zero,at_zero,← integral_add (riesz_integrable a u) (riesz_integrable a v)]
  simp only [← SchwartzMap.fourier_coe,FourierTransform.fourier_add,add_apply,mul_add]

lemma diagonal_odd_part (u : Cut m) (hu : Function.IsRadial u.fn) (a : Fin m) :
    symbolOp (rieszSym a) (diagonal u a) 0 = 2 * symbolOp (rieszSym a) (dj a u.sch) 0 := by
  rw [diagonal,riesz_sum_at_zero,riesz_sum_at_zero,riesz_even _ _ (square_even u hu a),
    add_zero,two_mul]


end VacuumTransport.Endpoint
