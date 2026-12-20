module

public import VacuumTransport.Controls.EndpointDisplacement
public import VacuumTransport.Controls.EndpointConnection

/-!
# Critical bounds for the metric perturbation

The estimates concern the entries of the actual metric and its coordinate
derivatives. All constants are independent of the smoothing parameter.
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
open scoped Matrix

variable [NeZero m] {a : Fin m} {B ε : ℝ}

lemma Bounds.metric_component (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) (x : E) (i j : Fin m) :
    |(metric a (displacement m ε) hs x).mat i j - bmat i j| ≤ 10 * B * ε := by
  let u := displacement m ε
  have e : (metric a u hs x).mat i j - bmat i j =
      axis a i * D j u x + axis a j * D i u x + D i u x * D j u x := by
    rw [metric_apply ha]
    ring
  rw [e]
  have h₁ := mul_le_mul (axis_le a i) (h.slope hε x j) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (axis_le a j) (h.slope hε x i) (abs_nonneg _) zero_le_one
  have h₃ := mul_le_mul (hs.slope x i) (h.slope hε x j) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁ h₂ h₃
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

omit [NeZero m] in
lemma row_bound {u : Cut m} (h : Small u) (a : Fin m) (x : E) (i : Fin m) :
    |row a u i x| ≤ 3/2 := by
  rw [row]
  exact (abs_add_le _ _).trans (by linarith [axis_le a i,h.slope x i])

lemma Bounds.coordinate_derivative (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) (x : E) (k i j : Fin m) :
    (‖x‖ + δ ε) * |dgF (chart (metric a (displacement m ε) hs)) (coord m x) k i j| ≤
      102 * B * ε := by
  have hδ := δ_pos ε
  have hB := h.pos
  rw [metric_gradient ha hs]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity :
    0 ≤ ‖x‖ + δ ε)).trans ?_
  rw [mul_comm (row _ _ i x),mul_add,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
  have H (p q : Fin m) := mul_le_mul (h.hessian hε x k p) (row_bound hs a x q)
    (abs_nonneg _) (by positivity)
  exact (add_le_add (H i j) (H j i)).trans_eq (by ring)

def budget (m : ℕ) (B : ℝ) := (m : ℝ)^3 * 102 * B

lemma Bounds.budget_pos (h : Bounds m B) : 0 < budget m B := by
  have := h.pos
  have hm := NeZero.pos m
  unfold budget
  positivity

lemma Bounds.derivative (h : Bounds m B) (hε : 0 < ε)
    (hs : Small (displacement m ε)) (ha : a ≠ 0) (x : E) :
    (‖x‖ + δ ε) * arrAbs (dgF (chart (metric a (displacement m ε) hs)) (coord m x)) ≤
      budget m B * ε := by
  simp only [arrAbs,Finset.mul_sum]
  refine le_trans (b := ∑ _ : Fin m, ∑ _ : Fin m, ∑ _ : Fin m, 102 * B * ε) ?_ ?_
  · exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => h.coordinate_derivative hε hs ha x k i j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,budget]
  exact le_of_eq (by ring)

lemma outside_metric (hs : Small (displacement m ε)) (ha : a ≠ 0) {x : E} (hx : 2 < ‖x‖) :
    (metric a (displacement m ε) hs x).mat = bmat := by
  ext i j
  simp [metric_apply ha,D,displacement_grad_zero ε hx]

lemma outside_derivative (hs : Small (displacement m ε)) (ha : a ≠ 0) {x : E}
    (hx : 2 < ‖x‖) :
    dgF (chart (metric a (displacement m ε) hs)) (coord m x) = 0 := by
  ext k i j
  simp [metric_gradient ha,displacement_hess_zero ε hx]

omit [NeZero m] in
lemma outside_shift (a : Fin m) (ε : ℝ) {x : E} (hx : 2 ≤ ‖x‖) :
    shift a (displacement m ε) x = x := by
  simp [shift, displacement_apply,profile,cutoffR_zero hx]

end VacuumTransport.Endpoint
