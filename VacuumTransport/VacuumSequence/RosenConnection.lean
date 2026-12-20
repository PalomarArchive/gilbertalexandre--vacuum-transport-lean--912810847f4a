module

public import VacuumTransport.VacuumSequence.RosenGradient

/-!
# The connection of a rotating Rosen wave

The longitudinal components of the connection are controlled by
the null phase gradient. Its transverse part is one half of the
logarithmic derivative of the transverse metric.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


namespace Wave

variable (W : Wave)

def K (u : ℝ) : Mat 4 :=
  transverse (-tan u - W.rate * W.a * sin (W.k * u))
    (W.rate * (W.a * cos (W.k * u) - W.b))
    (W.rate * (W.a * cos (W.k * u) + W.b))
    (-tan u + W.rate * W.a * sin (W.k * u))

lemma K_formula {u : ℝ} (hu : 0 < cos u) :
    block (W.R u / cos u ^ 2) (-W.Q u / cos u ^ 2) (W.P u / cos u ^ 2) * W.L u = W.K u := by
  have h₁ : W.R u * sin (W.k * u) + W.Q u * cos (W.k * u) = W.a * sin (W.k * u) := by
    unfold R Q
    ring
  have h₂ : W.R u * cos (W.k * u) - W.Q u * sin (W.k * u) =
      W.a * cos (W.k * u) - W.b := by
    unfold R Q
    linear_combination -W.b * Real.sin_sq_add_cos_sq (W.k * u)
  have h₃ : W.Q u * sin (W.k * u) + W.P u * cos (W.k * u) =
      W.a * cos (W.k * u) + W.b := by
    unfold P Q
    linear_combination W.b * Real.sin_sq_add_cos_sq (W.k * u)
  have h₄ : -W.Q u * cos (W.k * u) + W.P u * sin (W.k * u) = W.a * sin (W.k * u) := by
    unfold P Q
    ring
  have hd := W.det_one u
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,L,K,transverse,block]
  all_goals simp only [Lp,Lq,Lr,Real.tan_eq_sin_div_cos]
  all_goals field_simp

  · linear_combination -(sin u) * hd - cos u * W.rate * h₁
  · linear_combination cos u * W.rate * h₂
  · linear_combination cos u * W.rate * h₃
  · linear_combination -(sin u) * hd + cos u * W.rate * h₄

lemma K_eq {x : Pt} (hx : 0 < cos (phase x)) :
    GF (chart W.metric) x * W.L (phase x) = W.K (phase x) := by
  rw [W.inverse, scale_eq hx]
  exact W.K_formula hx

lemma inv_n (x : Pt) (a : Ix) :
    ∑ e, GF (chart W.metric) x a e * n e = -l a := by
  rw [W.inverse]
  fin_cases a <;> norm_num [n,l,block,Fin.sum_univ_succ]

def Γ (u : ℝ) (a b c : Ix) :=
  W.K u a c * n b + W.K u a b * n c + l a * W.L u b c

theorem connection {x : Pt} (hx : 0 < cos (phase x)) (a b c : Ix) :
    ChrF (chart W.metric) x a b c = W.Γ (phase x) a b c := by
  let G := GF (chart W.metric) x
  let D := W.L (phase x)
  calc
    _ = ∑ e, (G a e * D e c * n b + G a e * D e b * n c - G a e * n e * D b c) := by
      unfold ChrF ChrA
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [W.gradient hx, G,D]
      ring
    _ = (G * D) a c * n b + (G * D) a b * n c - (∑ e, G a e * n e) * D b c := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = _ := by
      rw [show G * D = W.K (phase x) from W.K_eq hx,
        show (∑ e, G a e * n e) = -l a from W.inv_n x a, neg_mul, sub_neg_eq_add]
      rfl

end Wave

end VacuumTransport.Microlocal.VacuumSequence.Rosen
