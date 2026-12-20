module

public import VacuumTransport.VacuumSequence.RosenDivergence

/-!
# Ricci curvature of the four-dimensional family

The trace-free part of the transverse connection has constant
squared trace `2 rate²`. It cancels precisely the focusing curvature
of the common scale when the polarization has unit rate.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


namespace Wave

variable (W : Wave)

lemma trace_product (u : ℝ) (b c : Ix) :
    ∑ a, ∑ d, W.Γ u a a d * W.Γ u d b c = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,W.Γ_trace]
  norm_num [Fin.sum_univ_succ,n,W.Γ_long]

lemma Γ_product (u : ℝ) (a b c d : Ix) :
    W.Γ u a c d * W.Γ u d a b =
      W.K u a d * W.K u d a * (n b * n c) +
        n d * l d * (W.K u a c * W.L u a b) +
        n a * l a * (W.L u c d * W.K u d b) := by
  fin_cases a <;> fin_cases d <;>
    norm_num [Γ,n,l,K,L,transverse] <;> ring

lemma trace_square (u : ℝ) :
    ∑ a, ∑ d, W.K u a d * W.K u d a = 2 * tan u ^ 2 + 2 * W.rate ^ 2 := by
  norm_num [K, transverse, Fin.sum_univ_succ]
  linear_combination 2 * W.rate ^ 2 * W.a ^ 2 * Real.sin_sq_add_cos_sq (W.k * u)
    + 2 * W.rate ^ 2 * W.a_sq

lemma Γ_square (u : ℝ) (b c : Ix) :
    ∑ a, ∑ d, W.Γ u a c d * W.Γ u d a b =
      (2 * tan u ^ 2 + 2 * W.rate ^ 2) * (n b * n c) := by
  have hn : ∑ a, n a * l a = 0 := by norm_num [n,l,Fin.sum_univ_succ]
  simp only [W.Γ_product, Finset.sum_add_distrib, ← Finset.sum_mul, hn, zero_mul,
    add_zero, W.trace_square]
  rw [Finset.sum_comm (f := fun a d => n a * l a * (W.L u c d * W.K u d b))]
  simp only [← Finset.sum_mul, hn, zero_mul, Finset.sum_const_zero, add_zero]

theorem ricci {x : Pt} (hx : 0 < cos (phase x)) (b c : Ix) :
    RicF (chart W.metric) x b c = 2 * (1 - W.rate ^ 2) * n b * n c := by
  rw [RicF, W.divergence hx, W.trace_derivative hx]
  simp only [W.connection hx, W.trace_product, W.Γ_square]
  have ht : 1 / cos (phase x) ^ 2 = 1 + tan (phase x) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (phase x)]
  rw [ht]
  ring

end Wave

end VacuumTransport.Microlocal.VacuumSequence.Rosen
