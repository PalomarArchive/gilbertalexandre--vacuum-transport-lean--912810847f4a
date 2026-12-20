module

public import VacuumTransport.VacuumSequence.RosenConnection

/-!
# The differentiated connection terms in the Ricci tensor

The two longitudinal derivatives in the divergence cancel.
The connection trace depends only on the common transverse scale.
All derivatives are justified on the open wave region.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


@[simp] lemma zero_row (i : Ix) : (![0,0,0,0] : Pt) i = 0 := by
  fin_cases i <;> rfl

@[simp] lemma transverse_row₀ (p q r s : ℝ) (i : Ix) : transverse p q r s 0 i = 0 := by
  fin_cases i <;> rfl
@[simp] lemma transverse_row₁ (p q r s : ℝ) (i : Ix) : transverse p q r s 1 i = 0 := by
  fin_cases i <;> rfl
@[simp] lemma transverse_col₀ (p q r s : ℝ) (i : Ix) : transverse p q r s i 0 = 0 := by
  fin_cases i <;> rfl
@[simp] lemma transverse_col₁ (p q r s : ℝ) (i : Ix) : transverse p q r s i 1 = 0 := by
  fin_cases i <;> rfl

namespace Wave

variable (W : Wave)

lemma K_diff {u : ℝ} (hu : 0 < cos u) (a b : Ix) :
    DifferentiableAt ℝ (fun t => W.K t a b) u := by
  have ht := Real.differentiableAt_tan.mpr hu.ne'
  fin_cases a <;> fin_cases b <;>
    norm_num [K, transverse] <;> fun_prop

lemma Γ_diff {u : ℝ} (hu : 0 < cos u) (a b c : Ix) :
    DifferentiableAt ℝ (fun t => W.Γ t a b c) u :=
  (((W.K_diff hu a c).mul_const (n b)).add ((W.K_diff hu a b).mul_const (n c))).add
    (((W.L_smooth b c).differentiable (by simp) u).const_mul (l a))

lemma connection_deriv {x : Pt} (hx : 0 < cos (phase x)) (i a b c : Ix) :
    HasDerivAt (fun t : ℝ => ChrF (chart W.metric) (x + t • Pi.single i 1) a b c)
      (deriv (fun u => W.Γ u a b c) (phase x) * n i) 0 := by
  refine (phase_derivative (W.Γ_diff hx a b c).hasDerivAt i).congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℝ => cos (phase (x + t • Pi.single i 1))) := by
    simp only [phase_line]
    fun_prop
  have h₀ : 0 < cos (phase (x + (0 : ℝ) • Pi.single i 1)) := by simpa using hx
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₀)] with t ht
  exact W.connection ht a b c

lemma connection_pdv {x : Pt} (hx : 0 < cos (phase x)) (i a b c : Ix) :
    pdv i (fun y => ChrF (chart W.metric) y a b c) x =
      deriv (fun u => W.Γ u a b c) (phase x) * n i :=
  (W.connection_deriv hx i a b c).deriv

lemma Γ_long (u : ℝ) (b c : Ix) : W.Γ u 0 b c = W.Γ u 1 b c := by
  simp [Γ,K,l]

lemma Γ_trace (u : ℝ) (b : Ix) : ∑ a, W.Γ u a a b = -2 * tan u * n b := by
  norm_num [Fin.sum_univ_succ, Γ, K, L, n,l,transverse]
  ring

theorem divergence {x : Pt} (hx : 0 < cos (phase x)) (b c : Ix) :
    ∑ a, pdv a (fun y => ChrF (chart W.metric) y a b c) x = 0 := by
  simp only [W.connection_pdv hx]
  norm_num [Fin.sum_univ_succ,W.Γ_long,n]

theorem trace_derivative {x : Pt} (hx : 0 < cos (phase x)) (b c : Ix) :
    ∑ a, pdv c (fun y => ChrF (chart W.metric) y a a b) x =
      -2 * (1 / cos (phase x) ^ 2) * n b * n c := by
  simp only [W.connection_pdv hx, ← Finset.sum_mul]
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (W.Γ_diff hx a a b).hasDerivAt
  simp only [W.Γ_trace] at h
  exact congrArg (· * n c) (h.unique
    (((Real.hasDerivAt_tan hx.ne').const_mul (-2)).mul_const (n b)))

end Wave

end VacuumTransport.Microlocal.VacuumSequence.Rosen
