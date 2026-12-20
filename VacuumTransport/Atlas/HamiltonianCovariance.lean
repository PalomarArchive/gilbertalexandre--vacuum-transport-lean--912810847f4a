module

public import VacuumTransport.Atlas.CanonicalLift
public import VacuumTransport.Atlas.NullHamiltonian
public import VacuumTransport.Atlas.Compatible

/-!
# Covariance of the microlocal transport integrand

The coordinate expansion of the canonical bracket agrees with
`exactBracket` on the unit sphere. For compatible charts the actual
Hamiltonians transform by cotangent pullback.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable [NeZero m]

local notation "E" => Rm m

private lemma bdot_sum_proj (b : LorentzMetric m) (ξ η : Cov m) :
    ∑ k, bdot_g b ξ (cv (ev k)) * η k = bdot_g b ξ η := by
  unfold bdot_g bdotI
  simp only [ev, cv, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.mem_univ, ite_true, Finset.sum_ite_eq']
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]


lemma canonical_hamiltonian {g : E → LorentzMetric m} {z : E × E}
    (hg : SmoothMetricAt g z.1) (a : E × E → ℝ) :
    canonical (hamiltonian g) a z =
      bracketQ (g z.1) (cv z.2) (fun i => fderiv ℝ a z (ev i,0))
        (fun i => fderiv ℝ a z (0,ev i)) (metricDeriv g z.1) := by
  unfold canonical bracketQ
  rw [Finset.sum_sub_distrib, ← bdot_sum_proj, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ => ?_)
    (Finset.sum_congr rfl fun k _ => ?_)
  · rw [hamiltonian_dξ hg, mul_assoc]
  rw [hamiltonian_dx hg, mul_comm]

lemma canonical_exact {g : E → LorentzMetric m} {z : Xs m}
    (hg : SmoothMetricAt g z.1) (a : E × E → ℝ) :
    canonical (hamiltonian g) a (z.1,z.2) = exactBracket g a z :=
  canonical_hamiltonian hg a

variable {T : Transition m} {p : ℝ} {X Y : OpenChart m p} {r : Selection}

lemma Compatible.hamiltonian_lift (h : T.Compatible X Y r) {z : E × E}
    (hz : z.1 ∈ T.e.target) :
    hamiltonian Y.g (T.lift z) = hamiltonian X.g z := by
  have hy := T.e.map_target hz
  have he : (Y.g (T.e.symm z.1)).mat =
      ((X.g z.1).pullback (T.J (T.e.symm z.1)) (T.det_ne hy)).mat := by
    rw [h.metric hy, T.e.right_inv hz, LorentzMetric.pullback_mat]
  have hq := qb_g_pullback (X.g z.1) (T.det_ne hy) (cv z.2)
  unfold qb_g at hq
  rw [← inv_of_mat he] at hq
  exact hq

theorem Compatible.canonical (h : T.Compatible X Y r) {z : E × E}
    (hz : z.1 ∈ T.e.target) {a : E × E → ℝ}
    (ha : DifferentiableAt ℝ a (T.lift z)) :
    Transition.canonical (hamiltonian X.g) (a ∘ T.lift) z =
      Transition.canonical (hamiltonian Y.g) a (T.lift z) := by
  have hq : hamiltonian X.g =ᶠ[𝓝 z] hamiltonian Y.g ∘ T.lift := by
    filter_upwards [continuousAt_fst.eventually (T.e.open_target.eventually_mem hz)] with z' hz'
    exact (h.hamiltonian_lift hz').symm
  have hy : (T.lift z).1 ∈ Y.dom := h.source (T.e.map_target hz)
  refine (canonical_congr hq EventuallyEq.rfl).trans (T.canonical_lift hz ?_ ha)
  exact (hamiltonian_smooth (smoothMetricAt_chart _ hy)).differentiableAt (by simp)

end Transition

end VacuumTransport.Atlas
