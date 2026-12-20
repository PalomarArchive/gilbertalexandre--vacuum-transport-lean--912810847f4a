module

public import VacuumTransport.Atlas.HamiltonianCovariance
public import VacuumTransport.HarmonicAnalysis.TransportSymbol

/-!
# Homogeneity of the physical transport bracket

Positive dilations in the cotangent directions act with weights one
and zero on the spatial and fiber derivatives of a transport test.
The bracket with the quadratic Hamiltonian consequently has weight two.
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

local notation "E" => Rm m

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

lemma symbol_diff (ha : TransportSymbolOn U a) {z : E × E} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ a z :=
  (ha.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hz)).differentiableAt
    (by simp)

lemma symbol_derivative_smul (ha : TransportSymbolOn U a) {x ξ : E} (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) (v w : E) :
    fderiv ℝ a (x,t • ξ) (v,t • w) = t * fderiv ℝ a (x,ξ) (v,w) := by
  let L : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (t • ContinuousLinearMap.snd ℝ E E)
  have he : a ∘ L = fun z => t • a z := funext fun z => ha.homog z.1 z.2 t ht
  have h₁ := (symbol_diff ha (z := (x,ξ)) hξ).hasFDerivAt.const_smul t
  have h₂ := (symbol_diff ha (z := L (x,ξ)) (smul_ne_zero ht.ne' hξ)).hasFDerivAt
  have hd := h₂.comp (x,ξ) L.hasFDerivAt
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique h₁) (v,w)

lemma symbol_dx_smul (ha : TransportSymbolOn U a) {x ξ : E} (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) (v : E) :
    fderiv ℝ a (x,t • ξ) (v,0) = t * fderiv ℝ a (x,ξ) (v,0) := by
  simpa only [smul_zero] using symbol_derivative_smul (x := x) ha hξ ht v 0

lemma symbol_dξ_smul (ha : TransportSymbolOn U a) {x ξ : E} (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) (v : E) :
    fderiv ℝ a (x,t • ξ) (0,v) = fderiv ℝ a (x,ξ) (0,v) := by
  apply mul_left_cancel₀ ht.ne'
  rw [← symbol_derivative_smul ha hξ ht, ← smul_eq_mul, ← map_smul]
  simp

variable [NeZero m]

theorem canonical_homogeneous {g : E → LorentzMetric m} {x ξ : E}
    (hg : SmoothMetricAt g x) (ha : TransportSymbolOn U a) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    canonical (hamiltonian g) a (x,t • ξ) = t ^ 2 * canonical (hamiltonian g) a (x,ξ) := by
  rw [canonical, canonical, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symbol_dx_smul ha hξ ht, symbol_dξ_smul ha hξ ht,
    hamiltonian_dξ (z := (x,t • ξ)) hg, hamiltonian_dξ (z := (x,ξ)) hg,
    hamiltonian_dx (z := (x,t • ξ)) hg, hamiltonian_dx (z := (x,ξ)) hg]
  simp only [show cv (t • ξ) = t • cv ξ by rfl, dqMetric_g, bdot_g, contr_g,
    contrI_smul_right, bdotI_smul_left, bdotI_smul_right]
  ring

lemma canonical_continuous {g : E → LorentzMetric m} {z : E × E}
    (hg : SmoothMetricAt g z.1) (ha : TransportSymbolOn U a) (hz : z.2 ≠ 0) :
    ContinuousAt (canonical (hamiltonian g) a) z := by
  have hq := ((hamiltonian_smooth (z := z) hg).fderiv_right (m := ∞) (by simp)).continuousAt
  have hda := ((ha.smooth.contDiffAt (isOpen_cot.mem_nhds hz)).fderiv_right
    (m := ∞) (by simp)).continuousAt
  unfold ContinuousAt canonical
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((hq.clm_apply continuousAt_const).mul (hda.clm_apply continuousAt_const)).sub
    ((hq.clm_apply continuousAt_const).mul (hda.clm_apply continuousAt_const))).tendsto

lemma canonical_support {K : Set E} (hK : IsClosed K) (hc : ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0)
    (g : E → LorentzMetric m) {z : E × E} (hz : z.1 ∉ K) :
    canonical (hamiltonian g) a z = 0 := by
  have he : a =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuousAt_fst.eventually (hK.isOpen_compl.eventually_mem hz)] with w hw
    exact hc _ hw _
  simp only [canonical, he.fderiv_eq, fderiv_const_apply, zero_apply,
    mul_zero, sub_zero, Finset.sum_const_zero]

end Transition

end VacuumTransport.Atlas
