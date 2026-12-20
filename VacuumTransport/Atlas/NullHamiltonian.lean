module

public import VacuumTransport.Atlas.Coordinates

/-!
# Differentiating the actual null Hamiltonian in both variables

We differentiate inverse metric entries in a finite matrix chart.
The position derivative is the metric variation used by the
microlocal stress calculation.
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
local notation "V" => (Fin m → ℝ)


/-- The actual Hamiltonian of a metric field in a cotangent chart. -/
def hamiltonian (g : E → LorentzMetric m) (z : E × E) : ℝ :=
  qb_g (g z.1) (cv z.2)

def SmoothMetricAt (g : E → LorentzMetric m) (x : E) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun y => (g y).mat i j) x

variable {g : Rm m → LorentzMetric m} {z : Rm m × Rm m}

lemma smoothMetricAt_chart {p : ℝ} (X : OpenChart m p) {x : E} (h : x ∈ X.dom) :
    SmoothMetricAt X.g x :=
  fun i j => (X.reg i j).contDiffAt (X.isOpen_dom.mem_nhds h)

private def expansion (b : LorentzMetric m) (w : (Fin m → V) × E) : ℝ :=
  qbI (b.mat + Matrix.of w.1)⁻¹ (cv w.2)

private lemma expansion_smooth (b : LorentzMetric m) (ξ : E) :
    ContDiffAt ℝ ∞ (expansion b) (0,ξ) := by
  unfold expansion qbI bdotI
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hc (k : Fin m) : ContDiffAt ℝ ∞ (fun w : (Fin m → V) × E => cv w.2 k) (0,ξ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp _ contDiffAt_snd
  exact (((contDiffAt_inv_entry b.det_mat_neg.ne (n := ∞) i j).comp (0,ξ)
    contDiffAt_fst).mul (hc i)).mul (hc j)

private lemma expansion_fderiv (b : LorentzMetric m) (ξ v : E) (H : Mat m) :
    fderiv ℝ (expansion b) (0,ξ) (toArr H,v) =
      dqMetric_g b H (cv ξ) + 2 * bdot_g b (cv ξ) (cv v) := by
  let L (t : ℝ) : (Fin m → V) × E := (t • toArr H, ξ + t • v)
  have hL : HasDerivAt L (toArr H,v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (toArr H)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add ξ))
  have hd : HasFDerivAt (expansion b) (fderiv ℝ (expansion b) (0,ξ)) (L 0) := by
    rw [show L 0 = (0,ξ) by simp [L]]
    exact ((expansion_smooth b ξ).differentiableAt (by simp)).hasFDerivAt
  have hc : HasVecDeriv (fun t => cv (ξ + t • v)) (cv v) := by
    intro i
    simpa [cv] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (ξ i))
  have hr := hasDerivAt_bdotI_path (hasMatDeriv_inv_line b.det_mat_neg.ne H) hc hc
  refine (hd.comp_hasDerivAt 0 hL).unique (hr.congr_deriv ?_)
  simp only [bdotD, zero_smul, add_zero, bdotI_negG, mat_inv_eq, bdotI_mulG,
    dqMetric_g, bdot_g, contr_g, bdotI_comm (cv v) _ b.inv_symM]
  ring

private def offset (g : E → LorentzMetric m) (x y : E) : Fin m → V :=
  toArr (g y).mat - toArr (g x).mat

private def dmat (g : E → LorentzMetric m) (x : E) : E →L[ℝ] (Fin m → V) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    fderiv ℝ (fun y => (g y).mat i j) x

private lemma offset_diff {x : E} (h : SmoothMetricAt g x) :
    HasFDerivAt (offset g x) (dmat g x) x := by
  refine hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => ?_
  exact (((h i j).differentiableAt (by simp)).hasFDerivAt).sub_const ((g x).mat i j)

private def framed (g : E → LorentzMetric m) (x : E) (w : E × E) :=
  (offset g x w.1, w.2)

private lemma framed_zero (g : E → LorentzMetric m) (z : E × E) :
    framed g z.1 z = (0,z.2) := by simp [framed,offset]

private lemma hamiltonian_expansion (g : E → LorentzMetric m) (x : E) :
    hamiltonian g = expansion (g x) ∘ framed g x := by
  funext w
  have he : (g x).mat + Matrix.of (offset g x w.1) = (g w.1).mat := by
    change (g x).mat + ((g w.1).mat - (g x).mat) = _
    abel
  simp only [hamiltonian, qb_g, Function.comp_apply, expansion, framed, he, mat_inv_eq]

lemma hamiltonian_smooth (h : SmoothMetricAt g z.1) :
    ContDiffAt ℝ ∞ (hamiltonian g) z := by
  have ho : ContDiffAt ℝ ∞ (offset g z.1) z.1 :=
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j).sub contDiffAt_const
  have hf : ContDiffAt ℝ ∞ (framed g z.1) z :=
    (ho.comp z contDiffAt_fst).prodMk contDiffAt_snd
  rw [hamiltonian_expansion g z.1]
  refine ContDiffAt.comp z ?_ hf
  rw [framed_zero]
  exact expansion_smooth _ _

private lemma hamiltonian_derivative (h : SmoothMetricAt g z.1) (v w : E) :
    fderiv ℝ (hamiltonian g) z (v,w) =
      dqMetric_g (g z.1) (Matrix.of (dmat g z.1 v)) (cv z.2) +
        2 * bdot_g (g z.1) (cv z.2) (cv w) := by
  have hf : HasFDerivAt (framed g z.1)
      (((dmat g z.1).comp (ContinuousLinearMap.fst ℝ E E)).prod (ContinuousLinearMap.snd ℝ E E))
      z := ((offset_diff h).comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have he : HasFDerivAt (expansion (g z.1))
      (fderiv ℝ (expansion (g z.1)) (0,z.2)) (framed g z.1 z) := by
    rw [framed_zero]
    exact ((expansion_smooth _ _).differentiableAt (by simp)).hasFDerivAt
  rw [hamiltonian_expansion g z.1, (he.comp z hf).fderiv]
  exact expansion_fderiv _ _ _ (Matrix.of (dmat g z.1 v))

lemma hamiltonian_dx (h : SmoothMetricAt g z.1) (k : Fin m) :
    fderiv ℝ (hamiltonian g) z (ev k,0) =
      dqMetric_g (g z.1) (metricDeriv g z.1 k) (cv z.2) := by
  rw [hamiltonian_derivative h, show cv (0 : E) = 0 by rfl, bdot_g, bdotI_zero_right,
    mul_zero, add_zero]
  rfl

lemma hamiltonian_dξ (h : SmoothMetricAt g z.1) (k : Fin m) :
    fderiv ℝ (hamiltonian g) z (0,ev k) =
      2 * bdot_g (g z.1) (cv z.2) (cv (ev k)) := by
  rw [hamiltonian_derivative h, map_zero]
  simp [dqMetric_g, bdot_g, contr_g]

end Transition

end VacuumTransport.Atlas
