module

public import VacuumTransport.VacuumSequence.RosenChart
public import VacuumTransport.VacuumSequence.TheoremOne

/-!
# Einstein tensor and probes of the weak limit

For the background `G^{ab} = 2 l^a l^b`. Rank-one covariant probes
read off the square of the corresponding inverse-metric pairing on
the physical defect.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


lemma background_inverse (x : Pt) :
    GF (chart background.metric) x =
      block (1 / scale (phase x) ^ 2) 0 (1 / scale (phase x) ^ 2) := by
  rw [background.inverse]
  simp [background,Wave.P,Wave.Q,Wave.R,Wave.a]

lemma background_inv (x : E) :
    (background.metric x).inv =
      block (1 / scale (phase (coord 4 x)) ^ 2) 0 (1 / scale (phase (coord 4 x)) ^ 2) := by
  rw [← mat_inv_eq]
  exact background_inverse (coord 4 x)

lemma background_scalar {x : Pt} (hx : 0 < cos (phase x)) :
    scalF (chart background.metric) x = 0 := by
  simp only [scalF,background_ricci hx,background_inverse]
  norm_num [Fin.sum_univ_succ,n,block]

theorem background_einstein {x : Pt} (hx : 0 < cos (phase x)) (a b : Ix) :
    EinUpF (chart background.metric) x a b = 2 * l a * l b := by
  have hi (i : Ix) : ∑ c, GF (chart background.metric) x c i * n c = -l i := by
    rw [background_inverse]
    fin_cases i <;> norm_num [Fin.sum_univ_succ,block,n,l]
  simp only [EinUpF,EinF,background_scalar hx,zero_mul,zero_div,sub_zero,background_ricci hx]
  calc
    _ = 2 * (∑ c, GF (chart background.metric) x a c * n c) *
        (∑ d, GF (chart background.metric) x d b * n d) := by
      rw [Finset.mul_sum (a := (2 : ℝ)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by rw [background.inv_n, hi]; ring

lemma background_density (x : Pt) : jF (chart background.metric) x = scale (phase x) ^ 2 := by
  rw [jF, chart, LorentzMetric.det_mat, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  change |(background.frame (phase x)).det| = _
  rw [background.frame_det,abs_of_nonneg (sq_nonneg _)]

def timeDir : Pt := ![1,0,0,0]

def probe (w : Pt) (χ : E → ℝ) : E → Mat 4 :=
  fun x => χ x • vecMulVec w w

lemma probe_symm (w : Pt) (χ : E → ℝ) (x : E) : IsSymmM (probe w χ x) := by
  intro i j
  simp only [probe,Matrix.smul_apply,vecMulVec_apply,mul_comm (w i) (w j)]

lemma probe_support (w : Pt) (χ : E → ℝ) : tsupport (probe w χ) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport χ)
  exact fun x hx => subset_tsupport _ fun he => hx (by simp [probe,he])

lemma probe_pair (b : LorentzMetric 4) (w ξ : Pt) :
    -dqMetric_g b (vecMulVec w w) ξ = (bdot_g b ξ w) ^ 2 := by
  have he : contrI b.inv (vecMulVec w w) ξ = bdotI b.inv ξ w • w := by
    funext i
    simp only [contrI, vecMulVec_apply, bdotI, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      mul_assoc]
  rw [dqMetric_g,neg_neg,contr_g,he,bdot_g,bdotI_smul_left,bdotI_comm w ξ b.inv_symM,
    bdot_g,sq]

lemma probe_stress (w : Pt) (χ : E → ℝ) (z : Xs 4) :
    stressDensity background.metric (probe w χ) z =
      χ z.1 * bdot_g (background.metric z.1) (cv (z.2 : E)) w ^ 2 := by
  rw [show probe w χ = χ • fun _ => vecMulVec w w by rfl, stressDensity_smul,
    stressDensity, probe_pair]

lemma probe_einstein {w : Pt} {χ : E → ℝ} (hs : tsupport χ ⊆ dom) (x : Pt) :
    einDensity background.metric (probe w χ) x =
      2 * (w 0 + w 1) ^ 2 * χ ((coord 4).symm x) * cos (phase x) ^ 2 := by
  by_cases hx : 0 < cos (phase x)
  · simp only [einDensity,background_einstein hx,background_density,scale_eq hx,probe,
      Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    apply congrArg (· * cos (phase x) ^ 2)
    norm_num [Fin.sum_univ_four,l]
    ring
  have hz : χ ((coord 4).symm x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  have he : probe w χ ((coord 4).symm x) = 0 := by rw [probe,hz,zero_smul]
  rw [einDensity_zero _ he,hz,mul_zero,zero_mul]

lemma pair_time (x ξ : E) :
    bdot_g (background.metric x) (cv ξ) timeDir = -ξ 0 := by
  rw [bdot_g,background_inv]
  norm_num [bdotI,block,Fin.sum_univ_succ,timeDir,cv]

lemma pair_null (x ξ : E) :
    bdot_g (background.metric x) (cv ξ) n = -(ξ 0 + ξ 1) := by
  rw [bdot_g,background_inv]
  norm_num [bdotI,block,Fin.sum_univ_four,n,cv]
  ring

end VacuumTransport.Microlocal.VacuumSequence.Rosen
