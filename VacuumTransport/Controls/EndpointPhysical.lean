module

public import VacuumTransport.Controls.EndpointSequence
public import VacuumTransport.VacuumSequence.OpenBurnett

/-!
# Vanishing of the physical defect at the critical exponent

Testing the Einstein equation by a scalar multiple of the Euclidean
identity measures the entire spatial marginal on a Minkowski limit.
Consequently the extracted measure is zero and satisfies transport.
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

variable [NeZero m] {p : ℝ} {S : OpenChart m p} {μ : Measure (Xs m)} {r : Selection}

lemma identity_test (z : Xs m) :
    -dqMetric_g minkowskiMetric 1 (cv (z.2 : E)) = 1 := by
  rw [dqMetric_g,neg_neg,bdot_g_minkowski,contr_g_minkowski]
  simp only [bdot,contr,Matrix.one_apply,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine Eq.trans ?_ (sum_sq_cv z)
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_assoc,η_mul_self,one_mul,sq]

lemma spatial_test (φ : E → ℝ) (z : Xs m) :
    stressDensity (fun _ => minkowskiMetric) (φ • fun _ => (1 : Mat m)) z = φ z.1 := by
  rw [stressDensity_smul,stressDensity,identity_test,mul_one]

lemma zero_probe (hg : S.g = fun _ => minkowskiMetric) (hd : S.dom = univ)
    (h : S.Physical r μ) (φ : E → ℝ) (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Integrable (fun z => φ z.1) μ ∧ (∫ z, φ z.1 ∂μ) = 0 := by
  let v := φ • fun _ : E => (1 : Mat m)
  have hv : Continuous v := hc.smul continuous_const
  have hs : ∀ x, IsSymmM (v x) := by
    intro x i j
    simp [v,Matrix.one_apply,eq_comm]
  have hK : HasCompactSupport v := hk.smul_right
  obtain ⟨_,hi,he⟩ := S.stress h.associated.locallyPhysical hv hK hs
    (show tsupport v ⊆ S.dom by rw [hd]; exact subset_univ _)
  rw [hg] at hi he
  change Integrable (stressDensity (fun _ => minkowskiMetric) v) μ at hi
  change coordEinsteinFunc (fun _ => bmat) _ =
    ∫ z, stressDensity (fun _ => minkowskiMetric) v z ∂μ at he
  rw [(coordEinsteinFunc_minkowski_eq_zero _).2] at he
  have hfun : stressDensity (fun _ => minkowskiMetric) v = fun z => φ z.1 :=
    funext (spatial_test φ)
  rw [hfun] at hi he
  exact ⟨hi,he.symm⟩

theorem physical_zero (hg : S.g = fun _ => minkowskiMetric) (hd : S.dom = univ)
    (h : S.Physical r μ) : μ = 0 := by
  let χ (k : ℕ) : ContDiffBump (0:E) := ⟨k+1,k+2,by positivity,by linarith⟩
  have hz (k : ℕ) : ∀ᵐ z ∂μ, χ k z.1 = 0 := by
    obtain ⟨hi,he⟩ := zero_probe hg hd h (χ k) (χ k).continuous (χ k).hasCompactSupport
    exact (integral_eq_zero_iff_of_nonneg (fun _ => (χ k).nonneg) hi).mp he
  apply Measure.measure_univ_eq_zero.mp
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.mpr hz] with z he
  obtain ⟨k,hk⟩ := exists_nat_gt ‖z.1‖
  have h1 : χ k z.1 = 1 := (χ k).one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right]
    change ‖z.1‖ ≤ (k:ℝ)+1
    linarith)
  exact (one_ne_zero (α := ℝ) (h1.symm.trans (he k))).elim

namespace Bounds

variable {B : ℝ} {a : Fin m}

lemma extensions (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    (h.openSequence ha hm).HasLocalExtensions :=
  fun _ _ => ⟨univ,univ_mem,isOpen_univ,Subset.rfl,h.family ha hm,
    critical_energy _,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem no_defect (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m)
    (hμ : (h.openSequence ha hm).Physical r μ) : μ = 0 :=
  physical_zero rfl rfl hμ

theorem transport (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    ∃ r : Selection, (h.openSequence ha hm).EinsteinVlasov r 0 := by
  let T := h.openSequence ha hm
  obtain ⟨r,μ,hμ⟩ := T.extract (h.extensions ha hm) Selection.start
  obtain rfl := h.no_defect ha hm hμ
  refine ⟨_,hμ,?_,?_⟩
  · intro v hv hc hs hi
    exact T.stress hμ.associated.locallyPhysical hv hc hs hi
  · intro a _
    simp

end Bounds

end VacuumTransport.Endpoint
