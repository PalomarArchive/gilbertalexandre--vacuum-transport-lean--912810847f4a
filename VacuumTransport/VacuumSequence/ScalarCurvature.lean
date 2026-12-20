module

public import VacuumTransport.VacuumSequence.Stress
public import VacuumTransport.VacuumSequence.LocalEinstein
public import VacuumTransport.VacuumSequence.ChartCompression
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The scalar curvature of the limit metric

Take metric multiples as test variations in (M2). Null support kills
the radiation side, and the contraction on the left gives (1 − m/2) R.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal Matrix ContDiff
namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ} [NeZero m] {p : ℝ}

open Finset

lemma metric_contr (b : LorentzMetric m) (ξ : Cov m) : contr_g b b.mat ξ = ξ := by
  funext c
  calc
    _ = ∑ a, (b.inv * b.mat) a c * ξ a := by
      simp only [contr_g, contrI, Matrix.mul_apply, Finset.sum_mul]
      exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring
    _ = _ := by simp [b.inv_mul, Matrix.one_apply]

lemma raised_contraction (b : LorentzMetric m) (E : Fin m → Fin m → ℝ) :
    (∑ a, ∑ d, (∑ c, ∑ e, b.inv a c * E c e * b.inv e d) * b.mat a d) =
      ∑ c, ∑ a, b.inv c a * E c a := by
  rw [Finset.sum_comm (f := fun c a => b.inv c a * E c a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ e, b.inv a c * E c e * (b.inv * b.mat) e a := by
      refine sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact sum_congr rfl fun d _ => by rw [b.symm a d, mul_assoc]
    _ = _ := by simp [b.inv_mul,Matrix.one_apply,b.inv_symm a c]

lemma trace_metric (b : LorentzMetric m) : (∑ c, ∑ a, b.inv c a * b.mat c a) = m := by
  have h (c : Fin m) : (∑ a, b.inv c a * b.mat c a) = (1:ℝ) := by
    rw [show (1:ℝ) = (b.inv * b.mat) c c by rw [b.inv_mul]; simp, Matrix.mul_apply]
    exact sum_congr rfl fun a _ => by rw [b.symm c a]
  simp [h]

abbrev metricTest (g : Rm m → LorentzMetric m) (x : Rm m) : Mat m := (g x).mat

lemma trace_einDensity (g : Rm m → LorentzMetric m) (x : Cov m) :
    einDensity g (metricTest g) x =
      (1 - (m:ℝ)/2) * scalF (chart g) x * jF (chart g) x := by
  let b := g ((coord m).symm x)
  have hi : GF (chart g) x = b.inv := Matrix.inv_eq_right_inv b.mul_inv
  have hm : chart g x = b.mat := rfl
  unfold einDensity EinUpF
  rw [hi]
  change (∑ a, ∑ d, (∑ c, ∑ e, b.inv a c * EinF (chart g) x c e * b.inv e d) * b.mat a d) * _ = _
  rw [raised_contraction b (EinF (chart g) x)]
  congr 1
  calc
    _ = scalF (chart g) x -
        scalF (chart g) x / 2 * (∑ c, ∑ a, b.inv c a * b.mat c a) := by
      simp only [scalF, EinF, hi, hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring
    _ = _ := by rw [trace_metric]; ring

lemma continuous_metricTest (F : Family m) : Continuous (metricTest F.g) := by
  refine continuous_matrix fun i j => ?_
  simpa only [Function.comp_def,chart_pull,metricTest] using
    (F.reg i j).continuous.comp (coord m).continuous

lemma continuous_metricTrace (F : Family m) :
    Continuous (einDensity F.g (metricTest F.g)) := by
  have he : einDensity F.g (metricTest F.g) =
      (fun x => ∑ P : FI m, metricTest F.g x P.1 P.2 * einstein F.g P x) ∘ (coord m).symm := by
    funext y
    rw [Function.comp_apply, einstein_sum F.g _ (F.g _).symm,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  refine Continuous.comp (continuous_finsetSum _ fun P _ =>
    Continuous.mul ?_ (smooth_einstein F.reg P).continuous) (coord m).symm.continuous
  exact (continuous_metricTest F).matrix_elem P.1 P.2

namespace OpenChart
variable {S : OpenChart m p} {μ : Measure (Xs m)}

lemma scalar_of_stress (hp : 3 < p) (hn : ∀ᵐ z ∂μ, z.1 ∈ S.dom ∧
    qb_g (S.g z.1) (cv (z.2 : Rm m)) = 0)
    (h : ∀ v : Rm m → Mat m, Continuous v → HasCompactSupport v →
      (∀ x, IsSymmM (v x)) → tsupport v ⊆ S.dom →
      (∫ y, einDensity S.g v y) = ∫ z, stressDensity S.g v z ∂μ)
    {x : Rm m} (hx : x ∈ S.dom) : scalF (chart S.g) (coord m x) = 0 := by
  obtain ⟨U,hu,ho,hi,F,-,hf,-⟩ := S.local_family hp hx
  let V := (coord m).symm ⁻¹' U
  have hV : IsOpen V := ho.preimage (coord m).symm.continuous
  have hv : coord m x ∈ V := by
    simp only [V,Set.mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    exact mem_of_mem_nhds hu
  let f := einDensity F.g (metricTest F.g)
  have hc : Continuous f := continuous_metricTrace F
  have hz : ∀ᵐ y ∂volume, y ∈ V → f y = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.continuousOn.locallyIntegrableOn hV.measurableSet)
    intro φ hφ hk ht
    let w := φ ∘ coord m
    let v : Rm m → Mat m := w • metricTest F.g
    have h₁ : Continuous v := (hφ.continuous.comp (coord m).continuous).smul
      (continuous_metricTest F)
    have h₂ : HasCompactSupport v :=
      (hk.comp_homeomorph (coord m).toHomeomorph).smul_right
    have h₃ : ∀ y, IsSymmM (v y) := by
      intro y i j
      change w y * (F.g y).mat i j = w y * (F.g y).mat j i
      rw [(F.g y).symm i j]
    have h₄ : tsupport v ⊆ U := by
      refine (tsupport_smul_subset_left w (metricTest F.g)).trans ?_
      intro y hy
      have h' := ht (tsupport_comp_subset_preimage φ (coord m).continuous hy)
      simpa only [V,Set.mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using h'
    have he := h v h₁ h₂ h₃ (h₄.trans hi)
    rw [← einDensity_eq ho hf h₄, ← stressDensity_eq hf h₄] at he
    calc
      _ = ∫ y, einDensity F.g v y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        rw [einDensity_smul]
        simp only [w, Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,smul_eq_mul,f]
      _ = _ := he
      _ = ∫ _z, (0:ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hn] with z hz
        by_cases ht : z.1 ∈ U
        · rw [stressDensity_smul, stressDensity, dqMetric_g, metricTest,
            metric_contr, neg_neg, hf ht]
          exact mul_eq_zero_of_right _ hz.2
        · exact stressDensity_zero _ (image_eq_zero_of_notMem_tsupport (mt (@h₄ z.1) ht))
      _ = 0 := integral_zero _ _
  have he : EqOn f (fun _ => 0) V :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hV.measurableSet).mpr hz) hV
      hc.continuousOn continuousOn_const
  have hz' := he hv
  change einDensity F.g (metricTest F.g) (coord m x) = 0 at hz'
  rw [trace_einDensity] at hz'
  have hj : 0 < jF (chart F.g) (coord m x) :=
    Real.sqrt_pos.mpr (abs_pos.mpr (chart_det _ _))
  have hm : (4 : ℝ) ≤ m := by exact_mod_cast S.dim
  have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hj.ne')).resolve_left
    (by linarith : 1 - (m:ℝ)/2 ≠ 0)
  have heq := chart_eq_near (x := coord m x) ho hf hv
  unfold scalF GF at hs ⊢
  rw [heq.eq_of_nhds, ric_eq_of_eq_near heq] at hs
  exact hs

end OpenChart

end VacuumTransport.Microlocal.VacuumSequence
