module

public import VacuumTransport.Controls.EndpointM18

/-!
# The common Dini condition fails for this example

The same perturbations have uniformly integrable cubic energy densities,
but even at the origin their diagonal entries have no common Dini bound.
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

lemma core_slope (ε : ℝ) (a : Fin m) {x : E} (hx : ‖x‖ < 1) :
    D a (displacement m ε) x = ε * (x a / core ε x) := by
  have he : (displacement m ε).fn =ᶠ[𝓝 x] fun y => ε * core ε y := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    simp only [displacement_formula,cutoff,cutoffR_one (norm_nonneg _) hy.le,one_mul]
  have hg : D a (core ε) x = x a / core ε x :=
    (eq_div_iff (core_pos ε x).ne').mpr ((mul_comm _ _).trans (core_partial _ _ _))
  rw [← hg,D,he.fderiv_eq,fderiv_const_mul ((core_smooth ε).differentiable (by simp) x),
    smul_apply,smul_eq_mul]
  rfl

lemma core_slope_axis (ε : ℝ) (a : Fin m) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    D a (displacement m ε) (r • ev a) = ε * (r / radius ε r) := by
  have hn : ‖r • ev a‖ = r := by
    rw [norm_smul,unit_ev,mul_one,Real.norm_of_nonneg hr.1.le]
  rw [core_slope ε _ (hn.trans_lt hr.2),PiLp.smul_apply,ev_apply,axis,ite_eq_left rfl,
    smul_eq_mul,mul_one,core,hn]

variable [NeZero m] {a : Fin m} {ε : ℝ}

lemma metric_oscillation (hε : 0 < ε) (hs : Small (displacement m ε))
    (ha : a ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ε * (r + δ ε)⁻¹ ≤
      |(metric a (displacement m ε) hs (r • ev a)).mat a a -
        (metric a (displacement m ε) hs 0).mat a a| / r := by
  have he : (metric a (displacement m ε) hs 0).mat a a = bmat a a := by
    apply sub_eq_zero.mp
    rw [metric_diagonal ha,core_slope ε a (by simp)]
    simp
  rw [he,metric_diagonal ha,core_slope_axis ε _ hr,le_div_iff₀ hr.1]
  have ht := hr.1
  have h : 0 ≤ ε * (r / radius ε r) :=
    mul_nonneg hε.le (div_nonneg ht.le (radius_pos _ _).le)
  refine le_trans ?_ (le_abs_self _)
  calc
    _ = ε * (r / (r + δ ε)) := by ring
    _ ≤ ε * (r / radius ε r) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht.le (radius_pos _ _)
        (radius_le _ ht.le)) hε.le
    _ ≤ _ := by linarith [sq_nonneg (ε * (r / radius ε r))]

lemma dini_lower (hε : 0 < ε) (hs : Small (displacement m ε)) (ha : a ≠ 0)
    {ρ : ℝ → ℝ} (hi : IntegrableOn (fun r => ρ r / r) (Ioo (0:ℝ) 1))
    (hw : ∀ x : E, ‖x‖ < 1 →
      |(metric a (displacement m ε) hs x).mat a a -
        (metric a (displacement m ε) hs 0).mat a a| ≤ ρ ‖x‖) :
    (ε ^ 2)⁻¹ ≤ ∫ r in Ioo (0:ℝ) 1, ρ r / r := by
  have hδ := δ_pos ε
  have h : ∀ r ∈ Ioo (0:ℝ) 1, ε * (r + δ ε)⁻¹ ≤ ρ r / r := by
    intro r hr
    have hn : ‖r • ev a‖ = r := by
      rw [norm_smul,unit_ev,mul_one,Real.norm_of_nonneg hr.1.le]
    have hρ := hw _ (hn.trans_lt hr.2)
    rw [hn] at hρ
    exact (metric_oscillation hε hs ha hr).trans (div_le_div_of_nonneg_right hρ hr.1.le)
  refine le_trans ?_ (setIntegral_mono_on
    (((resolvent_integrable hδ).mono_set Ioo_subset_Ioc_self).const_mul ε)
    hi measurableSet_Ioo h)
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,resolvent_integral hδ,
    show Real.log (δ ε) = -(ε^3)⁻¹ from Real.log_exp _]
  rw [show (ε^2)⁻¹ = ε * (ε^3)⁻¹ by field_simp]
  have hlog := Real.log_nonneg (show 1 ≤ 1 + δ ε by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

theorem Bounds.not_dini {B : ℝ} (h : Bounds m B) (ha : a ≠ 0) :
    ¬ ∃ ρ : ℝ → ℝ, IntegrableOn (fun r => ρ r / r) (Ioo (0:ℝ) 1) ∧
      ∀ k (x : E), ‖x‖ < 1 →
        |(h.sequence a k x).mat a a - (h.sequence a k 0).mat a a| ≤ ρ ‖x‖ := by
  rintro ⟨ρ,hi,hw⟩
  have ht : Tendsto (fun k => (scale B k)^2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (scale_limit B).pow 2,
      Eventually.of_forall fun k => pow_pos (h.scale_pos k) _⟩
  obtain ⟨k,hk⟩ := ((tendsto_inv_nhdsGT_zero.comp ht).eventually
    (eventually_gt_atTop (∫ r in Ioo (0:ℝ) 1, ρ r / r))).exists
  exact hk.not_ge (dini_lower (h.scale_pos k) (h.scaled_small k) ha hi (hw k))

end VacuumTransport.Endpoint
