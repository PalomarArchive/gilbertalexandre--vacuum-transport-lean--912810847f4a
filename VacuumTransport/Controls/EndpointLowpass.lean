module

public import VacuumTransport.Controls.EndpointLogarithm

/-!
# Failure of the endpoint bound in (M18)

The low-pass family converges uniformly. Its essential supremum is finite
for each input, and grows at least as the reciprocal square of the displacement scale.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Mixed

lemma bump_limit (ξ : E) :
    Tendsto (fun j : ℤ => bumpC ((2:ℝ)^(-j) • ξ)) atTop (𝓝 1) := by
  have ht : Tendsto Int.toNat atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b:ℤ)] with j hj using by omega
  apply ((tendsto_bumpC_dil ξ).comp ht).congr'
  filter_upwards [eventually_ge_atTop (0:ℤ)] with j hj
  simp only [Function.comp_apply,Int.toNat_of_nonneg hj]

lemma lowDensity_le (a : Fin m) (U : 𝓢(E, ℂ)) (j : ℤ) (ξ : E) :
    ‖lowDensity (rieszSym a) j U ξ‖ ≤ ‖rieszSym a ξ * 𝓕 (⇑U) ξ‖ := by
  rw [lowDensity,mul_assoc,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_bumpC_le _)

theorem low_uniform (a : Fin m) (U : 𝓢(E, ℂ)) :
    TendstoUniformly (fun j : ℤ => angularLow (rieszSym a) j U)
      (symbolOp (rieszSym a) U) atTop := by
  let F := fun ξ => rieszSym a ξ * 𝓕 (⇑U) ξ
  have hi : Integrable F := riesz_integrable a U
  let G := fun j : ℤ => lowDensity (rieszSym a) j U
  have hg (j : ℤ) : Integrable (G j) :=
    lowDensity_integrable (contDiffOn_rieszSym a) (rieszSym_homogeneous a) j U
  have h : Tendsto (fun j => ∫ ξ, ‖F ξ - G j ξ‖) atTop (𝓝 0) := by
    rw [← integral_zero (α := E) (G := ℝ) (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖F ξ‖ + ‖F ξ‖)
      (Eventually.of_forall fun j => (hi.sub (hg j)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun j => Eventually.of_forall fun ξ =>
        (norm_norm _).trans_le ((norm_sub_le _ _).trans (add_le_add le_rfl (lowDensity_le a U j ξ))))
      (hi.norm.add hi.norm) ?_
    refine Eventually.of_forall fun ξ => ?_
    simpa only [G,lowDensity,mul_assoc,F,one_mul,sub_self,norm_zero] using
      (tendsto_const_nhds (x := F ξ) |>.sub ((bump_limit ξ).mul_const (F ξ))).norm
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj x
  change dist (𝓕⁻ F x) (𝓕⁻ (G j) x) < ε
  rw [dist_eq_norm,Real.fourierInv_eq,Real.fourierInv_eq,
    ← integral_sub (inv_integral hi x) (inv_integral (hg j) x)]
  simp only [← smul_sub]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  simp only [Circle.norm_smul]
  exact hj

lemma continuous_lower_bound {F : E → ℂ} {G : E → ℝ≥0∞}
    (hc : Continuous F) (h : ∀ x, ‖F x‖ₑ ≤ G x) (x : E) :
    ‖F x‖ₑ ≤ essSup G volume := by
  by_contra! hx
  have hn : 0 < volume {y : E | essSup G volume < ‖F y‖ₑ} :=
    volume.measure_pos_of_mem_nhds ((isOpen_lt continuous_const hc.eNorm).mem_nhds hx)
  exact hn.ne' (measure_eq_zero_iff_ae_notMem.mpr (by
    filter_upwards [ENNReal.ae_le_essSup G] with y hy
    exact ((h y).trans hy).not_gt))

lemma center_le_lowSup [NeZero m] (a : Fin m) (U : 𝓢(E, ℂ)) :
    ‖symbolOp (rieszSym a) U 0‖ₑ ≤ essSup (lowSup (rieszSym a) U) volume := by
  refine le_of_tendsto ((low_uniform a U).tendsto_at 0).eNorm (Eventually.of_forall fun j => ?_)
  exact continuous_lower_bound (continuous_angularLow (NeZero.pos m)
    (contDiffOn_rieszSym a) (rieszSym_homogeneous a) j U)
    (fun x => le_iSup (fun k => ‖angularLow (rieszSym a) k U x‖ₑ) j) _

lemma center_growth [NeZero m] (a : Fin m) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1/3) :
    (coefficient a / 2) * (ε^2)⁻¹ ≤
      ‖symbolOp (rieszSym a) (diagonal (displacement m ε) a) 0‖ := by
  have hc : 10 ≤ (ε^3)⁻¹ := by
    have h : ε^3 ≤ (1/3:ℝ)^3 := pow_le_pow_left₀ hε.le hs _
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith
  have hl : (ε^3)⁻¹/2 ≤ radialIntegral ε := by
    linarith [(abs_le.mp (radial_error hε)).1]
  rw [riesz_center,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  convert mul_le_mul_of_nonneg_left hl (mul_pos (coefficient_pos a) hε).le using 1
  field_simp

theorem low_growth [NeZero m] (a : Fin m) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1/3) :
    ENNReal.ofReal ((coefficient a / 2) * (ε^2)⁻¹) ≤
      essSup (lowSup (rieszSym a) (diagonal (displacement m ε) a)) volume := by
  refine (ENNReal.ofReal_le_ofReal (center_growth a hε hs)).trans ?_
  rw [ofReal_norm]
  exact center_le_lowSup a _

theorem low_finite (a : Fin m) (U : 𝓢(E, ℂ)) :
    essSup (lowSup (rieszSym a) U) volume < ⊤ := by
  let M := ∫ ξ, ‖rieszSym a ξ * 𝓕 (⇑U) ξ‖
  refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal M) ?_) ENNReal.ofReal_lt_top
  refine Eventually.of_forall fun x => iSup_le fun j => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (inv_bound _ _).trans ?_
  exact integral_mono
    (lowDensity_integrable (contDiffOn_rieszSym a) (rieszSym_homogeneous a) j U).norm
    (riesz_integrable a U).norm (lowDensity_le a U j)

end VacuumTransport.Endpoint
