module

public import VacuumTransport.VacuumSequence.CommutatorTriple

/-!
# One derivative gained by the Taylor remainder

A weighted Fourier moment of the fixed coefficient and two applications
of Plancherel bound the integrated remainder by the product of the two
undifferentiated L² norms. No differentiability of the symbol at zero
is required.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


lemma l2_product {f g : Rm m → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ ξ, ‖f ξ‖ * ‖g ξ‖) ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have he : (∫ ξ, ‖f ξ‖ * ‖g ξ‖) = inner ℝ (hf.norm.toLp _) (hg.norm.toLp _) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hx hy
    simp only [hx, hy, Real.inner_apply]
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable]

lemma fourier_l2_pair (u v : Cut m) (η : Rm m) :
    Integrable (fun ξ => ‖𝓕 v.sch ξ‖ * ‖𝓕 u.sch (-(η+ξ))‖) ∧
    (∫ ξ, ‖𝓕 v.sch ξ‖ * ‖𝓕 u.sch (-(η+ξ))‖) ≤
      ‖v.sch.toLp 2 (volume : Measure (Rm m))‖ * ‖u.sch.toLp 2 (volume : Measure (Rm m))‖ := by
  have hp : MeasurePreserving (fun ξ => -(η+ξ)) :=
    (Measure.measurePreserving_neg volume).comp (measurePreserving_add_left volume η)
  have hf := (𝓕 v.sch).memLp 2 (volume : Measure (Rm m))
  have hg := (𝓕 u.sch).memLp 2 (volume : Measure (Rm m))
  refine ⟨hf.norm.integrable_mul (hg.comp_measurePreserving hp).norm, ?_⟩
  have h := l2_product hf (hg.comp_measurePreserving hp)
  rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp, ← SchwartzMap.norm_toLp,
    ← SchwartzMap.norm_toLp, ← FTL_toLp, ← FTL_toLp, norm_FTL, norm_FTL] at h
  exact h

lemma norm_fourier_diff [NeZero m] (v : Cut m) (j : Fin m) (ξ : Rm m) :
    ‖𝓕 (v.diff j).sch ξ‖ ≤
      ‖2 * (Real.pi : ℂ) * Complex.I‖ * ‖ξ‖ * ‖𝓕 v.sch ξ‖ := by
  rw [Cut.diff_sch]
  change ‖𝓕 (dS v.sch j) ξ‖ ≤ _
  rw [fourier_dS, norm_mul, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (PiLp.norm_apply_le _ _) (norm_nonneg _)) (norm_nonneg _)


namespace Angular

variable [NeZero m] (a : Angular m)

lemma density_weight (c : Cut m) :
    ∃ w : Rm m → ℝ, Integrable w ∧ (∀ η, 0 ≤ w η) ∧
      ∀ u v : Cut m, ∀ j : Fin m, ∀ η ξ,
        ‖a.errDensity c u (v.diff j) (η,ξ)‖ ≤
          w η * (‖𝓕 v.sch ξ‖ * ‖𝓕 u.sch (-(η+ξ))‖) := by
  obtain ⟨C,hC,h⟩ := a.errSymbol_bound
  let K := ‖2 * (Real.pi : ℂ) * Complex.I‖
  have hK : 0 ≤ K := norm_nonneg _
  refine ⟨fun η => K * C * (‖η‖ ^ 2 * ‖𝓕 c.sch η‖),
    ((𝓕 c.sch).integrable_pow_mul volume 2).const_mul _,
    fun _ => by positivity, fun u v j η ξ => ?_⟩
  simp only [a.errDensity_eq, triple, norm_mul]
  calc
    _ ≤ ‖a.errSymbol η ξ‖ *
        (‖𝓕 c.sch η‖ * (K * ‖ξ‖ * ‖𝓕 v.sch ξ‖) * ‖𝓕 u.sch (-(η+ξ))‖) := by
          gcongr
          exact norm_fourier_diff v j ξ
    _ = ‖a.errSymbol η ξ‖ * ‖ξ‖ *
        (K * ‖𝓕 c.sch η‖ * (‖𝓕 v.sch ξ‖ * ‖𝓕 u.sch (-(η+ξ))‖)) := by ring
    _ ≤ C * ‖η‖ ^ 2 * (K * ‖𝓕 c.sch η‖ *
        (‖𝓕 v.sch ξ‖ * ‖𝓕 u.sch (-(η+ξ))‖)) :=
          mul_le_mul_of_nonneg_right (h η ξ) (by positivity)
    _ = _ := by ring

theorem resid_bound (c : Cut m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Cut m, ∀ j : Fin m,
      |∫ x, u x * a.resid c (v.diff j) x| ≤
        C * (‖v.sch.toLp 2 (volume : Measure (Rm m))‖ *
          ‖u.sch.toLp 2 (volume : Measure (Rm m))‖) := by
  obtain ⟨w,hw,hw0,h⟩ := a.density_weight c
  refine ⟨∫ η, w η, integral_nonneg hw0, fun u v j => ?_⟩
  rw [a.resid_fourier]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hprod := integral_prod _ (a.int_err c u (v.diff j))
  refine (le_of_eq (congrArg norm hprod)).trans ?_
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall fun η => ?_)
  obtain ⟨hi,hb⟩ := fourier_l2_pair u v η
  refine (norm_integral_le_of_norm_le (hi.const_mul (w η))
    (Eventually.of_forall (h u v j η))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (hw0 η)

end Angular

end VacuumTransport.Microlocal.VacuumSequence
