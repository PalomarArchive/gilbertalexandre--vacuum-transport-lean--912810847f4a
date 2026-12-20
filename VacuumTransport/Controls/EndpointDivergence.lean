module

public import VacuumTransport.Controls.EndpointPhysical
public import VacuumTransport.Controls.EndpointLowpass

/-!
# Endpoint failure for the flat sequence

The low-pass maximal operator sends the decaying diagonal perturbations
to a sequence with diverging essential suprema.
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

open Mixed

variable [NeZero m] {B : ℝ} {a : Fin m}

def component (B : ℝ) (a : Fin m) (k : ℕ) :=
  diagonal (displacement m (scale B k)) a

def maximal (a : Fin m) (w : 𝓢(E,ℂ)) : ℝ≥0∞ :=
  essSup (lowSup (rieszSym a) w) volume

namespace Bounds

lemma diagonal_metric (h : Bounds m B) (ha : a ≠ 0) (k : ℕ) (x : E) :
    component B a k x = (((h.sequence a k x).mat a a - bmat a a : ℝ) : ℂ) := by
  rw [component,diagonal_apply,sequence,metric_diagonal ha]

lemma input_bound (h : Bounds m B) (ha : a ≠ 0) (k : ℕ) :
    eLpNorm (⇑(component B a k)) ⊤ volume ≤ ENNReal.ofReal (10 * B * scale B k) := by
  rw [eLpNorm_exponent_top (component B a k).continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
  rw [h.diagonal_metric ha,Complex.norm_real,Real.norm_eq_abs]
  exact h.metric_component (h.scale_pos k) (h.scaled_small k) ha x a a

lemma input_decay (h : Bounds m B) (ha : a ≠ 0) :
    Tendsto (fun k => eLpNorm (⇑(component B a k)) ⊤ volume) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) (h.input_bound ha)
  simpa using ENNReal.tendsto_ofReal ((scale_limit B).const_mul (10 * B))

lemma maximal_lower (h : Bounds m B) (a : Fin m) (k : ℕ) :
    ENNReal.ofReal ((coefficient a / 2) * ((scale B k)^2)⁻¹) ≤
      maximal a (component B a k) :=
  low_growth a (h.scale_pos k) ((h.scale_le k).trans h.threshold_le)

theorem divergence (h : Bounds m B) (a : Fin m) :
    Tendsto (fun k => maximal a (component B a k)) atTop (𝓝 ⊤) := by
  have ht : Tendsto (fun k => (scale B k)^2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (scale_limit B).pow 2,
      Eventually.of_forall fun k => pow_pos (h.scale_pos k) _⟩
  exact tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp
    ((tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop (half_pos (coefficient_pos a))))
    (Eventually.of_forall (h.maximal_lower a))

theorem failure (h : Bounds m B) (ha : a ≠ 0) :
    ¬ ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
      maximal a (component B a k) ≤ L * eLpNorm (⇑(component B a k)) ⊤ volume := by
  rintro ⟨L,hL,hle⟩
  apply hL
  apply top_unique
  refine le_of_tendsto (h.divergence a) ?_
  filter_upwards [(h.input_decay ha).eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))] with k hk
  exact (hle k).trans (mul_le_of_le_one_right bot_le hk.le)

end Bounds

end VacuumTransport.Endpoint
