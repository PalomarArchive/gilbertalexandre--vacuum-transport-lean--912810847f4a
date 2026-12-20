module

public import VacuumTransport.Controls.WaveCarrier

/-!
# Uniform integrable envelopes after shifting the carriers
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)


structure Envelope (G : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  bdd : ∃ B : ℝ, ∀ x, G x ≤ B
  measurable : Measurable G
  integrable : Integrable G
  decay : Tendsto G (cocompact E) (𝓝 0)

lemma Envelope.square {G : E → ℝ} (h : Envelope G) : MemLp G 2 volume := by
  obtain ⟨B,hB⟩ := h.bdd
  rw [memLp_two_iff_integrable_sq_norm h.measurable.aestronglyMeasurable]
  refine (h.integrable.const_mul B).mono'
    ((h.measurable.norm.pow_const 2).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (h.nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (hB _) (h.nonneg _)

namespace Carrier

variable (T : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))

theorem envelope :
    ∃ G : E → ℝ, Envelope G ∧ ∀ i x, ‖lamDensity (T.wave χ i) (x + T.p i)‖ ≤ G x := by
  obtain ⟨M,hM⟩ := T.along.norm.bddAbove_range
  have hb (i) : ‖(T.r i)⁻¹ • T.p i‖ ≤ M := hM (mem_range_self i)
  have hM₀ := (norm_nonneg _).trans (hb 0)
  let q := (𝓕 χ : S)
  let G := fun x => ‖x‖ * ‖q x‖ + M * ‖q x‖
  refine ⟨G,?_,?_⟩
  · have hc : Continuous G := by unfold G; fun_prop
    have hn (x) : 0 ≤ G x := by unfold G; positivity
    have h (j : ℕ) (x) : ‖x‖ ^ j * ‖q x‖ ≤ SchwartzMap.seminorm ℝ j 0 q := by
      simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ j 0 q x
    refine ⟨hn,⟨SchwartzMap.seminorm ℝ 1 0 q + M * SchwartzMap.seminorm ℝ 0 0 q,?_⟩,
      hc.measurable,?_,?_⟩
    · intro x
      simpa only [pow_one,pow_zero,one_mul] using
        add_le_add (h 1 x) (mul_le_mul_of_nonneg_left (h 0 x) hM₀)
    · simpa only [pow_one] using!
        (q.integrable_pow_mul volume 1).add (q.integrable.norm.const_mul M)
    · have ht : Tendsto (fun x => ‖x‖*‖q x‖) (cocompact E) (𝓝 0) := by
        have h₀ := (tendsto_norm_cocompact_atTop : Tendsto (fun x : E => ‖x‖) (cocompact E) atTop).inv_tendsto_atTop.const_mul
          (SchwartzMap.seminorm ℝ 2 0 q)
        rw [mul_zero] at h₀
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
          (Eventually.of_forall fun x => by positivity) ?_
        filter_upwards [tendsto_norm_cocompact_atTop.eventually
          (eventually_gt_atTop 0)] with x hx
        rw [Pi.inv_apply,← div_eq_mul_inv,le_div_iff₀ hx]
        nlinarith only [h 2 x]
      simpa only [norm_zero,mul_zero,add_zero] using
        ht.add (q.tendsto_cocompact.norm.const_mul M)
  · intro i x
    rw [T.shifted_lam,norm_mul,Complex.norm_real,norm_norm]
    change _ ≤ ‖x‖ * ‖𝓕 χ x‖ + M * ‖𝓕 χ x‖
    rw [← add_mul,smul_add]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ (hb i)))
      (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (T.positive i))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (T.lower i))

end Carrier

end Beats

end VacuumTransport
