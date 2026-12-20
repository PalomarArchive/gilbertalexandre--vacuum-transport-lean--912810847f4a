module

public import VacuumTransport.Controls.WaveEnvelope
public import VacuumTransport.HarmonicAnalysis.LambdaL3

/-!
# Cubic bounds from a translated integrable and square integrable envelope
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

variable {F : ℕ → EuclideanSpace ℝ (Fin m) → ℂ} {p : ℕ → EuclideanSpace ℝ (Fin m)}
  {G : EuclideanSpace ℝ (Fin m) → ℝ}
  (hf : ∀ i, FourierData (F i)) (hg : Envelope G)
  (hb : ∀ i x, ‖F i (x+p i)‖ ≤ G x)

include hf hg hb

omit hg in
lemma fourierBound (i : ℕ) :
    eLpNorm (𝓕⁻ (F i)) 3 volume ≤
      (ENNReal.ofReal (∫ x, ‖F i (x+p i)‖) * eLpNorm G 2 volume ^ 2) ^ (1/3:ℝ) := by
  rw [integral_add_right_eq_self (fun x => ‖F i x‖)]
  have hi (x : E) : ‖𝓕⁻ (F i) x‖ ≤ ∫ ξ, ‖F i ξ‖ := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hx := (hf i).square
  have hx' : MemLp (𝓕⁻ (F i)) 2 volume :=
    (Lp.memLp _).ae_eq (FTiL_eq_fourierInv_of_ae hx.coeFn_toLp (hf i).integrable)
  refine (eLpNorm_three_of_two_bound hx'.aestronglyMeasurable hi).trans ?_
  gcongr
  rw [← eLpNorm_congr_ae (FTiL_eq_fourierInv_of_ae hx.coeFn_toLp (hf i).integrable),
    ← Lp.eNorm_def,← ofReal_norm,norm_FTiL,ofReal_norm,Lp.eNorm_def,
    eLpNorm_congr_ae hx.coeFn_toLp,
    ← eLpNorm_comp_measurePreserving hx.aestronglyMeasurable
      (measurePreserving_add_right volume (p i))]
  exact eLpNorm_mono_real ((hf i).measurable.comp (measurable_id.add_const (p i))).aestronglyMeasurable (hb i)

lemma three_limit (ht : ∀ x, Tendsto (fun i => F i (x+p i)) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (𝓕⁻ (F i)) 3 volume) atTop (𝓝 0) := by
  have he : Tendsto (fun i => ∫ x, ‖F i (x+p i)‖) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence (F := fun i x => ‖F i (x+p i)‖)
      (f := fun _ => (0:ℝ)) G
      (fun i => (((hf i).measurable.comp (measurable_id.add_const (p i))).norm.aestronglyMeasurable))
      hg.integrable (fun i => ae_of_all _ fun x => by simpa using hb i x)
      (ae_of_all _ fun x => by simpa using (ht x).norm))
  have hd := (ENNReal.continuous_rpow_const (y := (1/3:ℝ))).tendsto _ |>.comp
    (ENNReal.Tendsto.mul_const (b := eLpNorm G 2 volume ^ 2) (ENNReal.tendsto_ofReal he)
      (Or.inr (ENNReal.pow_lt_top hg.square.eLpNorm_lt_top).ne))
  simp only [Function.comp_def,ENNReal.ofReal_zero,zero_mul,
    ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/3)] at hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => zero_le) (fourierBound hf hb)

theorem field_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖(hf i).field‖ ≤ B := by
  let b := (ENNReal.ofReal (∫ x, G x) * eLpNorm G 2 volume ^ 2) ^ (1/3:ℝ)
  have hbt : b ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top hg.square.eLpNorm_lt_top).ne)).ne
  refine ⟨b.toReal, ENNReal.toReal_nonneg, fun i => ?_⟩
  rw [← toReal_eNorm]
  apply ENNReal.toReal_mono hbt
  rw [Lp.eNorm_def,eLpNorm_congr_ae (hf i).coe_field]
  refine (fourierBound hf hb i).trans ?_
  unfold b
  have hi : (∫ x, ‖F i (x+p i)‖) ≤ ∫ x, G x :=
    integral_mono ((measurePreserving_add_right volume (p i)).integrable_comp_of_integrable
      (hf i).integrable.norm) hg.integrable (hb i)
  exact ENNReal.rpow_le_rpow (mul_le_mul_left (ENNReal.ofReal_le_ofReal hi) _) (by norm_num)

end Beats

end VacuumTransport
