module

public import VacuumTransport.Controls.WaveBlowupNorm

/-!
# Small compact real waves with uniformly bounded first derivatives
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport.Beats.First

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
open Microlocal Microlocal.VacuumSequence Principal FlatCubic

local notation "V" => Rm 4
local notation "W" => 𝓢(V, ℂ)

def N (r : ℕ) := 2 * Real.pi * high r

lemma N_ge (r : ℕ) : L r ≤ N r := by
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (low_pos r).le (low_one r)) (by positivity)

lemma N_pos (r : ℕ) : 0 < N r := (L_pos r).trans_le (N_ge r)

lemma N_large : Tendsto N atTop atTop := high_large.const_mul_atTop (by positivity)

lemma separated : Tendsto (fun r => L r / N r) atTop (𝓝 0) := by
  refine low_large.inv_tendsto_atTop.congr fun r => ?_
  simp only [Pi.inv_apply,L,N,high]
  have := low_pos r
  field_simp

variable (χ : Cut 4)

/-- Two physical polarizations and three frequencies, with angular
frequencies `L` and `N` in the Fourier normalization of the library. -/
def realPulse (r : ℕ) (P : FI 4) (x : V) : ℝ :=
  χ x * (Control1.H P.1 P.2 * Real.sin (2 * Real.pi * inner ℝ x (low r • light)) / L r +
    Control1.E P.1 P.2 * (Real.cos (2 * Real.pi * inner ℝ x (high r • fast)) +
      Real.cos (2 * Real.pi * inner ℝ x (beat r))) / N r)

lemma wave_eq (r : ℕ) (P : FI 4) (x : V) :
    waves χ.sch r P x = (realPulse χ r P x : ℂ) := by
  simp [waves,Mode.tensor,Mode.field_point,components,realPulse,Cut.sch_apply,N,L,beat]

lemma wave_small (hχ : ∀ x, χ x ∈ Icc 0 1) (r : ℕ) (P : FI 4) (x : V) :
    ‖waves χ.sch r P x‖ ≤
      (|Control1.H P.1 P.2| + |Control1.E P.1 P.2| * 2) * (L r)⁻¹ := by
  rw [wave_eq,Complex.norm_real,Real.norm_eq_abs,realPulse,abs_mul,abs_of_nonneg (hχ x).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans ((abs_add_le _ _).trans ?_)
  rw [add_mul,abs_div,abs_div,abs_mul,abs_mul,abs_of_pos (L_pos r),abs_of_pos (N_pos r),
    ← div_eq_mul_inv,← div_eq_mul_inv]
  have hc (u v : ℝ) : |Real.cos u + Real.cos v| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one u,Real.abs_cos_le_one v])
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (L_pos r).le)
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hc _ _) (abs_nonneg _))
      (L_pos r) (N_ge r))

lemma derivative_bound (P : FI 4) (a : Fin 4) :
    Uniform (fun r => dS (waves χ.sch r P) a) := by
  simp only [Uniform,waves,Mode.tensor,Mode.field,dS_sum,dS_smul,sum_apply,smul_apply,smul_eq_mul]
  exact Uniform.sum fun i => ((Mode.tone i light fast).bounded_first χ.sch a).const_mul _

lemma derivative_support (r : ℕ) (P : FI 4) (a : Fin 4) :
    Function.support (⇑(dS (waves χ.sch r P) a)) ⊆ tsupport χ.fn :=
  (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (ev a)).trans (wave_support χ r P))

theorem small_norm (hχ : ∀ x, χ x ∈ Icc 0 1) (P : FI 4) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    Tendsto (fun r => eLpNorm (⇑(waves χ.sch r P)) s volume) atTop (𝓝 0) := by
  let d := |Control1.H P.1 P.2| + |Control1.E P.1 P.2| * 2
  have h := ENNReal.tendsto_ofReal
    ((L_large.inv_tendsto_atTop.const_mul d).const_mul (supportFactor χ))
  simp only [mul_zero,Pi.inv_apply,ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun r => norm_bound χ ((subset_tsupport _).trans (wave_support χ r P)) (wave_small χ hχ r P) hs)

theorem bounded_slopes :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r P a x, ‖dS (waves χ.sch r P) a x‖ ≤ M := by
  choose M hm h using fun P a => derivative_bound χ P a
  refine ⟨∑ P, ∑ a, M P a,Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun a _ => hm P a,
    fun r P a x => (h P a r x).trans ?_⟩
  exact (Finset.single_le_sum (f := M P) (fun a _ => hm P a) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun P => ∑ a, M P a)
      (fun P _ => Finset.sum_nonneg fun a _ => hm P a) (Finset.mem_univ P))

theorem gradient_norms :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ r P a, ∀ s : ℝ≥0∞, 1 ≤ s →
      eLpNorm (⇑(dS (waves χ.sch r P) a)) s volume ≤ B := by
  obtain ⟨M,_,h⟩ := bounded_slopes χ
  exact ⟨_,ENNReal.ofReal_ne_top,fun r P a _ hs => norm_bound χ
    (derivative_support χ r P a) (h r P a) hs⟩

end VacuumTransport.Beats.First
end
