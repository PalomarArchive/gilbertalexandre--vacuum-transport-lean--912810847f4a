module

public import VacuumTransport.Controls.WavePoint

/-!
# Uniform pointwise bounds for mode expansions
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

/-- Uniform in the frequency and in space. -/
def Uniform (f : ℕ → EuclideanSpace ℝ (Fin m) → ℂ) := ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, ‖f i x‖ ≤ M

namespace Uniform

variable {f g : ℕ → EuclideanSpace ℝ (Fin m) → ℂ}

lemma add (hf : Uniform f) (hg : Uniform g) : Uniform (fun i x => f i x + g i x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨A+B,add_nonneg hA hB, fun i x =>
    (norm_add_le _ _).trans (add_le_add (ha i x) (hb i x))⟩

lemma mul (hf : Uniform f) (hg : Uniform g) : Uniform (fun i x => f i x * g i x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨A*B,mul_nonneg hA hB, fun i x => by
    rw [norm_mul]; exact mul_le_mul (ha i x) (hb i x) (norm_nonneg _) hA⟩

lemma const (z : ℂ) : Uniform (m := m) (fun _ _ => z) := ⟨‖z‖,norm_nonneg _,fun _ _ => le_rfl⟩

lemma const_mul (hf : Uniform f) (z : ℂ) : Uniform (fun i x => z * f i x) := (const z).mul hf

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℕ → EuclideanSpace ℝ (Fin m) → ℂ} (hf : ∀ t, Uniform (f t)) :
    Uniform (fun i x => ∑ t, f t i x) := by
  unfold Uniform at hf
  choose M hM h using hf
  exact ⟨∑ t, M t,Finset.sum_nonneg fun t _ => hM t, fun i x =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => h t i x)⟩

lemma schwartz (χ : S) : Uniform (fun _ => χ) := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 χ,apply_nonneg _ _,fun _ x => ?_⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 χ x

lemma modulation (T : Carrier m) : Uniform (fun i x => ewave (T.p i) x) :=
  ⟨1,zero_le_one,fun _ _ => (norm_ewave _ _).le⟩

lemma inverse (T : Carrier m) : Uniform (m := m) (fun i _ => (T.r i:ℂ)⁻¹) := by
  refine ⟨1,zero_le_one,fun i _ => ?_⟩
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (T.positive i)]
  exact inv_le_one_of_one_le₀ (T.lower i)

lemma velocity (T : Carrier m) (a : Fin m) :
    Uniform (m := m) (fun i _ => (T.r i:ℂ)⁻¹ * (T.p i a:ℂ)) := by
  obtain ⟨M,hM⟩ := T.along.norm.bddAbove_range
  have hb (i) : ‖(T.r i)⁻¹ • T.p i‖ ≤ M := hM (mem_range_self i)
  refine ⟨M,(norm_nonneg _).trans (hb 0),fun i _ => ?_⟩
  dsimp only
  rw [← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.norm_real]
  exact (PiLp.norm_apply_le ((T.r i)⁻¹ • T.p i) a).trans (hb i)

end Uniform

end Beats

end VacuumTransport
