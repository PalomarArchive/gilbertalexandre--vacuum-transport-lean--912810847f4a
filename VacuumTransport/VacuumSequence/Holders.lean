module

public import VacuumTransport.VacuumSequence.Angular
public import VacuumTransport.VacuumSequence.CubicSkew

/-!
# Uniform and vanishing Lᵖ estimates

Uniform bounds and strong convergence are carried in the extended
norm. Finiteness is tracked before passing to real-valued integrals.
The exponents in the cubic terms are 3, 3, 3 or 3 and 3/2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

abbrev p3 : ℝ≥0∞ := 3
abbrev p6 : ℝ≥0∞ := 6
abbrev dual3 := ENNReal.ofReal (3 / 2)

def LBound (p : ℝ≥0∞) (f : ℕ → Rm m → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ k, eLpNorm (f k) p volume ≤ C

structure LNull (p : ℝ≥0∞) (f : ℕ → Rm m → ℝ) : Prop where
  bound : LBound p f
  zero : Tendsto (fun k => eLpNorm (f k) p volume) atTop (𝓝 0)

variable {f g : ℕ → Rm m → ℝ} {p q r : ℝ≥0∞}

scoped instance holder_three : ENNReal.HolderTriple p3 p3 dual3 := by
  simpa [p3,dual3] using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)

scoped instance holder_three_dual : ENNReal.HolderTriple p3 dual3 1 := by
  simpa [p3,dual3] using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num)

scoped instance holder_dual_three : ENNReal.HolderTriple dual3 p3 1 := by
  simpa [p3,dual3] using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1) (by norm_num)

namespace LBound

lemma mem (hf : LBound p f) (k : ℕ) : MemLp (f k) p volume := by
  obtain ⟨_,hC,h⟩ := hf
  exact (h k).trans_lt (lt_top_iff_ne_top.mpr hC)

lemma integral (hf : LBound 1 f) (k : ℕ) : Integrable (f k) :=
  memLp_one_iff_integrable.mp (hf.mem k)

lemma congr (hf : LBound p f) (h : ∀ k x, f k x = g k x) : LBound p g :=
  funext (fun k => funext (h k)) ▸ hf

lemma cut (χ : Cut m) (p : ℝ≥0∞) : LBound p fun _ => χ.fn :=
  ⟨_, (χ.smooth.continuous.memLp_of_hasCompactSupport χ.compact (p := p)
    (μ := volume)).eLpNorm_lt_top.ne, fun _ => le_rfl⟩

lemma fixed {u : Rm m → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) (p : ℝ≥0∞) :
    LBound p fun _ => u :=
  ⟨_, (hu.memLp_of_hasCompactSupport hc (p := p) (μ := volume)).eLpNorm_lt_top.ne, fun _ => le_rfl⟩

lemma const (c : ℝ) : LBound ∞ (fun (_ : ℕ) (_ : Rm m) => c) := by
  refine ⟨ENNReal.ofReal ‖c‖, ENNReal.ofReal_ne_top, fun k => ?_⟩
  rw [eLpNorm_exponent_top aestronglyMeasurable_const]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ => le_rfl)

lemma add (hf : LBound p f) (hg : LBound p g) (hp : 1 ≤ p := by norm_num [p3,p6,dual3,ENNReal.one_le_ofReal]) :
    LBound p (fun k x => f k x + g k x) := by
  obtain ⟨M,hM,h⟩ := hf
  obtain ⟨N,hN,h'⟩ := hg
  exact ⟨M+N, ENNReal.add_ne_top.mpr ⟨hM,hN⟩, fun k =>
    (eLpNorm_add_le (f := f k) (g := g k) hp).trans (add_le_add (h k) (h' k))⟩

lemma sub (hf : LBound p f) (hg : LBound p g) (hp : 1 ≤ p := by norm_num [p3,p6,dual3,ENNReal.one_le_ofReal]) :
    LBound p (fun k x => f k x - g k x) := by
  obtain ⟨M,hM,h⟩ := hf
  obtain ⟨N,hN,h'⟩ := hg
  exact ⟨M+N, ENNReal.add_ne_top.mpr ⟨hM,hN⟩, fun k =>
    (eLpNorm_sub_le (f := f k) (g := g k) hp).trans (add_le_add (h k) (h' k))⟩

lemma mul [ENNReal.HolderTriple p q r] (hf : LBound p f) (hg : LBound q g) (hr : 0 < r := by norm_num [p3,p6,dual3]) :
    LBound r (fun k x => f k x * g k x) := by
  obtain ⟨M,hM,h⟩ := hf
  obtain ⟨N,hN,h'⟩ := hg
  exact ⟨M*N, ENNReal.mul_ne_top hM hN, fun k =>
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f k) (f := g k) hr).trans
      (mul_le_mul' (h k) (h' k))⟩

end LBound

namespace LNull

lemma congr (hf : LNull p f) (h : ∀ k x, f k x = g k x) : LNull p g :=
  funext (fun k => funext (h k)) ▸ hf

lemma integral (hf : LNull 1 f) : Tendsto (fun k => ∫ x, f k x) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf.zero
  rw [ENNReal.toReal_zero] at ht
  refine squeeze_zero_norm (fun k => ?_) ht
  simp only [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm
    (hf.bound.mem k).aestronglyMeasurable, ← ofReal_norm]
  exact norm_integral_le_lintegral_norm _

lemma add (hf : LNull p f) (hg : LNull p g) (hp : 1 ≤ p := by norm_num [p3,p6,dual3,ENNReal.one_le_ofReal]) :
    LNull p (fun k x => f k x + g k x) := by
  refine ⟨hf.bound.add hg.bound hp, ?_⟩
  have ht := hf.zero.add hg.zero
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun k => eLpNorm_add_le (f := f k) (g := g k) hp)

lemma sub (hf : LNull p f) (hg : LNull p g) (hp : 1 ≤ p := by norm_num [p3,p6,dual3,ENNReal.one_le_ofReal]) :
    LNull p (fun k x => f k x - g k x) := by
  refine ⟨hf.bound.sub hg.bound hp, ?_⟩
  have ht := hf.zero.add hg.zero
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun k => eLpNorm_sub_le (f := f k) (g := g k) hp)

lemma mul [ENNReal.HolderTriple p q r] (hf : LNull p f) (hg : LBound q g) (hr : 0 < r := by norm_num [p3,p6,dual3]) :
    LNull r (fun k x => f k x * g k x) := by
  refine ⟨hf.bound.mul hg hr, ?_⟩
  obtain ⟨C,hC,h⟩ := hg
  have ht := ENNReal.Tendsto.mul hf.zero (Or.inr hC) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  exact fun k => (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f k) (f := g k) hr).trans
    (mul_le_mul_of_nonneg_left (h k) bot_le)

end LNull

lemma LBound.mul_null [ENNReal.HolderTriple p q r] (hf : LBound p f) (hg : LNull q g)
    (hr : 0 < r := by norm_num [p3,p6,dual3]) : LNull r (fun k x => f k x * g k x) := by
  refine ⟨hf.mul hg.bound hr, ?_⟩
  obtain ⟨C,hC,h⟩ := hf
  have ht := ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
    hg.zero (Or.inr hC)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  exact fun k => (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f k) (f := g k) hr).trans
    (mul_le_mul_of_nonneg_right (h k) bot_le)

lemma LBound.sum {ι : Type*} [Fintype ι] {u : ι → ℕ → Rm m → ℝ}
    (h : ∀ i, LBound p (u i)) (hp : 1 ≤ p := by norm_num [p3,p6,dual3,ENNReal.one_le_ofReal]) :
    LBound p (fun k x => ∑ i, u i k x) := by
  choose C hC h using h
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.mpr fun i _ => hC i, fun k => ?_⟩
  change eLpNorm (fun x => ∑ i, u i k x) p volume ≤ _
  rw [show (fun x => ∑ i, u i k x) = ∑ i, u i k by ext x; simp]
  exact (eLpNorm_sum_le (f := fun i => u i k) hp).trans (sum_le_sum fun i _ => h i k)

lemma LNull.sum {ι : Type*} [Fintype ι] {u : ι → ℕ → Rm m → ℝ}
    (h : ∀ i, LNull p (u i)) (hp : 1 ≤ p := by norm_num [p3,p6,dual3,ENNReal.one_le_ofReal]) :
    LNull p (fun k x => ∑ i, u i k x) := by
  refine ⟨LBound.sum (fun i => (h i).bound) hp, ?_⟩
  have ht := tendsto_finsetSum (s := univ) fun i _ => (h i).zero
  rw [sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) fun k => ?_
  rw [show (fun x => ∑ i, u i k x) = ∑ i, u i k by ext x; simp]
  exact eLpNorm_sum_le (f := fun i => u i k) hp

lemma LBound.by_estimate (hf : LBound p f) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ k, eLpNorm (g k) q volume ≤ C * eLpNorm (f k) p volume) :
    LBound q g := by
  obtain ⟨M,hM,hf⟩ := hf
  exact ⟨C*M, ENNReal.mul_ne_top hC hM, fun k => (h k).trans
    (mul_le_mul_of_nonneg_left (hf k) bot_le)⟩

lemma LNull.by_estimate (hf : LNull p f) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ k, eLpNorm (g k) q volume ≤ C * eLpNorm (f k) p volume) :
    LNull q g := by
  refine ⟨hf.bound.by_estimate hC h, ?_⟩
  have ht := ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
    hf.zero (Or.inr hC)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) h

end VacuumTransport.Microlocal.VacuumSequence
