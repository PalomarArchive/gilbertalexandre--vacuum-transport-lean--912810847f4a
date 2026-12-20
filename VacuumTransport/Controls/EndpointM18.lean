module

public import VacuumTransport.Controls.EndpointSystemBounds
public import VacuumTransport.Controls.EndpointUniform

/-!
# The exact endpoint failure on the vacuum system

Both finite-exponent conclusions of (M18) hold on this mixed system.
Nevertheless the L∞ norm of the very same low-pass maximal function
diverges for every choice of the dyadic gap.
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
local notation "J" => (Fin m × FI m)

def lowWave (a : Fin m) (K : ℤ) (w : 𝓢(E,ℂ)) (x : E) :=
  ⨆ k : ℤ, ‖angularLow (rieszSym a) (k-K) w x‖ₑ

lemma lowWave_gap (a : Fin m) (K : ℤ) (w : 𝓢(E,ℂ)) :
    lowWave a K w = lowSup (rieszSym a) w := by
  ext x
  unfold lowWave lowSup
  exact le_antisymm (iSup_le fun k => le_iSup (fun j => ‖angularLow (rieszSym a) j w x‖ₑ) (k-K)) (iSup_le fun j => by
    simpa only [add_sub_cancel_right] using
      le_iSup (fun k => ‖angularLow (rieszSym a) (k-K) w x‖ₑ) (j+K))

variable [NeZero m]

lemma lowWave_norm (a : Fin m) (K : ℤ) (w : 𝓢(E,ℂ)) :
    eLpNorm (lowWave a K w) ⊤ volume = maximal a w := by
  rw [lowWave_gap]
  have h : Measurable (lowSup (rieszSym a) w) :=
    Measurable.iSup fun j => (continuous_angularLow (NeZero.pos m)
      (contDiffOn_rieszSym a) (rieszSym_homogeneous a) j _).measurable.eNorm
  rw [eLpNorm_exponent_top h.aestronglyMeasurable]
  rfl

theorem finite_M18 {S : Family m} (H : CompactFlat S) (a : Fin m) {s : ℝ} (hs : 1 < s) :
    (∀ K : ℕ → ℤ, Tendsto
      (fun k => ⨆ P, Lp' s (lowWave a (K k) (H.wave k P))) atTop (𝓝 0)) ∧
    (s ≤ 3 → ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k P, Lp' s
      (gradSup (rieszSym a) (H.wave k P)) ≤ L) := by
  obtain ⟨h₁,h₂⟩ := Mixed.M18 (NeZero.pos m) (contDiffOn_rieszSym a)
    (rieszSym_homogeneous a) H.M9.some hs
  exact ⟨fun _ => by simpa only [lowWave_gap] using h₁,h₂⟩

namespace Bounds

variable {B : ℝ} {a : Fin m}

lemma mixed_wave (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) (k : ℕ) :
    (h.compactFlat ha hm).wave k (a,a) = component B a k := by
  ext1 x
  rw [CompactFlat.wave_apply,h.diagonal_metric ha]
  rfl

theorem M18_divergent (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) (K : ℕ → ℤ) :
    Tendsto (fun k => eLpNorm
      (lowWave a (K k) ((h.compactFlat ha hm).wave k (a,a))) ⊤ volume) atTop (𝓝 ⊤) := by
  simp_rw [lowWave_norm,h.mixed_wave ha hm]
  exact h.divergence a

theorem M18_lower (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) (K : ℤ) (k : ℕ) :
    ENNReal.ofReal ((coefficient a / 2) * ((scale B k)^2)⁻¹) ≤ eLpNorm
      (lowWave a K ((h.compactFlat ha hm).wave k (a,a))) ⊤ volume := by
  rw [lowWave_norm,h.mixed_wave ha hm]
  exact h.maximal_lower a k

theorem M18_unbounded (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) (K : ℕ → ℤ) :
    ¬ ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
      eLpNorm (lowWave a (K k) ((h.compactFlat ha hm).wave k (a,a))) ⊤ volume ≤
      L * eLpNorm (⇑((h.compactFlat ha hm).wave k (a,a))) ⊤ volume := by
  simp_rw [lowWave_norm,h.mixed_wave ha hm]
  exact h.failure ha

end Bounds

end VacuumTransport.Endpoint
