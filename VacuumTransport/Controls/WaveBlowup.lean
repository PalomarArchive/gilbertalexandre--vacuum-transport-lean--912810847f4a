module

public import VacuumTransport.Controls.WaveBlowupFields

/-!
# Control 1 with a compact nonnegative envelope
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

def profile : ContDiffBump (0 : V) := ⟨1,2,by norm_num,by norm_num⟩

def cutoff : Cut 4 := ⟨profile,profile.contDiff,profile.hasCompactSupport⟩

lemma cutoff_one {x : V} (hx : ‖x‖ ≤ 1) : cutoff x = 1 :=
  profile.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)

lemma cutoff_zero {x : V} (hx : 2 ≤ ‖x‖) : cutoff x = 0 :=
  profile.zero_of_le_dist (by rwa [dist_zero_right])

lemma cutoff_range (x : V) : cutoff x ∈ Icc 0 1 := ⟨profile.nonneg,profile.le_one⟩

lemma mass_pos (k : ℕ) (hk : k ≠ 0) : 0 < ∫ x, cutoff x ^ k := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
  · exact cutoff.smooth.continuous.pow k
  · refine cutoff.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx he
    exact hx (by simp only [he,zero_pow hk])
  · exact fun x => pow_nonneg (cutoff_range x).1 k
  rw [cutoff_one (by simp : ‖(0 : V)‖ ≤ 1),one_pow]
  exact one_ne_zero

lemma mass_ne (k : ℕ) (hk : k ≠ 0) : (∫ x, cutoff.sch x ^ k) ≠ 0 := by
  simp only [Cut.sch_apply,← Complex.ofReal_pow,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr (mass_pos k hk).ne'

lemma symbol_bound : BoundedFamily (m14 minkowskiMetric test) := by
  have h : (8:ℤ) ≤ 8 := le_rfl
  have hl : BoundedFamily (lowFamily minkowskiMetric test 8) := by
    rw [low_decompose minkowskiMetric test (by decide) 8]
    exact (leading_bounded _ _ _ _).add (err_bounded _ _ h)
  rw [family_decompose minkowskiMetric test 8]
  exact (((regular_bounded _ _ h).add hl).add hl.cycle).add hl.cycle.cycle

def cubicValue : ℂ := (Control1.s:ℂ)^3 / 4 * ∫ x, cutoff.sch x ^ 3

lemma cubicValue_ne : cubicValue ≠ 0 := by
  have hs : Control1.s ≠ 0 := by unfold Control1.s; positivity
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs))
    (by norm_num)) (mass_ne 3 (by decide))

/-- The same real perturbation satisfies the normalized principal equation,
has linearly growing forcing in every norm from one to infinity, and gives a
nonzero limit in the full cubic integral. -/
theorem sharp_control :
    (0 < ∫ x, cutoff x ^ 3) ∧
    (∀ r P x, waves cutoff.sch r P x = (realPulse cutoff r P x : ℂ)) ∧
    (∀ r P, tsupport (⇑(waves cutoff.sch r P)) ⊆ tsupport cutoff.fn) ∧
    (∀ P, Tendsto (fun r => eLpNorm (⇑(waves cutoff.sch r P)) ⊤ volume) atTop (𝓝 0)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ r P a x, ‖dS (waves cutoff.sch r P) a x‖ ≤ M) ∧
    M12Sequence minkowskiMetric (waves cutoff.sch) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop, ∀ s : ℝ≥0∞, 1 ≤ s →
      ENNReal.ofReal (c * L r) ≤ eLpNorm (⇑(actual cutoff.sch r)) s volume ∧
      eLpNorm (⇑(actual cutoff.sch r)) s volume ≤ ENNReal.ofReal (C * L r)) ∧
    (∀ p : ℝ, 3 < p → ∀ D, IsEmpty (Mixed.M9Sequence p (frozen minkowskiMetric) D
      (waves cutoff.sch))) ∧
    cubicValue ≠ 0 ∧
    Tendsto (fun r => Complex.I / 3 * finSum (m14 minkowskiMetric test) (waves cutoff.sch r))
      atTop (𝓝 cubicValue) :=
  ⟨mass_pos 3 (by decide),wave_eq cutoff,wave_support cutoff,
    fun P => small_norm cutoff cutoff_range P le_top,bounded_slopes cutoff,m12 cutoff.sch,
    growth cutoff cutoff_range (mass_ne 2 (by decide)),
    fun _ hp => no_forcing cutoff.sch (mass_ne 3 (by decide)) hp,
    cubicValue_ne,cubic_limit cutoff.sch⟩

end VacuumTransport.Beats.First
end
