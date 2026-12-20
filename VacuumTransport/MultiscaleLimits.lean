module

public import Mathlib

/-!
# Exponents and elementary limits for the dyadic estimates

The actual order of limits for the vacuum sequence is proved in
`VacuumSequence.CubicConvergence`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace VacuumTransport

/-! ### Exponent arithmetic -/

/-- **Hölder exponent threshold** of the band-varying commutator: for `p > 2`,
`p > 3 ↔ p/(p−2) < p`. -/
theorem holder_exponent_threshold {p : ℝ} (hp : 2 < p) : 3 < p ↔ p / (p - 2) < p := by
  have h2 : 0 < p - 2 := by linarith
  rw [div_lt_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- The discarded-ball exponent `3/p − 1` is negative for `p > 3`. -/
theorem bad_exponent_neg {p : ℝ} (hp : 3 < p) : 3 / p - 1 < 0 := by
  have : 3 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  linarith

/-- The reciprocals of the Hölder exponents `(p/(p−3), p/2, p)` of the forcing term sum to one. -/
theorem holder_triple {p : ℝ} (hp : 3 < p) : 1 / (p / (p - 3)) + 1 / (p / 2) + 1 / p = 1 := by
  have h1 : p ≠ 0 := by linarith
  have h2 : p - 3 ≠ 0 := by linarith
  field_simp; ring

/-- The diagonal cap exponent `1 − (m−1)/(q−2)` is positive for `q > m + 1`. -/
theorem cap_exponent_pos {m : ℕ} {q : ℝ} (hq : (m : ℝ) + 1 < q) (hm : 1 ≤ m) :
    0 < 1 - ((m : ℝ) - 1) / (q - 2) := by
  have hq2 : 0 < q - 2 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                             linarith
  have : ((m : ℝ) - 1) / (q - 2) < 1 := by rw [div_lt_one hq2]; linarith
  linarith

/-- Exact model cap-count identity: for `q > 2` and `δ > 0`, multiplying `δ` by the exact power
`(δ ^ (-(m - 1))) ^ (1 / (q - 2))` gives `δ ^ (1 - (m - 1) / (q - 2))`. -/
theorem cap_count {m : ℕ} {q δ : ℝ} (hq : 2 < q) (hδ : 0 < δ) :
    δ * (δ ^ (-((m : ℝ) - 1))) ^ (1 / (q - 2)) = δ ^ (1 - ((m : ℝ) - 1) / (q - 2)) := by
  have hq2 : q - 2 ≠ 0 := (sub_pos.mpr hq).ne'
  rw [← Real.rpow_mul hδ.le]
  rw [show δ * δ ^ (-((m : ℝ) - 1) * (1 / (q - 2)))
      = δ ^ ((1 : ℝ) + -((m : ℝ) - 1) * (1 / (q - 2))) by rw [Real.rpow_add hδ, Real.rpow_one]]
  congr 1; field_simp [hq2]; ring

/-! ### Small helpers -/

lemma tendsto_zero_of_eventually_abs_le {x : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in atTop, |x i| ≤ ε) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with i hi
  rw [Real.dist_eq, sub_zero]; linarith

/-- For `α > 0` and any `C`, there is `δ ∈ (0, 1]` with `|C| δ^α ≤ η`. -/
lemma exists_small_rpow {α : ℝ} (hα : 0 < α) (C η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ |C| * δ ^ α ≤ η := by
  have hc : ContinuousAt (fun δ : ℝ => |C| * δ ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  have h0 : |C| * (0 : ℝ) ^ α = 0 := by simp [Real.zero_rpow hα.ne']
  have ht : Tendsto (fun δ : ℝ => |C| * δ ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto; rw [h0] at this; exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |C| * δ ^ α ≤ η ∧ 0 < δ ∧ δ ≤ 1 := by
    filter_upwards [ht.eventually (ge_mem_nhds hη), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ h1 h2 h3
    exact ⟨h1, Set.mem_Ioi.mp h2, h3.le⟩
  obtain ⟨δ, h1, h2, h3⟩ := hev.exists
  exact ⟨δ, h2, h3, h1⟩

end VacuumTransport

end
