module

public import VacuumTransport.VacuumSequence.GoodTiles

/-!
# From bounded normalized energies to a vanishing sum

If a tile contributes more than a fixed fraction of `1 + energy`, the
sublinear exponent `3 / p` forces its energy to be bounded. Extracting a
limit of its centers reduces the estimate to the good-tile statement.
The mesh is fixed before sending the metric index to infinity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => Rm m
local notation "J" => (Fin m × FI m)


namespace Tile

private lemma energy_if_large {p ε : ℝ} (hp : 3 < p) (hε : 0 < ε)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ E₀ : ℝ≥0∞,
      ENNReal.ofReal ε * (1 + E₀) < C * E₀ ^ (3 / p) → E₀ ≤ L := by
  have hp' : 0 < p := by linarith
  have hq : 0 < 1 - 3 / p := sub_pos.mpr ((div_lt_one hp').mpr hp)
  have ht := (tendsto_rpow_neg_atTop hq).const_mul C.toReal
  rw [mul_zero] at ht
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨ENNReal.ofReal (max 1 L), ENNReal.ofReal_ne_top, fun X h => ?_⟩
  have hx : X ≠ ⊤ := by
    rintro rfl
    rw [add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at h
    exact not_lt_of_ge le_top h
  rw [ENNReal.le_ofReal_iff_toReal_le hx (by positivity)]
  by_contra! hbig
  have hpos : 0 < X.toReal := (by positivity : (0 : ℝ) < max 1 L).trans hbig
  have hsmall := hL X.toReal ((le_max_right _ _).trans hbig.le)
  rw [neg_sub, Real.rpow_sub_one hpos.ne', ← mul_div_assoc, div_lt_iff₀ hpos] at hsmall
  have h' := (ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 3 / p) hx))).2
      ((mul_le_mul_right le_add_self _).trans_lt h)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow] at h'
  exact (not_lt_of_ge hsmall.le) h'

variable [NeZero m] (S : Family m) {p R : ℝ} (V : Tile m → ℕ → ℝ≥0∞)

/-- Only bounded-energy sequences can obstruct the uniform estimate. -/
theorem uniform_ratio (hp : 3 < p)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hg : ∀ t : Tile m, t.radius * t.size ≤ R → ∀ k,
      t.Close S k → V t k ≤ C * t.energy S k p ^ (3 / p))
    (hgood : ∀ (t : ℕ → Tile m) (ν : ℕ → ℕ) (c : E),
      Tendsto ν atTop atTop → Tendsto (fun n => (t n).center) atTop (𝓝 c) →
      Tendsto (fun n => (t n).radius) atTop (𝓝 0) →
      (∀ n, (t n).Close S (ν n)) → ∀ L : ℝ≥0∞, L ≠ ⊤ →
      (∀ n, (t n).energy S (ν n) p ≤ L) →
      Tendsto (fun n => V (t n) (ν n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (t : Tile m), t.radius * t.size ≤ R → t.radius ≤ 1 / (n + 1 : ℝ) →
      ∀ k ≥ n, t.Close S k →
      V t k ≤ ENNReal.ofReal ε * (1 + t.energy S k p) := by
  by_contra! h
  choose t ht hs ν hν hc hv using h
  have hcenter (n : ℕ) : (t n).center ∈ box m R := fun a => ((t n).center_box a).trans (ht n)
  obtain ⟨c,_,φ,hφ,hlim⟩ := (compact_box m R).tendsto_subseq hcenter
  have hr : Tendsto (fun n => (t n).radius) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (t n).pos.le) hs
  obtain ⟨L,hL,hl⟩ := energy_if_large hp hε hC
  have he (n : ℕ) := hl _ ((hv n).trans_le (hg _ (ht n) _ (hc n)))
  have h₁ : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
  have h₂ := hgood (t ∘ φ) (ν ∘ φ) c (h₁.comp hφ.tendsto_atTop) hlim
    (hr.comp hφ.tendsto_atTop) (fun n => hc (φ n)) L hL (fun n => he (φ n))
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp h₂ _ (ENNReal.ofReal_pos.mpr hε)).exists
  exact not_lt_of_ge (hn.trans (le_mul_of_one_le_right' le_self_add)) (hv (φ n))

omit [NeZero m] in
lemma mesh_size {ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    ρ * latN R ρ ≤ R + 1 := by
  have h := Nat.ceil_lt_add_one (div_nonneg hR hρ.le)
  refine (mul_le_mul_of_nonneg_left h.le hρ.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hρ.ne', mul_one]
  exact add_le_add_right h₁ _

abbrev mesh (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h₁ : ρ ≤ 1)
    (i : ↥(latBox (m := m) (latN R ρ))) : Tile m :=
  ⟨ρ, hρ, h₁, latN R ρ, i.val, i.property⟩

theorem mesh_budget (hR : 0 ≤ R) (hp : S.EnergyBound p) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (h₁ : ρ ≤ 1),
      ∑ i, ENNReal.ofReal (ρ ^ m) * (1 + (mesh R hρ h₁ i).energy S k p) ≤ L := by
  obtain ⟨L,hL,hl⟩ := sum_energy S hp (R + 1)
  refine ⟨ENNReal.ofReal ((2*R + 3) ^ m) + L, by finiteness, fun k ρ hρ h₁ => ?_⟩
  simp only [mul_add, mul_one, sum_add_distrib]
  exact add_le_add (by
    rw [sum_const, card_univ, Fintype.card_coe, card_latBox, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (latN_mul_le hR hρ h₁) _)
    (hl k ρ hρ h₁ _ (mesh_size hR hρ h₁))

lemma mesh_close {ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    ∀ᶠ k in atTop, ∀ i, (mesh R hρ h₁ i).Close S k := by
  obtain ⟨ε,hε,_,he⟩ := S.grid_small (compact_box m (R + 1 + 2))
  filter_upwards [hε.eventually (gt_mem_nhds (sq_pos_of_pos hρ))] with k hk i x hx
  exact (he k x ((mesh R hρ h₁ i).region_box (mesh_size hR hρ h₁) hx)).trans hk.le

/-- Gluing for a fixed-cutoff expansion. Each mesh is held fixed while the
expansion error and the uniform metric difference tend to zero. -/
theorem tendsto_of_good (hp : 3 < p) (hR : 0 ≤ R) (hb : S.EnergyBound p)
    (u : Tile m → ℕ → ℝ) (I : ℕ → ℝ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hg : ∀ t : Tile m, t.radius * t.size ≤ R + 1 → ∀ k,
      t.Close S k → ‖u t k‖ₑ ≤ C * t.energy S k p ^ (3 / p))
    (hgood : ∀ (t : ℕ → Tile m) (ν : ℕ → ℕ) (c : E),
      Tendsto ν atTop atTop → Tendsto (fun n => (t n).center) atTop (𝓝 c) →
      Tendsto (fun n => (t n).radius) atTop (𝓝 0) →
      (∀ n, (t n).Close S (ν n)) → ∀ L : ℝ≥0∞, L ≠ ⊤ →
      (∀ n, (t n).energy S (ν n) p ≤ L) →
      Tendsto (fun n => u (t n) (ν n)) atTop (𝓝 0))
    (hfixed : ∀ (ρ : ℝ) (hρ : 0 < ρ) (h₁ : ρ ≤ 1),
      Tendsto (fun k => I k - ∑ i, ρ ^ m * u (mesh R hρ h₁ i) k) atTop (𝓝 0)) :
    Tendsto I atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := mesh_budget S hR hb
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let ε := δ / 2 / (L.toReal + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn⟩ := uniform_ratio S (fun t k => ‖u t k‖ₑ) hp hC hg
    (fun t ν c hν hc hr hclose A hA he => tendsto_zero_iff_eNorm_tendsto_zero.mp
      (hgood t ν c hν hc hr hclose A hA he)) hε
  let ρ := 1 / ((n : ℝ) + 1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have h₁ : ρ ≤ 1 := by
    unfold ρ
    rw [div_le_iff₀ (by positivity), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  filter_upwards [eventually_ge_atTop n, mesh_close S hR hρ h₁,
    Metric.tendsto_nhds.mp (hfixed ρ hρ h₁) _ (half_pos hδ)] with k hk hc hfixed'
  let U := ∑ i, ρ ^ m * u (mesh R hρ h₁ i) k
  have hU : ‖U‖ₑ ≤ ENNReal.ofReal ε * L := by
    refine (eNorm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_right
      (hl k ρ hρ h₁) (ENNReal.ofReal ε)))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [eNorm_mul, ← ofReal_norm (ρ ^ m), Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_right (hn (mesh R hρ h₁ i) (mesh_size hR hρ h₁)
      le_rfl k hk (hc i)) _).trans_eq (mul_left_comm _ _ _)
  have hU' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL) hU
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at hU'
  have h₀ : ε * L.toReal ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  rw [dist_zero_right] at hfixed' ⊢
  change ‖I k - U‖ < _ at hfixed'
  exact (norm_le_norm_sub_add (I k) U).trans_lt (by linarith)

end Tile
end VacuumTransport.Microlocal.VacuumSequence
