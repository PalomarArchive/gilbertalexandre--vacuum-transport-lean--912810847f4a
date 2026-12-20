module

public import VacuumTransport.VacuumSequence.TileCoefficients

/-!
# Normalized local energies

The energy on an enlarged normalized cube controls first derivatives in
`L^p` and the quadratic force in `L^(p/2)`. Summing with the volume factor
recovers the physical energy up to the dimension-dependent overlap.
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

variable [NeZero m] (S : Family m)

def Family.EnergyBound (p : ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
    (∫⁻ x in K, ENNReal.ofReal (S.weight k x) ^ p) ≤ L

namespace Tile

variable (T : Tile m) (k : ℕ)

def energy (p : ℝ) := ∫⁻ y in box m 2, ENNReal.ofReal (S.weight k (T.phys y)) ^ p

theorem sum_energy {p : ℝ} (h : S.EnergyBound p) (R : ℝ) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
      (N : ℕ), ρ * N ≤ R →
      ∑ i : ↥(latBox (m := m) N), ENNReal.ofReal (ρ ^ m) *
        (Tile.mk ρ hρ h1 N i.val i.property).energy S k p ≤ L := by
  obtain ⟨L, hL, h⟩ := h _ (compact_box m (R + 2))
  refine ⟨5 ^ m * L, ENNReal.mul_ne_top (by finiteness) hL, fun k ρ hρ h1 N hR => ?_⟩
  have hf : Measurable fun x => ENNReal.ofReal (S.weight k x) ^ p :=
    (S.weight_cont k).measurable.ennreal_ofReal.pow_const _
  exact (sum_region_budget hρ h1 N hR hf).trans (mul_le_mul_right (h k) _)

lemma sn_energy (u : 𝓢(E, ℂ)) {A q p : ℝ} (ha : 0 ≤ A) (hq : 0 < q)
    (d : ℕ) (hd : d * q = p) (hz : ∀ y ∉ box m 2, u y = 0)
    (hb : ∀ y ∈ box m 2, ‖u y‖ ≤ A * S.weight k (T.phys y) ^ d) :
    Mixed.sn q u ≤ ENNReal.ofReal A * T.energy S k p ^ (1 / q) := by
  have hmeas := (compact_box m 2).measurableSet
  rw [Mixed.sn, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top u.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  let w := fun y => (ENNReal.ofReal A) ^ q * ENNReal.ofReal (S.weight k (T.phys y)) ^ p
  calc
    _ ≤ (∫⁻ y, (box m 2).indicator w y) ^ (1 / q) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ?_) (by positivity)
      by_cases hy : y ∈ box m 2
      · rw [Set.indicator_of_mem hy, ← ofReal_norm]
        refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hb y hy)) hq.le).trans_eq ?_
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_pow (S.weight_pos _ _).le,
          ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_natCast_mul, hd]
      · rw [hz y hy, eNorm_zero, ENNReal.zero_rpow_of_pos hq]
        exact zero_le
    _ = _ := by
      rw [lintegral_indicator hmeas]
      dsimp only [w]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      rfl

lemma grad_energy (u : 𝓢(E, ℂ)) {A p : ℝ} (ha : 0 ≤ A) (hp : 0 < p)
    (hz : ∀ a, ∀ y ∉ box m 2, dj a u y = 0)
    (hb : ∀ a, ∀ y ∈ box m 2, ‖dj a u y‖ ≤ A * S.weight k (T.phys y)) :
    Mixed.grad p u ≤ m * (ENNReal.ofReal A * T.energy S k p ^ (1 / p)) := by
  rw [Mixed.grad]
  refine (sum_le_card_nsmul _ _ _ (fun a _ => T.sn_energy (p := p) S k (dj a u) ha hp
    1 (by simp) (hz a) (by simpa using hb a))).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero m] in
lemma box_mono : box m 1 ⊆ box m 2 := fun _ h a => (h a).trans one_le_two

variable (ζ : Cut m)

omit [NeZero m] in
lemma dj_zero {u : 𝓢(E, ℂ)} (a : Fin m) (hu : ∀ y ∉ box m 2, u y = 0)
    {y : E} (hy : y ∉ box m 2) : dj a u y = 0 := by
  have h : tsupport (⇑u) ⊆ box m 2 := closure_minimal
    (fun x hx => by_contra fun he => hx (hu x he)) (compact_box m 2).isClosed
  rw [dj_apply, fderiv_of_notMem_tsupport ℝ (fun h' => hy (h h'))]
  rfl

lemma w_dj_zero (P : FI m) (a : Fin m) (y : E) (hy : y ∉ box m 2) :
    dj a (T.w ζ S k P) y = 0 := by
  rw [dj_apply, fderiv_of_notMem_tsupport ℝ (fun h => hy (box_mono (T.w_support ζ S k P h)))]
  rfl

lemma forcing_zero (b : LorentzMetric m) (P : FI m) (y : E) (hy : y ∉ box m 2) :
    Mixed.forcing (Principal.frozen b) (T.B S k b) (T.w ζ S k) P y = 0 := by
  rw [Mixed.forcing, sum_apply]
  refine sum_eq_zero fun a _ => dj_zero a (fun x hx => ?_) hy
  rw [sum_apply]
  exact sum_eq_zero fun j _ => by simp [Mixed.flux, Mixed.slope, smul2_apply,
    T.w_dj_zero S k ζ j.2 j.1 x hx]

omit [NeZero m] in
lemma entry_le (V : Mat m) (i j : Fin m) : |V i j| ≤ matAbs V :=
  (single_le_sum (f := fun b => |V i b|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, |V a b|) (fun _ _ => sum_nonneg
      fun _ _ => abs_nonneg _) (mem_univ i))

/-- At a fixed scale local uniform convergence supplies this from some index on. -/
def Close : Prop := ∀ x ∈ T.region, matAbs (S.H k (coord m x)) ≤ T.radius ^ 2

lemma wave_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : Tile m) k, T.Close S k → ∀ P y,
      ‖T.w ζ S k P y‖ₑ ≤ ENNReal.ofReal (D * T.radius) := by
  obtain ⟨D,hD,hd⟩ := grid_cutoff_bound ζ
  refine ⟨D,hD,fun t n h P y => ?_⟩
  rw [← ofReal_norm, w_apply, Complex.norm_real, Real.norm_eq_abs]
  by_cases hy : y ∈ box m 2
  · rw [field_apply, ← t.test_phys, abs_mul, abs_mul, abs_inv, abs_of_pos t.pos]
    have hh := (entry_le _ P.1 P.2).trans (h _ (t.phys_mem_region hy))
    have hψ := (hd t.radius t.pos t.small t.size t.index (t.phys y)).value
    rw [pull, ContinuousLinearEquiv.symm_apply_apply] at hψ
    have hr := t.pos
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ t.radius⁻¹ * D * t.radius ^ 2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hψ (by positivity)) hh (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  · rw [field_zero _ _ _ _ _ (fun h => hy (box_mono h)), abs_zero, ENNReal.ofReal_zero]
    exact zero_le

theorem system_bounds {p : ℝ} (hp : 0 < p) {K : Set E} (hK : IsCompact K) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (T : Tile m) k, T.region ⊆ K → T.Close S k →
      ∀ P, Mixed.grad p (T.w ζ S k P) ≤ A * T.energy S k p ^ (1 / p) ∧
      ∀ b, Mixed.sn (p / 2) (Mixed.forcing (Principal.frozen b)
        (T.B S k b) (T.w ζ S k) P) ≤ A * T.energy S k p ^ (1 / (p / 2)) := by
  obtain ⟨A,hA,h⟩ := S.grid_bounds hK ζ
  refine ⟨m * ENNReal.ofReal A + ENNReal.ofReal A, by finiteness, fun t n ht hc P => ?_⟩
  have hu (y : E) (hy : y ∈ box m 2) := h n t.radius t.pos t.small t.size t.index y
    (ht (t.phys_mem_region hy)) ((hc _ (t.phys_mem_region hy)).trans
      (sq_le t.pos.le t.small))
  constructor
  · have hd (a : Fin m) (y : E) (hy : y ∈ box m 2) :
        ‖dj a (t.w ζ S n P) y‖ ≤ A * S.weight n (t.phys y) := by
      rw [w_dj, Complex.norm_real, Real.norm_eq_abs]
      exact ((entry_le _ _ _).trans (matAbs_le_arrAbs _ a)).trans (hu y hy).1
    refine (t.grad_energy S n _ hA hp (t.w_dj_zero S n ζ P) hd).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · intro b
    refine (t.sn_energy (p := p) S n _ hA (half_pos hp) 2 (by norm_num; ring)
      (t.forcing_zero S n ζ b P) ?_).trans (mul_le_mul_left le_add_self _)
    intro y hy
    rw [forcing_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 ((abs_add_le _ _).trans
      ((add_le_add ((hu y hy).2 P) ((hu y hy).2 P.swap)).trans_eq (by rw [mul_two]; rfl)))

theorem sum_grad {p : ℝ} (hp : 3 < p) {K : Set E} (hK : IsCompact K) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (T : Tile m) k, T.region ⊆ K → T.Close S k →
      ∑ P, Mixed.grad 3 (T.w ζ S k P) ≤ A * T.energy S k p ^ (1 / p) := by
  obtain ⟨A,hA,h⟩ := system_bounds S ζ (by linarith : 0 < p) hK
  let B := volume (box m 1) ^ (1 / (3:ℝ) - 1 / p)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp.le))
    (compact_box _ _).measure_lt_top.ne
  refine ⟨Fintype.card (FI m) * (A * B), by finiteness, fun t n ht hc => ?_⟩
  have h' (P : FI m) := (Mixed.supported_grad (t.w_support ζ S n P) (by norm_num : (0:ℝ) < 3)
    hp.le).trans (mul_le_mul_left (h t n ht hc P).1 _)
  refine (sum_le_card_nsmul _ _ _ (fun P _ => h' P)).trans_eq ?_
  rw [card_univ, nsmul_eq_mul]
  dsimp only [B]
  ac_rfl

end Tile
end VacuumTransport.Microlocal.VacuumSequence
