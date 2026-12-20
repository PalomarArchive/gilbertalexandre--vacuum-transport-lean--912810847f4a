module

public import VacuumTransport.RescaledGrid

/-!
# Two nested cubes for a shrinking chart

The inner cube contains the support of the cubic bump and all its derivatives.
The outer cutoff modifies the coefficients, and the outer cubes have bounded
overlap even when the number of cubes grows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence
open CubicGrid

variable {m : ℕ}

local notation "E" => Rm m

def box (m : ℕ) (r : ℝ) : Set (Rm m) := {x | ∀ a, |x a| ≤ r}

theorem compact_box (m : ℕ) (r : ℝ) : IsCompact (box m r) := by
  have he : box m r = WithLp.toLp 2 '' Icc (fun _ : Fin m => -r) (fun _ => r) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, ⟨fun a => (abs_le.1 (hx a)).1, fun a => (abs_le.1 (hx a)).2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ a
      exact abs_le.2 ⟨hy.1 a, hy.2 a⟩
  rw [he]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

lemma profile_box : tsupport (profile (m := m)) ⊆ box m 1 := by
  refine closure_minimal ?_ (compact_box _ _).isClosed
  intro x hx a
  exact le_of_not_gt fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) (CubicGrid.η_zero h.le))

def gate (t : ℝ) := Real.smoothTransition (t + 2) - Real.smoothTransition (t - 1)

lemma smooth_gate : Smooth gate :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma gate_one {t : ℝ} (ht : |t| ≤ 1) : gate t = 1 := by
  obtain ⟨hl,hr⟩ := abs_le.1 ht
  rw [gate, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma gate_zero {t : ℝ} (ht : 2 < |t|) : gate t = 0 := by
  rcases lt_abs.mp ht with h | h
  · rw [gate, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [gate, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- Smooth cutoff with plateau on the full inner cube. -/
def outer (m : ℕ) : Cut m where
  fn x := ∏ a, gate (x a)
  smooth := contDiff_prod fun a _ => smooth_gate.comp
    (EuclideanSpace.proj (𝕜 := ℝ) a : Rm m →L[ℝ] ℝ).contDiff
  compact := by
    refine HasCompactSupport.intro (compact_box _ 2) ?_
    intro x hx
    by_contra hn
    exact hx fun a => le_of_not_gt fun ha =>
      hn (Finset.prod_eq_zero (Finset.mem_univ a) (gate_zero ha))

lemma outer_one {y : E} (hy : y ∈ box m 1) : outer m y = 1 :=
  Finset.prod_eq_one (s := Finset.univ) fun a _ => gate_one (hy a)

lemma outer_box : tsupport (outer m).fn ⊆ box m 2 := by
  refine closure_minimal ?_ (compact_box _ _).isClosed
  intro x hx a
  exact le_of_not_gt fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) (gate_zero h))

/-- The physical lattice parameters. -/
structure Tile (m : ℕ) where
  radius : ℝ
  pos : 0 < radius
  small : radius ≤ 1
  size : ℕ
  index : Fin m → ℕ
  mem : index ∈ latBox size

namespace Tile
variable (T : Tile m)

abbrev center : E := cellCenter T.radius T.size T.index

def phys (y : E) : E := T.center + T.radius • y

lemma smooth_phys : Smooth T.phys := by unfold Smooth phys; fun_prop

lemma coord_phys (y : E) : coord m (T.phys y) =
    Rescaling.chart (coord m T.center) T.radius (coord m y) := by
  simp [Rescaling.chart, phys]

def res (x : E) : E := T.radius⁻¹ • (x - T.center)

lemma res_phys (y : E) : T.res (T.phys y) = y := by
  rw [res, phys, add_sub_cancel_left, inv_smul_smul₀ T.pos.ne']

lemma phys_res (x : E) : T.phys (T.res x) = x := by
  rw [res, phys, smul_inv_smul₀ T.pos.ne', add_sub_cancel]

def test (ζ : Cut m) : Cut m where
  fn := piece ζ.fn T.radius T.size T.index
  smooth := smooth_piece ζ.smooth _ _ _
  compact := ζ.compact.mul_left

lemma test_phys (ζ : Cut m) (y : E) : T.test ζ (T.phys y) = profile y * ζ (T.phys y) := by
  change profile (T.res (T.phys y)) * ζ (T.phys y) = _
  rw [T.res_phys]

lemma support_phys (ζ : Cut m) {y : E}
    (hy : Rescaling.chart (coord m T.center) T.radius (coord m y) ∈
      tsupport (pull (T.test ζ).fn)) : y ∈ box m 1 := by
  have hc : Continuous fun z => T.res ((coord m).symm z) := by unfold res; fun_prop
  have hsub : tsupport (pull (T.test ζ).fn) ⊆
      (fun z => T.res ((coord m).symm z)) ⁻¹' box m 1 := by
    refine closure_minimal ?_ ((compact_box _ _).isClosed.preimage hc)
    intro z hz
    refine profile_box (subset_closure (show profile (T.res ((coord m).symm z)) ≠ 0 from ?_))
    intro he
    apply hz
    change profile (T.res ((coord m).symm z)) * _ = _
    rw [he, zero_mul]
  have h := hsub hy
  rwa [← T.coord_phys, mem_preimage, ContinuousLinearEquiv.symm_apply_apply, T.res_phys] at h

lemma plateau (ζ : Cut m) (y : Rescaling.Point m)
    (hy : Rescaling.chart (coord m T.center) T.radius y ∈ tsupport (pull (T.test ζ).fn)) :
    pull (outer m).fn y = 1 := by
  obtain ⟨z,rfl⟩ := (coord m).surjective y
  rw [pull, ContinuousLinearEquiv.symm_apply_apply]
  exact outer_one (T.support_phys ζ hy)

/-- The enlarged physical cube. -/
def region : Set E := T.res ⁻¹' box m 2

lemma compact_region : IsCompact T.region := by
  have he : T.region = T.phys '' box m 2 := by
    ext x
    constructor
    · exact fun hx => ⟨T.res x, hx, T.phys_res x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [region, mem_preimage, T.res_phys]
  rw [he]
  exact (compact_box _ _).image T.smooth_phys.continuous

lemma mem_region {x : E} : x ∈ T.region ↔ ∀ a, |x a - T.radius *
    ((T.index a : ℝ) - T.size)| ≤ 2 * T.radius := by
  change (∀ a, |T.radius⁻¹ * (x a - T.radius * ((T.index a : ℝ) - T.size))| ≤ 2) ↔ _
  simp only [abs_mul, abs_inv, abs_of_pos T.pos, inv_mul_le_iff₀ T.pos, mul_comm T.radius 2]

lemma phys_mem_region {y : E} (hy : y ∈ box m 2) : T.phys y ∈ T.region := by
  rwa [region, mem_preimage, T.res_phys]

lemma budget_identity (f : E → ℝ≥0∞) :
    ENNReal.ofReal (T.radius ^ m) * (∫⁻ y in box m 2, f (T.phys y)) =
    ∫⁻ x in T.region, f x := by
  classical
  have h := lintegral_comp_affine (T.region.indicator f) T.center T.pos
  have he : (fun y => T.region.indicator f (T.center + T.radius • y)) =
      (box m 2).indicator (fun y => f (T.phys y)) := by
    funext y
    simp only [Set.indicator_apply]
    change (if T.phys y ∈ T.region then f (T.phys y) else 0) = _
    simp only [region, mem_preimage, res_phys]
  rw [he, lintegral_indicator (compact_box _ _).measurableSet,
    lintegral_indicator T.compact_region.measurableSet] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg T.pos.le _),
    mul_inv_cancel₀ (pow_ne_zero _ T.pos.ne'), ENNReal.ofReal_one, one_mul]

lemma center_box : T.center ∈ box m (T.radius * T.size) := by
  intro a
  change |T.radius * ((T.index a : ℝ) - T.size)| ≤ _
  rw [abs_mul, abs_of_pos T.pos]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (T.index a)], ?_⟩)
    T.pos.le
  have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp T.mem a))
  have hi' : (T.index a : ℝ) ≤ 2 * T.size := by exact_mod_cast hi
  linarith

lemma region_box {R : ℝ} (hR : T.radius * T.size ≤ R) : T.region ⊆ box m (R+2) := by
  intro x hx a
  have h1 := T.center_box a
  have h2 := T.mem_region.mp hx a
  change |x a - T.center a| ≤ _ at h2
  have ht := abs_add_le (x a - T.center a) (T.center a)
  rw [sub_add_cancel] at ht
  linarith [T.small]

end Tile

open scoped Classical in
/-- At most five choices in each coordinate, including boundary contacts. -/
theorem region_overlap {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (N : ℕ) (x : E) :
    (Finset.univ.filter fun i : ↥(latBox (m := m) N) =>
      x ∈ (Tile.mk ρ hρ h1 N i.val i.property).region).card ≤ 5 ^ m := by
  classical
  let S := Finset.univ.filter fun i : ↥(latBox (m := m) N) =>
    x ∈ (Tile.mk ρ hρ h1 N i.val i.property).region
  let c : Fin m → ℕ := fun a => ⌈x a / ρ + N - 2⌉₊
  let F := Fintype.piFinset fun a => Finset.Ico (c a) (c a + 5)
  have hi : S.image Subtype.val ⊆ F := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [Fintype.mem_piFinset]
    intro a
    have hx := (Tile.mk ρ hρ h1 N j.val j.property).mem_region.mp (Finset.mem_filter.mp hj).2 a
    change |x a - ρ * ((j.val a : ℝ) - N)| ≤ 2 * ρ at hx
    obtain ⟨hl, hu⟩ := abs_le.1 hx
    have ht : ρ * (x a / ρ) = x a := mul_div_cancel₀ _ hρ.ne'
    have ha : x a / ρ + N - 2 ≤ (j.val a : ℝ) := by nlinarith
    have hb : (j.val a : ℝ) ≤ x a / ρ + N + 2 := by nlinarith
    have hc : x a / ρ + N - 2 ≤ c a := Nat.le_ceil _
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.mpr ha, ?_⟩
    have : (j.val a : ℝ) < (c a : ℝ) + 5 := by linarith
    exact_mod_cast this
  change S.card ≤ _
  rw [← Finset.card_image_of_injective S Subtype.val_injective]
  exact (Finset.card_le_card hi).trans_eq (by simp [F, Fintype.card_piFinset])

/-- The local budget counts the actual physical integrals, including the entire
region where the coefficients vary. -/
theorem sum_region_budget {ρ R : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (N : ℕ)
    (hR : ρ * N ≤ R) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∑ i : ↥(latBox (m := m) N),
      ENNReal.ofReal (ρ ^ m) * ∫⁻ y in box m 2, f (cellCenter ρ N i.val + ρ • y) ≤
      5 ^ m * ∫⁻ x in box m (R+2), f x := by
  classical
  let t : ↥(latBox (m := m) N) → Tile m := fun i => ⟨ρ,hρ,h1,N,i.val,i.property⟩
  have he (i : ↥(latBox (m := m) N)) :
      ENNReal.ofReal (ρ ^ m) * (∫⁻ y in box m 2, f (cellCenter ρ N i.val + ρ • y)) =
      ∫⁻ x, ((t i).region).indicator f x := by
    rw [lintegral_indicator (t i).compact_region.measurableSet]
    exact (t i).budget_identity _
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun i _ => hf.indicator (t i).compact_region.measurableSet),
    ← lintegral_indicator (compact_box _ _).measurableSet,
    ← lintegral_const_mul _ (hf.indicator (compact_box _ _).measurableSet)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ box m (R + 2)
  · rw [Set.indicator_of_mem hx]
    simp_rw [Set.indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast region_overlap hρ h1 N x) _
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (fun h => hx ((t i).region_box hR h)) _)

end VacuumTransport.Microlocal.VacuumSequence
