module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Explicit `δ`-cap partitions of the sphere

Geometry behind the explicit angular partition used in Proposition 19 `(M13)`: a maximal
`δ`-separated net `{ζ_γ}` of the unit sphere `S^{m-1} ⊂ ℝ^m` with `#{ζ_γ} ≤ C_m δ^{-(m-1)}`
(volume packing), the bounded-overlap count `#{γ : |ξ̂ - ζ_γ| ≤ 2δ} ≤ 5^m`, and the smooth
degree-zero partition `χ_γ = φ_γ / Σ_γ' φ_γ'` with `φ_γ(ξ) = β(|ξ̂ - ζ_γ|² / δ²)`.

The profile of `χ_γ` in the rescaled gnomonic chart about `ζ_γ`,
`u ↦ χ_γ(ζ_γ + δ P_γ u) · β(⟨ζ_γ, u⟩²)` (`P_γ` the projection onto `ζ_γ^⊥`), is smooth, supported
in `|u| ≤ 3`, and has derivatives up to any fixed order bounded by a constant depending only on
`m` and the order (`capProfR_bounds`): this is the uniform symbol bound required by Lemma 18.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Nat

noncomputable section

namespace VacuumTransport

/-! ### Smooth bumps -/

section Bumps

/-- A smooth cut-off equal to `1` on `(-∞, 1]` and to `0` on `[3, ∞)`. -/
def sbump (t : ℝ) : ℝ := Real.smoothTransition ((3 - t) / 2)

lemma contDiff_sbump : ContDiff ℝ ∞ sbump :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

lemma sbump_eq_one {t : ℝ} (ht : t ≤ 1) : sbump t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma sbump_eq_zero {t : ℝ} (ht : 3 ≤ t) : sbump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma sbump_nonneg (t : ℝ) : 0 ≤ sbump t := Real.smoothTransition.nonneg _

lemma sbump_le_one (t : ℝ) : sbump t ≤ 1 := Real.smoothTransition.le_one _

lemma lt_of_sbump_ne_zero {t : ℝ} (h : sbump t ≠ 0) : t < 3 :=
  lt_of_not_ge fun h3 => h (sbump_eq_zero h3)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The radial bump `y ↦ β(|y|²)`. -/
def bumpSq (y : F) : ℝ := sbump (‖y‖ ^ 2)

lemma contDiff_bumpSq : ContDiff ℝ ∞ (bumpSq : F → ℝ) :=
  contDiff_sbump.comp (contDiff_norm_sq ℝ)

lemma bumpSq_nonneg (y : F) : 0 ≤ bumpSq y := sbump_nonneg _

lemma bumpSq_le_one (y : F) : bumpSq y ≤ 1 := sbump_le_one _

lemma hasCompactSupport_bumpSq : HasCompactSupport (bumpSq : F → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : F) 2) fun y hy => sbump_eq_zero ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hy
  nlinarith

/-- Uniform bounds for the derivatives of the radial bump. -/
lemma exists_bound_bumpSq (N : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ N, ∀ y : F, ‖iteratedFDeriv ℝ i bumpSq y‖ ≤ M := by
  obtain ⟨C, -, hC⟩ := hasCompactSupport_bumpSq.exists_bound_iteratedFDeriv
    (contDiff_bumpSq (F := F)) N
  exact ⟨max C 1, le_max_right _ _, fun i hi y => (hC i hi y).trans (le_max_left _ _)⟩

/-- Uniform bounds on a closed ball for the derivatives of a smooth map. -/
lemma exists_bound_iteratedFDeriv_closedBall {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ ∞ f) (N : ℕ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ N, ∀ x ∈ closedBall (0 : F) R, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have key : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ closedBall (0 : F) R, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm.continuousOn
    exact ⟨C, fun x hx => by simpa only [norm_norm] using hC x hx⟩
  choose C hC using key
  refine ⟨∑ i ∈ Finset.range (N + 1), |C i|, by positivity, fun i hi x hx => ?_⟩
  exact (hC i x hx).trans ((le_abs_self _).trans (Finset.single_le_sum
    (fun j _ => abs_nonneg (C j)) (Finset.mem_range.2 (by omega))))

/-- Leibniz with uniform bounds on the factors. -/
lemma norm_iteratedFDeriv_mul_le_of_bounds {f g : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (u : F) {n : ℕ} {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g u‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) u‖ ≤ 2 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le hf hg u (by exact_mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f u‖
        * ‖iteratedFDeriv ℝ (n - i) g u‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i hi'
        · exact hB (n - i) (Nat.sub_le n i)
    _ = 2 ^ n * (A * B) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast; ring

end Bumps

/-! ### Volume packing on the sphere -/

section Packing

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A `δ`-separated finite subset of the unit sphere. -/
def IsCapNet (δ : ℝ) (s : Finset E) : Prop :=
  (∀ ζ ∈ s, ‖ζ‖ = 1) ∧ ∀ ζ ∈ s, ∀ ζ' ∈ s, ζ ≠ ζ' → δ ≤ ‖ζ - ζ'‖

lemma volume_ball_eq {r : ℝ} (hr : 0 < r) (x : E) :
    volume (ball x r) = ENNReal.ofReal (r ^ m) * volume (ball (0 : E) 1) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]

lemma volume_closedBall_eq {r : ℝ} (hr : 0 ≤ r) (x : E) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ m) * volume (ball (0 : E) 1) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin]

/-- Disjoint balls of radius `r` about the points of a `2r`-separated set, together with a
disjoint measurable set `Z`, fit inside `U`. -/
lemma packing_le {t : Finset E} {r : ℝ}
    (hsep : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → 2 * r ≤ ‖a - b‖) {U Z : Set E} (hZ : MeasurableSet Z)
    (hZU : Z ⊆ U) (hU : ∀ a ∈ t, ball a r ⊆ U) (hdisj : ∀ a ∈ t, Disjoint (ball a r) Z) :
    (t.card : ℝ≥0∞) * volume (ball (0 : E) r) + volume Z ≤ volume U := by
  have hpw : (t : Set E).PairwiseDisjoint fun a => ball a r := by
    intro a ha b hb hab
    exact ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep a ha b hb hab])
  calc (t.card : ℝ≥0∞) * volume (ball (0 : E) r) + volume Z
      = volume (⋃ a ∈ t, ball a r) + volume Z := by
        rw [measure_biUnion_finset hpw (fun a _ => measurableSet_ball)]
        congr 1
        rw [Finset.sum_congr rfl (fun a _ => Measure.addHaar_ball_center volume a r),
          Finset.sum_const, nsmul_eq_mul]
    _ = volume ((⋃ a ∈ t, ball a r) ∪ Z) := by
        refine (measure_union ?_ hZ).symm
        rw [Set.disjoint_iUnion₂_left]
        exact hdisj
    _ ≤ volume U := measure_mono (Set.union_subset (Set.iUnion₂_subset hU) hZU)

lemma volume_unitBall_ne_zero : volume (ball (0 : E) 1) ≠ 0 :=
  (measure_ball_pos volume 0 one_pos).ne'

lemma volume_unitBall_ne_top : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne

/-- Real form of a packing inequality between ball volumes. -/
lemma real_of_packing {n : ℕ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (n : ℝ≥0∞) * (ENNReal.ofReal a * volume (ball (0 : E) 1))
      + ENNReal.ofReal b * volume (ball (0 : E) 1)
      ≤ ENNReal.ofReal c * volume (ball (0 : E) 1)) :
    n * a + b ≤ c := by
  rw [← mul_assoc, ← add_mul, ENNReal.mul_le_mul_iff_left volume_unitBall_ne_zero
    volume_unitBall_ne_top, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_le_ofReal_iff hc] at h
  exact h

lemma pow_sub_pow_le_of_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x ^ n - y ^ n ≤ n * x ^ (n - 1) * (x - y) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  calc ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
      ≤ ∑ i ∈ Finset.range n, x ^ i * x ^ (n - 1 - i) := by
        gcongr with i hi
        · exact pow_nonneg (hy.trans hyx) _
    _ = n * x ^ (n - 1) := by
        rw [Finset.sum_congr rfl fun i hi => (pow_add x i (n - 1 - i)).symm]
        rw [Finset.sum_congr rfl fun i hi => by
          rw [show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Cardinality of a `δ`-net**: `#s · δ^{m-1} ≤ 2 m 3^{m-1}`. -/
lemma IsCapNet.card_mul_pow_le (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {s : Finset E} (hs : IsCapNet δ s) :
    (s.card : ℝ) * δ ^ (m - 1) ≤ 2 * m * 3 ^ (m - 1) := by
  set r := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * r ≤ ‖a - b‖ := fun a ha b hb hab => by
    rw [hr]; linarith [hs.2 a ha b hb hab]
  have hU : ∀ a ∈ s, ball a r ⊆ ball (0 : E) (1 + r) := fun a ha x hx => by
    rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hx
    have h1 : ‖x‖ ≤ ‖a‖ + ‖x - a‖ := norm_le_norm_add_norm_sub' x a
    rw [hs.1 a ha] at h1
    linarith
  have hZU : closedBall (0 : E) (1 - r) ⊆ ball (0 : E) (1 + r) :=
    closedBall_subset_ball (by linarith)
  have hdisj : ∀ a ∈ s, Disjoint (ball a r) (closedBall (0 : E) (1 - r)) := fun a ha => by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right] at hx'
    have h1 := norm_sub_norm_le a x
    rw [hs.1 a ha, norm_sub_rev] at h1
    linarith
  have h := packing_le hsep measurableSet_closedBall hZU hU hdisj
  rw [volume_ball_eq hr0, volume_closedBall_eq (r := 1 - r) (by linarith),
    volume_ball_eq (r := 1 + r) (by linarith)] at h
  have h' := real_of_packing (by positivity) (pow_nonneg (by linarith) _) (by positivity) h
  -- `#s r^m ≤ (1 + r)^m - (1 - r)^m ≤ m (1 + r)^{m-1} 2r ≤ 2 m r (3/2)^{m-1}`
  have hgeom := pow_sub_pow_le_of_le (x := 1 + r) (y := 1 - r) (by linarith) (by linarith) m
  have h32 : (1 + r) ^ (m - 1) ≤ (3 / 2) ^ (m - 1) := pow_le_pow_left₀ (by linarith)
    (by linarith) _
  have hm' : m = (m - 1) + 1 := by omega
  have key : (s.card : ℝ) * r ^ (m - 1) * r ≤ (2 * m * (3 / 2) ^ (m - 1)) * r := by
    have hrm : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, ← hm']
    calc (s.card : ℝ) * r ^ (m - 1) * r = s.card * r ^ m := by rw [hrm]; ring
      _ ≤ (1 + r) ^ m - (1 - r) ^ m := by linarith
      _ ≤ m * (1 + r) ^ (m - 1) * ((1 + r) - (1 - r)) := hgeom
      _ ≤ m * (3 / 2) ^ (m - 1) * (2 * r) := by
          rw [show (1 + r) - (1 - r) = 2 * r by ring]; gcongr
      _ = (2 * m * (3 / 2) ^ (m - 1)) * r := by ring
  have key' := le_of_mul_le_mul_right key hr0
  have h2 : (0 : ℝ) < 2 ^ (m - 1) := by positivity
  calc (s.card : ℝ) * δ ^ (m - 1) = (s.card * r ^ (m - 1)) * 2 ^ (m - 1) := by
        rw [mul_assoc, ← mul_pow, show r * 2 = δ by rw [hr]; ring]
    _ ≤ (2 * m * (3 / 2) ^ (m - 1)) * 2 ^ (m - 1) := by gcongr
    _ = 2 * m * 3 ^ (m - 1) := by
        rw [mul_assoc, ← mul_pow]; norm_num

/-- **Bounded overlap**: at most `5^m` points of a `δ`-net lie within `2δ` of any point. -/
lemma IsCapNet.card_filter_le {δ : ℝ} (hδ0 : 0 < δ) {s : Finset E} (hs : IsCapNet δ s)
    (x : E) : (s.filter fun ζ => ‖x - ζ‖ ≤ 2 * δ).card ≤ 5 ^ m := by
  set t := s.filter fun ζ => ‖x - ζ‖ ≤ 2 * δ
  set r := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hsep : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → 2 * r ≤ ‖a - b‖ := fun a ha b hb hab => by
    rw [hr]; linarith [hs.2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab]
  have hU : ∀ a ∈ t, ball a r ⊆ ball x (5 * r) := fun a ha y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have := (Finset.mem_filter.1 ha).2
    calc ‖y - x‖ ≤ ‖y - a‖ + ‖x - a‖ := by
          rw [norm_sub_rev x a]; exact norm_sub_le_norm_sub_add_norm_sub y a x
      _ < 5 * r := by rw [hr] at hy ⊢; linarith
  have h := packing_le (Z := ∅) hsep MeasurableSet.empty (Set.empty_subset _) hU
    (fun _ _ => Set.disjoint_empty _)
  rw [volume_ball_eq hr0, volume_ball_eq (r := 5 * r) (by linarith), measure_empty,
    ← zero_mul (volume (ball (0 : E) 1)), ← ENNReal.ofReal_zero] at h
  have h' := real_of_packing (by positivity) le_rfl (by positivity) h
  rw [add_zero, mul_pow] at h'
  have hrm : 0 < r ^ m := by positivity
  have : (t.card : ℝ) ≤ 5 ^ m := le_of_mul_le_mul_right (by linarith) hrm
  exact_mod_cast this

/-- **Existence of a maximal `δ`-net**: a `δ`-separated subset of the sphere such that every
unit vector lies within `δ` of a net point. -/
lemma exists_maximal_capNet (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ s : Finset E, IsCapNet δ s ∧ ∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ := by
  set S : Set ℕ := {n | ∃ s : Finset E, IsCapNet δ s ∧ s.card = n}
  have hne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨⌈2 * m * 3 ^ (m - 1) / δ ^ (m - 1)⌉₊, ?_⟩
    rintro n ⟨s, hs, rfl⟩
    have h := hs.card_mul_pow_le hm hδ0 hδ1
    have hpos : 0 < δ ^ (m - 1) := by positivity
    exact_mod_cast (Nat.le_ceil _).trans' ((le_div_iff₀ hpos).2 h)
  obtain ⟨s, hs, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨s, hs, fun x hx => ?_⟩
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hxs : x ∉ s := fun h => by have := hcon x h; simp at this; linarith
  have hnet : IsCapNet δ (insert x s) := by
    refine ⟨fun ζ hζ => ?_, fun ζ hζ ζ' hζ' hne' => ?_⟩
    · rcases Finset.mem_insert.1 hζ with h1 | h1
      · rw [h1]; exact hx
      · exact hs.1 ζ h1
    · rcases Finset.mem_insert.1 hζ with h1 | h1 <;>
        rcases Finset.mem_insert.1 hζ' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne'
      · rw [h1]; exact hcon ζ' h2
      · rw [h2, norm_sub_rev]; exact hcon ζ h1
      · exact hs.2 ζ h1 ζ' h2 hne'
  have hmem : (insert x s).card ∈ S := ⟨_, hnet, rfl⟩
  have := le_csSup hbdd hmem
  rw [Finset.card_insert_of_notMem hxs, hcard] at this
  omega

end Packing

/-! ### Calculus helpers -/

section CalculusHelpers

variable {F G G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']

lemma norm_iteratedFDeriv_zero_fun (k : ℕ) (u : F) :
    ‖iteratedFDeriv ℝ k (fun _ : F => (0 : G)) u‖ = 0 := by
  by_cases hk : k = 0
  · subst hk; rw [norm_iteratedFDeriv_zero, norm_zero]
  · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]

lemma iteratedFDeriv_sub_const_of_ne {f : F → G} (hf : ContDiff ℝ ∞ f) (c : G) {i : ℕ}
    (hi : i ≠ 0) (x : F) :
    iteratedFDeriv ℝ i (fun u => f u - c) x = iteratedFDeriv ℝ i f x := by
  have h : (fun u => f u - c) = f + fun _ => -c := by funext u; simp [sub_eq_add_neg]
  rw [h, iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    contDiffAt_const, iteratedFDeriv_const_of_ne hi, Pi.zero_apply, add_zero]

/-- Precomposition with a continuous linear map. -/
lemma norm_iteratedFDeriv_comp_clm_le {f : G' → G} (hf : ContDiff ℝ ∞ f) (L : F →L[ℝ] G')
    (u : F) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun u => f (L u)) u‖ ≤ ‖iteratedFDeriv ℝ i f (L u)‖ * ‖L‖ ^ i := by
  have h := L.iteratedFDeriv_comp_right hf u (i := i) (by exact_mod_cast le_top)
  rw [show (fun u => f (L u)) = f ∘ L from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Faà di Bruno for `1 / f` with `f ≥ 1`. -/
lemma norm_iteratedFDeriv_inv_comp_le {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (hf1 : ∀ x, 1 ≤ f x)
    (u : F) {n : ℕ} {D : ℝ} (hD1 : 1 ≤ D) (hD : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f u‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun x => (f x)⁻¹) u‖ ≤ n ! * n ! * D ^ n := by
  have ht : Set.range f ⊆ Ioi (1 / 2 : ℝ) := by
    rintro _ ⟨x, rfl⟩; exact lt_of_lt_of_le (by norm_num) (hf1 x)
  have hg : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi (1 / 2)) :=
    (contDiffOn_inv (𝕜 := ℝ)).mono fun y hy => ne_of_gt (lt_trans (by norm_num) hy)
  have hC : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioi (1 / 2)) (f u)‖
      ≤ (n ! : ℝ) := by
    intro i hi
    have hy : f u ∈ Ioi (1 / 2 : ℝ) := ht ⟨u, rfl⟩
    have hy1 := hf1 u
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, iter_deriv_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_natCast,
      Real.norm_of_nonneg (zpow_nonneg (by linarith) _)]
    calc (i ! : ℝ) * f u ^ (-1 - i : ℤ) ≤ i ! * 1 := by
          gcongr; exact zpow_le_one_of_nonpos₀ hy1 (by omega)
      _ ≤ n ! := by rw [mul_one]; exact_mod_cast Nat.factorial_le hi
  have h := norm_iteratedFDeriv_comp_le' ht isOpen_Ioi.uniqueDiffOn hg hf
    (n := n) (by exact_mod_cast le_top) u hC
    (fun i hi1 hi => (hD i hi).trans (le_self_pow₀ hD1 (by omega)))
  exact h

end CalculusHelpers

/-! ### The rescaled chart about a unit centre -/

section Chart

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Projection onto `ν^⊥` (orthogonal for unit `ν`). -/
def perpCLM (ν : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ ν).smulRight ν

lemma perpCLM_apply (ν u : E) : perpCLM ν u = u - ⟪ν, u⟫ • ν := by
  simp [perpCLM]

lemma inner_perpCLM {ν : E} (hν : ‖ν‖ = 1) (u : E) : ⟪ν, perpCLM ν u⟫ = 0 := by
  rw [perpCLM_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
  ring

lemma norm_sq_eq_perp {ν : E} (hν : ‖ν‖ = 1) (u : E) :
    ‖u‖ ^ 2 = ⟪ν, u⟫ ^ 2 + ‖perpCLM ν u‖ ^ 2 := by
  have hu : u = ⟪ν, u⟫ • ν + perpCLM ν u := by rw [perpCLM_apply]; abel
  conv_lhs => rw [hu]
  rw [norm_add_sq_real, norm_smul, hν, real_inner_smul_left, inner_perpCLM hν,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma norm_perpCLM_le {ν : E} (hν : ‖ν‖ = 1) : ‖perpCLM ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    have h := norm_sq_eq_perp hν u
    rw [one_mul]
    nlinarith [sq_nonneg ⟪ν, u⟫, norm_nonneg u, norm_nonneg (perpCLM ν u)]

/-- The rescaled chart map `u ↦ ν + δ P_ν u`. -/
def capT (δ : ℝ) (ν u : E) : E := ν + (δ • perpCLM ν) u

lemma inner_capT {ν : E} (hν : ‖ν‖ = 1) (δ : ℝ) (u : E) : ⟪ν, capT δ ν u⟫ = 1 := by
  rw [capT, inner_add_right, smul_apply, real_inner_smul_right,
    inner_perpCLM hν, real_inner_self_eq_norm_sq, hν]
  ring

lemma norm_capT_sq {ν : E} (hν : ‖ν‖ = 1) (δ : ℝ) (u : E) :
    ‖capT δ ν u‖ ^ 2 = 1 + ‖(δ • perpCLM ν) u‖ ^ 2 := by
  rw [capT, norm_add_sq_real, hν, smul_apply, real_inner_smul_right,
    inner_perpCLM hν]
  ring

lemma capT_ne_zero {ν : E} (hν : ‖ν‖ = 1) (δ : ℝ) (u : E) : capT δ ν u ≠ 0 := fun h => by
  have := inner_capT hν δ u
  rw [h, inner_zero_right] at this
  exact zero_ne_one this

/-- Radial normalisation `x ↦ x / |x|`. -/
def dirN (x : E) : E := ‖x‖⁻¹ • x

lemma norm_dirN {x : E} (hx : x ≠ 0) : ‖dirN x‖ = 1 := by
  rw [dirN, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma dirN_smul {c : ℝ} (hc : 0 < c) (x : E) : dirN (c • x) = dirN x := by
  rw [dirN, dirN, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  by_cases hx : x = 0
  · simp [hx]
  congr 1
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp

lemma inner_dirN (x ν : E) : ⟪dirN x, ν⟫ = ‖x‖⁻¹ * ⟪x, ν⟫ := by
  rw [dirN, real_inner_smul_left]

/-- `w ↦ (1 + |w|²)^{-1/2}`. -/
def gS (w : E) : ℝ := (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹

/-- `w ↦ (1 + |w|²)^{-1/2} w`. -/
def gS2 (w : E) : E := gS w • w

lemma contDiff_gS : ContDiff ℝ ∞ (gS : E → ℝ) := by
  have h1 : ContDiff ℝ ∞ fun w : E => 1 + ‖w‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have hpos : ∀ w : E, 0 < 1 + ‖w‖ ^ 2 := fun w => by positivity
  exact (h1.sqrt fun w => (hpos w).ne').inv fun w => (Real.sqrt_pos.2 (hpos w)).ne'

lemma contDiff_gS2 : ContDiff ℝ ∞ (gS2 : E → E) := contDiff_gS.smul contDiff_id

/-- In the rescaled chart the normalisation is a fixed smooth map of `δ P_ν u`. -/
lemma dirN_capT {ν : E} (hν : ‖ν‖ = 1) (δ : ℝ) :
    (fun u => dirN (capT δ ν u))
      = fun u => gS ((δ • perpCLM ν) u) • ν + gS2 ((δ • perpCLM ν) u) := by
  funext u
  have hn : ‖capT δ ν u‖ = Real.sqrt (1 + ‖(δ • perpCLM ν) u‖ ^ 2) := by
    rw [← norm_capT_sq hν, Real.sqrt_sq (norm_nonneg _)]
  rw [dirN, hn]
  simp only [gS2, gS, capT, smul_add]

lemma contDiff_dirN_capT {ν : E} (hν : ‖ν‖ = 1) (δ : ℝ) :
    ContDiff ℝ ∞ fun u => dirN (capT δ ν u) := by
  rw [dirN_capT hν δ]
  exact ((contDiff_gS.comp (δ • perpCLM ν).contDiff).smul contDiff_const).add
    (contDiff_gS2.comp (δ • perpCLM ν).contDiff)

lemma exists_bound_normalizer (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i ≤ N, ∀ w : E, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i gS w‖ + ‖iteratedFDeriv ℝ i gS2 w‖ ≤ K := by
  obtain ⟨M1, hM1, h1⟩ := exists_bound_iteratedFDeriv_closedBall (contDiff_gS (m := m)) N 1
  obtain ⟨M2, hM2, h2⟩ := exists_bound_iteratedFDeriv_closedBall (contDiff_gS2 (m := m)) N 1
  refine ⟨M1 + M2 + 1, by linarith, fun i hi w hw => ?_⟩
  have hw' : w ∈ closedBall (0 : E) 1 := by rwa [mem_closedBall, dist_zero_right]
  linarith [h1 i hi w hw', h2 i hi w hw']

lemma norm_iteratedFDeriv_dirN_capT_le {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) {N : ℕ}
    {K : ℝ} (hK : ∀ i ≤ N, ∀ w : E, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i gS w‖ + ‖iteratedFDeriv ℝ i gS2 w‖ ≤ K)
    {u : E} (hu : ‖(δ • perpCLM ν) u‖ ≤ 1) {i : ℕ} (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (fun u => dirN (capT δ ν u)) u‖ ≤ K * δ ^ i := by
  set L := δ • perpCLM ν with hLdef
  have hL : ‖L‖ ≤ δ := by
    rw [hLdef]
    refine (norm_smul_le δ (perpCLM ν)).trans ?_
    rw [Real.norm_of_nonneg hδ0]; exact mul_le_of_le_one_right hδ0 (norm_perpCLM_le hν)
  have hLi : ‖L‖ ^ i ≤ δ ^ i := pow_le_pow_left₀ (norm_nonneg _) hL i
  rw [dirN_capT hν δ]
  have hg1 : ContDiff ℝ ∞ fun u => gS (L u) := contDiff_gS.comp L.contDiff
  have hg2 : ContDiff ℝ ∞ fun u => gS2 (L u) := contDiff_gS2.comp L.contDiff
  have hsm : ContDiff ℝ ∞ fun u => gS (L u) • ν := hg1.smul contDiff_const
  have hsplit : (fun u => gS (L u) • ν + gS2 (L u))
      = (fun u => gS (L u) • ν) + fun u => gS2 (L u) := rfl
  rw [hsplit, iteratedFDeriv_add_apply (hsm.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg2.contDiffAt.of_le (by exact_mod_cast le_top))]
  have h1 : ‖iteratedFDeriv ℝ i (fun u => gS (L u) • ν) u‖
      ≤ ‖iteratedFDeriv ℝ i gS (L u)‖ * δ ^ i := by
    have hc : (fun u => gS (L u) • ν)
        = (ContinuousLinearMap.toSpanSingleton ℝ ν) ∘ fun u => gS (L u) := by
      funext u; simp
    rw [hc]
    refine ((ContinuousLinearMap.toSpanSingleton ℝ ν).norm_iteratedFDeriv_comp_left
      hg1.contDiffAt (by exact_mod_cast le_top)).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, hν, one_mul]
    exact (norm_iteratedFDeriv_comp_clm_le contDiff_gS L u i).trans
      (mul_le_mul_of_nonneg_left hLi (norm_nonneg _))
  have h2 : ‖iteratedFDeriv ℝ i (fun u => gS2 (L u)) u‖
      ≤ ‖iteratedFDeriv ℝ i gS2 (L u)‖ * δ ^ i :=
    (norm_iteratedFDeriv_comp_clm_le contDiff_gS2 L u i).trans
      (mul_le_mul_of_nonneg_left hLi (norm_nonneg _))
  have h3 := hK i hi (L u) hu
  have hδi : 0 ≤ δ ^ i := pow_nonneg hδ0 i
  calc _ ≤ ‖iteratedFDeriv ℝ i (fun u => gS (L u) • ν) u‖
        + ‖iteratedFDeriv ℝ i (fun u => gS2 (L u)) u‖ := norm_add_le _ _
    _ ≤ (‖iteratedFDeriv ℝ i gS (L u)‖ + ‖iteratedFDeriv ℝ i gS2 (L u)‖) * δ ^ i := by
        linarith
    _ ≤ K * δ ^ i := mul_le_mul_of_nonneg_right h3 hδi

/-- Derivatives (of order `≥ 1`) of the `δ`-rescaled displacement `δ⁻¹(û - ζ)` are uniformly
bounded where the chart point is within unit distance. -/
lemma norm_iteratedFDeriv_capH_le {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {N : ℕ} {K : ℝ} (hK : ∀ i ≤ N, ∀ w : E, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i gS w‖ + ‖iteratedFDeriv ℝ i gS2 w‖ ≤ K)
    {u : E} (hu : ‖(δ • perpCLM ν) u‖ ≤ 1) (ζ : E) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (fun u => δ⁻¹ • (dirN (capT δ ν u) - ζ)) u‖ ≤ K := by
  have hΦ := contDiff_dirN_capT hν δ
  rw [iteratedFDeriv_const_smul_apply' ((hΦ.sub contDiff_const).contDiffAt.of_le
      (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_const_of_ne hΦ ζ (by omega), norm_smul, norm_inv,
    Real.norm_of_nonneg hδ0.le]
  have hb := norm_iteratedFDeriv_dirN_capT_le hν hδ0.le hK hu hi
  have hK0 : 0 ≤ K := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans hb) (pow_pos hδ0 i)
  have hpow : δ ^ i = δ ^ (i - 1) * δ := by rw [← pow_succ]; congr 1; omega
  calc δ⁻¹ * ‖iteratedFDeriv ℝ i (fun u => dirN (capT δ ν u)) u‖ ≤ δ⁻¹ * (K * δ ^ i) := by
        gcongr
    _ = K * δ ^ (i - 1) := by rw [hpow]; field_simp
    _ ≤ K := mul_le_of_le_one_right hK0 (pow_le_one₀ hδ0.le hδ1)

/-- The geometry of the chart: if the chart point is `√3 δ`-close to the centre, then
`|δ P_ν u|² ≤ 4 δ²`. -/
lemma norm_sq_perp_le_of_near {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {u : E} (h : ‖dirN (capT δ ν u) - ν‖ ^ 2 ≤ 3 * δ ^ 2) :
    ‖(δ • perpCLM ν) u‖ ^ 2 ≤ 4 * δ ^ 2 := by
  set x := capT δ ν u
  set a := ‖(δ • perpCLM ν) u‖ ^ 2
  set r := ‖x‖
  have hx0 : x ≠ 0 := capT_ne_zero hν δ u
  have hr0 : 0 < r := norm_pos_iff.2 hx0
  have hrr : r ^ 2 = 1 + a := norm_capT_sq hν δ u
  have ha0 : 0 ≤ a := by positivity
  have hr1 : 1 ≤ r := by nlinarith
  have hd : ‖dirN x - ν‖ ^ 2 = 2 - 2 * r⁻¹ := by
    rw [norm_sub_sq_real, norm_dirN hx0, hν, inner_dirN, real_inner_comm, inner_capT hν]
    ring
  rw [hd] at h
  have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
  have h2 : r * (2 - 3 * δ ^ 2) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left h hr0.le
    nlinarith
  set e := δ ^ 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 16 := by rw [he]; nlinarith
  have hy0 : 0 ≤ r * (1 - 3 / 2 * e) := mul_nonneg hr0.le (by linarith)
  have hy1 : r * (1 - 3 / 2 * e) ≤ 1 := by linarith
  have hyy : (r * (1 - 3 / 2 * e)) ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
  have hpoly : 1 ≤ (1 + 4 * e) * (1 - 3 / 2 * e) ^ 2 := by
    nlinarith [mul_nonneg he0.le he0.le, mul_nonneg (mul_nonneg he0.le he0.le) he0.le]
  by_contra hcon
  push Not at hcon
  have hX : 0 < (1 - 3 / 2 * e) ^ 2 := by have : 0 < 1 - 3 / 2 * e := by linarith
                                          positivity
  have := mul_lt_mul_of_pos_right (show 1 + 4 * e < 1 + a by linarith) hX
  have hyy' : (r * (1 - 3 / 2 * e)) ^ 2 = (1 + a) * (1 - 3 / 2 * e) ^ 2 := by
    rw [mul_pow, hrr]
  linarith

end Chart

/-! ### The explicit partition of unity -/

section Partition

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The bump `φ_ζ(x) = β(|x̂ - ζ|² / δ²)` about a centre `ζ`. -/
def capBumpR (δ : ℝ) (ζ x : E) : ℝ := bumpSq (δ⁻¹ • (dirN x - ζ))

/-- `Σ_ζ φ_ζ`. -/
def capSum (δ : ℝ) (s : Finset E) (x : E) : ℝ := ∑ ζ ∈ s, capBumpR δ ζ x

/-- The partition function `χ_ζ = φ_ζ / Σ_ζ' φ_ζ'`. -/
def capPart (δ : ℝ) (s : Finset E) (ζ x : E) : ℝ := capBumpR δ ζ x / capSum δ s x

/-- The profile of `χ_ν` in the rescaled chart about `ν`, cut off in the normal direction. -/
def capProfR (δ : ℝ) (s : Finset E) (ν u : E) : ℝ :=
  capPart δ s ν (capT δ ν u) * bumpSq ⟪ν, u⟫

lemma capBumpR_nonneg (δ : ℝ) (ζ x : E) : 0 ≤ capBumpR δ ζ x := bumpSq_nonneg _

lemma capBumpR_le_one (δ : ℝ) (ζ x : E) : capBumpR δ ζ x ≤ 1 := bumpSq_le_one _

lemma norm_smul_inv_sq {δ : ℝ} (hδ : 0 < δ) (v : E) : ‖δ⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / δ ^ 2 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]; field_simp

lemma capBumpR_eq_one {δ : ℝ} (hδ : 0 < δ) {ζ x : E} (h : ‖dirN x - ζ‖ < δ) :
    capBumpR δ ζ x = 1 := by
  refine sbump_eq_one ?_
  rw [norm_smul_inv_sq hδ, div_le_one (by positivity)]
  nlinarith [norm_nonneg (dirN x - ζ)]

lemma capBumpR_eq_zero {δ : ℝ} (hδ : 0 < δ) {ζ x : E} (h : 3 * δ ^ 2 ≤ ‖dirN x - ζ‖ ^ 2) :
    capBumpR δ ζ x = 0 := by
  refine sbump_eq_zero ?_
  rw [norm_smul_inv_sq hδ, le_div_iff₀ (by positivity)]
  exact h

lemma norm_sq_lt_of_capBumpR_ne_zero {δ : ℝ} (hδ : 0 < δ) {ζ x : E}
    (h : capBumpR δ ζ x ≠ 0) : ‖dirN x - ζ‖ ^ 2 < 3 * δ ^ 2 :=
  lt_of_not_ge fun h' => h (capBumpR_eq_zero hδ h')

lemma capSum_nonneg (δ : ℝ) (s : Finset E) (x : E) : 0 ≤ capSum δ s x :=
  Finset.sum_nonneg fun ζ _ => capBumpR_nonneg δ ζ x

lemma one_le_capSum {δ : ℝ} (hδ : 0 < δ) {s : Finset E}
    (hcov : ∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ) {x : E} (hx : x ≠ 0) :
    1 ≤ capSum δ s x := by
  obtain ⟨ζ, hζ, hd⟩ := hcov (dirN x) (norm_dirN hx)
  calc (1 : ℝ) = capBumpR δ ζ x := (capBumpR_eq_one hδ hd).symm
    _ ≤ capSum δ s x := Finset.single_le_sum (fun ζ' _ => capBumpR_nonneg δ ζ' x) hζ

lemma capPart_nonneg (δ : ℝ) (s : Finset E) (ζ x : E) : 0 ≤ capPart δ s ζ x :=
  div_nonneg (capBumpR_nonneg δ ζ x) (capSum_nonneg δ s x)

lemma sum_capPart {δ : ℝ} (hδ : 0 < δ) {s : Finset E}
    (hcov : ∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ) {x : E} (hx : x ≠ 0) :
    ∑ ζ ∈ s, capPart δ s ζ x = 1 := by
  simp only [capPart]
  rw [← Finset.sum_div]
  exact div_self (one_pos.trans_le (one_le_capSum hδ hcov hx)).ne'

lemma capPart_le_one {δ : ℝ} (hδ : 0 < δ) {s : Finset E}
    (hcov : ∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ) {ζ x : E} (hx : x ≠ 0) :
    capPart δ s ζ x ≤ 1 := by
  have h1 := one_le_capSum hδ hcov hx
  rw [capPart, div_le_one (by linarith)]
  exact (capBumpR_le_one δ ζ x).trans h1

lemma capPart_smul {δ : ℝ} (s : Finset E) (ζ : E) {c : ℝ} (hc : 0 < c) (x : E) :
    capPart δ s ζ (c • x) = capPart δ s ζ x := by
  simp only [capPart, capSum, capBumpR, dirN_smul hc]

/-- The cap bump about a unit centre vanishes on the closed half-space opposite to it. -/
lemma capBumpR_eq_zero_of_inner_nonpos {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {x : E} (hx : ⟪x, ν⟫ ≤ 0) : capBumpR δ ν x = 0 := by
  refine capBumpR_eq_zero hδ0 ?_
  rw [norm_sub_sq_real, hν, inner_dirN]
  have h1 : ‖x‖⁻¹ * ⟪x, ν⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
  nlinarith [norm_nonneg (dirN x)]

lemma capPart_eq_zero_of_inner_nonpos {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) (s : Finset E) {x : E} (hx : ⟪x, ν⟫ ≤ 0) : capPart δ s ν x = 0 := by
  rw [capPart, capBumpR_eq_zero_of_inner_nonpos hν hδ0 hδ1 hx, zero_div]

/-- On the rescaled gnomonic chart of the cone `⟨ξ, ν⟩ > 0` the profile reproduces `χ_ν`. -/
lemma capProfR_chart {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (s : Finset E) {ξ : E}
    (hξ : 0 < ⟪ξ, ν⟫) :
    capProfR δ s ν (δ⁻¹ • (⟪ξ, ν⟫⁻¹ • ξ - ν)) = capPart δ s ν ξ := by
  set u : E := δ⁻¹ • (⟪ξ, ν⟫⁻¹ • ξ - ν)
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hu : ⟪ν, u⟫ = 0 := by
    simp only [u, real_inner_smul_right, inner_sub_right, hνν, real_inner_comm ξ ν]
    rw [inv_mul_cancel₀ hξ.ne']; ring
  have hTu : capT δ ν u = ⟪ξ, ν⟫⁻¹ • ξ := by
    rw [capT, smul_apply, perpCLM_apply, hu, zero_smul, sub_zero]
    simp only [u, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
    abel
  rw [capProfR, hTu, capPart_smul s ν (inv_pos.2 hξ), hu, bumpSq, norm_zero,
    sbump_eq_one (by norm_num), mul_one]

/-- **Uniform smoothness, support and derivative bounds of the cap profiles**: the constant is
independent of `δ ∈ (0, 1/4]`, of the net, and of the centre. -/
theorem capProfR_bounds (N : ℕ) :
    ∃ Bp : ℝ, 0 < Bp ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 → ∀ {s : Finset E}, IsCapNet δ s →
      (∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ) → ∀ {ν : E}, ‖ν‖ = 1 →
      ContDiff ℝ ∞ (capProfR δ s ν) ∧ (∀ u, capProfR δ s ν u ≠ 0 → ‖u‖ ≤ 3) ∧
        ∀ k ≤ N, ∀ u, ‖iteratedFDeriv ℝ k (capProfR δ s ν) u‖ ≤ Bp := by
  obtain ⟨Mb, hMb1, hMb⟩ := exists_bound_bumpSq (F := E) N
  obtain ⟨Mc, hMc1, hMc⟩ := exists_bound_bumpSq (F := ℝ) N
  obtain ⟨K, hK1, hK⟩ := exists_bound_normalizer (m := m) N
  set Bb : ℝ := N ! * Mb * K ^ N with hBbdef
  have hN1 : (1 : ℝ) ≤ N ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hBb1 : 1 ≤ Bb := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hMb1)
    (one_le_pow₀ hK1)
  set D : ℝ := 5 ^ m * Bb with hDdef
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hBb1
  set Binv : ℝ := N ! * N ! * D ^ N with hBinvdef
  have hBinv1 : 1 ≤ Binv := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hN1)
    (one_le_pow₀ hD1)
  refine ⟨2 ^ N * (2 ^ N * (Bb * Binv) * Mc), by positivity, ?_⟩
  intro δ hδ0 hδ1 s hs hcov ν hν
  have hδ1' : δ ≤ 1 := by linarith
  set L := δ • perpCLM ν with hLdef
  have hΦ : ContDiff ℝ ∞ fun u => dirN (capT δ ν u) := contDiff_dirN_capT hν δ
  have hH : ∀ ζ : E, ContDiff ℝ ∞ fun u => δ⁻¹ • (dirN (capT δ ν u) - ζ) := fun ζ =>
    (hΦ.sub contDiff_const).const_smul δ⁻¹
  have hb : ∀ ζ : E, ContDiff ℝ ∞ fun u => capBumpR δ ζ (capT δ ν u) := fun ζ =>
    contDiff_bumpSq.comp (hH ζ)
  have hS : ContDiff ℝ ∞ fun u => capSum δ s (capT δ ν u) := ContDiff.sum fun ζ _ => hb ζ
  have hS1 : ∀ u, 1 ≤ capSum δ s (capT δ ν u) := fun u =>
    one_le_capSum hδ0 hcov (capT_ne_zero hν δ u)
  have hSinv : ContDiff ℝ ∞ fun u => (capSum δ s (capT δ ν u))⁻¹ :=
    hS.inv fun u => (one_pos.trans_le (hS1 u)).ne'
  have hc : ContDiff ℝ ∞ fun u : E => bumpSq ⟪ν, u⟫ :=
    contDiff_bumpSq.comp (innerSL ℝ ν).contDiff
  have hprof : capProfR δ s ν = fun u => (capBumpR δ ν (capT δ ν u)
      * (capSum δ s (capT δ ν u))⁻¹) * bumpSq ⟪ν, u⟫ := by
    funext u; simp only [capProfR, capPart, div_eq_mul_inv]
  have hP : ContDiff ℝ ∞ fun u => capBumpR δ ν (capT δ ν u) * (capSum δ s (capT δ ν u))⁻¹ :=
    (hb ν).mul hSinv
  refine ⟨?_, ?_, ?_⟩
  · rw [hprof]; exact hP.mul hc
  · intro u hu
    rw [hprof] at hu
    beta_reduce at hu
    have hb0 : capBumpR δ ν (capT δ ν u) ≠ 0 := fun h => hu (by rw [h]; ring)
    have hc0 : bumpSq ⟪ν, u⟫ ≠ 0 := fun h => hu (by rw [h]; ring)
    have hnear := norm_sq_lt_of_capBumpR_ne_zero hδ0 hb0
    have hL := norm_sq_perp_le_of_near hν hδ0 hδ1 hnear.le
    have hc3 : ‖⟪ν, u⟫‖ ^ 2 < 3 := lt_of_sbump_ne_zero hc0
    rw [Real.norm_eq_abs, sq_abs] at hc3
    have hLu : ‖L u‖ ^ 2 = δ ^ 2 * ‖perpCLM ν u‖ ^ 2 := by
      rw [hLdef, smul_apply, norm_smul, Real.norm_of_nonneg hδ0.le, mul_pow]
    rw [hLu] at hL
    have hP4 : ‖perpCLM ν u‖ ^ 2 ≤ 4 := le_of_mul_le_mul_left (by linarith) (pow_pos hδ0 2)
    have hu2 := norm_sq_eq_perp hν u
    nlinarith [norm_nonneg u]
  · intro k hk u
    by_cases hfar : 3 < ‖δ⁻¹ • (dirN (capT δ ν u) - ν)‖ ^ 2
    · have hopen : IsOpen {v : E | 3 < ‖δ⁻¹ • (dirN (capT δ ν v) - ν)‖ ^ 2} :=
        isOpen_lt continuous_const ((hH ν).continuous.norm.pow 2)
      have hev : capProfR δ s ν =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hfar] with v hv
        rw [hprof]
        simp only
        rw [show capBumpR δ ν (capT δ ν v) = 0 from sbump_eq_zero hv.le]
        ring
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, norm_iteratedFDeriv_zero_fun]
      positivity
    push Not at hfar
    have hnear : ‖dirN (capT δ ν u) - ν‖ ^ 2 ≤ 3 * δ ^ 2 := by
      rw [norm_smul_inv_sq hδ0, div_le_iff₀ (by positivity)] at hfar
      linarith
    have hLu : ‖L u‖ ≤ 1 := by
      have h4 := norm_sq_perp_le_of_near hν hδ0 hδ1 hnear
      have : ‖L u‖ ^ 2 ≤ 1 := h4.trans (by nlinarith)
      nlinarith [norm_nonneg (L u)]
    -- derivative bounds of the bumps
    have hbB : ∀ ζ : E, ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun u => capBumpR δ ζ (capT δ ν u)) u‖
        ≤ Bb := by
      intro ζ j hj
      have h := norm_iteratedFDeriv_comp_le (contDiff_bumpSq (F := E)) (hH ζ) (n := j)
        (by exact_mod_cast le_top) u (C := Mb) (D := K) (fun i hi => hMb i (hi.trans hj) _)
        (fun i hi1 hi => (norm_iteratedFDeriv_capH_le hν hδ0 hδ1' hK hLu ζ hi1
          (hi.trans hj)).trans (le_self_pow₀ hK1 (by omega)))
      have hMb0 : 0 ≤ Mb := by linarith
      calc _ = ‖iteratedFDeriv ℝ j (bumpSq ∘ fun u => δ⁻¹ • (dirN (capT δ ν u) - ζ)) u‖ := rfl
        _ ≤ j ! * Mb * K ^ j := h
        _ ≤ N ! * Mb * K ^ N := by
          gcongr
    have hbz : ∀ ζ : E, ∀ j : ℕ, 2 * δ < ‖dirN (capT δ ν u) - ζ‖ →
        iteratedFDeriv ℝ j (fun u => capBumpR δ ζ (capT δ ν u)) u = 0 := by
      intro ζ j hζ
      have hopen : IsOpen {v : E | 3 * δ ^ 2 < ‖dirN (capT δ ν v) - ζ‖ ^ 2} :=
        isOpen_lt continuous_const ((hΦ.continuous.sub continuous_const).norm.pow 2)
      have hmem : u ∈ {v : E | 3 * δ ^ 2 < ‖dirN (capT δ ν v) - ζ‖ ^ 2} := by
        show 3 * δ ^ 2 < ‖dirN (capT δ ν u) - ζ‖ ^ 2
        nlinarith
      have hev : (fun u => capBumpR δ ζ (capT δ ν u)) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with v hv
        exact capBumpR_eq_zero hδ0 hv.le
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      by_cases hj : j = 0
      · subst hj; ext v; simp
      · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply]
    -- the sum
    have hSB : ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun u => capSum δ s (capT δ ν u)) u‖ ≤ D := by
      intro j hj
      have hsum : iteratedFDeriv ℝ j (fun u => capSum δ s (capT δ ν u)) u
          = ∑ ζ ∈ s, iteratedFDeriv ℝ j (fun u => capBumpR δ ζ (capT δ ν u)) u := by
        simp only [capSum]
        rw [iteratedFDeriv_sum fun ζ _ => (hb ζ).of_le (by exact_mod_cast le_top),
          Finset.sum_apply]
      rw [hsum]
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not s
        (fun ζ => ‖dirN (capT δ ν u) - ζ‖ ≤ 2 * δ)]
      have hfar0 : ∑ ζ ∈ s.filter (fun ζ => ¬ ‖dirN (capT δ ν u) - ζ‖ ≤ 2 * δ),
          ‖iteratedFDeriv ℝ j (fun u => capBumpR δ ζ (capT δ ν u)) u‖ = 0 := by
        refine Finset.sum_eq_zero fun ζ hζ => ?_
        rw [hbz ζ j (lt_of_not_ge (Finset.mem_filter.1 hζ).2), norm_zero]
      rw [hfar0, add_zero]
      calc _ ≤ ∑ ζ ∈ s.filter (fun ζ => ‖dirN (capT δ ν u) - ζ‖ ≤ 2 * δ), Bb :=
            Finset.sum_le_sum fun ζ _ => hbB ζ j hj
        _ = (s.filter (fun ζ => ‖dirN (capT δ ν u) - ζ‖ ≤ 2 * δ)).card * Bb := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 ^ m * Bb := by
            gcongr
            exact_mod_cast hs.card_filter_le hδ0 (dirN (capT δ ν u))
    have hSinvB : ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun u => (capSum δ s (capT δ ν u))⁻¹) u‖
        ≤ Binv := by
      intro j hj
      refine (norm_iteratedFDeriv_inv_comp_le hS hS1 u hD1
        (fun i hi => hSB i (hi.trans hj))).trans ?_
      rw [hBinvdef]
      gcongr
    have hPB : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun u => capBumpR δ ν (capT δ ν u)
        * (capSum δ s (capT δ ν u))⁻¹) u‖ ≤ 2 ^ N * (Bb * Binv) := by
      intro j hj
      refine (norm_iteratedFDeriv_mul_le_of_bounds (hb ν) hSinv u
        (fun i hi => hbB ν i (hi.trans (hj.trans hk)))
        (fun i hi => hSinvB i (hi.trans (hj.trans hk)))).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hj.trans hk))
        (by positivity)
    have hcB : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun u : E => bumpSq ⟪ν, u⟫) u‖ ≤ Mc := by
      intro j hj
      have h := norm_iteratedFDeriv_comp_clm_le (contDiff_bumpSq (F := ℝ)) (innerSL ℝ ν) u j
      rw [innerSL_apply_norm, hν, one_pow, mul_one] at h
      exact h.trans (hMc j (hj.trans hk) _)
    rw [hprof]
    refine (norm_iteratedFDeriv_mul_le_of_bounds hP hc u hPB hcB).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)

end Partition

end VacuumTransport
