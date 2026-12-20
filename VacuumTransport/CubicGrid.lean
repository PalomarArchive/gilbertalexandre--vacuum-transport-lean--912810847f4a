module

public import VacuumTransport.ShrinkingBallConcrete

/-!
# Cubic localization on the actual lattice

The translates of the one-dimensional transition overlap in pairs. Normalizing a
transition and its complement before taking the product gives a single fixed smooth
profile. Its translates have cubed sum one, with uniform derivative estimates of all
orders including across the boundary of the box. The energy cells are unchanged.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff
noncomputable section

namespace VacuumTransport.CubicGrid

def cubePair (u : ℝ) : ℝ := u ^ 3 + (1 - u) ^ 3

private lemma den_pos (u : ℝ) : 0 < cubePair u := by
  unfold cubePair
  nlinarith [sq_nonneg (u - 1/2)]

def cubicWeight (u : ℝ) : ℝ := u * cubePair u ^ (-(1 / 3 : ℝ))

private lemma smooth_cubicWeight : ContDiff ℝ ∞ cubicWeight := by
  have hd : ContDiff ℝ ∞ cubePair :=
    (contDiff_id.pow 3).add ((contDiff_const.sub contDiff_id).pow 3)
  exact contDiff_id.mul (contDiff_iff_contDiffAt.2 fun x =>
    hd.contDiffAt.rpow_const_of_ne (den_pos x).ne')

private lemma cube_cubicWeight (u : ℝ) : cubicWeight u ^ 3 = u ^ 3 / cubePair u := by
  have h : (cubePair u ^ (-(1 / 3 : ℝ))) ^ 3 = (cubePair u)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (den_pos u).le,
      show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [cubicWeight, mul_pow, h, div_eq_mul_inv]

private lemma complementary (u : ℝ) : cubicWeight (1 - u) ^ 3 = 1 - cubicWeight u ^ 3 := by
  have hd : cubePair (1 - u) = cubePair u := by unfold cubePair; ring
  rw [cube_cubicWeight, cube_cubicWeight, hd]
  have h := (den_pos u).ne'
  field_simp
  unfold cubePair
  ring

/-- Scalar profile supported in the interval of radius one. -/
def η (t : ℝ) : ℝ := cubicWeight (latTheta t)

lemma smooth_η : ContDiff ℝ ∞ η := smooth_cubicWeight.comp contDiff_latTheta

lemma η_nonneg (t : ℝ) : 0 ≤ η t :=
  mul_nonneg (latTheta_nonneg t) (Real.rpow_nonneg (den_pos _).le _)

lemma η_le_one (t : ℝ) : η t ≤ 1 := by
  refine (pow_le_pow_iff_left₀ (η_nonneg t) zero_le_one (by decide : 3 ≠ 0)).mp ?_
  rw [η, cube_cubicWeight, one_pow, div_le_iff₀ (den_pos _), one_mul]
  exact le_add_of_nonneg_right (pow_nonneg (sub_nonneg.2 (latTheta_le_one t)) _)

lemma η_zero {t : ℝ} (ht : 1 ≤ |t|) : η t = 0 := by
  simp [η, cubicWeight, latTheta_eq_zero ht]

private def step (t : ℝ) : ℝ := cubicWeight (Real.smoothTransition t) ^ 3

private lemma step_zero {t : ℝ} (ht : t ≤ 0) : step t = 0 := by
  simp [step, Real.smoothTransition.zero_of_nonpos ht, cubicWeight]

private lemma step_one {t : ℝ} (ht : 1 ≤ t) : step t = 1 := by
  simp [step, Real.smoothTransition.one_of_one_le ht, cube_cubicWeight, cubePair]

private lemma η_cube (t : ℝ) : η t ^ 3 = step (t + 1) - step t := by
  rw [η, latTheta]
  rcases le_total t 0 with he | he
  · rw [step_zero he, Real.smoothTransition.zero_of_nonpos he, sub_zero, sub_zero]; rfl
  · have ht : 1 ≤ t + 1 := by linarith
    rw [step_one ht, Real.smoothTransition.one_of_one_le ht, complementary]; rfl

theorem sum_η_cube (N : ℕ) {t : ℝ} (ht : |t| ≤ N) :
    ∑ j ∈ Finset.range (2 * N + 1), η (t - ((j : ℝ) - N)) ^ 3 = 1 := by
  have hf : ∀ j : ℕ, η (t - ((j : ℝ) - N)) ^ 3 =
      step (t + N + 1 - j) - step (t + N + 1 - (j + 1 : ℕ)) := fun j => by
    rw [η_cube]; push_cast; ring_nf
  simp_rw [hf]
  rw [Finset.sum_range_sub' (fun j : ℕ => step (t + N + 1 - j))]
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  push_cast
  rw [step_one (by linarith), step_zero (by linarith), sub_zero]

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- One profile for all cubes, also in rescaled coordinates. -/
def profile (x : E) : ℝ := ∏ a, η (x a)

theorem smooth_profile : ContDiff ℝ ∞ (profile (m := m)) := by
  unfold profile
  exact contDiff_prod fun a _ => smooth_η.comp
    (EuclideanSpace.proj (𝕜 := ℝ) a : E →L[ℝ] ℝ).contDiff

theorem compact_profile : HasCompactSupport (profile (m := m)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := fun _ : Fin m => (-1:ℝ))
    (b := fun _ => 1) |>.image (PiLp.continuous_toLp 2 _)) ?_
  intro x hx
  by_contra he
  refine hx ⟨WithLp.ofLp x, ?_, rfl⟩
  have h : ∀ a, |x a| ≤ 1 := fun a => le_of_not_gt fun h' =>
    he (Finset.prod_eq_zero (Finset.mem_univ a) (η_zero h'.le))
  exact ⟨fun a => (abs_le.1 (h a)).1, fun a => (abs_le.1 (h a)).2⟩

/-- Translated, dilated bump in physical coordinates. -/
def bump (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) : ℝ :=
  profile (ρ⁻¹ • (x - cellCenter ρ N k))

theorem bump_formula {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) (x : E) :
    bump ρ N k x = ∏ a, η (x a / ρ - ((k a : ℝ) - N)) := by
  unfold bump profile
  refine Finset.prod_congr rfl fun a _ => congrArg η ?_
  change ρ⁻¹ * (x a - ρ * ((k a : ℝ) - N)) = _
  field_simp

theorem cubic_partition {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {x : E} (hx : ∀ a, |x a| ≤ ρ * N) :
    ∑ k ∈ latBox N, bump ρ N k x ^ 3 = 1 := by
  classical
  simp_rw [bump_formula hρ, ← Finset.prod_pow]
  unfold latBox
  rw [← Finset.prod_univ_sum (fun _ => Finset.range (2 * N + 1))
    (fun a j => η (x a / ρ - ((j : ℝ) - N)) ^ 3)]
  refine Finset.prod_eq_one fun a _ => sum_η_cube N ?_
  rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ, mul_comm]
  exact hx a

theorem smooth_bump (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) :
    ContDiff ℝ ∞ (bump ρ N k) :=
  smooth_profile.comp ((contDiff_const (c := ρ⁻¹) : ContDiff ℝ ∞ (fun _ : E => ρ⁻¹)).smul
    (contDiff_id.sub (contDiff_const (c := cellCenter ρ N k))))

theorem bump_range (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) :
    bump ρ N k x ∈ Icc (0:ℝ) 1 := by
  unfold bump profile
  exact ⟨Finset.prod_nonneg (fun _ _ => η_nonneg _),
    Finset.prod_le_one₀ (fun _ _ => η_nonneg _) fun _ _ => η_le_one _⟩

theorem bump_support {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) :
    tsupport (bump ρ N k) ⊆ cell ρ N k := by
  refine closure_minimal ?_ (isClosed_cell _ _ _)
  intro x hx
  rw [mem_cell]
  intro a
  have ht : |x a - ρ * ((k a : ℝ) - N)| / ρ < 1 := by
    by_contra! he
    nth_rw 2 [← abs_of_pos hρ] at he
    rw [← abs_div, show (x a - ρ * ((k a : ℝ) - N)) / ρ =
      x a / ρ - ((k a : ℝ) - N) by field_simp] at he
    apply hx
    rw [bump_formula hρ]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (η_zero he)
  simpa only [one_mul] using ((div_lt_iff₀ hρ).1 ht).le

theorem bump_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ (N : ℕ) (k : Fin m → ℕ) (x : E),
      ‖iteratedFDeriv ℝ n (bump ρ N k) x‖ ≤ ρ⁻¹ ^ n * C := by
  obtain ⟨C, hC⟩ := ((compact_profile (m := m)).iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    (smooth_profile.continuous_iteratedFDeriv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro ρ hρ N k x
  unfold bump
  rw [iteratedFDeriv_comp_sub (f := fun z => profile (m := m) (ρ⁻¹ • z)),
    iteratedFDeriv_comp_const_smul ρ⁻¹ (smooth_profile.of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-- Actual pieces of a fixed test function. -/
def piece (ζ : E → ℝ) (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) : ℝ :=
  bump ρ N k x * ζ x

theorem smooth_piece {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) :
    ContDiff ℝ ∞ (piece ζ ρ N k) :=
  (smooth_bump _ _ _).mul hζ

theorem piece_support (ζ : E → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) :
    tsupport (piece ζ ρ N k) ⊆ cell ρ N k ∩ tsupport ζ :=
  subset_inter (tsupport_mul_subset_left.trans (bump_support hρ _ _)) tsupport_mul_subset_right

theorem piece_partition {ζ : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ)
    (hbox : ∀ x, ζ x ≠ 0 → ∀ a, |x a| ≤ ρ * N) (x : E) :
    ∑ k ∈ latBox N, piece ζ ρ N k x ^ 3 = ζ x ^ 3 := by
  by_cases hx : ζ x = 0
  · simp [piece, hx]
  simp only [piece, mul_pow]
  rw [← Finset.sum_mul, cubic_partition hρ N (hbox x hx), one_mul]

/-- Derivative constants depend only on dimension, order and the fixed test function.
In particular they are uniform in the index and in the total size of the box. -/
theorem piece_derivatives {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ (N : ℕ) (k : Fin m → ℕ) (x : E),
      ‖iteratedFDeriv ℝ n (piece ζ ρ N k) x‖ ≤ ρ⁻¹ ^ n * C := by
  choose A hA ha using (bump_derivatives (m := m))
  have h : ∀ i : ℕ, ∃ B : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ i ζ x‖ ≤ B := fun i =>
    (hc.iteratedFDeriv i).exists_bound_of_continuous (hζ.continuous_iteratedFDeriv (by simp))
  choose B hb using h
  have hB (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hb i 0)
  refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A i * B (n-i),
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB _), ?_⟩
  intro ρ hρ hρ1 N k x
  rw [Finset.mul_sum]
  refine (norm_iteratedFDeriv_mul_le (smooth_bump ρ N k) hζ x (n := n) (by simp)).trans
    (Finset.sum_le_sum fun i hi => ?_)
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp := pow_le_pow_right₀ (one_le_inv₀ hρ |>.mpr hρ1) hin
  calc
    _ ≤ (n.choose i : ℝ) * (ρ⁻¹ ^ n * A i) * B (n-i) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        ((ha i ρ hρ N k x).trans (mul_le_mul_of_nonneg_right hp (hA i))) (by positivity))
        (hb _ x) (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hA _)))
    _ = _ := by ring

/-- Normalized test functions are uniformly smooth on the rescaled ball. -/
theorem rescaled_derivatives {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ (N : ℕ) (k : Fin m → ℕ) (y : E),
      ‖iteratedFDeriv ℝ n (fun z => piece ζ ρ N k (cellCenter ρ N k + ρ • z)) y‖ ≤ C := by
  obtain ⟨C, hC, he⟩ := piece_derivatives hζ hc n
  refine ⟨C, hC, ?_⟩
  intro ρ hρ hρ1 N k y
  have h : ContDiff ℝ n (fun z => piece ζ ρ N k (cellCenter ρ N k + z)) :=
    (smooth_piece hζ ρ N k).comp (contDiff_const.add contDiff_id) |>.of_le (by simp)
  rw [iteratedFDeriv_comp_const_smul ρ h]
  dsimp only
  rw [iteratedFDeriv_comp_add_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (he ρ hρ hρ1 N k _) (by positivity : 0 ≤ ρ ^ n)).trans
    (by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul])

end VacuumTransport.CubicGrid
