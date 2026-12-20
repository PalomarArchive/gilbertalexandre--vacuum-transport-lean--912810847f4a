module

public import VacuumTransport.Microlocal.Symbols

/-!
# Tent partitions of unity and quasi-interpolation

The countable family of test functions behind the defect-measure construction.

* **The hat function** `hat t = max 0 (1 − |t|)`, with the explicit two-term formula
  `hat (t − k) = [k = ⌊t⌋](1 − {t}) + [k = ⌊t⌋ + 1]{t}` (`hat_sub_int`), hence
  `Σ_{|k| ≤ N} hat (t − k) = 1` for `|t| ≤ N − 1` and `≤ 1` always.
* **Tent functions** `tent δ i x = Πⱼ hat (xⱼ/δ − iⱼ)` on `ℝ^m`, `i ∈ ℤ^m`: continuous, valued in
  `[0, 1]`, supported in the cube of side `2δ` around the grid point `δ i`
  (`norm_sub_gridPt_le`), and a partition of unity on large boxes (`sum_tent_eq_one`).
* **Quasi-interpolation** `interp δ N ψ = Σ_{i ∈ box N} ψ(δ i) tent δ i` and its spherical version
  `interpS δ N σ = Σⱼ σ(δ j / |δ j|) tent δ j`: uniform errors controlled by the modulus of
  continuity at scale `√m δ` (`norm_sub_interp_le`, `norm_sub_interpS_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### The hat function -/

/-- The hat function `max 0 (1 − |t|)`. -/
def hat (t : ℝ) : ℝ := max 0 (1 - |t|)

lemma hat_nonneg (t : ℝ) : 0 ≤ hat t := le_max_left _ _

lemma hat_le_one (t : ℝ) : hat t ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg t])

lemma continuous_hat : Continuous hat := continuous_const.max (continuous_const.sub continuous_abs)

lemma abs_lt_one_of_hat_ne_zero {t : ℝ} (h : hat t ≠ 0) : |t| < 1 := by
  by_contra h'
  push Not at h'
  exact h (max_eq_left (by linarith))

/-- The two-term formula `hat (t − k) = [k = ⌊t⌋](1 − {t}) + [k = ⌊t⌋ + 1]{t}`. -/
lemma hat_sub_int (t : ℝ) (k : ℤ) :
    hat (t - k) = (if k = ⌊t⌋ then 1 - (t - ⌊t⌋) else 0) +
      (if k = ⌊t⌋ + 1 then t - ⌊t⌋ else 0) := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases lt_trichotomy k ⌊t⌋ with hk | rfl | hk
  · have hk' : k + 1 ≤ ⌊t⌋ := hk
    have hk'' : (k : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast hk'
    simp only [show k ≠ ⌊t⌋ by omega, show k ≠ ⌊t⌋ + 1 by omega, ↓reduceIte, add_zero]
    refine max_eq_left ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp only [↓reduceIte, show ⌊t⌋ ≠ ⌊t⌋ + 1 by omega, add_zero]
    unfold hat
    rw [abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)
  · rcases eq_or_lt_of_le (show ⌊t⌋ + 1 ≤ k from hk) with hk1 | hk1
    · subst hk1
      simp only [show ⌊t⌋ + 1 ≠ ⌊t⌋ by omega, ↓reduceIte, zero_add]
      unfold hat
      push_cast
      rw [abs_of_neg (show t - ((⌊t⌋ : ℝ) + 1) < 0 by linarith),
        max_eq_right (show (0 : ℝ) ≤ 1 - -(t - ((⌊t⌋ : ℝ) + 1)) by linarith)]
      ring
    · have hk'' : (⌊t⌋ : ℝ) + 2 ≤ k := by exact_mod_cast (show ⌊t⌋ + 2 ≤ k by omega)
      simp only [show k ≠ ⌊t⌋ by omega, show k ≠ ⌊t⌋ + 1 by omega, ↓reduceIte, add_zero]
      refine max_eq_left ?_
      rw [abs_of_neg (by linarith)]; linarith

lemma sum_hat_eq (s : Finset ℤ) (t : ℝ) :
    ∑ k ∈ s, hat (t - k) = (if ⌊t⌋ ∈ s then 1 - (t - ⌊t⌋) else 0) +
      (if ⌊t⌋ + 1 ∈ s then t - ⌊t⌋ else 0) := by
  simp only [hat_sub_int, Finset.sum_add_distrib, Finset.sum_ite_eq']

lemma sum_hat_le_one (s : Finset ℤ) (t : ℝ) : ∑ k ∈ s, hat (t - k) ≤ 1 := by
  rw [sum_hat_eq]
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  split_ifs <;> linarith

/-- **Partition of unity in one variable**: `Σ_{|k| ≤ N} hat (t − k) = 1` for `|t| ≤ N − 1`. -/
lemma sum_hat_eq_one {N : ℕ} {t : ℝ} (ht : |t| ≤ (N : ℝ) - 1) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, hat (t - k) = 1 := by
  rw [sum_hat_eq]
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rw [abs_le] at ht
  have hlo : -(N : ℤ) ≤ ⌊t⌋ := by
    have : ((-(N : ℤ) : ℤ) : ℝ) < ⌊t⌋ + 1 := by push_cast; linarith
    have : -(N : ℤ) < ⌊t⌋ + 1 := by exact_mod_cast this
    omega
  have hhi : ⌊t⌋ + 1 ≤ (N : ℤ) := by
    have : (⌊t⌋ : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have : (⌊t⌋ : ℤ) ≤ (N : ℤ) - 1 := by exact_mod_cast this
    omega
  simp only [Finset.mem_Icc, hlo, hhi, show ⌊t⌋ ≤ (N : ℤ) by omega,
    show -(N : ℤ) ≤ ⌊t⌋ + 1 by omega, and_self, ↓reduceIte]
  ring

/-! ### Tent functions on `ℝ^m` -/

/-- The grid point `δ i ∈ ℝ^m`. -/
def gridPt (δ : ℝ) (i : Fin m → ℤ) : Rm m := WithLp.toLp 2 (fun j => δ * (i j : ℝ))

lemma gridPt_apply (δ : ℝ) (i : Fin m → ℤ) (j : Fin m) : gridPt δ i j = δ * i j :=
  PiLp.toLp_apply 2 _ _ j

/-- The tent function `Ψ_{δ,i}(x) = Πⱼ hat (xⱼ/δ − iⱼ)`. -/
def tent (δ : ℝ) (i : Fin m → ℤ) (x : Rm m) : ℝ := ∏ j, hat (x j / δ - i j)

/-- The index box `{−N, …, N}^m`. -/
def box (N : ℕ) : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

lemma tent_nonneg (δ : ℝ) (i : Fin m → ℤ) (x : Rm m) : 0 ≤ tent δ i x :=
  Finset.prod_nonneg fun _ _ => hat_nonneg _

lemma tent_le_one (δ : ℝ) (i : Fin m → ℤ) (x : Rm m) : tent δ i x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => hat_nonneg _) fun _ _ => hat_le_one _

lemma continuous_tent (δ : ℝ) (i : Fin m → ℤ) : Continuous (tent δ i) :=
  continuous_finsetProd _ fun j _ => continuous_hat.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j).continuous).div_const δ).sub
      continuous_const)

lemma sum_tent (δ : ℝ) (N : ℕ) (x : Rm m) :
    ∑ i ∈ box N, tent δ i x = ∏ j, ∑ k ∈ Finset.Icc (-(N : ℤ)) N, hat (x j / δ - k) :=
  (Finset.prod_univ_sum (fun _ => Finset.Icc (-(N : ℤ)) N) fun j k => hat (x j / δ - k)).symm

lemma sum_tent_le_one (δ : ℝ) (N : ℕ) (x : Rm m) : ∑ i ∈ box N, tent δ i x ≤ 1 := by
  rw [sum_tent]
  exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hat_nonneg _)
    fun _ _ => sum_hat_le_one _ _

lemma sum_tent_nonneg (δ : ℝ) (N : ℕ) (x : Rm m) : 0 ≤ ∑ i ∈ box N, tent δ i x :=
  Finset.sum_nonneg fun _ _ => tent_nonneg _ _ _

/-- **Partition of unity on `ℝ^m`**: `Σ_{i ∈ box N} tent δ i x = 1` when `|xⱼ| ≤ δ(N − 1)`. -/
lemma sum_tent_eq_one {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {x : Rm m}
    (hx : ∀ j, |x j| ≤ δ * ((N : ℝ) - 1)) : ∑ i ∈ box N, tent δ i x = 1 := by
  rw [sum_tent]
  refine Finset.prod_eq_one fun j _ => sum_hat_eq_one ?_
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ, mul_comm]
  exact hx j

lemma abs_coord_le_norm (x : Rm m) (j : Fin m) : |x j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x j

/-- **Locality**: `tent δ i x ≠ 0` forces `|xⱼ − δ iⱼ| < δ` for every coordinate. -/
lemma abs_sub_lt_of_tent_ne_zero {δ : ℝ} (hδ : 0 < δ) {i : Fin m → ℤ} {x : Rm m}
    (h : tent δ i x ≠ 0) (j : Fin m) : |x j - δ * i j| < δ := by
  have hj : hat (x j / δ - i j) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have := abs_lt_one_of_hat_ne_zero hj
  rw [show x j / δ - i j = (x j - δ * i j) / δ by field_simp, abs_div, abs_of_pos hδ,
    div_lt_one hδ] at this
  exact this

lemma norm_le_sqrt_mul_of_abs_le {v : Rm m} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, |v j| ≤ c) :
    ‖v‖ ≤ Real.sqrt m * c := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg m)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j, ‖v.ofLp j‖ ^ 2 ≤ ∑ _j : Fin m, c ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = m * c ^ 2 := by simp

/-- `tent δ i x ≠ 0 ⇒ |x − δ i| ≤ √m δ`. -/
lemma norm_sub_gridPt_le {δ : ℝ} (hδ : 0 < δ) {i : Fin m → ℤ} {x : Rm m}
    (h : tent δ i x ≠ 0) : ‖x - gridPt δ i‖ ≤ Real.sqrt m * δ := by
  refine norm_le_sqrt_mul_of_abs_le hδ.le fun j => ?_
  have : (x - gridPt δ i) j = x j - δ * i j := by
    rw [PiLp.sub_apply, gridPt_apply]
  rw [this]
  exact (abs_sub_lt_of_tent_ne_zero hδ h j).le

/-! ### Quasi-interpolation -/

/-- **Spatial quasi-interpolant** `I ψ = Σ_{i ∈ box N} ψ(δ i) tent δ i`. -/
def interp (δ : ℝ) (N : ℕ) (ψ : Rm m → ℂ) (x : Rm m) : ℂ :=
  ∑ i ∈ box N, ψ (gridPt δ i) * (tent δ i x : ℂ)

lemma norm_interp_le (δ : ℝ) (N : ℕ) {ψ : Rm m → ℂ} {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : Rm m) :
    ‖interp δ N ψ x‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ box N, ‖ψ (gridPt δ i) * (tent δ i x : ℂ)‖ ≤ ∑ i ∈ box N, B * tent δ i x :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_right (hB _) (tent_nonneg _ _ _)
    _ = B * ∑ i ∈ box N, tent δ i x := (Finset.mul_sum _ _ _).symm
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (sum_tent_le_one _ _ _) hB0
    _ = B := mul_one B

/-- **Quasi-interpolation error**: if `ψ` vanishes outside the box `|xⱼ| ≤ δ(N − 1)` and varies by
at most `ε` at distance `√m δ`, then `|ψ − I ψ| ≤ ε`. -/
lemma norm_sub_interp_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {ψ : Rm m → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hsupp : ∀ x, ψ x ≠ 0 → ∀ j, |x j| ≤ δ * ((N : ℝ) - 1))
    (hunif : ∀ x y : Rm m, dist x y ≤ Real.sqrt m * δ → ‖ψ x - ψ y‖ ≤ ε) (x : Rm m) :
    ‖ψ x - interp δ N ψ x‖ ≤ ε := by
  have e : ψ x - interp δ N ψ x = ψ x * (1 - ∑ i ∈ box N, (tent δ i x : ℂ)) +
      ∑ i ∈ box N, (ψ x - ψ (gridPt δ i)) * (tent δ i x : ℂ) := by
    simp only [interp, sub_mul, Finset.sum_sub_distrib, mul_sub, mul_one, Finset.mul_sum]
    ring
  have h1 : ψ x * (1 - ∑ i ∈ box N, (tent δ i x : ℂ)) = 0 := by
    by_cases hψ : ψ x = 0
    · rw [hψ, zero_mul]
    · have := sum_tent_eq_one hδ (hsupp x hψ)
      rw [← Complex.ofReal_sum, this, Complex.ofReal_one, sub_self, mul_zero]
  rw [e, h1, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ box N, ‖(ψ x - ψ (gridPt δ i)) * (tent δ i x : ℂ)‖ ≤
        ∑ i ∈ box N, ε * tent δ i x := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _ _)]
          by_cases h0 : tent δ i x = 0
          · rw [h0, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (hunif x _ (by
              rw [dist_eq_norm]; exact norm_sub_gridPt_le hδ h0)) (tent_nonneg _ _ _)
    _ = ε * ∑ i ∈ box N, tent δ i x := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (sum_tent_le_one _ _ _) hε
    _ = ε := mul_one ε

/-- **Spherical quasi-interpolant** `J σ = Σⱼ σ(δ j/|δ j|) tent δ j`. -/
def interpS (δ : ℝ) (N : ℕ) (σ : Rm m → ℂ) (ω : Rm m) : ℂ :=
  ∑ j ∈ box N, σ (‖gridPt δ j‖⁻¹ • gridPt δ j) * (tent δ j ω : ℂ)

lemma norm_interpS_le (δ : ℝ) (N : ℕ) {σ : Rm m → ℂ} {B : ℝ} (hB : ∀ ω, ‖σ ω‖ ≤ B)
    (ω : Rm m) : ‖interpS δ N σ ω‖ ≤ B :=
  norm_interp_le δ N (ψ := fun v => σ (‖v‖⁻¹ • v)) (fun _ => hB _) ω

/-- **Spherical quasi-interpolation error**: on the unit sphere, `|σ − J σ| ≤ ε` when `σ` varies by
at most `ε` at distance `2√m δ` on the sphere, `√m δ < 1` and `δ(N − 1) ≥ 1`. -/
lemma norm_sub_interpS_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : Real.sqrt m * δ < 1) {N : ℕ}
    (hN : 1 ≤ δ * ((N : ℝ) - 1)) {σ : Rm m → ℂ} {ε : ℝ}
    (hunif : ∀ ω ω' : Rm m, ‖ω‖ = 1 → ‖ω'‖ = 1 → dist ω ω' ≤ 2 * (Real.sqrt m * δ) →
      ‖σ ω - σ ω'‖ ≤ ε) {ω : Rm m} (hω : ‖ω‖ = 1) :
    ‖σ ω - interpS δ N σ ω‖ ≤ ε := by
  have hsum : ∑ j ∈ box N, tent δ j ω = 1 :=
    sum_tent_eq_one hδ fun j => (abs_coord_le_norm ω j).trans (hω.trans_le hN)
  have e : σ ω - interpS δ N σ ω =
      ∑ j ∈ box N, (σ ω - σ (‖gridPt δ j‖⁻¹ • gridPt δ j)) * (tent δ j ω : ℂ) := by
    have h1 : σ ω = ∑ j ∈ box N, σ ω * (tent δ j ω : ℂ) := by
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, mul_one]
    conv_lhs => rw [h1]
    simp only [interpS, ← Finset.sum_sub_distrib, sub_mul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ box N, ‖(σ ω - σ (‖gridPt δ j‖⁻¹ • gridPt δ j)) * (tent δ j ω : ℂ)‖ ≤
        ∑ j ∈ box N, ε * tent δ j ω := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _ _)]
          by_cases h0 : tent δ j ω = 0
          · rw [h0, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ (tent_nonneg _ _ _)
            have hd := norm_sub_gridPt_le hδ h0
            have hp : gridPt δ j ≠ 0 := by
              rintro hp
              rw [hp, sub_zero, hω] at hd
              linarith
            have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
            refine hunif ω _ hω (norm_normalize hp) ?_
            rw [dist_eq_norm]
            have := norm_normalize_sub_le (y := gridPt δ j) hω0
            rw [hω, inv_one, one_smul, div_one, norm_sub_rev] at this
            have hd' : ‖gridPt δ j - ω‖ ≤ Real.sqrt m * δ := by rw [norm_sub_rev]; exact hd
            linarith
    _ = ε * ∑ j ∈ box N, tent δ j ω := (Finset.mul_sum _ _ _).symm
    _ = ε := by rw [hsum, mul_one]

end VacuumTransport.Microlocal
