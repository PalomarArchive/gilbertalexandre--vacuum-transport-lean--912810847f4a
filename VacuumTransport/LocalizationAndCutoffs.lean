module

public import VacuumTransport.MultiscaleLimits
public import VacuumTransport.GeneralLorentzian

/-!
# Smooth cutoffs for the cubic localization

The two cube roots in (M11) recover an arbitrary signed test as a
difference of cubes. Normalizing a finite family gives a partition by
cubes on its positive locus.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology Set Finset
open scoped ContDiff

noncomputable section

namespace VacuumTransport

/-! ### Lemma M11(3): smooth cube-root cutoffs -/

section CubeRoot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ζ₁ = χ₀ (κ₀ + φ)^{1/3}`. -/
def cubeRootCutoff (χ₀ φ : E → ℝ) (κ₀ : ℝ) : E → ℝ :=
  fun x => χ₀ x * (κ₀ + φ x) ^ (1 / 3 : ℝ)

/-- `ζ₂ = χ₀ κ₀^{1/3}`. -/
def cubeRootConst (χ₀ : E → ℝ) (κ₀ : ℝ) : E → ℝ :=
  fun x => χ₀ x * κ₀ ^ (1 / 3 : ℝ)

lemma rpow_third_cube {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

variable {χ₀ φ : E → ℝ} {κ₀ : ℝ}

/-- `κ₀ + φ > 0` everywhere. -/
lemma kappa_add_pos (hκ : ∀ x, |φ x| < κ₀) (x : E) : 0 < κ₀ + φ x := by
  have := hκ x; rw [abs_lt] at this; linarith

theorem cubeRootCutoff_contDiff (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ₀)
    (hκ : ∀ x, |φ x| < κ₀) : ContDiff ℝ ∞ (cubeRootCutoff χ₀ φ κ₀) := by
  refine hχ.mul ?_
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_const.add hφ.contDiffAt).rpow_const_of_ne (kappa_add_pos hκ x).ne'

theorem cubeRootConst_contDiff (hχ : ContDiff ℝ ∞ χ₀) : ContDiff ℝ ∞ (cubeRootConst χ₀ κ₀) :=
  hχ.mul contDiff_const

theorem cubeRootCutoff_hasCompactSupport (hχ : HasCompactSupport χ₀) :
    HasCompactSupport (cubeRootCutoff χ₀ φ κ₀) := hχ.mul_right

theorem cubeRootConst_hasCompactSupport (hχ : HasCompactSupport χ₀) :
    HasCompactSupport (cubeRootConst χ₀ κ₀) := hχ.mul_right

/-- **Lemma M11(3)**: `ζ₁³ − ζ₂³ = φ` when `χ₀ = 1` on the support of `φ`. -/
theorem cube_sub_cube (hsupp : ∀ x ∈ Function.support φ, χ₀ x = 1) (hκ : ∀ x, |φ x| < κ₀)
    (x : E) : cubeRootCutoff χ₀ φ κ₀ x ^ 3 - cubeRootConst χ₀ κ₀ x ^ 3 = φ x := by
  have hκ0 : 0 ≤ κ₀ := (abs_nonneg _).trans (hκ x).le
  simp only [cubeRootCutoff, cubeRootConst, mul_pow, rpow_third_cube (kappa_add_pos hκ x).le,
    rpow_third_cube hκ0]
  by_cases hx : φ x = 0
  · rw [hx]; ring
  · rw [hsupp x hx]; ring

/-- **Lemma M11(3), all clauses together.** -/
theorem lem_M11_cube_root (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ₀)
    (hχc : HasCompactSupport χ₀) (hsupp : ∀ x ∈ Function.support φ, χ₀ x = 1)
    (hκ : ∀ x, |φ x| < κ₀) :
    (∀ x, 0 < κ₀ + φ x) ∧ ContDiff ℝ ∞ (cubeRootCutoff χ₀ φ κ₀) ∧
      ContDiff ℝ ∞ (cubeRootConst χ₀ κ₀) ∧ HasCompactSupport (cubeRootCutoff χ₀ φ κ₀) ∧
      HasCompactSupport (cubeRootConst χ₀ κ₀) ∧
      ∀ x, cubeRootCutoff χ₀ φ κ₀ x ^ 3 - cubeRootConst χ₀ κ₀ x ^ 3 = φ x :=
  ⟨kappa_add_pos hκ, cubeRootCutoff_contDiff hφ hχ hκ, cubeRootConst_contDiff hχ,
    cubeRootCutoff_hasCompactSupport hχc, cubeRootConst_hasCompactSupport hχc,
    cube_sub_cube hsupp hκ⟩

end CubeRoot

/-! ### The cubic partition of unity -/

section Partition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- `Σ(x) = Σ_j ψ_j(x)³`. -/
def cubeSum (ψ : ι → E → ℝ) : E → ℝ := fun x => ∑ j, ψ j x ^ 3

/-- `η_j = ψ_j Σ^{-1/3}`. -/
def cubicBump (ψ : ι → E → ℝ) (j : ι) : E → ℝ :=
  fun x => ψ j x * cubeSum ψ x ^ (-(1 / 3 : ℝ))

variable {ψ : ι → E → ℝ}

theorem cubeSum_contDiff (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) : ContDiff ℝ ∞ (cubeSum ψ) := by
  have : ContDiff ℝ ∞ (fun x => ∑ k, ψ k x ^ 3) := ContDiff.sum fun k _ => (hψ k).pow 3
  exact this

theorem cubicBump_contDiffOn (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (j : ι) :
    ContDiffOn ℝ ∞ (cubicBump ψ j) {x | 0 < cubeSum ψ x} := fun _x hx =>
  ((hψ j).contDiffAt.mul ((cubeSum_contDiff hψ).contDiffAt.rpow_const_of_ne
    (ne_of_gt hx))).contDiffWithinAt

/-- **Cubic partition of unity**: `Σ_j η_j³ = 1` wherever `Σ > 0`. -/
theorem cubicBump_sum_cube {x : E} (hx : 0 < cubeSum ψ x) : ∑ j, cubicBump ψ j x ^ 3 = 1 := by
  have h3 : (cubeSum ψ x ^ (-(1 / 3 : ℝ))) ^ 3 = (cubeSum ψ x)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, show (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 by
      norm_num, Real.rpow_neg_one]
  simp only [cubicBump, mul_pow, h3]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hx.ne'

/-- With `ζ_j = η_j ζ`: `Σ_j ζ_j³ = ζ³` wherever `Σ > 0`. -/
theorem cubicBump_mul_sum_cube {x : E} (hx : 0 < cubeSum ψ x) (ζ : E → ℝ) :
    ∑ j, (cubicBump ψ j x * ζ x) ^ 3 = ζ x ^ 3 := by
  simp only [mul_pow]
  rw [← Finset.sum_mul, cubicBump_sum_cube hx, one_mul]

/-- **The partition on a compact set** `K` on which `Σ ≥ 1`. -/
theorem cubic_partition_on (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) {K : Set E}
    (hK : ∀ x ∈ K, 1 ≤ cubeSum ψ x) (ζ : E → ℝ) :
    (∀ j, ContDiffOn ℝ ∞ (cubicBump ψ j) {x | 0 < cubeSum ψ x}) ∧
      IsOpen {x | 0 < cubeSum ψ x} ∧ K ⊆ {x | 0 < cubeSum ψ x} ∧
      (∀ x ∈ K, ∑ j, cubicBump ψ j x ^ 3 = 1) ∧
      ∀ x ∈ K, ∑ j, (cubicBump ψ j x * ζ x) ^ 3 = ζ x ^ 3 :=
  ⟨cubicBump_contDiffOn hψ, isOpen_lt continuous_const (cubeSum_contDiff hψ).continuous,
    fun x hx => lt_of_lt_of_le one_pos (hK x hx),
    fun x hx => cubicBump_sum_cube (lt_of_lt_of_le one_pos (hK x hx)),
    fun x hx => cubicBump_mul_sum_cube (lt_of_lt_of_le one_pos (hK x hx)) ζ⟩

end Partition

/-! ### Non-vacuity of the cutoff lemmas -/

section CutoffWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bump `1` on `closedBall 0 r`, supported in `ball 0 R`. -/
def stdBump (r R : ℝ) (hr : 0 < r) (hR : r < R) : ContDiffBump (0 : E) := ⟨r, R, hr, hR⟩

lemma stdBump_contDiff (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ContDiff ℝ ∞ (stdBump (E := E) r R hr hR : E → ℝ) :=
  (stdBump (E := E) r R hr hR).contDiff (n := ⊤)

/-- **Witness for Lemma M11(3)**: a nonzero bump `φ`, a cutoff `χ₀` equal to one on its support
and `κ₀ = 2` satisfy every hypothesis, and `ζ₁³ − ζ₂³ = φ` with `φ(0) = 1`. -/
theorem exists_cube_root_witness :
    ∃ (φ χ₀ : E → ℝ) (κ₀ : ℝ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport φ ∧
      HasCompactSupport χ₀ ∧ (∀ x ∈ Function.support φ, χ₀ x = 1) ∧ (∀ x, |φ x| < κ₀) ∧
      φ 0 = 1 ∧ ∀ x, cubeRootCutoff χ₀ φ κ₀ x ^ 3 - cubeRootConst χ₀ κ₀ x ^ 3 = φ x := by
  set φb := stdBump (E := E) 1 2 one_pos one_lt_two
  set χb := stdBump (E := E) 2 3 two_pos (by norm_num)
  have hsupp : ∀ x ∈ Function.support (φb : E → ℝ), (χb : E → ℝ) x = 1 := by
    intro x hx
    rw [φb.support_eq] at hx
    exact χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hκ : ∀ x, |(φb : E → ℝ) x| < 2 := fun x => by
    rw [abs_of_nonneg φb.nonneg]; linarith [φb.le_one (x := x)]
  refine ⟨φb, χb, 2, stdBump_contDiff 1 2 one_pos one_lt_two,
    stdBump_contDiff 2 3 two_pos (by norm_num), φb.hasCompactSupport, χb.hasCompactSupport,
    hsupp, hκ, φb.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
    cube_sub_cube hsupp hκ⟩

/-- **Witness for the cubic partition**: one bump, `Σ ≥ 1` on `closedBall 0 1`. -/
theorem exists_cubic_partition_witness :
    ∃ (ψ : Fin 1 → E → ℝ) (K : Set E), K.Nonempty ∧ IsCompact K ∧
      (∀ j, ContDiff ℝ ∞ (ψ j)) ∧ (∀ j x, 0 ≤ ψ j x) ∧ (∀ x ∈ K, 1 ≤ cubeSum ψ x) ∧
      ∀ x ∈ K, ∑ j, cubicBump ψ j x ^ 3 = 1 := by
  set b := stdBump (E := E) 1 2 one_pos one_lt_two
  have hK : ∀ x ∈ Metric.closedBall (0 : E) 1, 1 ≤ cubeSum (fun _ : Fin 1 => (b : E → ℝ)) x := by
    intro x hx
    simp [cubeSum, b.one_of_mem_closedBall hx]
  exact ⟨fun _ => b, Metric.closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    isCompact_closedBall 0 1, fun _ => stdBump_contDiff 1 2 one_pos one_lt_two,
    fun _ _ => b.nonneg, hK, fun x hx => cubicBump_sum_cube (lt_of_lt_of_le one_pos (hK x hx))⟩

end CutoffWitness

lemma eventually_abs_le_of_tendsto_zero {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in atTop, |e i| ≤ ε := by
  have h := (Metric.tendsto_nhds.mp he) ε hε
  filter_upwards [h] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  exact hi.le

/-- A matrix regarded as an element of the normed space `Fin m → Fin m → ℝ` (sup norm). -/
def matVec {m : ℕ} (M : Mat m) : Fin m → Fin m → ℝ := fun a c => M a c

end VacuumTransport

end
