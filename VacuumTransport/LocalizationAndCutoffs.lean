module

public import VacuumTransport.MultiscaleLimits
public import VacuumTransport.GeneralLorentzian

/-!
# Localization without a pointwise gradient bound (Section 3)

The cutoff algebra and the shrinking-ball bookkeeping of Section 3 of the paper, ending in a
concrete instance of `MultiscaleAnalyticalInputs` and hence `Cubic_i → 0`.

* **Lemma M11(3)** (`cube_sub_cube`): for smooth compactly supported `φ`, `χ₀` with `χ₀ = 1` on
  `supp φ` and `κ₀ > |φ|`, the cutoffs `ζ₁ = χ₀ (κ₀ + φ)^{1/3}` and `ζ₂ = χ₀ κ₀^{1/3}` are smooth
  (`C^∞`, i.e. `ContDiff ℝ ∞`), compactly supported, and `ζ₁³ − ζ₂³ = φ`.
* **The cubic partition** (`cubicBump_sum_cube`): `η_j = ψ_j Σ^{-1/3}` with `Σ = Σ_j ψ_j³` is smooth
  where `Σ > 0` and `Σ_j η_j³ = 1` there, so `Σ_j (η_j ζ)³ = ζ³`.
* **`ShrinkingBallData`**: per-ball energies `E ≥ 1` with the bounded-overlap budgets
  `Σ_j ρ^m E_j ≤ C₁`, `Σ_j ρ^m ≤ C₃`, the rescaled cubic bounds of Lemma cubic and the
  fixed-cutoff decomposition `Cubic_i = Σ_j ρ^m Ĩ_{ij} + e_i(ρ)` with `e_i(ρ) → 0`.
* **Bad balls** (`bad_ball_bound`): `Σ_{E_j > Υ} ρ^m |Ĩ_j| ≤ C₀ C₁ Υ^{3/p−1}`;
  **good balls** (`good_ball_freeze_bound`): `Σ_{E_j ≤ Υ} ρ^m |Ĩ_j − Ĩ⁰_j| ≤ C₀ C₃ Υ^{3/p} ρ`;
  **the split `(eq:quant)`** (`quant_split`).
* **Prop. good** (`GoodBallExtraction`, `ShrinkingBallData.toMultiscale`): the frozen metrics
  `g(x_j)` lie in a compact set of Lorentzian metrics; along the worst good balls a subsequence
  converges to a constant Lorentzian `b` (`IsCompact.tendsto_subseq`), and the flat lemma at `b`
  together with the constant-metric perturbation `|Ĩ⁰ − ∫𝒱_b| ≤ C ‖g(x_j) − b‖ Υ^{3/p}`
  (`FlatBandInputs.perturb`) gives the good-ball domination of `MultiscaleAnalyticalInputs`.
  `shrinkingBall_cubic_tendsto_zero` then yields `Cubic_i → 0`.

Every structure carries a compiled witness with nonzero data (`exists_cube_root_witness`,
`exists_cubic_partition_witness`, `exists_shrinkingBall_witness`). The analytic inputs (Lemma
cubic, the bounded-overlap counts, the verification of `(M9)` on rescaled balls and the flat
lemma itself) enter as the fields of the two structures; they are not derived here.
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

/-! ### Flat-lemma inputs along convergent sequences -/

lemma eventually_abs_le_of_tendsto_zero {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in atTop, |e i| ≤ ε := by
  have h := (Metric.tendsto_nhds.mp he) ε hε
  filter_upwards [h] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  exact hi.le

namespace FlatBandInputs

variable {m : ℕ} {q : ℝ}

/-- A sequence tending to zero carries trivial band data (no band split is needed). -/
def ofTendstoZero (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0)) : FlatBandInputs m q where
  I := x
  Comp := fun _ _ => 0
  Off := fun _ _ _ => 0
  Diag := fun _ _ _ => 0
  Ccomp := fun _ => 0
  Cdir := 0
  Cdiag := 0
  comp_cap := fun _ _ _ _ _ ε hε => Eventually.of_forall fun _ => by simp; linarith
  sep_split := fun _ _ _ _ _ ε hε => by
    filter_upwards [eventually_abs_le_of_tendsto_zero hx hε] with i hi
    simpa using hi
  off_ideal := fun _ _ _ ε hε => ⟨0, fun _ _ ε' hε' => Eventually.of_forall fun _ => by
    simp; linarith⟩
  diag_cap := fun _ _ _ _ _ _ => by simp

/-- **Perturbation of the flat cubic by a null sequence**: the band estimates of `F` remain valid
for `I + e` when `e → 0` (they are `limsup` bounds). This is how the constant-metric perturbation
`Ĩ⁰ − ∫𝒱_b = O(‖g(x_j) − b‖)` of Prop. good is absorbed. -/
def perturb (F : FlatBandInputs m q) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    FlatBandInputs m q where
  I := fun i => F.I i + e i
  Comp := F.Comp
  Off := F.Off
  Diag := F.Diag
  Ccomp := F.Ccomp
  Cdir := F.Cdir
  Cdiag := F.Cdiag
  comp_cap := F.comp_cap
  sep_split := fun K hK δ hδ hδ1 ε hε => by
    filter_upwards [F.sep_split K hK δ hδ hδ1 (ε / 2) (by linarith),
      eventually_abs_le_of_tendsto_zero he (half_pos hε)] with i hi hei
    have : |F.I i + e i - F.Comp i K - (F.Off i K δ + F.Diag i K δ)|
        ≤ |F.I i - F.Comp i K - (F.Off i K δ + F.Diag i K δ)| + |e i| := by
      have h := abs_add_le (F.I i - F.Comp i K - (F.Off i K δ + F.Diag i K δ)) (e i)
      rwa [show F.I i - F.Comp i K - (F.Off i K δ + F.Diag i K δ) + e i
        = F.I i + e i - F.Comp i K - (F.Off i K δ + F.Diag i K δ) by ring] at h
    linarith
  off_ideal := F.off_ideal
  diag_cap := F.diag_cap

@[simp] lemma perturb_I (F : FlatBandInputs m q) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (i : ℕ) : (F.perturb e he).I i = F.I i + e i := rfl

@[simp] lemma ofTendstoZero_I (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0)) (i : ℕ) :
    (ofTendstoZero (m := m) (q := q) x hx).I i = x i := rfl

end FlatBandInputs

/-! ### Shrinking balls -/

/-- **Shrinking-ball data** (Section 3, "Rescaling and per-ball energy"): finite ball index sets
`J(ρ)`, energies `E_{ij}(ρ) ≥ 1` with the bounded-overlap budgets, the rescaled cubics `Ĩ_{ij}` and
their frozen-metric versions `Ĩ⁰_{ij}` obeying Lemma cubic once `i ≥ N_cut(ρ)` (so that
`‖h_i‖_∞ ≤ ρ`), and the fixed-cutoff decomposition of the localized cubic `I_i(ζ)`. -/
structure ShrinkingBallData (m : ℕ) (p q : ℝ) where
  hm : 4 ≤ m
  hp : 3 < p
  hq : (m : ℝ) + 1 < q
  /-- The balls `B(x_j, ρ)` meeting `supp ζ`. -/
  J : ℝ → Finset ℕ
  /-- `E_{ij} = 1 + avg|∂h|^p + ρ^{p/2} avg|F_i|^{p/2}` over `B(x_j, 2ρ)`. -/
  E : ℕ → ℝ → ℕ → ℝ
  /-- `Ĩ_{ij} = ∫ 𝒱_{g(x_j + ρy)}(w_{ij}, w_{ij}, 𝒜₁ w_{ij}) dy`. -/
  Itilde : ℕ → ℝ → ℕ → ℝ
  /-- `Ĩ⁰_{ij} = ∫ 𝒱_{g(x_j)}(w_{ij}, w_{ij}, 𝒜₁ w_{ij}) dy`. -/
  Itilde0 : ℕ → ℝ → ℕ → ℝ
  /-- The localized cubic `I_i(ζ)`. -/
  Cubic : ℕ → ℝ
  /-- The fixed-cutoff error `e_i(ρ)` of `(M11)` applied to the finitely many `ζ_j`. -/
  ecut : ℕ → ℝ → ℝ
  C₀ : ℝ
  C₁ : ℝ
  C₃ : ℝ
  C₀_nonneg : 0 ≤ C₀
  /-- Index past which `‖h_i‖_∞ ≤ ρ`. -/
  Ncut : ℝ → ℕ
  E_ge_one : ∀ i ρ j, 1 ≤ E i ρ j
  /-- Bounded overlap: `Σ_j ρ^m E_{ij} ≤ C₁`. -/
  energy_budget : ∀ i ρ, 0 < ρ → ρ ≤ 1 → ∑ j ∈ J ρ, ρ ^ m * E i ρ j ≤ C₁
  /-- `C₃ = sup_ρ Σ_j ρ^m`. -/
  volume_budget : ∀ ρ, 0 < ρ → ρ ≤ 1 → ∑ _j ∈ J ρ, ρ ^ m ≤ C₃
  /-- Lemma cubic with `‖∂w‖_3 ≤ C ‖∂w‖_p ≤ C E^{1/p}`. -/
  cubic_bound : ∀ ρ, 0 < ρ → ρ ≤ 1 → ∀ i, Ncut ρ ≤ i → ∀ j ∈ J ρ,
    |Itilde i ρ j| ≤ C₀ * E i ρ j ^ (3 / p)
  /-- Lemma cubic, freezing estimate. -/
  freeze_bound : ∀ ρ, 0 < ρ → ρ ≤ 1 → ∀ i, Ncut ρ ≤ i → ∀ j ∈ J ρ,
    |Itilde i ρ j - Itilde0 i ρ j| ≤ C₀ * ρ * E i ρ j ^ (3 / p)
  /-- `I_i(ζ) = Σ_j ρ^m Ĩ_{ij} + e_i(ρ)` (exact homogeneity of `𝒜₁` under rescaling). -/
  decomp : ∀ ρ, 0 < ρ → ρ ≤ 1 → ∀ i, Cubic i = ∑ j ∈ J ρ, ρ ^ m * Itilde i ρ j + ecut i ρ
  /-- Each fixed-cutoff error vanishes as `i → ∞` at fixed `ρ`. -/
  ecut_tendsto : ∀ ρ, 0 < ρ → ρ ≤ 1 → Tendsto (fun i => ecut i ρ) atTop (𝓝 0)

namespace ShrinkingBallData

variable {m : ℕ} {p q : ℝ} (S : ShrinkingBallData m p q)

lemma p_pos (S : ShrinkingBallData m p q) : 0 < p := by linarith [S.hp]

lemma C₁_nonneg (S : ShrinkingBallData m p q) : 0 ≤ S.C₁ := by
  refine le_trans (Finset.sum_nonneg fun j _ => ?_) (S.energy_budget 0 1 one_pos le_rfl)
  rw [one_pow, one_mul]; linarith [S.E_ge_one 0 1 j]

lemma C₃_nonneg (S : ShrinkingBallData m p q) : 0 ≤ S.C₃ :=
  le_trans (Finset.sum_nonneg fun j _ => by positivity) (S.volume_budget 1 one_pos le_rfl)

/-- The good balls `E_{ij} ≤ Υ`. -/
def good (Υ ρ : ℝ) (i : ℕ) : Finset ℕ := (S.J ρ).filter fun j : ℕ => S.E i ρ j ≤ Υ

/-- The bad balls `E_{ij} > Υ`. -/
def bad (Υ ρ : ℝ) (i : ℕ) : Finset ℕ := (S.J ρ).filter fun j : ℕ => ¬ S.E i ρ j ≤ Υ

lemma good_subset (Υ ρ : ℝ) (i : ℕ) : S.good Υ ρ i ⊆ S.J ρ := Finset.filter_subset _ _

lemma bad_subset (Υ ρ : ℝ) (i : ℕ) : S.bad Υ ρ i ⊆ S.J ρ := Finset.filter_subset _ _

lemma mem_good {Υ ρ : ℝ} {i j : ℕ} : j ∈ S.good Υ ρ i ↔ j ∈ S.J ρ ∧ S.E i ρ j ≤ Υ :=
  Finset.mem_filter

lemma mem_bad {Υ ρ : ℝ} {i j : ℕ} : j ∈ S.bad Υ ρ i ↔ j ∈ S.J ρ ∧ Υ < S.E i ρ j := by
  rw [bad, Finset.mem_filter, not_le]

/-- The frozen good-ball sum `Σ_{E_j ≤ Υ} ρ^m Ĩ⁰_{ij}`. -/
def GBsum (Υ ρ : ℝ) (i : ℕ) : ℝ := ∑ j ∈ S.good Υ ρ i, ρ ^ m * S.Itilde0 i ρ j

/-- **Bad balls** (`line 428`): for `p > 3` and `Υ > 0`,
`Σ_{E_j > Υ} ρ^m |Ĩ_j| ≤ C₀ C₁ Υ^{3/p − 1}`. -/
theorem bad_ball_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {i : ℕ} (hi : S.Ncut ρ ≤ i) {Υ : ℝ}
    (hΥ : 0 < Υ) :
    ∑ j ∈ S.bad Υ ρ i, ρ ^ m * |S.Itilde i ρ j| ≤ S.C₀ * S.C₁ * Υ ^ (3 / p - 1) := by
  have hexp : 3 / p - 1 ≤ 0 := (bad_exponent_neg S.hp).le
  have hterm : ∀ j ∈ S.bad Υ ρ i,
      ρ ^ m * |S.Itilde i ρ j| ≤ S.C₀ * Υ ^ (3 / p - 1) * (ρ ^ m * S.E i ρ j) := by
    intro j hj
    rw [mem_bad] at hj
    have hE : 0 < S.E i ρ j := lt_of_lt_of_le one_pos (S.E_ge_one i ρ j)
    have h1 := S.cubic_bound ρ hρ hρ1 i hi j hj.1
    have h2 : S.E i ρ j ^ (3 / p) = S.E i ρ j ^ (3 / p - 1) * S.E i ρ j := by
      rw [← Real.rpow_add_one hE.ne']; ring_nf
    have h3 : S.E i ρ j ^ (3 / p - 1) ≤ Υ ^ (3 / p - 1) :=
      Real.rpow_le_rpow_of_nonpos hΥ hj.2.le hexp
    calc ρ ^ m * |S.Itilde i ρ j| ≤ ρ ^ m * (S.C₀ * S.E i ρ j ^ (3 / p)) := by gcongr
      _ = S.C₀ * S.E i ρ j ^ (3 / p - 1) * (ρ ^ m * S.E i ρ j) := by rw [h2]; ring
      _ ≤ S.C₀ * Υ ^ (3 / p - 1) * (ρ ^ m * S.E i ρ j) := by
        have := S.C₀_nonneg; gcongr
  calc ∑ j ∈ S.bad Υ ρ i, ρ ^ m * |S.Itilde i ρ j|
      ≤ ∑ j ∈ S.bad Υ ρ i, S.C₀ * Υ ^ (3 / p - 1) * (ρ ^ m * S.E i ρ j) :=
        Finset.sum_le_sum hterm
    _ = S.C₀ * Υ ^ (3 / p - 1) * ∑ j ∈ S.bad Υ ρ i, ρ ^ m * S.E i ρ j := by
        rw [Finset.mul_sum]
    _ ≤ S.C₀ * Υ ^ (3 / p - 1) * ∑ j ∈ S.J ρ, ρ ^ m * S.E i ρ j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (S.bad_subset Υ ρ i) fun j _ _ => mul_nonneg (pow_nonneg hρ.le m)
            (le_trans zero_le_one (S.E_ge_one i ρ j))) ?_
        exact mul_nonneg S.C₀_nonneg (Real.rpow_nonneg hΥ.le _)
    _ ≤ S.C₀ * Υ ^ (3 / p - 1) * S.C₁ := by
        have := S.C₀_nonneg; gcongr; exact S.energy_budget i ρ hρ hρ1
    _ = S.C₀ * S.C₁ * Υ ^ (3 / p - 1) := by ring

/-- **Good balls, freezing** (`line 432`):
`Σ_{E_j ≤ Υ} ρ^m |Ĩ_j − Ĩ⁰_j| ≤ C₀ C₃ Υ^{3/p} ρ`. -/
theorem good_ball_freeze_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {i : ℕ} (hi : S.Ncut ρ ≤ i)
    {Υ : ℝ} (hΥ : 0 ≤ Υ) :
    ∑ j ∈ S.good Υ ρ i, ρ ^ m * |S.Itilde i ρ j - S.Itilde0 i ρ j|
      ≤ S.C₀ * S.C₃ * Υ ^ (3 / p) * ρ := by
  have hp0 : 0 ≤ 3 / p := div_nonneg (by norm_num) S.p_pos.le
  have hterm : ∀ j ∈ S.good Υ ρ i,
      ρ ^ m * |S.Itilde i ρ j - S.Itilde0 i ρ j| ≤ S.C₀ * ρ * Υ ^ (3 / p) * ρ ^ m := by
    intro j hj
    rw [mem_good] at hj
    have h1 := S.freeze_bound ρ hρ hρ1 i hi j hj.1
    have h3 : S.E i ρ j ^ (3 / p) ≤ Υ ^ (3 / p) :=
      Real.rpow_le_rpow (le_trans zero_le_one (S.E_ge_one i ρ j)) hj.2 hp0
    calc ρ ^ m * |S.Itilde i ρ j - S.Itilde0 i ρ j|
        ≤ ρ ^ m * (S.C₀ * ρ * S.E i ρ j ^ (3 / p)) := by gcongr
      _ ≤ ρ ^ m * (S.C₀ * ρ * Υ ^ (3 / p)) := by have := S.C₀_nonneg; gcongr
      _ = S.C₀ * ρ * Υ ^ (3 / p) * ρ ^ m := by ring
  have hΥ0 : 0 ≤ Υ ^ (3 / p) := Real.rpow_nonneg hΥ _
  calc ∑ j ∈ S.good Υ ρ i, ρ ^ m * |S.Itilde i ρ j - S.Itilde0 i ρ j|
      ≤ ∑ j ∈ S.good Υ ρ i, S.C₀ * ρ * Υ ^ (3 / p) * ρ ^ m := Finset.sum_le_sum hterm
    _ = S.C₀ * ρ * Υ ^ (3 / p) * ∑ j ∈ S.good Υ ρ i, ρ ^ m := by rw [Finset.mul_sum]
    _ ≤ S.C₀ * ρ * Υ ^ (3 / p) * ∑ j ∈ S.J ρ, ρ ^ m := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (S.good_subset Υ ρ i) fun _ _ _ => pow_nonneg hρ.le m) ?_
        exact mul_nonneg (mul_nonneg S.C₀_nonneg hρ.le) hΥ0
    _ ≤ S.C₀ * ρ * Υ ^ (3 / p) * S.C₃ := by
        have := S.C₀_nonneg; gcongr; exact S.volume_budget ρ hρ hρ1
    _ = S.C₀ * S.C₃ * Υ ^ (3 / p) * ρ := by ring

/-- **The quantitative split `(eq:quant)`**: past the cutoff index,
`|I_i(ζ) − Σ_{E_j ≤ Υ} ρ^m Ĩ⁰_{ij}| ≤ C₀C₁ Υ^{3/p−1} + C₀C₃ Υ^{3/p} ρ + |e_i(ρ)|`. -/
theorem quant_split {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {i : ℕ} (hi : S.Ncut ρ ≤ i) {Υ : ℝ}
    (hΥ : 0 < Υ) :
    |S.Cubic i - S.GBsum Υ ρ i|
      ≤ S.C₀ * S.C₁ * Υ ^ (3 / p - 1) + S.C₀ * S.C₃ * Υ ^ (3 / p) * ρ + |S.ecut i ρ| := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.J ρ) (fun j : ℕ => S.E i ρ j ≤ Υ)
    (fun j => ρ ^ m * S.Itilde i ρ j)
  have hrm : |ρ ^ m| = ρ ^ m := abs_of_nonneg (pow_nonneg hρ.le m)
  have e1 : S.Cubic i - S.GBsum Υ ρ i = ∑ j ∈ S.bad Υ ρ i, ρ ^ m * S.Itilde i ρ j
      + ∑ j ∈ S.good Υ ρ i, ρ ^ m * (S.Itilde i ρ j - S.Itilde0 i ρ j) + S.ecut i ρ := by
    rw [S.decomp ρ hρ hρ1 i, ← hsplit, GBsum, good, bad]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have hb : |∑ j ∈ S.bad Υ ρ i, ρ ^ m * S.Itilde i ρ j|
      ≤ ∑ j ∈ S.bad Υ ρ i, ρ ^ m * |S.Itilde i ρ j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [abs_mul, hrm]))
  have hg : |∑ j ∈ S.good Υ ρ i, ρ ^ m * (S.Itilde i ρ j - S.Itilde0 i ρ j)|
      ≤ ∑ j ∈ S.good Υ ρ i, ρ ^ m * |S.Itilde i ρ j - S.Itilde0 i ρ j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [abs_mul, hrm]))
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl
  · exact hb.trans (S.bad_ball_bound hρ hρ1 hi hΥ)
  · exact hg.trans (S.good_ball_freeze_bound hρ hρ1 hi hΥ.le)

/-- The good-ball sum vanishes when there are no good balls. -/
lemma GBsum_eq_zero {Υ ρ : ℝ} {i : ℕ} (h : S.good Υ ρ i = ∅) : S.GBsum Υ ρ i = 0 := by
  rw [GBsum, h, Finset.sum_empty]

/-- **Worst good ball**: `|Σ_{E_j ≤ Υ} ρ^m Ĩ⁰_j| ≤ C₃ max_{E_j ≤ Υ} |Ĩ⁰_j|`. -/
lemma GBsum_abs_le_worst {Υ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {i jw : ℕ}
    (hmax : ∀ j ∈ S.good Υ ρ i, |S.Itilde0 i ρ j| ≤ |S.Itilde0 i ρ jw|) :
    |S.GBsum Υ ρ i| ≤ S.C₃ * |S.Itilde0 i ρ jw| := by
  have hrm : |ρ ^ m| = ρ ^ m := abs_of_nonneg (pow_nonneg hρ.le m)
  calc |S.GBsum Υ ρ i| ≤ ∑ j ∈ S.good Υ ρ i, ρ ^ m * |S.Itilde0 i ρ j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
          rw [abs_mul, hrm]))
    _ ≤ ∑ j ∈ S.good Υ ρ i, ρ ^ m * |S.Itilde0 i ρ jw| :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (pow_nonneg hρ.le m)
    _ = (∑ _j ∈ S.good Υ ρ i, ρ ^ m) * |S.Itilde0 i ρ jw| := by rw [Finset.sum_mul]
    _ ≤ (∑ _j ∈ S.J ρ, ρ ^ m) * |S.Itilde0 i ρ jw| :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (S.good_subset Υ ρ i)
          fun _ _ _ => pow_nonneg hρ.le m) (abs_nonneg _)
    _ ≤ S.C₃ * |S.Itilde0 i ρ jw| :=
        mul_le_mul_of_nonneg_right (S.volume_budget ρ hρ hρ1) (abs_nonneg _)

/-- The good-ball contribution fed to `MultiscaleAnalyticalInputs`: the frozen good-ball sum for
`ρ ≤ 1` (radii `ρ > 1` are never used and are given the trivial value `I_i(ζ)`). -/
def GB (Υ ρ : ℝ) (i : ℕ) : ℝ := if ρ ≤ 1 then S.GBsum Υ ρ i else S.Cubic i

lemma GB_of_le {Υ ρ : ℝ} (hρ1 : ρ ≤ 1) (i : ℕ) : S.GB Υ ρ i = S.GBsum Υ ρ i := by
  simp [GB, hρ1]

/-- **The split as a `limsup` bound** (the `ball_split` field of `MultiscaleAnalyticalInputs`):
`limsup_i (|I_i(ζ)| − |GB|) ≤ C₀C₁ Υ^{3/p−1} + C₀C₃Υ^{3/p} ρ`. -/
theorem ball_split_limsup {Υ : ℝ} (hΥ : 0 < Υ) {ρ : ℝ} (hρ : 0 < ρ) :
    LimsupLE (fun i => |S.Cubic i| - |S.GB Υ ρ i|)
      (S.C₀ * S.C₁ * Υ ^ (3 / p - 1) + S.C₀ * S.C₃ * Υ ^ (3 / p) * ρ) := by
  intro ε hε
  by_cases hρ1 : ρ ≤ 1
  · filter_upwards [eventually_ge_atTop (S.Ncut ρ),
      eventually_abs_le_of_tendsto_zero (S.ecut_tendsto ρ hρ hρ1) hε] with i hi he
    rw [S.GB_of_le hρ1]
    have h1 := S.quant_split hρ hρ1 hi hΥ
    have h2 := abs_sub_abs_le_abs_sub (S.Cubic i) (S.GBsum Υ ρ i)
    linarith
  · refine Eventually.of_forall fun i => ?_
    have h0 : 0 ≤ S.C₀ * S.C₁ * Υ ^ (3 / p - 1) + S.C₀ * S.C₃ * Υ ^ (3 / p) * ρ := by
      have := S.C₀_nonneg; have := S.C₁_nonneg; have := S.C₃_nonneg
      have := Real.rpow_nonneg hΥ.le (3 / p - 1); have := Real.rpow_nonneg hΥ.le (3 / p)
      positivity
    simp only [GB, hρ1, ↓reduceIte, sub_self]
    linarith

end ShrinkingBallData

/-- A matrix regarded as an element of the normed space `Fin m → Fin m → ℝ` (sup norm). -/
def matVec {m : ℕ} (M : Mat m) : Fin m → Fin m → ℝ := fun a c => M a c

/-- **Prop. good: the flat-background extraction.** The frozen metric `g(x_j)` of every ball is a
constant Lorentzian metric whose array lies in a fixed compact set `K_g` (in the paper,
`{g(x) : x ∈ Ω₁}`), every point of which is a Lorentzian metric. Along any sequence of good balls
(`E ≤ Υ`) with `ρ_n → 0`, `i_n → ∞` past the threshold `N_thr(Υ, ρ_n)` (which secures
`‖h_{i_n}‖_∞ ≤ ρ_n²` and `sup|C(g_{i_n}) − C(g)| ≤ 1/n`), whose frozen metrics converge to `b`,
the rescaled fields satisfy `(M9)` around `b`, so the flat lemma supplies `FlatBandInputs` for the
flat cubics `∫𝒱_b(w_n, w_n, 𝒜₁w_n)`, and the constant-coefficient perturbation gives
`|Ĩ⁰ − ∫𝒱_b| ≤ C_pert ‖g(x_{j_n}) − b‖ Υ^{3/p}`. -/
structure GoodBallExtraction {m : ℕ} [NeZero m] {p q : ℝ} (S : ShrinkingBallData m p q) where
  /-- The frozen metric `g(x_j)`. -/
  gfrz : ℕ → ℝ → ℕ → LorentzMetric m
  Kg : Set (Fin m → Fin m → ℝ)
  Kg_compact : IsCompact Kg
  gfrz_mem : ∀ i ρ j, matVec (gfrz i ρ j).mat ∈ Kg
  Kg_lorentz : ∀ M ∈ Kg, ∃ b : LorentzMetric m, matVec b.mat = M
  Cpert : ℝ
  Nthr : ℝ → ℝ → ℕ
  flat : ∀ Υ > 0, ∀ (b : LorentzMetric m) (i : ℕ → ℕ) (ρ : ℕ → ℝ) (j : ℕ → ℕ),
    (∀ n, 0 < ρ n ∧ ρ n ≤ 1) → Tendsto ρ atTop (𝓝 0) → Tendsto i atTop atTop →
    (∀ n, Nthr Υ (ρ n) ≤ i n) → (∀ n, j n ∈ S.good Υ (ρ n) (i n)) →
    Tendsto (fun n => matVec (gfrz (i n) (ρ n) (j n)).mat) atTop (𝓝 (matVec b.mat)) →
    ∃ F : FlatBandInputs m q, ∀ n, |S.Itilde0 (i n) (ρ n) (j n) - F.I n|
      ≤ Cpert * ‖matVec (gfrz (i n) (ρ n) (j n)).mat - matVec b.mat‖ * Υ ^ (3 / p)

namespace ShrinkingBallData

variable {m : ℕ} [NeZero m] {p q : ℝ} (S : ShrinkingBallData m p q)

/-- **Prop. good** (the `good_ball_flat` field): along `ρ_k → 0`, `i_k → ∞` past the threshold,
the worst good balls have a subsequence whose frozen metrics converge (compactness of `K_g`) to a
constant Lorentzian `b`; the flat lemma at `b` plus the perturbation dominate the good-ball sum. -/
theorem good_ball_flat_of_extraction (X : GoodBallExtraction S) {Υ : ℝ} (hΥ : 0 < Υ) :
    ∃ Nthr : ℝ → ℕ, ∀ (ρ : ℕ → ℝ) (i : ℕ → ℕ), (∀ k, 0 < ρ k) →
      Tendsto ρ atTop (𝓝 0) → (∀ k, Nthr (ρ k) ≤ i k) → Tendsto i atTop atTop →
      ∃ (φ : ℕ → ℕ) (F : FlatBandInputs m q) (C : ℝ), StrictMono φ ∧
        ∀ k, |S.GB Υ (ρ (φ k)) (i (φ k))| ≤ C * |F.I k| := by
  refine ⟨fun r => X.Nthr Υ r, fun ρ i hρ0 hρlim hthr hilim => ?_⟩
  have hρ1 : ∀ᶠ k in atTop, ρ k ≤ 1 := hρlim.eventually (ge_mem_nhds one_pos)
  by_cases hfreq : ∃ᶠ k in atTop, ρ k ≤ 1 ∧ (S.good Υ (ρ k) (i k)).Nonempty
  · obtain ⟨ψ₁, hψ₁mono, hψ₁⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hworst : ∀ n, ∃ j ∈ S.good Υ (ρ (ψ₁ n)) (i (ψ₁ n)),
        ∀ j' ∈ S.good Υ (ρ (ψ₁ n)) (i (ψ₁ n)),
          |S.Itilde0 (i (ψ₁ n)) (ρ (ψ₁ n)) j'| ≤ |S.Itilde0 (i (ψ₁ n)) (ρ (ψ₁ n)) j| :=
      fun n => Finset.exists_max_image _ _ (hψ₁ n).2
    choose jw hjw hjmax using hworst
    obtain ⟨M, hMK, ψ₂, hψ₂mono, hψ₂lim⟩ :=
      X.Kg_compact.tendsto_subseq fun n => X.gfrz_mem (i (ψ₁ n)) (ρ (ψ₁ n)) (jw n)
    obtain ⟨b, hb⟩ := X.Kg_lorentz M hMK
    have hφmono : StrictMono (ψ₁ ∘ ψ₂) := hψ₁mono.comp hψ₂mono
    have hglim : Tendsto (fun n => matVec (X.gfrz ((i ∘ (ψ₁ ∘ ψ₂)) n) ((ρ ∘ (ψ₁ ∘ ψ₂)) n)
        ((jw ∘ ψ₂) n)).mat) atTop (𝓝 (matVec b.mat)) := by
      rw [hb]; exact hψ₂lim
    obtain ⟨F, hF⟩ := X.flat Υ hΥ b (i ∘ (ψ₁ ∘ ψ₂)) (ρ ∘ (ψ₁ ∘ ψ₂)) (jw ∘ ψ₂)
      (fun n => ⟨hρ0 _, (hψ₁ (ψ₂ n)).1⟩) (hρlim.comp hφmono.tendsto_atTop)
      (hilim.comp hφmono.tendsto_atTop) (fun _ => hthr _) (fun n => hjw (ψ₂ n)) hglim
    set e : ℕ → ℝ := fun n =>
      S.Itilde0 ((i ∘ (ψ₁ ∘ ψ₂)) n) ((ρ ∘ (ψ₁ ∘ ψ₂)) n) ((jw ∘ ψ₂) n) - F.I n with he_def
    have he : Tendsto e atTop (𝓝 0) := by
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hglim
      have h1 : Tendsto (fun n => X.Cpert * ‖matVec (X.gfrz ((i ∘ (ψ₁ ∘ ψ₂)) n)
          ((ρ ∘ (ψ₁ ∘ ψ₂)) n) ((jw ∘ ψ₂) n)).mat - matVec b.mat‖ * Υ ^ (3 / p))
          atTop (𝓝 0) := by
        simpa using (h0.const_mul X.Cpert).mul_const (Υ ^ (3 / p))
      exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hF n) h1
    refine ⟨ψ₁ ∘ ψ₂, F.perturb e he, S.C₃, hφmono, fun n => ?_⟩
    have hρφ : ρ ((ψ₁ ∘ ψ₂) n) ≤ 1 := (hψ₁ (ψ₂ n)).1
    have hI : (F.perturb e he).I n
        = S.Itilde0 (i ((ψ₁ ∘ ψ₂) n)) (ρ ((ψ₁ ∘ ψ₂) n)) (jw (ψ₂ n)) := by
      simp [he_def]
    rw [hI, S.GB_of_le hρφ]
    exact S.GBsum_abs_le_worst (hρ0 _) hρφ (hjmax (ψ₂ n))
  · rw [Filter.not_frequently] at hfreq
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hfreq.and hρ1)
    refine ⟨fun k => k + K₁, FlatBandInputs.ofTendstoZero (fun _ => 0) tendsto_const_nhds, 0,
      fun a b hab => by simpa using hab, fun k => ?_⟩
    obtain ⟨hne, hle⟩ := hK₁ (k + K₁) (Nat.le_add_left _ _)
    have hempty : S.good Υ (ρ (k + K₁)) (i (k + K₁)) = ∅ := by
      by_contra h
      exact hne ⟨hle, Finset.nonempty_iff_ne_empty.mpr h⟩
    rw [S.GB_of_le hle, S.GBsum_eq_zero hempty]
    simp

/-- **Section 3 as a concrete instance of `MultiscaleAnalyticalInputs`.** -/
def toMultiscale (X : GoodBallExtraction S) : MultiscaleAnalyticalInputs m p q where
  hm := S.hm
  hp := S.hp
  hq := S.hq
  Cubic := S.Cubic
  GB := S.GB
  Cbad := S.C₀ * S.C₁
  Cfreeze := fun Υ => S.C₀ * S.C₃ * Υ ^ (3 / p)
  ball_split := fun _ hΥ _ hρ => S.ball_split_limsup hΥ hρ
  good_ball_flat := fun _ hΥ => S.good_ball_flat_of_extraction X hΥ

/-- **The localized cubic vanishes**: the bad-ball bound, the freezing bound, the fixed-cutoff
errors and the flat extraction of Prop. good, in the order `i → ∞`, `ρ → 0`, `Υ → ∞`, give
`I_i(ζ) → 0`. -/
theorem shrinkingBall_cubic_tendsto_zero (X : GoodBallExtraction S) :
    Tendsto S.Cubic atTop (𝓝 0) :=
  cubic_tendsto_zero (S.toMultiscale X)

end ShrinkingBallData

/-! ### A nondegenerate shrinking-ball witness -/

/-- One ball of energy one at every radius, cubics `1/(i+1)`, and the fixed-cutoff error
`(1 − ρ⁴)/(i+1)`, in dimension `m = 4` with `p = 4` and `q = 6`. -/
def witnessBallData : ShrinkingBallData 4 4 6 where
  hm := le_rfl
  hp := by norm_num
  hq := by norm_num
  J := fun _ => {0}
  E := fun _ _ _ => 1
  Itilde := fun i _ _ => 1 / ((i : ℝ) + 1)
  Itilde0 := fun i _ _ => 1 / ((i : ℝ) + 1)
  Cubic := fun i => 1 / ((i : ℝ) + 1)
  ecut := fun i ρ => (1 - ρ ^ 4) * (1 / ((i : ℝ) + 1))
  C₀ := 1
  C₁ := 1
  C₃ := 1
  C₀_nonneg := zero_le_one
  Ncut := fun _ => 0
  E_ge_one := fun _ _ _ => le_rfl
  energy_budget := fun _ ρ hρ hρ1 => by simpa using pow_le_one₀ hρ.le hρ1
  volume_budget := fun ρ hρ hρ1 => by simpa using pow_le_one₀ hρ.le hρ1
  cubic_bound := fun _ _ _ i _ _ _ => by
    rw [Real.one_rpow, mul_one, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  freeze_bound := fun ρ hρ _ _ _ _ _ => by simp; positivity
  decomp := fun ρ _ _ i => by simp; ring
  ecut_tendsto := fun ρ _ _ => by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 - ρ ^ 4)
    rw [mul_zero] at h
    exact h

/-- The extraction for `witnessBallData`: every frozen metric is Minkowski. -/
def witnessExtraction : GoodBallExtraction witnessBallData where
  gfrz := fun _ _ _ => minkowskiMetric
  Kg := {matVec (bmat : Mat 4)}
  Kg_compact := isCompact_singleton
  gfrz_mem := fun _ _ _ => rfl
  Kg_lorentz := fun M hM => ⟨minkowskiMetric, by rw [Set.mem_singleton_iff] at hM; rw [hM]; rfl⟩
  Cpert := 0
  Nthr := fun _ _ => 0
  flat := fun _ _ _ i ρ j _ _ hi _ _ _ => by
    have ht : Tendsto (fun n => witnessBallData.Itilde0 (i n) (ρ n) (j n)) atTop (𝓝 0) :=
      show Tendsto (fun n => 1 / ((i n : ℝ) + 1)) atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hi
    exact ⟨FlatBandInputs.ofTendstoZero _ ht, fun n => by simp⟩

/-- **`ShrinkingBallData` and `GoodBallExtraction` are satisfiable with nonzero data**: a single
ball at every radius, a nonzero localized cubic `I_0(ζ) = 1`, and the conclusion
`I_i(ζ) → 0` of `shrinkingBall_cubic_tendsto_zero`. -/
theorem exists_shrinkingBall_witness :
    ∃ (S : ShrinkingBallData 4 4 6) (_ : GoodBallExtraction S), S.Cubic 0 = 1 ∧
      (∀ ρ, 0 < ρ → ρ ≤ 1 → (S.J ρ).Nonempty) ∧ (∀ i ρ j, S.Itilde i ρ j ≠ 0) ∧
      Tendsto S.Cubic atTop (𝓝 0) :=
  ⟨witnessBallData, witnessExtraction, by simp [witnessBallData],
    fun _ _ _ => Finset.singleton_nonempty 0,
    fun i _ _ => by simp only [witnessBallData]; positivity,
    witnessBallData.shrinkingBall_cubic_tendsto_zero witnessExtraction⟩

end VacuumTransport

end
