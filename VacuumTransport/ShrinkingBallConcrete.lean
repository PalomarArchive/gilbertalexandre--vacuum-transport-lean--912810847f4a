module

public import VacuumTransport.LocalizationAndCutoffs

/-!
# Shrinking balls on a lattice

The lattice bumps cover boxes with bounded overlap. The estimates use
the derivative energy of the fields on each cell. The corresponding
bounds for the localized vacuum equation use the same lattice in
`VacuumSequence.GoodTiles` and `VacuumSequence.TileSummation`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace VacuumTransport

/-! ### The one-dimensional lattice profile -/

section Lattice1D

/-- `θ(t) = S(t + 1) − S(t)`, `S` the smooth transition from `0` (`t ≤ 0`) to `1` (`t ≥ 1`). -/
def latTheta (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

lemma contDiff_latTheta : ContDiff ℝ ∞ latTheta :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

lemma latTheta_nonneg (t : ℝ) : 0 ≤ latTheta t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

lemma latTheta_le_one (t : ℝ) : latTheta t ≤ 1 := by
  have := Real.smoothTransition.le_one (t + 1)
  have := Real.smoothTransition.nonneg t
  unfold latTheta; linarith

lemma abs_latTheta_le_one (t : ℝ) : |latTheta t| ≤ 1 := by
  rw [abs_of_nonneg (latTheta_nonneg t)]; exact latTheta_le_one t

lemma latTheta_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : latTheta t = 0 := by
  rcases le_abs'.1 ht with h | h
  · unfold latTheta
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · unfold latTheta
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]

lemma abs_lt_one_of_latTheta_ne_zero {t : ℝ} (h : latTheta t ≠ 0) : |t| < 1 :=
  not_le.1 fun h' => h (latTheta_eq_zero h')

lemma hasCompactSupport_latTheta : HasCompactSupport latTheta :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht => by
    refine latTheta_eq_zero ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma exists_lipschitz_latTheta : ∃ L : ℝ≥0, LipschitzWith L latTheta :=
  ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hasCompactSupport_latTheta
    contDiff_latTheta (by simp)

/-- A Lipschitz constant of `θ`. -/
def latThetaLip : ℝ≥0 := Classical.choose exists_lipschitz_latTheta

lemma lipschitzWith_latTheta : LipschitzWith latThetaLip latTheta :=
  Classical.choose_spec exists_lipschitz_latTheta

/-- **Telescoping partition of unity on the line**: `Σ_{j=0}^{2N} θ(t − (j − N)) = 1` for
`|t| ≤ N`. -/
theorem sum_latTheta (N : ℕ) {t : ℝ} (ht : |t| ≤ N) :
    ∑ j ∈ Finset.range (2 * N + 1), latTheta (t - ((j : ℝ) - N)) = 1 := by
  have hf : ∀ j : ℕ, latTheta (t - ((j : ℝ) - N))
      = Real.smoothTransition (t + N + 1 - j) - Real.smoothTransition (t + N + 1 - (j + 1 : ℕ)) :=
    fun j => by
      unfold latTheta; push_cast; ring_nf
  simp_rw [hf]
  rw [Finset.sum_range_sub' (fun j : ℕ => Real.smoothTransition (t + N + 1 - j))]
  have h1 := (abs_le.1 ht).1
  have h2 := (abs_le.1 ht).2
  push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

end Lattice1D

/-! ### The lattice partition of unity on `ℝ^m` -/

section Lattice

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The lattice index box `{0, …, 2N}^m` (cell `k` is centred at `ρ(k − N)`). -/
def latBox (N : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => Finset.range (2 * N + 1)

lemma card_latBox (N : ℕ) : (latBox (m := m) N).card = (2 * N + 1) ^ m := by
  simp [latBox, Fintype.card_piFinset]

/-- The centre `x_k = ρ(k − N)` of cell `k`. -/
def cellCenter (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : E := WithLp.toLp 2 fun a => ρ * ((k a : ℝ) - N)

/-- The closed cube `Q_k = x_k + [−ρ, ρ]^m`. -/
def cell (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : Set E :=
  WithLp.ofLp ⁻¹' Icc (fun a => ρ * ((k a : ℝ) - N) - ρ) (fun a => ρ * ((k a : ℝ) - N) + ρ)

lemma mem_cell {ρ : ℝ} {N : ℕ} {k : Fin m → ℕ} {x : E} :
    x ∈ cell ρ N k ↔ ∀ a, |x a - ρ * ((k a : ℝ) - N)| ≤ ρ := by
  simp only [cell, mem_preimage, mem_Icc, Pi.le_def]
  refine ⟨fun h a => abs_le.2 ⟨by linarith [h.1 a], by linarith [h.2 a]⟩,
    fun h => ⟨fun a => by linarith [(abs_le.1 (h a)).1], fun a => by linarith [(abs_le.1 (h a)).2]⟩⟩

lemma measurableSet_cell (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : MeasurableSet (cell (m := m) ρ N k) :=
  measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin m)).measurable

lemma isClosed_cell (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : IsClosed (cell (m := m) ρ N k) :=
  isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

lemma volume_cell {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) (k : Fin m → ℕ) :
    volume (cell (m := m) ρ N k) = ENNReal.ofReal ((2 * ρ) ^ m) := by
  rw [cell, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp_rw [show ∀ a : Fin m, ρ * ((k a : ℝ) - N) + ρ - (ρ * ((k a : ℝ) - N) - ρ) = 2 * ρ from
    fun a => by ring]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

/-- **The lattice bump** `χ_k(x) = Π_a θ(x_a/ρ − (k_a − N))`. -/
def latBump (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) : ℝ :=
  ∏ a, latTheta (x a / ρ - ((k a : ℝ) - N))

lemma contDiff_latBump (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : ContDiff ℝ ∞ (latBump (m := m) ρ N k) := by
  unfold latBump
  refine contDiff_prod fun a _ => contDiff_latTheta.comp ?_
  have : ContDiff ℝ ∞ fun x : E => x a :=
    (EuclideanSpace.proj (𝕜 := ℝ) a : E →L[ℝ] ℝ).contDiff
  exact (this.div_const ρ).sub contDiff_const

lemma latBump_nonneg (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) : 0 ≤ latBump ρ N k x :=
  Finset.prod_nonneg fun _ _ => latTheta_nonneg _

lemma latBump_le_one (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) : latBump ρ N k x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => latTheta_nonneg _) fun _ _ => latTheta_le_one _

lemma abs_latBump_le_one (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (x : E) : |latBump ρ N k x| ≤ 1 := by
  rw [abs_of_nonneg (latBump_nonneg ρ N k x)]; exact latBump_le_one ρ N k x

/-- **Support**: `χ_k` vanishes off the cube `Q_k`. -/
lemma mem_cell_of_latBump_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {k : Fin m → ℕ} {x : E}
    (h : latBump ρ N k x ≠ 0) : x ∈ cell ρ N k := by
  rw [mem_cell]
  intro a
  have ha : latTheta (x a / ρ - ((k a : ℝ) - N)) ≠ 0 := fun h0 =>
    h (Finset.prod_eq_zero (Finset.mem_univ a) h0)
  have h1 := (abs_lt_one_of_latTheta_ne_zero ha).le
  have he : x a - ρ * ((k a : ℝ) - N) = ρ * (x a / ρ - ((k a : ℝ) - N)) := by
    field_simp
  rw [he, abs_mul, abs_of_pos hρ]
  nlinarith

lemma latBump_eq_zero_of_notMem {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {k : Fin m → ℕ} {x : E}
    (hx : x ∉ cell ρ N k) : latBump ρ N k x = 0 := by
  by_contra h; exact hx (mem_cell_of_latBump_ne_zero hρ h)

/-- **The lattice partition of unity**: `Σ_{k ∈ {0,…,2N}^m} χ_k = 1` on the cube `[−ρN, ρN]^m`. -/
theorem sum_latBump {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {x : E} (hx : ∀ a, |x a| ≤ ρ * N) :
    ∑ k ∈ latBox N, latBump ρ N k x = 1 := by
  classical
  unfold latBox latBump
  rw [← Finset.prod_univ_sum (fun _ => Finset.range (2 * N + 1))
    (fun a j => latTheta (x a / ρ - ((j : ℝ) - N)))]
  refine Finset.prod_eq_one fun a _ => sum_latTheta N ?_
  rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ, mul_comm]
  exact hx a

/-- `|Π u_i − Π v_i| ≤ Σ |u_i − v_i|` for factors of modulus at most one. -/
lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (hu : ∀ i, |u i| ≤ 1)
    (hv : ∀ i, |v i| ≤ 1) : |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hQ : |∏ i ∈ s, v i| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hv i
    have e : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i
        = u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u a - v a) * ∏ i ∈ s, v i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |u a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ |∏ i ∈ s, u i - ∏ i ∈ s, v i| :=
      mul_le_of_le_one_left (abs_nonneg _) (hu a)
    have h2 : |u a - v a| * |∏ i ∈ s, v i| ≤ |u a - v a| :=
      mul_le_of_le_one_right (abs_nonneg _) hQ
    linarith

/-- The gradient constant `C(m) = m L_θ` of the lattice bumps: `χ_k` is `C(m)/ρ`-Lipschitz. -/
def latLip (m : ℕ) : ℝ := m * latThetaLip

lemma latLip_nonneg : 0 ≤ latLip m := by unfold latLip; positivity

/-- **Gradient bound** `|χ_k(x) − χ_k(y)| ≤ (C(m)/ρ) |x − y|`. -/
theorem abs_latBump_sub_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) (x y : E) :
    |latBump ρ N k x - latBump ρ N k y| ≤ latLip m / ρ * ‖x - y‖ := by
  unfold latBump
  refine (abs_prod_sub_prod_le _ _ _ (fun _ => abs_latTheta_le_one _)
    (fun _ => abs_latTheta_le_one _)).trans ?_
  have hterm : ∀ a, |latTheta (x a / ρ - ((k a : ℝ) - N)) - latTheta (y a / ρ - ((k a : ℝ) - N))|
      ≤ latThetaLip / ρ * ‖x - y‖ := fun a => by
    have h := lipschitzWith_latTheta.dist_le_mul (x a / ρ - ((k a : ℝ) - N))
      (y a / ρ - ((k a : ℝ) - N))
    rw [Real.dist_eq, Real.dist_eq] at h
    refine h.trans ?_
    have hxy : |x a - y a| ≤ ‖x - y‖ := by
      have := PiLp.norm_apply_le (x - y) a
      rwa [Real.norm_eq_abs] at this
    have e : x a / ρ - ((k a : ℝ) - N) - (y a / ρ - ((k a : ℝ) - N)) = (x a - y a) / ρ := by ring
    rw [e, abs_div, abs_of_pos hρ]
    have hL : (0 : ℝ) ≤ latThetaLip := latThetaLip.2
    calc (latThetaLip : ℝ) * (|x a - y a| / ρ) ≤ latThetaLip * (‖x - y‖ / ρ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxy hρ.le) hL
      _ = latThetaLip / ρ * ‖x - y‖ := by ring
  refine (Finset.sum_le_sum fun a _ => hterm a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, latLip]
  ring

lemma lipschitzWith_latBump {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) :
    LipschitzWith (Real.toNNReal (latLip m / ρ)) (latBump (m := m) ρ N k) :=
  LipschitzWith.of_dist_le' fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_latBump_sub_le hρ N k x y

lemma norm_fderiv_latBump_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) (x : E) :
    ‖fderiv ℝ (latBump ρ N k) x‖ ≤ latLip m / ρ := by
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_latBump hρ N k)
  rwa [Real.coe_toNNReal _ (div_nonneg latLip_nonneg hρ.le)] at h

end Lattice

/-! ### Bounded overlap, cell energies and the bad-cell estimate -/

section Energy

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open scoped Classical in
/-- **Bounded overlap**: at most `3^m` of the cubes `Q_k` contain a given point. -/
theorem card_filter_mem_cell_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (x : E) :
    ((latBox N).filter fun k => x ∈ cell ρ N k).card ≤ 3 ^ m := by
  classical
  set c : Fin m → ℕ := fun a => ⌈x a / ρ + N - 1⌉₊ with hc
  have hsub : ((latBox N).filter fun k => x ∈ cell ρ N k)
      ⊆ Fintype.piFinset fun a => Finset.Ico (c a) (c a + 3) := by
    intro k hk
    rw [Finset.mem_filter, mem_cell] at hk
    rw [Fintype.mem_piFinset]
    intro a
    have h := abs_le.1 (hk.2 a)
    have ht : ρ * (x a / ρ) = x a := mul_div_cancel₀ _ hρ.ne'
    have h1 : x a / ρ + N - 1 ≤ k a := by nlinarith
    have h2 : (k a : ℝ) ≤ x a / ρ + N + 1 := by nlinarith
    have h3 : x a / ρ + N - 1 ≤ (c a : ℝ) := Nat.le_ceil _
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.2 h1, ?_⟩
    have : (k a : ℝ) < (c a : ℝ) + 3 := by linarith
    exact_mod_cast this
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  simp [Fintype.card_piFinset]

/-- **Bounded overlap of the cube integrals**: `Σ_k ∫_{Q_k} f ≤ 3^m ∫ f`. -/
theorem sum_setLIntegral_cell_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∑ k ∈ latBox N, ∫⁻ x in cell ρ N k, f x ≤ 3 ^ m * ∫⁻ x, f x := by
  classical
  have e : ∀ k, ∫⁻ x in cell ρ N k, f x = ∫⁻ x, (cell ρ N k).indicator f x := fun k =>
    (lintegral_indicator (measurableSet_cell ρ N k) f).symm
  simp_rw [e]
  rw [← lintegral_finsetSum _ fun k _ => hf.indicator (measurableSet_cell ρ N k),
    ← lintegral_const_mul _ hf]
  refine lintegral_mono fun x => ?_
  simp_rw [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast card_filter_mem_cell_le hρ N x

/-- The `L^p` energy `∫_{Q_k} |∂f|^p` of `f` on the cube `Q_k`. -/
def cellEnergy (f : E → ℝ) (p ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : ℝ≥0∞ :=
  ∫⁻ x in cell ρ N k, ‖fderiv ℝ f x‖ₑ ^ p

lemma measurable_gradPow (f : E → ℝ) (p : ℝ) : Measurable fun x : E => ‖fderiv ℝ f x‖ₑ ^ p :=
  (measurable_fderiv ℝ f).eNorm.pow_const p

/-- **The energy budget**: `Σ_k ∫_{Q_k} |∂f|^p ≤ 3^m ∫ |∂f|^p`. -/
theorem sum_cellEnergy_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (f : E → ℝ) (p : ℝ) :
    ∑ k ∈ latBox N, cellEnergy f p ρ N k ≤ 3 ^ m * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p :=
  sum_setLIntegral_cell_le hρ N (measurable_gradPow f p)

/-- The bad cubes `∫_{Q_k} |∂f|^p > Υ^p ρ^m`. -/
def badCells (f : E → ℝ) (p ρ Υ : ℝ) (N : ℕ) : Finset (Fin m → ℕ) :=
  (latBox N).filter fun k => ENNReal.ofReal (Υ ^ p * ρ ^ m) < cellEnergy f p ρ N k

/-- The good cubes `∫_{Q_k} |∂f|^p ≤ Υ^p ρ^m`. -/
def goodCells (f : E → ℝ) (p ρ Υ : ℝ) (N : ℕ) : Finset (Fin m → ℕ) :=
  (latBox N).filter fun k => cellEnergy f p ρ N k ≤ ENNReal.ofReal (Υ ^ p * ρ ^ m)

/-- Hölder on a set: `∫_s g³ ≤ (∫_s g^p)^{3/p} |s|^{1−3/p}` for `p > 3`. -/
theorem setLIntegral_cube_le {s : Set E} {g : E → ℝ≥0∞} (hg : Measurable g) {p : ℝ}
    (hp : 3 < p) :
    ∫⁻ x in s, g x ^ (3 : ℝ) ≤ (∫⁻ x in s, g x ^ p) ^ (3 / p) * volume s ^ (1 - 3 / p) := by
  have hP := Real.HolderConjugate.conjExponent (by linarith : 1 < p / 3)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hP
    (f := fun x => g x ^ (3 : ℝ)) (g := fun _ => 1) (hg.pow_const _).aemeasurable aemeasurable_const
  have hq : 1 / (p / 3).conjExponent = 1 - 3 / p := by
    rw [Real.conjExponent]; field_simp
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, one_mul, hq] at h
  have e1 : ∀ x, (g x ^ (3 : ℝ)) ^ (p / 3) = g x ^ p := fun x => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  simp_rw [e1, show 1 / (p / 3) = 3 / p by field_simp] at h
  exact h

lemma bad_const_eq {p ρ Υ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hΥ : 0 < Υ) (m : ℕ) :
    (Υ ^ p * ρ ^ m) ^ (3 / p - 1) * ((2 * ρ) ^ m) ^ (1 - 3 / p)
      = 2 ^ ((m : ℝ) * (1 - 3 / p)) * Υ ^ (3 - p) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hΥ.le,
    ← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast (2 * ρ) m,
    ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hρ.le]
  have e1 : p * (3 / p - 1) = 3 - p := by field_simp
  have e2 : ρ ^ ((m : ℝ) * (3 / p - 1)) * ρ ^ ((m : ℝ) * (1 - 3 / p)) = 1 := by
    rw [← Real.rpow_add hρ, show (m : ℝ) * (3 / p - 1) + (m : ℝ) * (1 - 3 / p) = 0 by ring,
      Real.rpow_zero]
  rw [e1]
  linear_combination (2 ^ ((m : ℝ) * (1 - 3 / p)) * Υ ^ (3 - p)) * e2

/-- **The bad-cube estimate (Markov/Chebyshev on cubes, `p > 3`)**: if `∫ |∂f|^p ≤ M_p`, then the
cubic energy on the bad cubes is at most `2^{m(1−3/p)} Υ^{3−p} · 3^m M_p`; it vanishes as `Υ → ∞`
precisely because `p > 3`. -/
theorem bad_cells_cubic_le (f : E → ℝ) {p ρ Υ : ℝ} (hp : 3 < p) (hρ : 0 < ρ) (hΥ : 0 < Υ)
    (N : ℕ) {Mp : ℝ≥0∞} (hMp : Mp ≠ ⊤) (hM : ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p ≤ Mp) :
    ∑ k ∈ badCells f p ρ Υ N, ∫⁻ x in cell ρ N k, ‖fderiv ℝ f x‖ₑ ^ (3 : ℝ)
      ≤ ENNReal.ofReal (2 ^ ((m : ℝ) * (1 - 3 / p)) * Υ ^ (3 - p)) * (3 ^ m * Mp) := by
  have hp0 : 0 < p := by linarith
  set Cb : ℝ := 2 ^ ((m : ℝ) * (1 - 3 / p)) * Υ ^ (3 - p) with hCb
  have htot := sum_cellEnergy_le hρ N f p
  have hfin : ∀ k ∈ latBox N, cellEnergy f p ρ N k ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hMp)
      ((Finset.single_le_sum (fun _ _ => zero_le) hk).trans (htot.trans (by gcongr)))
  have hcell : ∀ k ∈ badCells f p ρ Υ N, ∫⁻ x in cell ρ N k, ‖fderiv ℝ f x‖ₑ ^ (3 : ℝ)
      ≤ ENNReal.ofReal Cb * cellEnergy f p ρ N k := fun k hk => by
    rw [badCells, Finset.mem_filter] at hk
    have hne := hfin k hk.1
    have h3p : 3 / p < 1 := (div_lt_one hp0).2 hp
    set a := (cellEnergy f p ρ N k).toReal with ha
    have hT : 0 < Υ ^ p * ρ ^ m := by positivity
    have haT : Υ ^ p * ρ ^ m < a := (ENNReal.ofReal_lt_iff_lt_toReal hT.le hne).1 hk.2
    have ha0 : 0 < a := hT.trans haT
    have he : cellEnergy f p ρ N k = ENNReal.ofReal a := (ENNReal.ofReal_toReal hne).symm
    refine (setLIntegral_cube_le (measurable_fderiv ℝ f).eNorm hp).trans ?_
    rw [show (∫⁻ x in cell ρ N k, ‖fderiv ℝ f x‖ₑ ^ p) = cellEnergy f p ρ N k from rfl, he,
      volume_cell hρ.le, ENNReal.ofReal_rpow_of_nonneg ha0.le (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : a ^ (3 / p) = a ^ (3 / p - 1) * a := by
      rw [Real.rpow_sub_one ha0.ne']; field_simp
    have hmono : a ^ (3 / p - 1) ≤ (Υ ^ p * ρ ^ m) ^ (3 / p - 1) :=
      Real.rpow_le_rpow_of_nonpos hT haT.le (by
        have : 3 / p < 1 := (div_lt_one hp0).2 hp
        linarith)
    have hV : 0 ≤ ((2 * ρ) ^ m) ^ (1 - 3 / p) := by positivity
    calc a ^ (3 / p) * ((2 * ρ) ^ m) ^ (1 - 3 / p)
        = a ^ (3 / p - 1) * ((2 * ρ) ^ m) ^ (1 - 3 / p) * a := by rw [hsplit]; ring
      _ ≤ (Υ ^ p * ρ ^ m) ^ (3 / p - 1) * ((2 * ρ) ^ m) ^ (1 - 3 / p) * a := by gcongr
      _ = Cb * a := by rw [bad_const_eq hp0 hρ hΥ m]
  calc ∑ k ∈ badCells f p ρ Υ N, ∫⁻ x in cell ρ N k, ‖fderiv ℝ f x‖ₑ ^ (3 : ℝ)
      ≤ ∑ k ∈ badCells f p ρ Υ N, ENNReal.ofReal Cb * cellEnergy f p ρ N k :=
        Finset.sum_le_sum hcell
    _ ≤ ∑ k ∈ latBox N, ENNReal.ofReal Cb * cellEnergy f p ρ N k :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal Cb * ∑ k ∈ latBox N, cellEnergy f p ρ N k := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal Cb * (3 ^ m * Mp) := by gcongr; exact htot.trans (by gcongr)

/-- The bad-cube cubic energy vanishes as `Υ → ∞` (`p > 3`), uniformly in `ρ`, `N`. -/
theorem tendsto_bad_const {p : ℝ} (hp : 3 < p) (m : ℕ) :
    Tendsto (fun Υ : ℝ => 2 ^ ((m : ℝ) * (1 - 3 / p)) * Υ ^ (3 - p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < p - 3)).const_mul
    (2 ^ ((m : ℝ) * (1 - 3 / p)))
  rw [mul_zero] at h
  refine h.congr' (eventually_gt_atTop 0 |>.mono fun Υ _ => ?_)
  rw [neg_sub]

end Energy

/-! ### Good cubes: rescaling `w(y) = ρ⁻¹ (χ_k f)(x_k + ρ y)` -/

section Rescale

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **Affine change of variables** `∫ G(c + r y) dy = r^{−m} ∫ G`. -/
theorem lintegral_comp_affine (G : E → ℝ≥0∞) (c : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, G (c + r • y) = ENNReal.ofReal ((r ^ m)⁻¹) * ∫⁻ x, G x := by
  have h := lintegral_map_equiv (μ := (volume : Measure E)) (fun x => G (c + x))
    (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hm : Measure.map (⇑(Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv) (volume : Measure E)
      = Measure.map (fun x => r • x) volume := rfl
  rw [hm, Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self (fun x => G x) c, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity)] at h
  exact h.symm

/-- The rescaled localized field `w_k(y) = ρ⁻¹ (χ_k f)(x_k + ρ y)`. -/
def rescaled (f : E → ℝ) (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (y : E) : ℝ :=
  ρ⁻¹ * (latBump ρ N k (cellCenter ρ N k + ρ • y) * f (cellCenter ρ N k + ρ • y))

/-- **Uniform smallness**: `|w_k| ≤ ‖f‖_∞ / ρ`. -/
theorem abs_rescaled_le {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) {η : ℝ}
    (hη : ∀ x, |f x| ≤ η) (y : E) : |rescaled f ρ N k y| ≤ η / ρ := by
  unfold rescaled
  rw [abs_mul, abs_mul, abs_inv, abs_of_pos hρ, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ.le)
  have h1 := abs_latBump_le_one ρ N k (cellCenter ρ N k + ρ • y)
  have h2 := hη (cellCenter ρ N k + ρ • y)
  calc |latBump ρ N k (cellCenter ρ N k + ρ • y)| * |f (cellCenter ρ N k + ρ • y)|
      ≤ 1 * η := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = η := one_mul η

/-- **The gradient of `χ_k f`**: `|∂(χ_k f)| ≤ 1_{Q_k} (|∂f| + ‖f‖_∞ C(m)/ρ)`. -/
theorem norm_fderiv_bump_mul_le {f : E → ℝ} (hf : Differentiable ℝ f) {ρ : ℝ} (hρ : 0 < ρ)
    (N : ℕ) (k : Fin m → ℕ) {η : ℝ} (hη : ∀ x, |f x| ≤ η) (x : E) :
    ‖fderiv ℝ (fun x => latBump ρ N k x * f x) x‖
      ≤ (cell ρ N k).indicator (fun x => ‖fderiv ℝ f x‖ + η * (latLip m / ρ)) x := by
  by_cases hx : x ∈ cell ρ N k
  · rw [indicator_of_mem hx]
    have hχ : HasFDerivAt (latBump ρ N k) (fderiv ℝ (latBump ρ N k) x) x :=
      ((contDiff_latBump ρ N k).differentiable (by simp) x).hasFDerivAt
    rw [show (fun x => latBump ρ N k x * f x) = latBump ρ N k * f from rfl,
      (hχ.mul (hf x).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_latBump_le_one ρ N k x)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hη x) (norm_fderiv_latBump_le hρ N k x) (norm_nonneg _)
        ((abs_nonneg _).trans (hη x))
  · rw [indicator_of_notMem hx]
    have hev : (fun x => latBump ρ N k x * f x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_cell ρ N k).isOpen_compl.mem_nhds hx] with z hz
      rw [latBump_eq_zero_of_notMem hρ hz, zero_mul]
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]

/-- **The gradient of the rescaling**: `|∂w_k(y)| ≤ |∂(χ_k f)(x_k + ρ y)|`. -/
theorem norm_fderiv_rescaled_le {f : E → ℝ} (hf : Differentiable ℝ f) {ρ : ℝ} (hρ : 0 < ρ)
    (N : ℕ) (k : Fin m → ℕ) (y : E) :
    ‖fderiv ℝ (rescaled f ρ N k) y‖
      ≤ ‖fderiv ℝ (fun x => latBump ρ N k x * f x) (cellCenter ρ N k + ρ • y)‖ := by
  set F : E → ℝ := fun x => latBump ρ N k x * f x with hF
  have hFd : Differentiable ℝ F :=
    ((contDiff_latBump ρ N k).differentiable (by simp)).mul hf
  have hA : HasFDerivAt (fun y : E => cellCenter ρ N k + ρ • y)
      (ρ • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).const_smul ρ).const_add _
  have hcomp := ((hFd (cellCenter ρ N k + ρ • y)).hasFDerivAt.comp y hA).const_mul ρ⁻¹
  rw [show rescaled f ρ N k = fun y => ρ⁻¹ * (F ∘ fun y => cellCenter ρ N k + ρ • y) y from rfl,
    hcomp.fderiv]
  set L := fderiv ℝ F (cellCenter ρ N k + ρ • y)
  have hid : ‖ρ • ContinuousLinearMap.id ℝ E‖ ≤ ρ := by
    refine (norm_smul_le ρ (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (ContinuousLinearMap.norm_id_le)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
  calc ρ⁻¹ * ‖L.comp (ρ • ContinuousLinearMap.id ℝ E)‖
      ≤ ρ⁻¹ * (‖L‖ * ρ) := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hid (norm_nonneg _))
    _ = ‖L‖ := by field_simp

/-- **Good cubes** (`‖∂w‖_p ≲ Υ`): if `∫_{Q_k} |∂f|^p ≤ Υ^p ρ^m` and `|f| ≤ η`, then
`∫ |∂w_k|^p ≤ 2^{p−1}(Υ^p + (η C(m)/ρ)^p 2^m)`. -/
theorem good_cell_grad_le {f : E → ℝ} (hf : Differentiable ℝ f) {p : ℝ} (hp : 1 ≤ p) {ρ : ℝ}
    (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη : ∀ x, |f x| ≤ η) {Υ : ℝ}
    (hΥ : 0 ≤ Υ) (hk : cellEnergy f p ρ N k ≤ ENNReal.ofReal (Υ ^ p * ρ ^ m)) :
    ∫⁻ y, ‖fderiv ℝ (rescaled f ρ N k) y‖ₑ ^ p
      ≤ 2 ^ (p - 1) * ENNReal.ofReal (Υ ^ p + (η * (latLip m / ρ)) ^ p * 2 ^ m) := by
  have hp0 : 0 < p := by linarith
  set b := η * (latLip m / ρ) with hb
  have hb0 : 0 ≤ b := mul_nonneg hη0 (div_nonneg latLip_nonneg hρ.le)
  set c := cellCenter ρ N k
  set G : E → ℝ≥0∞ :=
    (cell ρ N k).indicator fun x => ENNReal.ofReal (‖fderiv ℝ f x‖ + b) ^ p with hG
  have hpt : ∀ y, ‖fderiv ℝ (rescaled f ρ N k) y‖ₑ ^ p ≤ G (c + ρ • y) := fun y => by
    have h1 := norm_fderiv_rescaled_le hf hρ N k y
    have h2 := norm_fderiv_bump_mul_le hf hρ N k hη (c + ρ • y)
    by_cases hx : c + ρ • y ∈ cell ρ N k
    · rw [hG, indicator_of_mem hx]
      rw [indicator_of_mem hx] at h2
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1.trans h2)
    · rw [hG, indicator_of_notMem hx]
      rw [indicator_of_notMem hx] at h2
      have h0 : ‖fderiv ℝ (rescaled f ρ N k) y‖ = 0 := le_antisymm (h1.trans h2) (norm_nonneg _)
      rw [← ofReal_norm, h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0]
  have hmeas : Measurable fun x : E => ‖fderiv ℝ f x‖ₑ ^ p := measurable_gradPow f p
  have hm2 : Measurable fun x : E => ‖fderiv ℝ f x‖ₑ ^ p + ENNReal.ofReal b ^ p :=
    hmeas.add measurable_const
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg hb0 p
  have hΥp : 0 ≤ Υ ^ p := Real.rpow_nonneg hΥ p
  calc ∫⁻ y, ‖fderiv ℝ (rescaled f ρ N k) y‖ₑ ^ p ≤ ∫⁻ y, G (c + ρ • y) := lintegral_mono hpt
    _ = ENNReal.ofReal ((ρ ^ m)⁻¹) * ∫⁻ x, G x := lintegral_comp_affine G c hρ
    _ = ENNReal.ofReal ((ρ ^ m)⁻¹)
          * ∫⁻ x in cell ρ N k, ENNReal.ofReal (‖fderiv ℝ f x‖ + b) ^ p := by
        rw [hG, lintegral_indicator (measurableSet_cell ρ N k)]
    _ ≤ ENNReal.ofReal ((ρ ^ m)⁻¹)
          * ∫⁻ x in cell ρ N k, 2 ^ (p - 1) * (‖fderiv ℝ f x‖ₑ ^ p + ENNReal.ofReal b ^ p) := by
        gcongr with x
        rw [ENNReal.ofReal_add (norm_nonneg _) hb0, ofReal_norm]
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ = ENNReal.ofReal ((ρ ^ m)⁻¹) * (2 ^ (p - 1)
          * (cellEnergy f p ρ N k + ENNReal.ofReal b ^ p * volume (cell ρ N k))) := by
        rw [lintegral_const_mul _ hm2, lintegral_add_left hmeas,
          setLIntegral_const, cellEnergy]
    _ ≤ ENNReal.ofReal ((ρ ^ m)⁻¹) * (2 ^ (p - 1)
          * (ENNReal.ofReal (Υ ^ p * ρ ^ m) + ENNReal.ofReal (b ^ p) * ENNReal.ofReal ((2 * ρ) ^ m))) := by
        rw [volume_cell hρ.le, ENNReal.ofReal_rpow_of_nonneg hb0 hp0.le]
        gcongr
    _ = 2 ^ (p - 1) * ENNReal.ofReal (Υ ^ p + b ^ p * 2 ^ m) := by
        rw [← ENNReal.ofReal_mul hbp, ← ENNReal.ofReal_add (by positivity)
          (by positivity), mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [mul_pow]; field_simp

/-- The good-cube constant `C_good(m, p) = 2^{p−1}(1 + C(m)^p 2^m)`. -/
def goodConst (m : ℕ) (p : ℝ) : ℝ := 2 ^ (p - 1) * (1 + latLip m ^ p * 2 ^ m)

/-- **Good cubes, normalized**: when `‖f‖_∞ ≤ ρ` and `Υ ≥ 1`, every good cube has
`∫ |∂w_k|^p ≤ C_good Υ^p`, i.e. `‖∂w_k‖_p ≤ C_good^{1/p} Υ`. -/
theorem good_cell_grad_le' {f : E → ℝ} (hf : Differentiable ℝ f) {p : ℝ} (hp : 1 ≤ p) {ρ : ℝ}
    (hρ : 0 < ρ) (N : ℕ) (k : Fin m → ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hηρ : η ≤ ρ)
    (hη : ∀ x, |f x| ≤ η) {Υ : ℝ} (hΥ : 1 ≤ Υ)
    (hk : cellEnergy f p ρ N k ≤ ENNReal.ofReal (Υ ^ p * ρ ^ m)) :
    ∫⁻ y, ‖fderiv ℝ (rescaled f ρ N k) y‖ₑ ^ p ≤ ENNReal.ofReal (goodConst m p * Υ ^ p) := by
  have hp0 : 0 < p := by linarith
  refine (good_cell_grad_le hf hp hρ N k hη0 hη (by linarith) hk).trans ?_
  have hL := latLip_nonneg (m := m)
  have hb : η * (latLip m / ρ) ≤ latLip m := by
    rw [mul_div_assoc', div_le_iff₀ hρ, mul_comm]
    exact mul_le_mul_of_nonneg_left hηρ hL
  have hbp : (η * (latLip m / ρ)) ^ p ≤ latLip m ^ p :=
    Real.rpow_le_rpow (by positivity) hb hp0.le
  have hΥp : 1 ≤ Υ ^ p := Real.one_le_rpow hΥ hp0.le
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold goodConst
  have hLp : 0 ≤ latLip m ^ p := Real.rpow_nonneg hL p
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  have : (η * (latLip m / ρ)) ^ p * 2 ^ m ≤ latLip m ^ p * 2 ^ m * Υ ^ p := by
    calc (η * (latLip m / ρ)) ^ p * 2 ^ m ≤ latLip m ^ p * 2 ^ m := by gcongr
      _ ≤ latLip m ^ p * 2 ^ m * Υ ^ p := le_mul_of_one_le_right (by positivity) hΥp
  have h2p : (0 : ℝ) ≤ 2 ^ (p - 1) := by positivity
  nlinarith

/-- **Uniform smallness along the sequence**: if `‖h_i‖_∞ ≤ η_i → 0`, then at fixed `ρ` the
rescaled fields satisfy `sup_y |w_{i,k}(y)| → 0` uniformly in `k`. -/
theorem rescaled_uniformly_small {h : ℕ → E → ℝ} {η : ℕ → ℝ} (hη : ∀ i x, |h i x| ≤ η i)
    (hlim : Tendsto η atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ k y, |rescaled (h i) ρ N k y| ≤ ε := by
  have h1 : Tendsto (fun i => η i / ρ) atTop (𝓝 0) := by
    simpa using hlim.div_const ρ
  filter_upwards [h1.eventually (ge_mem_nhds hε)] with i hi k y
  exact (abs_rescaled_le hρ N k (hη i) y).trans hi

end Rescale

section Concrete

variable {m : ℕ}

local notation "ℝᵐ" => EuclideanSpace ℝ (Fin m)

/-- The lattice size `N(ρ) = ⌈R/ρ⌉` covering `[−R, R]^m` at scale `ρ`. -/
def latN (R ρ : ℝ) : ℕ := ⌈R / ρ⌉₊

/-- **The cubes cover the domain**: `Σ_k χ_k = 1` on `[−R, R]^m` at every scale `ρ > 0`. -/
theorem sum_latBump_cover {R ρ : ℝ} (hρ : 0 < ρ) {x : ℝᵐ} (hx : ∀ a, |x a| ≤ R) :
    ∑ k ∈ latBox (latN R ρ), latBump ρ (latN R ρ) k x = 1 :=
  sum_latBump hρ _ fun a => (hx a).trans (by
    rw [latN, ← div_le_iff₀' hρ]; exact Nat.le_ceil _)

lemma latN_mul_le {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (2 * (latN R ρ : ℝ) + 1) * ρ ≤ 2 * R + 3 := by
  have h := Nat.ceil_lt_add_one (div_nonneg hR hρ.le)
  rw [← latN] at h
  have : (latN R ρ : ℝ) * ρ ≤ (R / ρ + 1) * ρ := mul_le_mul_of_nonneg_right h.le hρ.le
  rw [add_mul, div_mul_cancel₀ _ hρ.ne'] at this
  nlinarith

/-- **Per-ball energy** `E_k = 1 + ρ^{−m} ∫_{Q_k} |∂h|^p` (Section 3, "Rescaling and per-ball
energy", with the cube `Q_k` for the doubled ball). -/
def ballEnergy (f : ℝᵐ → ℝ) (p R ρ : ℝ) (k : Fin m → ℕ) : ℝ :=
  1 + (cellEnergy f p ρ (latN R ρ) k).toReal / |ρ| ^ m

lemma one_le_ballEnergy (f : ℝᵐ → ℝ) (p R ρ : ℝ) (k : Fin m → ℕ) : 1 ≤ ballEnergy f p R ρ k := by
  unfold ballEnergy
  have : 0 ≤ (cellEnergy f p ρ (latN R ρ) k).toReal / |ρ| ^ m := by positivity
  linarith

lemma pow_mul_ballEnergy (f : ℝᵐ → ℝ) (p R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (k : Fin m → ℕ) :
    ρ ^ m * ballEnergy f p R ρ k = ρ ^ m + (cellEnergy f p ρ (latN R ρ) k).toReal := by
  unfold ballEnergy
  rw [abs_of_pos hρ, mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]

/-- **Good balls are good cubes**: `E_k ≤ 1 + Υ^p` iff `∫_{Q_k} |∂h|^p ≤ Υ^p ρ^m`. -/
lemma ballEnergy_le_iff (f : ℝᵐ → ℝ) {p R ρ Υ : ℝ} (hρ : 0 < ρ) (hΥ : 0 ≤ Υ) (k : Fin m → ℕ)
    (hfin : cellEnergy f p ρ (latN R ρ) k ≠ ⊤) :
    ballEnergy f p R ρ k ≤ 1 + Υ ^ p
      ↔ cellEnergy f p ρ (latN R ρ) k ≤ ENNReal.ofReal (Υ ^ p * ρ ^ m) := by
  have hm : 0 < ρ ^ m := by positivity
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity), ballEnergy, abs_of_pos hρ,
    add_le_add_iff_left, div_le_iff₀ hm]

/-- Fields on a fixed box with a common gradient energy budget. -/
structure ConcreteShrinkingBall (m : ℕ) (p : ℝ) where
  hp : 3 < p
  R : ℝ
  R_nonneg : 0 ≤ R
  h : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  h_diff : ∀ i, Differentiable ℝ (h i)
  Mp : ℝ≥0∞
  Mp_ne_top : Mp ≠ ⊤
  grad_le : ∀ i, ∫⁻ x, ‖fderiv ℝ (h i) x‖ₑ ^ p ≤ Mp

namespace ConcreteShrinkingBall

variable {p : ℝ} (C : ConcreteShrinkingBall m p)

/-- `C₃ = (2R + 3)^m ≥ Σ_k ρ^m`. -/
def C₃ : ℝ := (2 * C.R + 3) ^ m

lemma volume_budget {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∑ _k ∈ latBox (m := m) (latN C.R ρ), ρ ^ m ≤ C.C₃ := by
  rw [Finset.sum_const, card_latBox, nsmul_eq_mul, C₃]
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (latN_mul_le C.R_nonneg hρ hρ1) m

lemma energy_sum_le (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ k ∈ latBox (m := m) (latN C.R ρ), (cellEnergy (C.h i) p ρ (latN C.R ρ) k).toReal
      ≤ 3 ^ m * C.Mp.toReal := by
  have htot := (sum_cellEnergy_le hρ (latN C.R ρ) (C.h i) p).trans
    (mul_le_mul_right (C.grad_le i) _)
  have hfin : 3 ^ m * C.Mp ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    C.Mp_ne_top
  have hk : ∀ k ∈ latBox (m := m) (latN C.R ρ), cellEnergy (C.h i) p ρ (latN C.R ρ) k ≠ ⊤ :=
    fun k hk => ne_top_of_le_ne_top hfin
      ((Finset.single_le_sum (fun _ _ => zero_le) hk).trans htot)
  rw [← ENNReal.toReal_sum hk]
  refine (ENNReal.toReal_mono hfin htot).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num

end ConcreteShrinkingBall

end Concrete

/-! ### A compiled witness on `ℝ⁴` with `p = 4` -/

section Witness

/-- The bump `ψ` on `ℝ⁴`: one on `B(0, 1)`, supported in `B(0, 2)`. -/
def fieldBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The witness fields `h_i = (i + 1)⁻¹ ψ`: smooth, compactly supported, `‖h_i‖_∞ → 0`. -/
def witnessField (i : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 1 / ((i : ℝ) + 1) * fieldBump x

lemma contDiff_fieldBump : ContDiff ℝ 1 (⇑fieldBump) := fieldBump.contDiff

/-- `M_p = ∫ |∂ψ|⁴`. -/
def witnessMp : ℝ≥0∞ := ∫⁻ x, ‖fderiv ℝ (⇑fieldBump) x‖ₑ ^ (4 : ℝ)

lemma witnessMp_ne_top : witnessMp ≠ ⊤ := by
  have hc : Continuous (fderiv ℝ (⇑fieldBump)) := contDiff_fieldBump.continuous_fderiv one_ne_zero
  have hs : HasCompactSupport (fderiv ℝ (⇑fieldBump)) := fieldBump.hasCompactSupport.fderiv ℝ
  have h' : eLpNorm (fderiv ℝ (⇑fieldBump)) (ENNReal.ofReal 4) volume < ⊤ :=
    hc.memLp_of_hasCompactSupport hs
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    ENNReal.ofReal_ne_top hc.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)] at h'
  exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h').ne

lemma differentiable_witnessField (i : ℕ) : Differentiable ℝ (witnessField i) :=
  (contDiff_fieldBump.differentiable one_ne_zero).const_mul _

lemma abs_witnessField_le (i : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    |witnessField i x| ≤ 1 / ((i : ℝ) + 1) := by
  unfold witnessField
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1)),
    abs_of_nonneg fieldBump.nonneg]
  exact mul_le_of_le_one_right (by positivity) fieldBump.le_one

lemma witness_grad_le (i : ℕ) :
    ∫⁻ x, ‖fderiv ℝ (witnessField i) x‖ₑ ^ (4 : ℝ) ≤ witnessMp := by
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hd : DifferentiableAt ℝ (⇑fieldBump) x := contDiff_fieldBump.differentiable one_ne_zero x
  rw [show witnessField i = fun y => 1 / ((i : ℝ) + 1) * fieldBump y from rfl,
    fderiv_const_mul hd, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The test family has a nonzero member, vanishes uniformly, and has a
uniformly bounded fourth-power derivative integral. -/
theorem witnessField_bounds :
    witnessField 0 0 = 1 ∧ TendstoUniformly witnessField (fun _ => 0) atTop ∧
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ i, (∫⁻ x, ‖fderiv ℝ (witnessField i) x‖ₑ ^ (4 : ℝ)) ≤ B := by
  refine ⟨?_, ?_, witnessMp, witnessMp_ne_top, witness_grad_le⟩
  · simp [witnessField, fieldBump.one_of_mem_closedBall (Metric.mem_closedBall_self
      fieldBump.rIn_pos.le)]
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with i hi x
    rw [dist_zero_left, Real.norm_eq_abs]
    exact (abs_witnessField_le i x).trans_lt hi

end Witness

end VacuumTransport

end
