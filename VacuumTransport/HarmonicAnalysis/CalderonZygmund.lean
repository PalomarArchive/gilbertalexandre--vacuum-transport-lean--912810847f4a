module

public import VacuumTransport.HarmonicAnalysis.RieszThorin

/-!
# Calderón–Zygmund theory on `ℝ^m`

The Calderón–Zygmund decomposition and the Calderón–Zygmund theorem for convolution operators
`f ↦ K ∗ f` with integrable kernel `K : ℝ^m → ℂ` (`m ≥ 1`).

* `calderon_zygmund_decomp`: the dyadic stopping-time decomposition `f = g + Σ_Q b_Q` of
  `f ∈ L¹` at height `t > 0`, with `|g| ≤ 2^m t`, `‖g‖₂² ≤ 2^m t ‖f‖₁`, mean-zero `b_Q`
  supported on disjoint dyadic cubes `Q` with `∫_Q |b_Q| ≤ 2^{m+1} t |Q|`, and
  `t Σ |Q| ≤ ‖f‖₁`; `g = f` off the cubes, where `|f| ≤ t` a.e. by Lebesgue differentiation
  along dyadic cubes.
* `eLpNorm_kconv_le`: Young's inequality `‖K ∗ h‖_p ≤ ‖K‖₁ ‖h‖_p`, `1 ≤ p ≤ ∞`.
* `calderon_zygmund_weak_one_one`: if `‖K ∗ h‖₂ ≤ A ‖h‖₂` and `K` satisfies the Hörmander
  condition `sup_y ∫_{|x| ≥ 2|y|} |K(x − y) − K(x)| dx ≤ B`, then
  `|{|K ∗ f| > s}| ≤ (4·2^m A + |B(0, √m)| A + 4 B) ‖f‖₁ / s`.
* `calderon_zygmund_Lp_bound`: `‖K ∗ f‖_p ≤ C_p(m, A, B) ‖f‖_p` for `1 < p < ∞`
  (Marcinkiewicz for `p < 2`, duality with `K̃(x) = K(−x)` for `p > 2`).

All constants depend only on `m`, `A`, `B` (and `p`), never on `‖K‖₁`: integrability of `K` is
only used to make `K ∗ f` well defined.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace VacuumTransport

/-! ### Dyadic cubes in `ℝ^m` -/

section Dyadic

variable {m : ℕ}

/-- The index of the dyadic cube of generation `n` (side `2^{-n}`) containing `x`. -/
def dyIdx (n : ℤ) (x : EuclideanSpace ℝ (Fin m)) : Fin m → ℤ := fun i => ⌊(2 : ℝ) ^ n * x i⌋

/-- The half-open dyadic cube `∏ᵢ [kᵢ 2^{-n}, (kᵢ + 1) 2^{-n})`. -/
def dyCube (n : ℤ) (k : Fin m → ℤ) : Set (EuclideanSpace ℝ (Fin m)) := {x | dyIdx n x = k}

lemma measurable_dyIdx (n : ℤ) : Measurable (dyIdx (m := m) n) :=
  Measurable.of_eval fun i => (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin m) =>
    (2 : ℝ) ^ n * x i).floor

lemma measurableSet_dyCube (n : ℤ) (k : Fin m → ℤ) : MeasurableSet (dyCube n k) :=
  measurable_dyIdx n (measurableSet_singleton k)

lemma mem_dyCube_self (n : ℤ) (x : EuclideanSpace ℝ (Fin m)) : x ∈ dyCube n (dyIdx n x) := rfl

lemma mem_dyCube_iff {n : ℤ} {k : Fin m → ℤ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ dyCube n k ↔ ∀ i, (k i : ℝ) / 2 ^ n ≤ x i ∧ x i < (k i + 1) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := zpow_pos two_pos n
  simp only [dyCube, mem_ofPred_eq, funext_iff, dyIdx, Int.floor_eq_iff, div_le_iff₀ h2,
    lt_div_iff₀ h2]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Nesting**: points in a common cube of generation `n'` share their cube of every coarser
generation `n ≤ n'`. -/
lemma dyIdx_eq_of_le {n n' : ℤ} (hnn' : n ≤ n') {x y : EuclideanSpace ℝ (Fin m)}
    (h : dyIdx n' x = dyIdx n' y) : dyIdx n x = dyIdx n y := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n' = n + d := ⟨(n' - n).toNat, by omega⟩
  have hscale : ∀ z : EuclideanSpace ℝ (Fin m), ∀ i,
      (2 : ℝ) ^ n * z i = (2 : ℝ) ^ n' * z i / ((2 ^ d : ℕ) : ℝ) := by
    intro z i
    rw [hd, zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast
    field_simp
  funext i
  have hi := congrFun h i
  simp only [dyIdx] at hi ⊢
  rw [hscale x i, hscale y i, Int.floor_div_natCast, Int.floor_div_natCast, hi]

lemma dyCube_eq_preimage (n : ℤ) (k : Fin m → ℤ) :
    dyCube n k = WithLp.ofLp ⁻¹' (univ.pi fun i => Ico ((k i : ℝ) / 2 ^ n) ((k i + 1) / 2 ^ n)) := by
  ext x
  rw [mem_dyCube_iff]
  simp [Set.mem_pi]

/-- The volume of a dyadic cube of generation `n` is `2^{-nm}`. -/
lemma volume_dyCube (n : ℤ) (k : Fin m → ℤ) :
    volume (dyCube n k) = ENNReal.ofReal ((2 : ℝ) ^ (-n)) ^ m := by
  rw [dyCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin m, ((k i : ℝ) + 1) / 2 ^ n - (k i : ℝ) / 2 ^ n = (2 : ℝ) ^ (-n) := by
    intro i; rw [zpow_neg]; field_simp; ring
  simp [this, Finset.prod_const]

lemma volume_dyCube_ne_zero (n : ℤ) (k : Fin m → ℤ) : volume (dyCube n k) ≠ 0 := by
  rw [volume_dyCube]; exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (zpow_pos two_pos _)).ne'

lemma volume_dyCube_ne_top (n : ℤ) (k : Fin m → ℤ) : volume (dyCube n k) ≠ ∞ := by
  rw [volume_dyCube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- The parent cube has volume `2^m` times larger. -/
lemma volume_dyCube_pred (n : ℤ) (k k' : Fin m → ℤ) :
    volume (dyCube (n - 1) k') = 2 ^ m * volume (dyCube n k) := by
  rw [volume_dyCube, volume_dyCube, ← mul_pow]
  congr 1
  rw [neg_sub, zpow_sub₀ two_ne_zero, zpow_one, zpow_neg, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1

/-- The centre of a dyadic cube. -/
def dyCenter (n : ℤ) (k : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ((k i : ℝ) + 1 / 2) / 2 ^ n

lemma norm_sub_dyCenter_le {n : ℤ} {k : Fin m → ℤ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ dyCube n k) : ‖y - dyCenter n k‖ ≤ Real.sqrt m * (2 ^ (-n) / 2) := by
  rw [mem_dyCube_iff] at hy
  have h2 : (0 : ℝ) < 2 ^ n := zpow_pos two_pos n
  have hc : ∀ i, |y i - ((k i : ℝ) + 1 / 2) / 2 ^ n| ≤ 2 ^ (-n) / 2 := by
    intro i
    obtain ⟨h1, h3⟩ := hy i
    rw [abs_le, zpow_neg]
    constructor
    · have : (k i : ℝ) / 2 ^ n - ((k i : ℝ) + 1 / 2) / 2 ^ n = -((2 ^ n)⁻¹ / 2) := by
        field_simp; ring
      linarith
    · have : ((k i : ℝ) + 1) / 2 ^ n - ((k i : ℝ) + 1 / 2) / 2 ^ n = (2 ^ n)⁻¹ / 2 := by
        field_simp; ring
      linarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  · calc ∑ i, ‖(y - dyCenter n k).ofLp i‖ ^ 2 ≤ ∑ _i : Fin m, (2 ^ (-n) / 2 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [dyCenter, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2 |>.trans_eq' (by rw [sq_abs])
      _ = (Real.sqrt m * (2 ^ (-n) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; simp

/-- Two points of a common dyadic cube of generation `n` are within `√m 2^{-n}`. -/
lemma norm_sub_le_of_mem_dyCube {n : ℤ} {k : Fin m → ℤ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ dyCube n k) (hy : y ∈ dyCube n k) : ‖y - x‖ ≤ Real.sqrt m * 2 ^ (-n) := by
  calc ‖y - x‖ = ‖(y - dyCenter n k) - (x - dyCenter n k)‖ := by congr 1; abel
    _ ≤ ‖y - dyCenter n k‖ + ‖x - dyCenter n k‖ := norm_sub_le _ _
    _ ≤ Real.sqrt m * (2 ^ (-n) / 2) + Real.sqrt m * (2 ^ (-n) / 2) :=
        add_le_add (norm_sub_dyCenter_le hy) (norm_sub_dyCenter_le hx)
    _ = Real.sqrt m * 2 ^ (-n) := by ring

end Dyadic

/-! ### The stopping-time selection of the Calderón–Zygmund cubes -/

section CZSelection

variable {m : ℕ}

/-- The average of `‖f‖ₑ` over the dyadic cube of generation `n` containing `x`. -/
def cubeAvg (f : EuclideanSpace ℝ (Fin m) → ℂ) (n : ℤ) (x : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  (volume (dyCube n (dyIdx n x)))⁻¹ * ∫⁻ y in dyCube n (dyIdx n x), ‖f y‖ₑ

/-- The union `Ω_t` of the dyadic cubes on which the average of `‖f‖` exceeds `t`. -/
def czSet (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ n : ℤ, ENNReal.ofReal t < cubeAvg f n x}

/-- The stopping generation: the coarsest dyadic generation whose cube around `x` has average
of `‖f‖` exceeding `t`. -/
def czGen (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℤ :=
  sInf {n : ℤ | ENNReal.ofReal t < cubeAvg f n x}

/-- The label (generation, index) of the maximal Calderón–Zygmund cube containing `x`. -/
def czKey (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ℤ × (Fin m → ℤ) := (czGen f t x, dyIdx (czGen f t x) x)

/-- The labels of the Calderón–Zygmund cubes. -/
def czLabels (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) : Set (ℤ × (Fin m → ℤ)) :=
  czKey f t '' czSet f t

/-- The dyadic cube with a given label. -/
def labCube (s : ℤ × (Fin m → ℤ)) : Set (EuclideanSpace ℝ (Fin m)) := dyCube s.1 s.2

lemma cubeAvg_congr {f : EuclideanSpace ℝ (Fin m) → ℂ} {n : ℤ} {x y : EuclideanSpace ℝ (Fin m)}
    (h : dyIdx n x = dyIdx n y) : cubeAvg f n x = cubeAvg f n y := by
  simp only [cubeAvg, h]

lemma measurable_cubeAvg (f : EuclideanSpace ℝ (Fin m) → ℂ) (n : ℤ) :
    Measurable (cubeAvg f n) :=
  (measurable_of_countable (fun k : Fin m → ℤ =>
    (volume (dyCube n k))⁻¹ * ∫⁻ y in dyCube n k, ‖f y‖ₑ)).comp (measurable_dyIdx n)

lemma measurableSet_czSet (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) :
    MeasurableSet (czSet f t) := by
  have : czSet f t = ⋃ n : ℤ, {x | ENNReal.ofReal t < cubeAvg f n x} := by
    ext x; simp [czSet]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_cubeAvg f n)

lemma cubeAvg_le_volume_inv_mul (f : EuclideanSpace ℝ (Fin m) → ℂ) (n : ℤ)
    (x : EuclideanSpace ℝ (Fin m)) :
    cubeAvg f n x ≤ ENNReal.ofReal ((2 : ℝ) ^ n) ^ m * ∫⁻ y, ‖f y‖ₑ := by
  unfold cubeAvg
  have hinv : (ENNReal.ofReal ((2 : ℝ) ^ (-n)) ^ m)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ n) ^ m := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_pow (by positivity), zpow_neg, inv_pow, inv_inv]
  rw [volume_dyCube, hinv]
  gcongr
  exact Measure.restrict_le_self

/-- Large cubes have small averages: for `f ∈ L¹`, `t > 0`, `m ≥ 1`, all averages over cubes of
generation `n ≤ N` are at most `t`. -/
lemma exists_cubeAvg_le (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℤ, ∀ n ≤ N, ∀ x, cubeAvg f n x ≤ ENNReal.ofReal t := by
  set r := (∫⁻ y, ‖f y‖ₑ).toReal with hr
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos ht (by positivity : (0 : ℝ) < r + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨-k, fun n hn x => (cubeAvg_le_volume_inv_mul f n x).trans ?_⟩
  have h2n : (2 : ℝ) ^ n ≤ (1 / 2) ^ k := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ one_le_two hn
  have h2n1 : (2 : ℝ) ^ n ≤ 1 := h2n.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ n) ^ m ≤ ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [← ENNReal.ofReal_pow (zpow_nonneg zero_le_two _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((2 : ℝ) ^ n) ^ m = ((2 : ℝ) ^ n) ^ (m - 1) * 2 ^ n := by
          rw [← pow_succ]; congr 1; omega
      _ ≤ 1 * 2 ^ n := by
          gcongr
          exact pow_le_one₀ (zpow_nonneg zero_le_two _) h2n1
      _ = 2 ^ n := one_mul _
  calc ENNReal.ofReal ((2 : ℝ) ^ n) ^ m * ∫⁻ y, ‖f y‖ₑ
      ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal r := by
        rw [hr, ENNReal.ofReal_toReal hf]; gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * r) := (ENNReal.ofReal_mul (zpow_nonneg zero_le_two _)).symm
    _ ≤ ENNReal.ofReal t := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
        calc (2 : ℝ) ^ n * r ≤ (1 / 2) ^ k * (r + 1) := by gcongr; linarith
          _ ≤ t / (r + 1) * (r + 1) := by gcongr
          _ = t := by field_simp

variable {f : EuclideanSpace ℝ (Fin m) → ℂ} {t : ℝ}

lemma bddBelow_czGen_set (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) : BddBelow {n : ℤ | ENNReal.ofReal t < cubeAvg f n x} := by
  obtain ⟨N, hN⟩ := exists_cubeAvg_le hm hf ht
  refine ⟨N, fun n hn => ?_⟩
  by_contra hlt
  exact absurd hn (not_lt.2 (hN n (not_le.1 hlt).le x))

lemma lt_cubeAvg_czGen (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ czSet f t) :
    ENNReal.ofReal t < cubeAvg f (czGen f t x) x :=
  Int.csInf_mem (by obtain ⟨n, hn⟩ := hx; exact ⟨n, hn⟩) (bddBelow_czGen_set hm hf ht x)

lemma cubeAvg_le_of_lt_czGen (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin m)} {n : ℤ} (hn : n < czGen f t x) :
    cubeAvg f n x ≤ ENNReal.ofReal t :=
  not_lt.1 (notMem_of_lt_csInf hn (bddBelow_czGen_set hm hf ht x))

lemma czGen_le (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin m)} {n : ℤ} (hn : ENNReal.ofReal t < cubeAvg f n x) :
    czGen f t x ≤ n :=
  csInf_le (bddBelow_czGen_set hm hf ht x) hn

/-- **Maximality**: every point `z` of the Calderón–Zygmund cube of `x ∈ Ω` lies in `Ω` and has
the same cube. -/
lemma czKey_eq_of_mem (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    {x z : EuclideanSpace ℝ (Fin m)} (hx : x ∈ czSet f t) (hz : z ∈ labCube (czKey f t x)) :
    z ∈ czSet f t ∧ czKey f t z = czKey f t x := by
  have hz' : dyIdx (czGen f t x) z = dyIdx (czGen f t x) x := hz
  have hsame : ∀ n ≤ czGen f t x, cubeAvg f n z = cubeAvg f n x := fun n hn =>
    cubeAvg_congr (dyIdx_eq_of_le hn hz')
  have hzmem : z ∈ czSet f t :=
    ⟨czGen f t x, (hsame _ le_rfl).symm ▸ lt_cubeAvg_czGen hm hf ht hx⟩
  have hle : czGen f t z ≤ czGen f t x :=
    czGen_le hm hf ht ((hsame _ le_rfl).symm ▸ lt_cubeAvg_czGen hm hf ht hx)
  have hge : czGen f t x ≤ czGen f t z := by
    by_contra hlt
    push Not at hlt
    have h1 := lt_cubeAvg_czGen hm hf ht hzmem
    rw [hsame _ hlt.le] at h1
    exact absurd (cubeAvg_le_of_lt_czGen hm hf ht hlt) (not_le.2 h1)
  have hgen : czGen f t z = czGen f t x := le_antisymm hle hge
  refine ⟨hzmem, ?_⟩
  simp only [czKey, hgen, hz']

lemma mem_labCube_czKey (x : EuclideanSpace ℝ (Fin m)) : x ∈ labCube (czKey f t x) := rfl

lemma czSet_eq_biUnion (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    czSet f t = ⋃ s ∈ czLabels f t, labCube s := by
  ext z
  simp only [mem_iUnion, czLabels, mem_image, exists_prop]
  constructor
  · intro hz; exact ⟨_, ⟨z, hz, rfl⟩, mem_labCube_czKey z⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩; exact (czKey_eq_of_mem hm hf ht hx hzx).1

lemma czLabels_pairwiseDisjoint (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    (czLabels f t).PairwiseDisjoint labCube := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  refine Set.disjoint_left.2 fun z hzx hzy => hne ?_
  rw [← (czKey_eq_of_mem hm hf ht hx hzx).2, (czKey_eq_of_mem hm hf ht hy hzy).2]

lemma czLabels_countable : (czLabels f t).Countable := Set.to_countable _

lemma measurableSet_labCube (s : ℤ × (Fin m → ℤ)) : MeasurableSet (labCube s) :=
  measurableSet_dyCube s.1 s.2

/-- `czGen` is measurable (a function to `ℤ` with measurable fibres). -/
lemma measurable_czGen (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    Measurable (czGen f t) := by
  refine measurable_to_countable' fun n => ?_
  have hchar : czGen f t ⁻¹' {n} = (czSet f t ∩ ({x | ENNReal.ofReal t < cubeAvg f n x} ∩
      ⋂ j : ℤ, ⋂ (_ : j < n), {x | cubeAvg f j x ≤ ENNReal.ofReal t})) ∪
      ((czSet f t)ᶜ ∩ {_x | (0 : ℤ) = n}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    by_cases hx : x ∈ czSet f t
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl
        exact ⟨lt_cubeAvg_czGen hm hf ht hx, fun j hj => cubeAvg_le_of_lt_czGen hm hf ht hj⟩
      · rintro ⟨h1, h2⟩
        refine le_antisymm (czGen_le hm hf ht h1) ?_
        by_contra hlt
        push Not at hlt
        exact absurd (h2 _ hlt) (not_le.2 (lt_cubeAvg_czGen hm hf ht hx))
    · simp only [hx, false_and, not_false_eq_true, true_and, false_or]
      have : {n : ℤ | ENNReal.ofReal t < cubeAvg f n x} = ∅ := by
        ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx ⟨n, h⟩
      simp only [czGen, this, Int.csInf_empty]
  rw [hchar]
  refine ((measurableSet_czSet f t).inter ((measurableSet_lt measurable_const
    (measurable_cubeAvg f n)).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_cubeAvg f j) measurable_const))).union
    ((measurableSet_czSet f t).compl.inter (MeasurableSet.const _))

lemma measurable_czKey (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    Measurable (czKey f t) := by
  refine measurable_to_countable' fun s => ?_
  have : czKey f t ⁻¹' {s} = czGen f t ⁻¹' {s.1} ∩ dyIdx s.1 ⁻¹' {s.2} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, czKey, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1]; exact h2⟩
  rw [this]
  exact (measurable_czGen hm hf ht (measurableSet_singleton _)).inter
    (measurable_dyIdx _ (measurableSet_singleton _))

/-- **Lebesgue differentiation along dyadic cubes**: for locally integrable `f`, for a.e. `x`,
`|Qₙ(x)|⁻¹ ∫_{Qₙ(x)} |f − f(x)| → 0`. The cubes are compared with the balls
`B(x, √m 2^{−n}) ⊇ Qₙ(x)` of comparable volume, to which Mathlib's Vitali-family
differentiation theorem applies. -/
lemma ae_tendsto_dyadic_lintegral_sub (hm : 1 ≤ m) {g : EuclideanSpace ℝ (Fin m) → ℂ}
    (hg : LocallyIntegrable g volume) :
    ∀ᵐ x, Tendsto (fun n : ℕ => (volume (dyCube n (dyIdx n x)))⁻¹ *
      ∫⁻ y in dyCube n (dyIdx n x), ‖g y - g x‖ₑ) atTop (𝓝 0) := by
  have hv := (IsUnifLocDoublingMeasure.vitaliFamily
    (volume : Measure (EuclideanSpace ℝ (Fin m))) 1).ae_tendsto_lintegral_eNorm_sub_div hg
  filter_upwards [hv] with x hx
  have hm0 : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  set δ : ℕ → ℝ := fun n => Real.sqrt m * (2 : ℝ) ^ (-(n : ℤ)) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => mul_pos hm0 (zpow_pos two_pos _)
  have hδlim : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδpos⟩
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      refine this.congr fun n => ?_
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have h2 := h1.const_mul (Real.sqrt m)
    rw [mul_zero] at h2
    exact h2
  have hB := hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume
    (fun _ => x) δ hδlim (Eventually.of_forall fun n => by
      simp only [one_mul, mem_closedBall, dist_self]; exact (hδpos n).le))
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt m ^ m) * volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    with hc
  have hcne : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hvolB : ∀ n : ℕ, volume (closedBall x (δ n)) = c * volume (dyCube n (dyIdx n x)) := by
    intro n
    rw [Measure.addHaar_closedBall _ _ (hδpos n).le, finrank_euclideanSpace, Fintype.card_fin,
      volume_dyCube, hc, hδ, mul_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (zpow_nonneg zero_le_two _)]
    ring
  have hle : ∀ n : ℕ, (volume (dyCube n (dyIdx n x)))⁻¹ *
      ∫⁻ y in dyCube n (dyIdx n x), ‖g y - g x‖ₑ ≤
      c * ((∫⁻ y in closedBall x (δ n), ‖g y - g x‖ₑ) / volume (closedBall x (δ n))) := by
    intro n
    have hsub : dyCube (n : ℤ) (dyIdx n x) ⊆ closedBall x (δ n) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      exact norm_sub_le_of_mem_dyCube (mem_dyCube_self _ x) hy
    have hQ0 := volume_dyCube_ne_zero (m := m) n (dyIdx n x)
    have hQt := volume_dyCube_ne_top (m := m) n (dyIdx n x)
    rcases eq_or_ne c 0 with hc0 | hc0
    · have : volume (closedBall x (δ n)) = 0 := by rw [hvolB, hc0, zero_mul]
      have hpos := measure_closedBall_pos (volume : Measure (EuclideanSpace ℝ (Fin m))) x
        (hδpos n)
      exact absurd this hpos.ne'
    rw [hvolB n, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hcne), mul_comm _ (c⁻¹ * _),
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hcne, one_mul]
    gcongr
  have hlim : Tendsto (fun n : ℕ => c * ((∫⁻ y in closedBall x (δ n), ‖g y - g x‖ₑ) /
      volume (closedBall x (δ n)))) atTop (𝓝 (c * 0)) :=
    ENNReal.Tendsto.const_mul hB (Or.inr hcne)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hle

/-- Off `Ω_t`, `|f| ≤ t` almost everywhere. -/
lemma ae_enorm_le_of_notMem_czSet (hm : 1 ≤ m) (hf : Integrable f volume) :
    ∀ᵐ x, x ∉ czSet f t → ‖f x‖ₑ ≤ ENNReal.ofReal t := by
  filter_upwards [ae_tendsto_dyadic_lintegral_sub hm hf.locallyIntegrable] with x hx hxΩ
  have hbound : ∀ n : ℕ, ‖f x‖ₑ ≤ ENNReal.ofReal t + (volume (dyCube n (dyIdx n x)))⁻¹ *
      ∫⁻ y in dyCube n (dyIdx n x), ‖f y - f x‖ₑ := by
    intro n
    have hQ0 := volume_dyCube_ne_zero (m := m) n (dyIdx n x)
    have hQt := volume_dyCube_ne_top (m := m) n (dyIdx n x)
    have havg : cubeAvg f n x ≤ ENNReal.ofReal t := not_lt.1 fun h => hxΩ ⟨n, h⟩
    calc ‖f x‖ₑ = (volume (dyCube n (dyIdx n x)))⁻¹ *
          ∫⁻ _ in dyCube n (dyIdx n x), ‖f x‖ₑ := by
          rw [setLIntegral_const, mul_comm ‖f x‖ₑ, ← mul_assoc, ENNReal.inv_mul_cancel hQ0 hQt, one_mul]
      _ ≤ (volume (dyCube n (dyIdx n x)))⁻¹ *
          ∫⁻ y in dyCube n (dyIdx n x), (‖f y‖ₑ + ‖f y - f x‖ₑ) := by
          gcongr with y
          calc ‖f x‖ₑ = ‖f y - (f y - f x)‖ₑ := by rw [sub_sub_cancel]
            _ ≤ ‖f y‖ₑ + ‖f y - f x‖ₑ := eNorm_sub_le
      _ = cubeAvg f n x + (volume (dyCube n (dyIdx n x)))⁻¹ *
          ∫⁻ y in dyCube n (dyIdx n x), ‖f y - f x‖ₑ := by
          rw [lintegral_add_left' hf.aestronglyMeasurable.eNorm.restrict, mul_add]; rfl
      _ ≤ _ := by gcongr
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal t + (volume (dyCube n (dyIdx n x)))⁻¹ *
      ∫⁻ y in dyCube n (dyIdx n x), ‖f y - f x‖ₑ) atTop (𝓝 (ENNReal.ofReal t + 0)) :=
    tendsto_const_nhds.add hx
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

/-- The average `|Q|⁻¹ ∫_Q f` of `f` over the dyadic cube with label `s`. -/
def labAvg (f : EuclideanSpace ℝ (Fin m) → ℂ) (s : ℤ × (Fin m → ℤ)) : ℂ :=
  (((volume (labCube s)).toReal⁻¹ : ℝ) : ℂ) * ∫ y in labCube s, f y

lemma enorm_labAvg_le (f : EuclideanSpace ℝ (Fin m) → ℂ) (s : ℤ × (Fin m → ℤ)) :
    ‖labAvg f s‖ₑ ≤ (volume (labCube s))⁻¹ * ∫⁻ y in labCube s, ‖f y‖ₑ := by
  have hQ0 : volume (labCube (m := m) s) ≠ 0 := volume_dyCube_ne_zero _ _
  have hQt : volume (labCube (m := m) s) ≠ ∞ := volume_dyCube_ne_top _ _
  rw [labAvg, eNorm_mul, enorm_ofReal_complex (inv_nonneg.2 ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQ0 hQt), ENNReal.ofReal_toReal hQt]
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

open scoped Classical in
/-- The **good function** of the Calderón–Zygmund decomposition: `f` off `Ω_t`, and the average
of `f` over the Calderón–Zygmund cube on each cube. -/
def czGood (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin m) → ℂ :=
  (czSet f t).piecewise (fun x => labAvg f (czKey f t x)) f

lemma czGood_of_mem {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ czSet f t) :
    czGood f t x = labAvg f (czKey f t x) := by
  simp [czGood, Set.piecewise, hx]

lemma czGood_of_notMem {x : EuclideanSpace ℝ (Fin m)} (hx : x ∉ czSet f t) :
    czGood f t x = f x := by
  simp [czGood, Set.piecewise, hx]

/-- On each Calderón–Zygmund cube, `|Q|⁻¹ ∫_Q |f| ≤ 2^m t` (the parent cube has average `≤ t`). -/
lemma volume_inv_mul_lintegral_czCube_le (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    (volume (labCube (czKey f t x)))⁻¹ * ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ
      ≤ 2 ^ m * ENNReal.ofReal t := by
  set n := czGen f t x
  set P := dyCube (n - 1) (dyIdx (n - 1) x)
  have hsub : labCube (czKey f t x) ⊆ P := fun y hy =>
    (dyIdx_eq_of_le (n := n - 1) (n' := n) (by omega) (hy : dyIdx n y = dyIdx n x))
  have hvol : volume P = 2 ^ m * volume (labCube (czKey f t x)) := volume_dyCube_pred n _ _
  have hpar : cubeAvg f (n - 1) x ≤ ENNReal.ofReal t :=
    cubeAvg_le_of_lt_czGen hm hf ht (by omega)
  have h2 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ m ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc (volume (labCube (czKey f t x)))⁻¹ * ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ
      ≤ (volume (labCube (czKey f t x)))⁻¹ * ∫⁻ y in P, ‖f y‖ₑ := by
        gcongr
    _ = 2 ^ m * cubeAvg f (n - 1) x := by
        rw [cubeAvg, hvol, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'), ← mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel h2 h2', one_mul]
    _ ≤ 2 ^ m * ENNReal.ofReal t := by gcongr

lemma lintegral_czCube_le (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ
      ≤ 2 ^ m * ENNReal.ofReal t * volume (labCube (czKey f t x)) := by
  have hQ0 : volume (labCube (m := m) (czKey f t x)) ≠ 0 := volume_dyCube_ne_zero _ _
  have hQt : volume (labCube (m := m) (czKey f t x)) ≠ ∞ := volume_dyCube_ne_top _ _
  calc ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ
      = ((volume (labCube (czKey f t x)))⁻¹ * ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ) *
          volume (labCube (czKey f t x)) := by
        rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQt, one_mul]
    _ ≤ _ := by gcongr ?_ * _; exact volume_inv_mul_lintegral_czCube_le hm hf ht x

lemma enorm_labAvg_czKey_le (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖labAvg f (czKey f t x)‖ₑ ≤ 2 ^ m * ENNReal.ofReal t :=
  (enorm_labAvg_le f _).trans (volume_inv_mul_lintegral_czCube_le hm hf ht x)

lemma czGood_of_mem_labCube (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    {s : ℤ × (Fin m → ℤ)} (hs : s ∈ czLabels f t) {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ labCube s) : y ∈ czSet f t ∧ czGood f t y = labAvg f s := by
  obtain ⟨x, hx, rfl⟩ := hs
  obtain ⟨hyΩ, hkey⟩ := czKey_eq_of_mem hm hf ht hx hy
  exact ⟨hyΩ, by rw [czGood_of_mem hyΩ, hkey]⟩

lemma czSet_eq_iUnion (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    czSet f t = ⋃ s : czLabels f t, labCube (s : ℤ × (Fin m → ℤ)) := by
  rw [czSet_eq_biUnion hm hf ht, Set.biUnion_eq_iUnion]

lemma pairwise_disjoint_czLabels (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    Pairwise (Function.onFun Disjoint fun s : czLabels f t => labCube (s : ℤ × (Fin m → ℤ))) :=
  fun a b hab => czLabels_pairwiseDisjoint hm hf ht a.2 b.2 (fun h => hab (Subtype.ext h))

lemma lintegral_czSet_eq_tsum (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    (G : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ y in czSet f t, G y = ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), G y := by
  have : Countable (czLabels f t) := czLabels_countable.to_subtype
  rw [czSet_eq_iUnion hm hf ht]
  exact lintegral_iUnion (fun s => measurableSet_labCube _) (pairwise_disjoint_czLabels hm hf ht) G

lemma volume_czSet_eq_tsum (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t) :
    volume (czSet f t) = ∑' s : czLabels f t, volume (labCube (s : ℤ × (Fin m → ℤ))) := by
  have : Countable (czLabels f t) := czLabels_countable.to_subtype
  rw [czSet_eq_iUnion hm hf ht]
  exact measure_iUnion (pairwise_disjoint_czLabels hm hf ht) fun s => measurableSet_labCube _

lemma aestronglyMeasurable_czGood (hm : 1 ≤ m) (hf : Integrable f volume) (ht : 0 < t) :
    AEStronglyMeasurable (czGood f t) volume := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  classical
  refine AEStronglyMeasurable.piecewise (measurableSet_czSet f t).nullMeasurableSet ?_
    hf.aestronglyMeasurable.restrict
  exact ((measurable_of_countable (labAvg f)).comp (measurable_czKey hm hfin ht)).aestronglyMeasurable

lemma ae_enorm_czGood_le (hm : 1 ≤ m) (hf : Integrable f volume) (ht : 0 < t) :
    ∀ᵐ x, ‖czGood f t x‖ₑ ≤ 2 ^ m * ENNReal.ofReal t := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  filter_upwards [ae_enorm_le_of_notMem_czSet (t := t) hm hf] with x hx
  by_cases hxΩ : x ∈ czSet f t
  · rw [czGood_of_mem hxΩ]; exact enorm_labAvg_czKey_le hm hfin ht x
  · rw [czGood_of_notMem hxΩ]
    exact (hx hxΩ).trans (le_mul_of_one_le_left bot_le (one_le_pow₀ one_le_two))

lemma lintegral_czGood_le (hm : 1 ≤ m) (hf : Integrable f volume) (ht : 0 < t) :
    ∫⁻ x, ‖czGood f t x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  have hΩm := measurableSet_czSet f t
  rw [← lintegral_add_compl _ hΩm, ← lintegral_add_compl (fun x => ‖f x‖ₑ) hΩm]
  gcongr ?_ + ?_
  · rw [lintegral_czSet_eq_tsum hm hfin ht, lintegral_czSet_eq_tsum hm hfin ht]
    refine tsum_le_tsum fun s => ?_
    have hQ0 : volume (labCube (m := m) s) ≠ 0 := volume_dyCube_ne_zero _ _
    have hQt : volume (labCube (m := m) s) ≠ ∞ := volume_dyCube_ne_top _ _
    calc ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖czGood f t y‖ₑ
        = ∫⁻ _ in labCube (s : ℤ × (Fin m → ℤ)), ‖labAvg f s‖ₑ :=
          setLIntegral_congr_fun (measurableSet_labCube _) fun y hy => by
            rw [(czGood_of_mem_labCube hm hfin ht s.2 hy).2]
      _ = ‖labAvg f s‖ₑ * volume (labCube (s : ℤ × (Fin m → ℤ))) := setLIntegral_const _ _
      _ ≤ ((volume (labCube (s : ℤ × (Fin m → ℤ))))⁻¹ *
            ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y‖ₑ) *
            volume (labCube (s : ℤ × (Fin m → ℤ))) := by gcongr; exact enorm_labAvg_le f _
      _ = ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y‖ₑ := by
          rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQt, one_mul]
  · exact le_of_eq (setLIntegral_congr_fun hΩm.compl fun x hx => by
      rw [czGood_of_notMem hx])

lemma lintegral_czGood_sq_le (hm : 1 ≤ m) (hf : Integrable f volume) (ht : 0 < t) :
    ∫⁻ x, ‖czGood f t x‖ₑ ^ 2 ≤ 2 ^ m * ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ := by
  calc ∫⁻ x, ‖czGood f t x‖ₑ ^ 2 ≤ ∫⁻ x, 2 ^ m * ENNReal.ofReal t * ‖czGood f t x‖ₑ := by
        refine lintegral_mono_ae ((ae_enorm_czGood_le hm hf ht).mono fun x hx => ?_)
        rw [sq]; gcongr
    _ = 2 ^ m * ENNReal.ofReal t * ∫⁻ x, ‖czGood f t x‖ₑ := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ 2 ^ m * ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ := by
        gcongr 2 ^ m * ENNReal.ofReal t * ?_; exact lintegral_czGood_le hm hf ht

lemma setIntegral_sub_czGood (hm : 1 ≤ m) (hf : Integrable f volume) (ht : 0 < t)
    {s : ℤ × (Fin m → ℤ)} (hs : s ∈ czLabels f t) :
    ∫ y in labCube s, (f y - czGood f t y) = 0 := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  have hQ0 : volume (labCube (m := m) s) ≠ 0 := volume_dyCube_ne_zero _ _
  have hQt : volume (labCube (m := m) s) ≠ ∞ := volume_dyCube_ne_top _ _
  rw [setIntegral_congr_fun (measurableSet_labCube s) fun y hy => by
      rw [(czGood_of_mem_labCube hm hfin ht hs hy).2],
    integral_sub hf.integrableOn (integrableOn_const hQt), setIntegral_const, labAvg,
    Complex.real_smul]
  have hpos : (volume (labCube (m := m) s)).toReal ≠ 0 := (ENNReal.toReal_pos hQ0 hQt).ne'
  rw [measureReal_def, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos, Complex.ofReal_one,
    one_mul, sub_self]

lemma lintegral_sub_czGood_le (hm : 1 ≤ m) (hf : Integrable f volume) (ht : 0 < t)
    {s : ℤ × (Fin m → ℤ)} (hs : s ∈ czLabels f t) :
    ∫⁻ y in labCube s, ‖f y - czGood f t y‖ₑ ≤ 2 * ∫⁻ y in labCube s, ‖f y‖ₑ := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  have hQ0 : volume (labCube (m := m) s) ≠ 0 := volume_dyCube_ne_zero _ _
  have hQt : volume (labCube (m := m) s) ≠ ∞ := volume_dyCube_ne_top _ _
  calc ∫⁻ y in labCube s, ‖f y - czGood f t y‖ₑ
      ≤ ∫⁻ y in labCube s, (‖f y‖ₑ + ‖labAvg f s‖ₑ) :=
        setLIntegral_mono' (measurableSet_labCube s) fun y hy => by
          rw [(czGood_of_mem_labCube hm hfin ht hs hy).2]; exact eNorm_sub_le
    _ = (∫⁻ y in labCube s, ‖f y‖ₑ) + ‖labAvg f s‖ₑ * volume (labCube s) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (∫⁻ y in labCube s, ‖f y‖ₑ) + ((volume (labCube s))⁻¹ * ∫⁻ y in labCube s, ‖f y‖ₑ) *
          volume (labCube s) := by gcongr; exact enorm_labAvg_le f s
    _ = 2 * ∫⁻ y in labCube s, ‖f y‖ₑ := by
        rw [mul_comm _ (volume _), ← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQt, one_mul, two_mul]

lemma ofReal_mul_volume_labCube_le (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    {s : ℤ × (Fin m → ℤ)} (hs : s ∈ czLabels f t) :
    ENNReal.ofReal t * volume (labCube s) ≤ ∫⁻ y in labCube s, ‖f y‖ₑ := by
  obtain ⟨x, hx, rfl⟩ := hs
  have hQ0 : volume (labCube (m := m) (czKey f t x)) ≠ 0 := volume_dyCube_ne_zero _ _
  have hQt : volume (labCube (m := m) (czKey f t x)) ≠ ∞ := volume_dyCube_ne_top _ _
  have hlt := lt_cubeAvg_czGen hm hf ht hx
  calc ENNReal.ofReal t * volume (labCube (czKey f t x))
      ≤ cubeAvg f (czGen f t x) x * volume (labCube (czKey f t x)) := by gcongr
    _ = ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ := by
        rw [cubeAvg, mul_comm, ← mul_assoc]
        change volume (labCube (czKey f t x)) * (volume (labCube (czKey f t x)))⁻¹ * _ = _
        rw [ENNReal.mul_inv_cancel hQ0 hQt, one_mul]
        rfl

lemma eq_czGood_add_tsum (hm : 1 ≤ m) (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    f x = czGood f t x + ∑' s : czLabels f t,
      (labCube (s : ℤ × (Fin m → ℤ))).indicator (f - czGood f t) x := by
  by_cases hx : x ∈ czSet f t
  · have hs₀ : czKey f t x ∈ czLabels f t := ⟨x, hx, rfl⟩
    rw [tsum_eq_single ⟨czKey f t x, hs₀⟩, indicator_of_mem (mem_labCube_czKey x), Pi.sub_apply,
      add_sub_cancel]
    intro s hs
    refine indicator_of_notMem (fun hxs => hs ?_) _
    by_contra hne
    have hdis : Disjoint (labCube (s : ℤ × (Fin m → ℤ))) (labCube (czKey f t x)) :=
      czLabels_pairwiseDisjoint hm hf ht s.2 hs₀ (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.1 hdis hxs (mem_labCube_czKey x)
  · rw [czGood_of_notMem hx]
    have : ∀ s : czLabels f t, (labCube (s : ℤ × (Fin m → ℤ))).indicator (f - czGood f t) x = 0 :=
      fun s => indicator_of_notMem (fun hxs => hx (czKey_eq_of_mem hm hf ht (Classical.choose_spec
        s.2).1 (by rw [(Classical.choose_spec s.2).2]; exact hxs)).1) _
    simp [this]

end CZSelection

/-! ### The decomposition theorem -/

/-- **The Calderón–Zygmund decomposition** of `f ∈ L¹(ℝ^m)` (`m ≥ 1`) at height `t > 0`. The
maximal dyadic cubes `Q_s` (`s ∈ S`, a countable family of labels with pairwise disjoint cubes)
with `|Q_s|⁻¹ ∫_{Q_s} |f| > t` give `f = g + Σ_s b_s`, `b_s = 1_{Q_s} (f − g)`, where
1. `|g| ≤ 2^m t` a.e., `‖g‖₁ ≤ ‖f‖₁`, `‖g‖₂² ≤ 2^m t ‖f‖₁`, and `g = f` off `⋃ Q_s`;
2. `∫_{Q_s} b_s = 0` and `∫_{Q_s} |b_s| ≤ 2^{m+1} t |Q_s|`, with `Σ_s ∫ |b_s| ≤ 2 ‖f‖₁`;
3. `t Σ_s |Q_s| ≤ ‖f‖₁`. -/
theorem calderon_zygmund_decomp {m : ℕ} (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) :
    ∃ (g : EuclideanSpace ℝ (Fin m) → ℂ) (S : Set (ℤ × (Fin m → ℤ))),
      S.Countable ∧ S.PairwiseDisjoint labCube ∧ AEStronglyMeasurable g volume ∧
      (∀ x, f x = g x + ∑' s : S, (labCube (s : ℤ × (Fin m → ℤ))).indicator (f - g) x) ∧
      (∀ᵐ x, ‖g x‖ₑ ≤ 2 ^ m * ENNReal.ofReal t) ∧
      ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∧
      ∫⁻ x, ‖g x‖ₑ ^ 2 ≤ 2 ^ m * ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ ∧
      (∀ x, x ∉ ⋃ s ∈ S, labCube s → g x = f x) ∧
      (∀ s ∈ S, ∫ y in labCube s, (f y - g y) = 0) ∧
      (∀ s ∈ S, ∫⁻ y in labCube s, ‖f y - g y‖ₑ ≤ 2 ^ (m + 1) * ENNReal.ofReal t * volume (labCube s)) ∧
      ∑' s : S, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y - g y‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ ∧
      ENNReal.ofReal t * ∑' s : S, volume (labCube (s : ℤ × (Fin m → ℤ))) ≤ ∫⁻ x, ‖f x‖ₑ := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  refine ⟨czGood f t, czLabels f t, czLabels_countable, czLabels_pairwiseDisjoint hm hfin ht,
    aestronglyMeasurable_czGood hm hf ht, eq_czGood_add_tsum hm hfin ht,
    ae_enorm_czGood_le hm hf ht, lintegral_czGood_le hm hf ht, lintegral_czGood_sq_le hm hf ht,
    ?_, fun s hs => setIntegral_sub_czGood hm hf ht hs, ?_, ?_, ?_⟩
  · intro x hx
    rw [← czSet_eq_biUnion hm hfin ht] at hx
    exact czGood_of_notMem hx
  · intro s hs
    refine (lintegral_sub_czGood_le hm hf ht hs).trans ?_
    obtain ⟨x, -, rfl⟩ := hs
    calc 2 * ∫⁻ y in labCube (czKey f t x), ‖f y‖ₑ
        ≤ 2 * (2 ^ m * ENNReal.ofReal t * volume (labCube (czKey f t x))) := by
          gcongr; exact lintegral_czCube_le hm hfin ht x
      _ = 2 ^ (m + 1) * ENNReal.ofReal t * volume (labCube (czKey f t x)) := by ring
  · calc ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y - czGood f t y‖ₑ
        ≤ ∑' s : czLabels f t, 2 * ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y‖ₑ :=
          tsum_le_tsum fun s => lintegral_sub_czGood_le hm hf ht s.2
      _ = 2 * ∫⁻ y in czSet f t, ‖f y‖ₑ := by
          rw [ENNReal.tsum_mul_left, lintegral_czSet_eq_tsum hm hfin ht]
      _ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by gcongr; exact Measure.restrict_le_self
  · calc ENNReal.ofReal t * ∑' s : czLabels f t, volume (labCube (s : ℤ × (Fin m → ℤ)))
        = ∑' s : czLabels f t, ENNReal.ofReal t * volume (labCube (s : ℤ × (Fin m → ℤ))) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y‖ₑ :=
          tsum_le_tsum fun s => ofReal_mul_volume_labCube_le hm hfin ht s.2
      _ = ∫⁻ y in czSet f t, ‖f y‖ₑ := (lintegral_czSet_eq_tsum hm hfin ht _).symm
      _ ≤ ∫⁻ x, ‖f x‖ₑ := lintegral_mono' Measure.restrict_le_self le_rfl

/-! ### Convolution operators and Young's inequality -/

section Convolution

variable {m : ℕ}

/-- The convolution `(K ∗ h)(x) = ∫ K(x − y) h(y) dy` on `ℝ^m`. -/
def kconv (K h : EuclideanSpace ℝ (Fin m) → ℂ) : EuclideanSpace ℝ (Fin m) → ℂ :=
  convolution h K (ContinuousLinearMap.mul ℂ ℂ) volume

lemma kconv_apply (K h : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    kconv K h x = ∫ y, K (x - y) * h y := by
  simp [kconv, convolution_def, mul_comm]

lemma aestronglyMeasurable_kconv {K h : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : AEStronglyMeasurable K volume) (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (kconv K h) volume :=
  AEStronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ) hh hK

lemma aestronglyMeasurable_comp_sub_left {K : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : AEStronglyMeasurable K volume) (x : EuclideanSpace ℝ (Fin m)) :
    AEStronglyMeasurable (fun y => K (x - y)) volume :=
  hK.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving

lemma kconv_congr_left {K K' : EuclideanSpace ℝ (Fin m) → ℂ} (hKK' : K =ᵐ[volume] K')
    (h : EuclideanSpace ℝ (Fin m) → ℂ) : kconv K h = kconv K' h := by
  funext x
  rw [kconv_apply, kconv_apply]
  refine integral_congr_ae ?_
  have := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hKK'
  filter_upwards [this] with y hy
  simp only [Function.comp_apply] at hy
  rw [hy]

lemma kconv_congr_right (K : EuclideanSpace ℝ (Fin m) → ℂ) {h h' : EuclideanSpace ℝ (Fin m) → ℂ}
    (hhh' : h =ᵐ[volume] h') : kconv K h = kconv K h' := by
  funext x
  rw [kconv_apply, kconv_apply]
  exact integral_congr_ae (hhh'.mono fun y hy => by simp only [hy])

/-- The pointwise bound `|K ∗ h(x)| ≤ ∫ |K(x − y)| |h(y)| dy`. -/
lemma enorm_kconv_le (K h : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖kconv K h x‖ₑ ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ := by
  rw [kconv_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp

lemma lintegral_comp_sub_left (K : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ y, ‖K (x - y)‖ₑ = ∫⁻ y, ‖K y‖ₑ :=
  lintegral_sub_left_eq_self (fun y => ‖K y‖ₑ) x

/-- **Young's inequality for the majorant**:
`∫ (∫ |K(x − y)| |h(y)| dy)^P dx ≤ ‖K‖₁^P ∫ |h|^P` for `1 ≤ P < ∞`. -/
lemma lintegral_kabs_rpow_le {K h : EuclideanSpace ℝ (Fin m) → ℂ}
    (hKm : AEStronglyMeasurable K volume) (hKfin : ∫⁻ y, ‖K y‖ₑ ≠ ∞)
    (hh : AEStronglyMeasurable h volume) {P : ℝ} (hP1 : 1 ≤ P) :
    ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ) ^ P ≤ (∫⁻ y, ‖K y‖ₑ) ^ P * ∫⁻ y, ‖h y‖ₑ ^ P := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  set I := ∫⁻ y, ‖K y‖ₑ with hI
  -- pointwise Jensen–Hölder bound
  have hpt : ∀ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ) ^ P
      ≤ I ^ (P - 1) * ∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P := by
    intro x
    have hw : AEMeasurable (fun y => ‖K (x - y)‖ₑ) volume :=
      (aestronglyMeasurable_comp_sub_left hKm x).eNorm
    have hwI : ∫⁻ y, ‖K (x - y)‖ₑ = I := lintegral_comp_sub_left K x
    rcases eq_or_lt_of_le hP1 with hP1' | hP1'
    · rw [← hP1', sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
      exact le_of_eq (by simp)
    · set Q := P / (P - 1) with hQ
      have hPQ : P.HolderConjugate Q := Real.HolderConjugate.conjExponent hP1'
      have hsum : 1 / P + 1 / Q = 1 := by rw [one_div, one_div]; exact hPQ.inv_add_inv_eq_one
      have hQpos : 0 < Q := hPQ.symm.pos
      have hmul : (fun y => ‖K (x - y)‖ₑ * ‖h y‖ₑ) = fun y =>
          (‖h y‖ₑ * ‖K (x - y)‖ₑ ^ (1 / P)) * ‖K (x - y)‖ₑ ^ (1 / Q) := by
        funext y
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hsum,
          ENNReal.rpow_one, mul_comm]
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hPQ
        (hh.eNorm.mul (hw.pow_const (1 / P))) (hw.pow_const (1 / Q))
      simp only [Pi.mul_apply] at hH
      have hLHS : ∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ = ∫⁻ y, ‖h y‖ₑ * ‖K (x - y)‖ₑ ^ (1 / P) *
          ‖K (x - y)‖ₑ ^ (1 / Q) := lintegral_congr fun y => congrFun hmul y
      rw [← hLHS] at hH
      have hF : ∀ y, (‖h y‖ₑ * ‖K (x - y)‖ₑ ^ (1 / P)) ^ P = ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P := by
        intro y
        rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne',
          ENNReal.rpow_one, mul_comm]
      have hG : ∀ y, (‖K (x - y)‖ₑ ^ (1 / Q)) ^ Q = ‖K (x - y)‖ₑ := by
        intro y
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hPQ.symm.pos.ne', ENNReal.rpow_one]
      simp only [hF, hG, hwI] at hH
      calc (∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ) ^ P
          ≤ ((∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P) ^ (1 / P) * I ^ (1 / Q)) ^ P :=
            ENNReal.rpow_le_rpow hH hP0.le
        _ = I ^ (P - 1) * ∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_cancel hP0.ne', ENNReal.rpow_one, mul_comm]
            congr 2
            rw [hQ]; field_simp
  -- integrate and swap
  have hprod : AEMeasurable (Function.uncurry fun x y => ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P)
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        K (q.1 - q.2)) (volume.prod volume) :=
      hKm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have h2 : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        h q.2) (volume.prod volume) := hh.comp_snd
    exact h1.eNorm.mul (h2.eNorm.pow_const P)
  calc ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ) ^ P
      ≤ ∫⁻ x, I ^ (P - 1) * ∫⁻ y, ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P := lintegral_mono hpt
    _ = I ^ (P - 1) * ∫⁻ y, ∫⁻ x, ‖K (x - y)‖ₑ * ‖h y‖ₑ ^ P := by
        rw [lintegral_const_mul' _ _ (by
          rcases eq_or_ne I ∞ with hItop | hItop
          · exact absurd hItop (hKfin)
          · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) hItop),
          lintegral_lintegral_swap hprod]
    _ = I ^ (P - 1) * ∫⁻ y, I * ‖h y‖ₑ ^ P := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const' _ _ (by
          rcases eq_or_ne (‖h y‖ₑ ^ P) ∞ with h0 | h0
          · exact absurd h0 (ENNReal.rpow_ne_top_of_nonneg hP0.le eNorm_ne_top)
          · exact h0), lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ) y]
    _ = I ^ P * ∫⁻ y, ‖h y‖ₑ ^ P := by
        rw [lintegral_const_mul' _ _ hKfin, ← mul_assoc]
        congr 1
        rcases eq_or_ne I 0 with h0 | h0
        · rw [h0, ENNReal.zero_rpow_of_pos hP0, mul_zero]
        · conv_rhs => rw [show P = (P - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ h0 hKfin, ENNReal.rpow_one]

/-- **Young's inequality** `‖K ∗ h‖_p ≤ ‖K‖₁ ‖h‖_p`, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_kconv_le {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    (hh : AEStronglyMeasurable h volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (kconv K h) p volume ≤ eLpNorm K 1 volume * eLpNorm h p volume := by
  have hKm := hK.aestronglyMeasurable
  have hK1 : eLpNorm K 1 volume = ∫⁻ y, ‖K y‖ₑ := eLpNorm_one_eq_lintegral_eNorm hKm
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top (aestronglyMeasurable_kconv hKm hh)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x => ?_)
    have := eNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (p := ∞) (q := 1)
      hh hKm x
    refine this.trans ?_
    have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le _ _)
    calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm h ∞ volume * eLpNorm K 1 volume
        ≤ 1 * eLpNorm h ∞ volume * eLpNorm K 1 volume := by gcongr
      _ = eLpNorm K 1 volume * eLpNorm h ∞ volume := by ring
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set P := p.toReal with hP
  have hP1 : 1 ≤ P := by rw [hP, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hptop hp
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  set I := ∫⁻ y, ‖K y‖ₑ with hI
  have hint : ∫⁻ x, ‖kconv K h x‖ₑ ^ P ≤ I ^ P * ∫⁻ y, ‖h y‖ₑ ^ P :=
    (lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_kconv_le K h x) hP0.le).trans
      (lintegral_kabs_rpow_le hKm hK.2.ne hh hP1)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (aestronglyMeasurable_kconv hKm hh),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh, ← hP, hK1]
  calc (∫⁻ x, ‖kconv K h x‖ₑ ^ P) ^ (1 / P) ≤ (I ^ P * ∫⁻ y, ‖h y‖ₑ ^ P) ^ (1 / P) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = I * (∫⁻ y, ‖h y‖ₑ ^ P) ^ (1 / P) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

end Convolution

/-! ### The Calderón–Zygmund operator estimates -/

section CZOperator

variable {m : ℕ}

/-- The **Hörmander condition** `sup_y ∫_{|x| ≥ 2|y|} |K(x − y) − K(x)| dx ≤ B`. -/
def HormanderCondition (K : EuclideanSpace ℝ (Fin m) → ℂ) (B : ℝ≥0∞) : Prop :=
  ∀ y, ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ B

lemma HormanderCondition.congr {K K' : EuclideanSpace ℝ (Fin m) → ℂ} {B : ℝ≥0∞}
    (hH : HormanderCondition K B) (hKK' : K =ᵐ[volume] K') : HormanderCondition K' B := by
  intro y
  refine le_of_eq_of_le (setLIntegral_congr_fun_ae (measurableSet_le measurable_const
    measurable_norm) ?_) (hH y)
  have h1 := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hKK'
  filter_upwards [h1, hKK'] with x hx1 hx2 _
  simp only [Function.comp_apply] at hx1
  rw [hx1, hx2]

/-- The dilated cube `Q* = B(c_Q, √m ℓ(Q))` of a dyadic cube. -/
def labBall (s : ℤ × (Fin m → ℤ)) : Set (EuclideanSpace ℝ (Fin m)) :=
  ball (dyCenter s.1 s.2) (Real.sqrt m * 2 ^ (-s.1))

/-- The union `Ω*` of the dilated Calderón–Zygmund cubes. -/
def czStar (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  ⋃ s ∈ czLabels f t, labBall s

/-- The volume ratio `|B(0, √m)| = (√m)^m |B(0,1)|` between a dilated cube and the cube. -/
def czBallConst (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt m ^ m) * volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)

lemma czBallConst_ne_top : czBallConst m ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

lemma volume_labBall (hm : 1 ≤ m) (s : ℤ × (Fin m → ℤ)) :
    volume (labBall s) = czBallConst m * volume (labCube s) := by
  have hm0 : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [labBall, Measure.addHaar_ball_of_pos _ _ (mul_pos hm0 (zpow_pos two_pos _)),
    finrank_euclideanSpace, Fintype.card_fin, labCube, volume_dyCube, czBallConst, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (zpow_nonneg zero_le_two _)]
  ring

lemma measurableSet_czStar (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) :
    MeasurableSet (czStar f t) :=
  MeasurableSet.biUnion czLabels_countable fun _ _ => measurableSet_ball

lemma volume_czStar_le (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℂ) (t : ℝ) :
    volume (czStar f t) ≤ czBallConst m * ∑' s : czLabels f t,
      volume (labCube (s : ℤ × (Fin m → ℤ))) := by
  refine (measure_biUnion_le _ czLabels_countable _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact le_of_eq (tsum_congr fun s => volume_labBall hm _)

/-- **The Hörmander condition on one cube**: for `y ∈ Q`,
`∫_{(Q*)ᶜ} |K(x − y) − K(x − c_Q)| dx ≤ B`. -/
lemma lintegral_compl_labBall_le {K : EuclideanSpace ℝ (Fin m) → ℂ} {B : ℝ≥0∞}
    (hH : HormanderCondition K B) {s : ℤ × (Fin m → ℤ)}
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ labCube s) :
    ∫⁻ x in (labBall s)ᶜ, ‖K (x - y) - K (x - dyCenter s.1 s.2)‖ₑ ≤ B := by
  set c := dyCenter s.1 s.2
  set r := Real.sqrt m * 2 ^ (-s.1)
  have hyc : 2 * ‖y - c‖ ≤ r := by
    have := norm_sub_dyCenter_le (n := s.1) (k := s.2) hy
    simp only [r]; linarith
  have hball : MeasurableSet (labBall s) := measurableSet_ball
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | 2 * ‖y - c‖ ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  set F : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun x => ‖K (x - y) - K (x - c)‖ₑ
  calc ∫⁻ x in (labBall s)ᶜ, F x = ∫⁻ x, (labBall s)ᶜ.indicator F x :=
        (lintegral_indicator hball.compl _).symm
    _ = ∫⁻ x, (labBall s)ᶜ.indicator F (x + c) := (lintegral_add_right_eq_self _ c).symm
    _ ≤ ∫⁻ x, {x | 2 * ‖y - c‖ ≤ ‖x‖}.indicator
          (fun x => ‖K (x - (y - c)) - K x‖ₑ) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x + c ∈ (labBall s)ᶜ
        · have hxn : r ≤ ‖x‖ := by
            have : ¬ dist (x + c) c < r := hx
            rw [dist_eq_norm, add_sub_cancel_right, not_lt] at this
            exact this
          rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x | 2 * ‖y - c‖ ≤ ‖x‖} from
            hyc.trans hxn)]
          simp only [F, add_sub_cancel_right, show x + c - y = x - (y - c) by abel]
          exact le_rfl
        · rw [indicator_of_notMem hx]; exact bot_le
    _ = ∫⁻ x in {x | 2 * ‖y - c‖ ≤ ‖x‖}, ‖K (x - (y - c)) - K x‖ₑ :=
        lintegral_indicator hS _
    _ ≤ B := hH (y - c)

lemma measurable_czGood (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℂ} (hfm : Measurable f)
    (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) {t : ℝ} (ht : 0 < t) : Measurable (czGood f t) := by
  classical
  exact Measurable.piecewise (measurableSet_czSet f t)
    ((measurable_of_countable (labAvg f)).comp (measurable_czKey hm hf ht)) hfm

lemma integrable_czGood (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) : Integrable (czGood f t) volume :=
  ⟨aestronglyMeasurable_czGood hm hf ht, (lintegral_czGood_le hm hf ht).trans_lt hf.2⟩

lemma ofReal_mul_tsum_volume_le (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : ∫⁻ y, ‖f y‖ₑ ≠ ∞) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * ∑' s : czLabels f t, volume (labCube (s : ℤ × (Fin m → ℤ)))
      ≤ ∫⁻ y, ‖f y‖ₑ := by
  rw [← ENNReal.tsum_mul_left]
  calc ∑' s : czLabels f t, ENNReal.ofReal t * volume (labCube (s : ℤ × (Fin m → ℤ)))
      ≤ ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y‖ₑ :=
        tsum_le_tsum fun s => ofReal_mul_volume_labCube_le hm hf ht s.2
    _ = ∫⁻ y in czSet f t, ‖f y‖ₑ := (lintegral_czSet_eq_tsum hm hf ht _).symm
    _ ≤ ∫⁻ y, ‖f y‖ₑ := setLIntegral_le_lintegral _ _

/-- The pointwise Hörmander reduction of the bad part: where `K ∗ b` converges,
`|K ∗ b(x)| ≤ Σ_Q ∫_Q |K(x − y) − K(x − c_Q)| |b(y)| dy` (the cubes have mean-zero `b`). -/
lemma enorm_kconv_bad_le (hm : 1 ≤ m) {K f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : Integrable f volume) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin m)}
    (hx : Integrable (fun y => K (x - y) * (f y - czGood f t y)) volume) :
    ‖kconv K (f - czGood f t) x‖ₑ ≤ ∑' s : czLabels f t,
      ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)),
        ‖K (x - y) - K (x - dyCenter s.1.1 s.1.2)‖ₑ * ‖f y - czGood f t y‖ₑ := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  have : Countable (czLabels f t) := czLabels_countable.to_subtype
  have hbi : Integrable (fun y => f y - czGood f t y) volume := hf.sub (integrable_czGood hm hf ht)
  have hzero : ∀ y, y ∉ czSet f t → K (x - y) * (f y - czGood f t y) = 0 := fun y hy => by
    simp [czGood_of_notMem hy]
  have hconv : kconv K (f - czGood f t) x = ∑' s : czLabels f t,
      ∫ y in labCube (s : ℤ × (Fin m → ℤ)), K (x - y) * (f y - czGood f t y) := by
    rw [kconv_apply]
    change ∫ y, K (x - y) * (f y - czGood f t y) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, czSet_eq_iUnion hm hfin ht]
    exact integral_iUnion (fun s => measurableSet_labCube _)
      (pairwise_disjoint_czLabels hm hfin ht) hx.integrableOn
  rw [hconv]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun s => ?_)
  have h0 : ∫ y in labCube (s : ℤ × (Fin m → ℤ)),
      K (x - dyCenter s.1.1 s.1.2) * (f y - czGood f t y) = 0 := by
    rw [integral_const_mul, setIntegral_sub_czGood hm hf ht s.2, mul_zero]
  have hterm : ∫ y in labCube (s : ℤ × (Fin m → ℤ)), K (x - y) * (f y - czGood f t y)
      = ∫ y in labCube (s : ℤ × (Fin m → ℤ)),
          (K (x - y) - K (x - dyCenter s.1.1 s.1.2)) * (f y - czGood f t y) := by
    simp_rw [sub_mul]
    rw [integral_sub hx.integrableOn (hbi.const_mul _).integrableOn, h0, sub_zero]
  rw [hterm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp only [eNorm_mul]

/-- **The off-`Ω*` estimate**: `∫_{(Ω*)ᶜ} |K ∗ b| ≤ 2 B ‖f‖₁` for a kernel with Hörmander
constant `B`. -/
lemma lintegral_compl_czStar_le (hm : 1 ≤ m) {K f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : Integrable K volume) (hKm : Measurable K) {B : ℝ≥0∞} (hH : HormanderCondition K B)
    (hf : Integrable f volume) (hfm : Measurable f) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in (czStar f t)ᶜ, ‖kconv K (f - czGood f t) x‖ₑ ≤ 2 * B * ∫⁻ x, ‖f x‖ₑ := by
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  have : Countable (czLabels f t) := czLabels_countable.to_subtype
  have hgm : Measurable (czGood f t) := measurable_czGood hm hfm hfin ht
  have hbi : Integrable (f - czGood f t) volume := hf.sub (integrable_czGood hm hf ht)
  have hbm : Measurable (fun y => f y - czGood f t y) := hfm.sub hgm
  have hae : ∀ᵐ x, Integrable (fun y => K (x - y) * (f y - czGood f t y)) volume := by
    filter_upwards [hbi.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hK] with x hx
    refine hx.congr (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.mul_apply', Pi.sub_apply]
    ring
  have hFm : ∀ s : czLabels f t, Measurable (fun p : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) => ‖K (p.1 - p.2) - K (p.1 - dyCenter s.1.1 s.1.2)‖ₑ *
        ‖f p.2 - czGood f t p.2‖ₑ) := fun s =>
    ((hKm.comp (measurable_fst.sub measurable_snd)).sub
      (hKm.comp (measurable_fst.sub_const _))).eNorm.mul (hbm.comp measurable_snd).eNorm
  calc ∫⁻ x in (czStar f t)ᶜ, ‖kconv K (f - czGood f t) x‖ₑ
      ≤ ∫⁻ x in (czStar f t)ᶜ, ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)),
          ‖K (x - y) - K (x - dyCenter s.1.1 s.1.2)‖ₑ * ‖f y - czGood f t y‖ₑ :=
        lintegral_mono_ae (ae_restrict_of_ae (hae.mono fun x hx => enorm_kconv_bad_le hm hf ht hx))
    _ = ∑' s : czLabels f t, ∫⁻ x in (czStar f t)ᶜ, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)),
          ‖K (x - y) - K (x - dyCenter s.1.1 s.1.2)‖ₑ * ‖f y - czGood f t y‖ₑ :=
        lintegral_tsum fun s => ((hFm s).lintegral_prod_right'
          (ν := volume.restrict (labCube (s : ℤ × (Fin m → ℤ))))).aemeasurable
    _ ≤ ∑' s : czLabels f t, ∫⁻ x in (labBall (s : ℤ × (Fin m → ℤ)))ᶜ,
          ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)),
          ‖K (x - y) - K (x - dyCenter s.1.1 s.1.2)‖ₑ * ‖f y - czGood f t y‖ₑ :=
        tsum_le_tsum fun s => lintegral_mono_set (compl_subset_compl.2
          (subset_biUnion_of_mem (u := labBall) s.2))
    _ = ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)),
          ∫⁻ x in (labBall (s : ℤ × (Fin m → ℤ)))ᶜ,
          ‖K (x - y) - K (x - dyCenter s.1.1 s.1.2)‖ₑ * ‖f y - czGood f t y‖ₑ :=
        tsum_congr fun s => lintegral_lintegral_swap (hFm s).aemeasurable
    _ ≤ ∑' s : czLabels f t, ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)),
          B * ‖f y - czGood f t y‖ₑ := by
        refine tsum_le_tsum fun s => setLIntegral_mono' (measurableSet_labCube _) fun y hy => ?_
        rw [lintegral_mul_const' _ _ eNorm_ne_top]
        gcongr
        exact lintegral_compl_labBall_le hH hy
    _ ≤ ∑' s : czLabels f t, B * (2 * ∫⁻ y in labCube (s : ℤ × (Fin m → ℤ)), ‖f y‖ₑ) := by
        refine tsum_le_tsum fun s => ?_
        rw [lintegral_const_mul _ hbm.eNorm]
        gcongr
        exact lintegral_sub_czGood_le hm hf ht s.2
    _ = 2 * B * ∫⁻ y in czSet f t, ‖f y‖ₑ := by
        rw [lintegral_czSet_eq_tsum hm hfin ht, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        ring
    _ ≤ 2 * B * ∫⁻ x, ‖f x‖ₑ := by gcongr 2 * B * ?_; exact setLIntegral_le_lintegral _ _

/-- The weak-type `(1, 1)` constant `4·2^m A + |B(0, √m)| A + 4 B`. -/
def czWeakConst (m : ℕ) (A B : ℝ) : ℝ := 4 * 2 ^ m * A + (czBallConst m).toReal * A + 4 * B

lemma czWeakConst_pos {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) : 0 < czWeakConst m A B := by
  unfold czWeakConst
  have := (czBallConst m).toReal_nonneg
  positivity

lemma memLp_two_czGood (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : Integrable f volume)
    {t : ℝ} (ht : 0 < t) : MemLp (czGood f t) 2 volume := by
  have hgi := integrable_czGood hm hf ht
  have h := eLpNorm_rpow_eq_lintegral hgi.1 (r := 2) two_pos
  rw [ENNReal.ofReal_ofNat] at h
  have hlt : eLpNorm (czGood f t) 2 volume ^ (2 : ℝ) < ∞ := by
    rw [h]
    simp only [ENNReal.rpow_two]
    exact (lintegral_czGood_sq_le hm hf ht).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hf.2)
  exact (ENNReal.rpow_lt_top_iff_of_pos two_pos).1 hlt

/-- The weak-type `(1, 1)` estimate for measurable kernel and input. -/
lemma czWeak_core (hm : 1 ≤ m) {K f : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    (hKm : Measurable K) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hH : HormanderCondition K (ENNReal.ofReal B)) (hf : Integrable f volume) (hfm : Measurable f)
    {s : ℝ} (hs : 0 < s) :
    volume {x | ENNReal.ofReal s < ‖kconv K f x‖ₑ}
      ≤ ENNReal.ofReal (czWeakConst m A B / s) * ∫⁻ x, ‖f x‖ₑ := by
  set t := s / A with ht_def
  have ht : 0 < t := div_pos hs hA
  have hfin : ∫⁻ y, ‖f y‖ₑ ≠ ∞ := hf.2.ne
  set F := ∫⁻ x, ‖f x‖ₑ with hF
  have hgi := integrable_czGood hm hf ht
  have hbi : Integrable (f - czGood f t) volume := hf.sub hgi
  have hκ := (czBallConst m).toReal_nonneg
  -- the good part
  have hTg : ∫⁻ x, ‖kconv K (czGood f t) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (A ^ 2) * (2 ^ m * ENNReal.ofReal t * F) := by
    have h := lintegral_rpow_le_of_eLpNorm_le (r := 2) two_pos hA.le
      (aestronglyMeasurable_kconv hK.1 hgi.1) hgi.1
      (by rw [ENNReal.ofReal_ofNat]; exact hL2 _ (memLp_two_czGood hm hf ht))
    simp only [ENNReal.rpow_two, Real.rpow_two] at h
    exact h.trans (by gcongr; exact lintegral_czGood_sq_le hm hf ht)
  have h1 : volume {x | ENNReal.ofReal (s / 2) < ‖kconv K (czGood f t) x‖ₑ}
      ≤ ENNReal.ofReal (4 * 2 ^ m * A / s) * F := by
    have hε : ENNReal.ofReal ((s / 2) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    calc volume {x | ENNReal.ofReal (s / 2) < ‖kconv K (czGood f t) x‖ₑ}
        ≤ volume {x | ENNReal.ofReal ((s / 2) ^ 2) ≤ ‖kconv K (czGood f t) x‖ₑ ^ 2} := by
          refine measure_mono fun x hx => ?_
          simp only [mem_ofPred_eq] at hx ⊢
          rw [ENNReal.ofReal_pow (by positivity)]
          exact pow_le_pow_left₀ bot_le hx.le 2
      _ ≤ (∫⁻ x, ‖kconv K (czGood f t) x‖ₑ ^ 2) / ENNReal.ofReal ((s / 2) ^ 2) :=
          meas_ge_le_lintegral_div ((aestronglyMeasurable_kconv hK.1 hgi.1).eNorm.pow_const 2)
            hε ENNReal.ofReal_ne_top
      _ ≤ (ENNReal.ofReal (A ^ 2) * (2 ^ m * ENNReal.ofReal t * F))
            / ENNReal.ofReal ((s / 2) ^ 2) := by gcongr
      _ = ENNReal.ofReal (4 * 2 ^ m * A / s) * F := by
          rw [show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) by
              rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [ht_def]
          field_simp
          ring
  -- the exceptional set
  have h2 : volume (czStar f t) ≤ ENNReal.ofReal ((czBallConst m).toReal * A / s) * F := by
    have hT : ∑' s : czLabels f t, volume (labCube (s : ℤ × (Fin m → ℤ)))
        ≤ F / ENNReal.ofReal t :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 (by rw [mul_comm]; exact ofReal_mul_tsum_volume_le hm hfin ht)
    calc volume (czStar f t)
        ≤ czBallConst m * ∑' s : czLabels f t, volume (labCube (s : ℤ × (Fin m → ℤ))) :=
          volume_czStar_le hm f t
      _ ≤ czBallConst m * (F / ENNReal.ofReal t) := by gcongr
      _ = ENNReal.ofReal ((czBallConst m).toReal * A / s) * F := by
          conv_lhs => rw [← ENNReal.ofReal_toReal czBallConst_ne_top]
          rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos ht, ← mul_assoc,
            ← ENNReal.ofReal_mul hκ]
          congr 2
          rw [ht_def]
          field_simp
  -- the bad part off the exceptional set
  have h3 : volume ({x | ENNReal.ofReal (s / 2) < ‖kconv K (f - czGood f t) x‖ₑ}
      ∩ (czStar f t)ᶜ) ≤ ENNReal.ofReal (4 * B / s) * F := by
    have hΩm := (measurableSet_czStar f t).compl
    have hε : ENNReal.ofReal (s / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    calc volume ({x | ENNReal.ofReal (s / 2) < ‖kconv K (f - czGood f t) x‖ₑ} ∩ (czStar f t)ᶜ)
        ≤ volume.restrict (czStar f t)ᶜ
            {x | ENNReal.ofReal (s / 2) ≤ ‖kconv K (f - czGood f t) x‖ₑ} := by
          rw [Measure.restrict_apply' hΩm]
          exact measure_mono (inter_subset_inter_left _ fun x hx => by
            simp only [mem_ofPred_eq] at hx ⊢; exact hx.le)
      _ ≤ (∫⁻ x in (czStar f t)ᶜ, ‖kconv K (f - czGood f t) x‖ₑ) / ENNReal.ofReal (s / 2) :=
          meas_ge_le_lintegral_div (aestronglyMeasurable_kconv hK.1 hbi.1).eNorm.restrict hε
            ENNReal.ofReal_ne_top
      _ ≤ (2 * ENNReal.ofReal B * F) / ENNReal.ofReal (s / 2) := by
          gcongr; exact lintegral_compl_czStar_le hm hK hKm hH hf hfm ht
      _ = ENNReal.ofReal (4 * B / s) * F := by
          rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul zero_le_two, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
          ring
  -- the splitting
  have hsplit : ∀ᵐ x, kconv K f x = kconv K (czGood f t) x + kconv K (f - czGood f t) x := by
    filter_upwards [hgi.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hK,
      hbi.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hK] with x h1 h2
    have := h1.add_distrib h2
    rw [add_sub_cancel] at this
    exact this
  have hsub : {x | ENNReal.ofReal s < ‖kconv K f x‖ₑ} ≤ᵐ[volume]
      (({x | ENNReal.ofReal (s / 2) < ‖kconv K (czGood f t) x‖ₑ} ∪ czStar f t) ∪
        ({x | ENNReal.ofReal (s / 2) < ‖kconv K (f - czGood f t) x‖ₑ} ∩ (czStar f t)ᶜ) :
          Set (EuclideanSpace ℝ (Fin m))) := by
    filter_upwards [hsplit] with x hx hxs
    change ENNReal.ofReal s < ‖kconv K f x‖ₑ at hxs
    by_cases hΩx : x ∈ czStar f t
    · exact Or.inl (Or.inr hΩx)
    by_cases hgx : ENNReal.ofReal (s / 2) < ‖kconv K (czGood f t) x‖ₑ
    · exact Or.inl (Or.inl hgx)
    refine Or.inr ⟨?_, hΩx⟩
    by_contra hbx
    have hle : ‖kconv K f x‖ₑ ≤ ENNReal.ofReal s := by
      rw [hx]
      calc ‖kconv K (czGood f t) x + kconv K (f - czGood f t) x‖ₑ
          ≤ ‖kconv K (czGood f t) x‖ₑ + ‖kconv K (f - czGood f t) x‖ₑ := eNorm_add_le _ _
        _ ≤ ENNReal.ofReal (s / 2) + ENNReal.ofReal (s / 2) :=
            add_le_add (not_lt.1 hgx) (not_lt.1 hbx)
        _ = ENNReal.ofReal s := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    exact absurd hxs (not_lt.2 hle)
  calc volume {x | ENNReal.ofReal s < ‖kconv K f x‖ₑ}
      ≤ volume (({x | ENNReal.ofReal (s / 2) < ‖kconv K (czGood f t) x‖ₑ} ∪ czStar f t) ∪
        ({x | ENNReal.ofReal (s / 2) < ‖kconv K (f - czGood f t) x‖ₑ} ∩ (czStar f t)ᶜ)) :=
        measure_mono_ae hsub
    _ ≤ volume {x | ENNReal.ofReal (s / 2) < ‖kconv K (czGood f t) x‖ₑ} + volume (czStar f t)
          + volume ({x | ENNReal.ofReal (s / 2) < ‖kconv K (f - czGood f t) x‖ₑ}
            ∩ (czStar f t)ᶜ) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (4 * 2 ^ m * A / s) * F
          + ENNReal.ofReal ((czBallConst m).toReal * A / s) * F
          + ENNReal.ofReal (4 * B / s) * F := add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (czWeakConst m A B / s) * F := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        unfold czWeakConst
        ring

/-- **The Calderón–Zygmund theorem, weak type `(1, 1)`**: if `K ∈ L¹(ℝ^m)` (`m ≥ 1`) defines an
`L²`-bounded convolution operator `‖K ∗ h‖₂ ≤ A ‖h‖₂` and satisfies the Hörmander condition with
constant `B`, then for `f ∈ L¹` and `s > 0`,
`|{|K ∗ f| > s}| ≤ (4·2^m A + |B(0, √m)| A + 4 B) ‖f‖₁ / s`. The constant depends only on
`m`, `A`, `B` (not on `‖K‖₁`). -/
theorem calderon_zygmund_weak_one_one {m : ℕ} (hm : 1 ≤ m) {K : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : Integrable K volume) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hH : HormanderCondition K (ENNReal.ofReal B)) {f : EuclideanSpace ℝ (Fin m) → ℂ}
    (hf : Integrable f volume) {s : ℝ} (hs : 0 < s) :
    volume {x | ENNReal.ofReal s < ‖kconv K f x‖ₑ}
      ≤ ENNReal.ofReal (czWeakConst m A B / s) * ∫⁻ x, ‖f x‖ₑ := by
  have hKK := hK.1.ae_eq_mk
  have hff := hf.1.ae_eq_mk
  have hK' : Integrable (hK.1.mk K) volume := hK.congr hKK
  have hf' : Integrable (hf.1.mk f) volume := hf.congr hff
  have hL2' : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv (hK.1.mk K) h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume :=
    fun h hh => by rw [← kconv_congr_left hKK]; exact hL2 h hh
  have h := czWeak_core hm hK' hK.1.stronglyMeasurable_mk.measurable hA hB hL2' (hH.congr hKK) hf'
    hf.1.stronglyMeasurable_mk.measurable hs
  rw [← kconv_congr_left hKK, ← kconv_congr_right K hff] at h
  rwa [lintegral_congr_ae (hff.mono fun x hx => by rw [hx])]

/-! ### Strong type `(p, p)` -/

/-- `K ∗ h` converges absolutely at almost every point. -/
def ConvGood (K h : EuclideanSpace ℝ (Fin m) → ℂ) : Prop :=
  ∀ᵐ x, ConvolutionExistsAt h K x (ContinuousLinearMap.mul ℂ ℂ) volume

lemma convGood_of_integrable {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    (hh : Integrable h volume) : ConvGood K h :=
  hh.ae_convolution_exists _ hK

lemma convGood_of_bound {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    (hh : AEStronglyMeasurable h volume) {c : ℝ} (hc : ∀ᵐ y, ‖h y‖ ≤ c) : ConvGood K h := by
  refine Eventually.of_forall fun x => ?_
  have hKx : Integrable (fun y => K (x - y)) volume :=
    (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hK
  exact (hKx.bdd_mul hh hc).congr (Eventually.of_forall fun y => by simp)

lemma ConvGood.add {K h h' : EuclideanSpace ℝ (Fin m) → ℂ} (h1 : ConvGood K h)
    (h2 : ConvGood K h') : ConvGood K (h + h') := by
  filter_upwards [h1, h2] with x hx1 hx2
  unfold ConvolutionExistsAt at hx1 hx2 ⊢
  simp only [Pi.add_apply, map_add, add_apply]
  exact hx1.add hx2

lemma convGood_of_memLp {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume) {P : ℝ}
    (hP : 1 ≤ P) (hh : MemLp h (ENNReal.ofReal P) volume) : ConvGood K h := by
  have hhm := hh.aestronglyMeasurable
  rw [← truncAbove_add_truncBelow h 1]
  refine (convGood_of_integrable hK ⟨aestronglyMeasurable_truncAbove hhm 1, ?_⟩).add
    (convGood_of_bound hK (aestronglyMeasurable_truncBelow hhm 1) (c := 1)
      (Eventually.of_forall fun y => ?_))
  · have hfin : ∫⁻ y, ‖h y‖ₑ ^ P < ∞ := by
      rw [← eLpNorm_rpow_eq_lintegral hhm (by linarith : 0 < P)]
      exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hh.ne
    refine (lintegral_mono fun y => ?_).trans_lt hfin
    by_cases hy : 1 < ‖h y‖
    · rw [truncAbove, indicator_of_mem (show y ∈ {x | 1 < ‖h x‖} from hy)]
      have h1 : 1 ≤ ‖h y‖ₑ := by rw [← ofReal_norm]; exact ENNReal.one_le_ofReal.2 hy.le
      calc ‖h y‖ₑ = ‖h y‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ ‖h y‖ₑ ^ P := ENNReal.rpow_le_rpow_of_exponent_le h1 hP
    · rw [truncAbove, indicator_of_notMem (show y ∉ {x | 1 < ‖h x‖} from hy)]; simp
  · by_cases hy : 1 < ‖h y‖
    · rw [truncBelow, indicator_of_notMem (show y ∉ {x | 1 < ‖h x‖}ᶜ from fun h' => h' hy)]
      simp
    · rw [truncBelow, indicator_of_mem (show y ∈ {x | 1 < ‖h x‖}ᶜ from hy)]
      exact not_lt.1 hy

open scoped Classical in
/-- The sublinear operator `f ↦ |K ∗ f|`, set to `∞` when `K ∗ f` diverges on a non-null set. -/
def czOp (K h : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  if ConvGood K h then ‖kconv K h x‖ₑ else ∞

lemma czOp_of_good {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ConvGood K h) :
    czOp K h = fun x => ‖kconv K h x‖ₑ := by
  funext x; simp [czOp, hg]

lemma czOp_of_not_good {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hg : ¬ ConvGood K h) :
    czOp K h = fun _ => ∞ := by
  funext x; simp [czOp, hg]

lemma aemeasurable_czOp {K h : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    (hh : AEStronglyMeasurable h volume) : AEMeasurable (czOp K h) volume := by
  by_cases hg : ConvGood K h
  · rw [czOp_of_good hg]; exact (aestronglyMeasurable_kconv hK.1 hh).eNorm
  · rw [czOp_of_not_good hg]; exact aemeasurable_const

lemma czOp_aeSubadditive (K : EuclideanSpace ℝ (Fin m) → ℂ) :
    AESubadditive (czOp K) volume volume := by
  intro f g _ _
  by_cases h1 : ConvGood K f
  · by_cases h2 : ConvGood K g
    · rw [czOp_of_good (h1.add h2), czOp_of_good h1, czOp_of_good h2]
      filter_upwards [h1, h2] with x hx1 hx2
      rw [show kconv K (f + g) x = kconv K f x + kconv K g x from hx1.add_distrib hx2]
      exact eNorm_add_le _ _
    · rw [czOp_of_not_good h2]; exact Eventually.of_forall fun x => by simp
  · rw [czOp_of_not_good h1]; exact Eventually.of_forall fun x => by simp

lemma czOp_weakTypeBound_one (hm : 1 ≤ m) {K : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : Integrable K volume) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hH : HormanderCondition K (ENNReal.ofReal B)) :
    WeakTypeBound (czOp K) 1 (czWeakConst m A B) volume volume := by
  intro f hf t ht
  have hM := czWeakConst_pos (m := m) hA hB
  simp only [ENNReal.rpow_one, Real.rpow_one, Real.rpow_neg_one]
  by_cases hfi : ∫⁻ x, ‖f x‖ₑ = ∞
  · rw [hfi, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  · have hint : Integrable f volume := ⟨hf, lt_top_iff_ne_top.2 hfi⟩
    rw [czOp_of_good (convGood_of_integrable hK hint)]
    exact (calderon_zygmund_weak_one_one hm hK hA hB hL2 hH hint ht).trans_eq
      (by rw [div_eq_mul_inv])

lemma czOp_weakTypeBound_two {K : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    {A : ℝ} (hA : 0 < A)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume) :
    WeakTypeBound (czOp K) 2 A volume volume := by
  refine weakTypeBound_of_lintegral_le two_pos hA.le (fun f hf => aemeasurable_czOp hK hf)
    fun f hf => ?_
  by_cases hf2 : MemLp f 2 volume
  · rw [czOp_of_good (convGood_of_memLp hK one_le_two (by rwa [ENNReal.ofReal_ofNat]))]
    exact lintegral_rpow_le_of_eLpNorm_le two_pos hA.le (aestronglyMeasurable_kconv hK.1 hf) hf
      (by rw [ENNReal.ofReal_ofNat]; exact hL2 f hf2)
  · have h2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) = ∞ := by
      rw [← eLpNorm_rpow_eq_lintegral hf two_pos, ENNReal.ofReal_ofNat,
        not_lt_top_iff.1 hf2, ENNReal.top_rpow_of_pos two_pos]
    rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top

/-- The Marcinkiewicz constant `p (2/(p − 1) + 4/(2 − p)) (C₁^{1−θ} A^θ)^p`, `θ = 2 − 2/p`. -/
def czMarcConst (m : ℕ) (A B p : ℝ) : ℝ :=
  p * (2 ^ (1 : ℝ) / (p - 1) + 2 ^ (2 : ℝ) / (2 - p))
    * (czWeakConst m A B ^ (1 - (2 - 2 / p)) * A ^ (2 - 2 / p)) ^ p

/-- The `L^p` constant on `1 < p < 2`. -/
def czLpConstLow (m : ℕ) (A B p : ℝ) : ℝ := czMarcConst m A B p ^ (1 / p)

lemma eLpNorm_kconv_le_low (hm : 1 ≤ m) {K : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : Integrable K volume) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hH : HormanderCondition K (ENNReal.ofReal B)) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kconv K f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (czLpConstLow m A B p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hfm := hf.aestronglyMeasurable
  have hM := czWeakConst_pos (m := m) hA hB
  have hθ : 1 / p = (1 - (2 - 2 / p)) / 1 + (2 - 2 / p) / 2 := by field_simp; ring
  have hmar := marcinkiewicz_interpolation (μ := volume) (ν := volume) one_pos hp1 hp2 hM hA hθ
    (fun f hf => aemeasurable_czOp hK hf) (czOp_aeSubadditive K)
    (czOp_weakTypeBound_one hm hK hA hB hL2 hH) (czOp_weakTypeBound_two hK hA hL2) hfm
  rw [czOp_of_good (convGood_of_memLp hK hp1.le hf)] at hmar
  have hC : 0 ≤ czMarcConst m A B p :=
    mul_nonneg (mul_nonneg (by linarith) (add_nonneg (div_nonneg (by positivity) (by linarith))
      (div_nonneg (by positivity) (by linarith))))
      (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hA.le _)) _)
  refine eLpNorm_le_of_lintegral_rpow_le (by linarith) (Real.rpow_nonneg hC _)
    (aestronglyMeasurable_kconv hK.1 hfm) hfm ?_
  rw [czLpConstLow, ← Real.rpow_mul hC, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
  exact hmar

/-! ### Duality -/

/-- The transposed kernel `K̃(x) = K(−x)`. -/
def ktrans (K : EuclideanSpace ℝ (Fin m) → ℂ) : EuclideanSpace ℝ (Fin m) → ℂ := fun x => K (-x)

lemma ktrans_ktrans (K : EuclideanSpace ℝ (Fin m) → ℂ) : ktrans (ktrans K) = K :=
  funext fun x => by simp [ktrans]

lemma integrable_ktrans {K : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume) :
    Integrable (ktrans K) volume :=
  (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hK

lemma hormanderCondition_ktrans {K : EuclideanSpace ℝ (Fin m) → ℂ} {B : ℝ≥0∞}
    (hH : HormanderCondition K B) : HormanderCondition (ktrans K) B := by
  intro y
  have hS : ∀ z : EuclideanSpace ℝ (Fin m), MeasurableSet {x : EuclideanSpace ℝ (Fin m) |
      2 * ‖z‖ ≤ ‖x‖} := fun z => measurableSet_le measurable_const measurable_norm
  calc ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖ktrans K (x - y) - ktrans K x‖ₑ
      = ∫⁻ x, {x | 2 * ‖y‖ ≤ ‖x‖}.indicator (fun x => ‖ktrans K (x - y) - ktrans K x‖ₑ) x :=
        (lintegral_indicator (hS y) _).symm
    _ = ∫⁻ x, {x | 2 * ‖y‖ ≤ ‖x‖}.indicator (fun x => ‖ktrans K (x - y) - ktrans K x‖ₑ) (-x) :=
        (lintegral_neg_eq_self _).symm
    _ = ∫⁻ x, {x | 2 * ‖-y‖ ≤ ‖x‖}.indicator (fun x => ‖K (x - -y) - K x‖ₑ) x := by
        refine lintegral_congr fun x => ?_
        by_cases hx : 2 * ‖y‖ ≤ ‖x‖
        · rw [indicator_of_mem (show -x ∈ {x : EuclideanSpace ℝ (Fin m) | 2 * ‖y‖ ≤ ‖x‖} by
              simpa using hx),
            indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin m) | 2 * ‖-y‖ ≤ ‖x‖} by
              simpa using hx)]
          simp only [ktrans, neg_sub, sub_neg_eq_add, neg_neg, add_comm]
        · rw [indicator_of_notMem (show -x ∉ {x : EuclideanSpace ℝ (Fin m) | 2 * ‖y‖ ≤ ‖x‖} by
              simpa using hx),
            indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin m) | 2 * ‖-y‖ ≤ ‖x‖} by
              simpa using hx)]
    _ = ∫⁻ x in {x | 2 * ‖-y‖ ≤ ‖x‖}, ‖K (x - -y) - K x‖ₑ := lintegral_indicator (hS (-y)) _
    _ ≤ B := hH (-y)

lemma holderConjugate_ennreal_ofReal {P P' : ℝ} (h : P.HolderConjugate P') :
    (ENNReal.ofReal P).HolderConjugate (ENNReal.ofReal P') :=
  ENNReal.holderConjugate_iff.2 h.inv_add_inv_ennreal

/-- **The transposition identity** `∫ (K̃ ∗ g) φ = ∫ g (K ∗ φ)` for `g ∈ L^{P'}`, `φ ∈ L^P`. -/
lemma integral_kconv_ktrans_mul {K : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    {P P' : ℝ} (hPP' : P.HolderConjugate P') {g φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hg : MemLp g (ENNReal.ofReal P') volume) (hφ : MemLp φ (ENNReal.ofReal P) volume) :
    ∫ x, kconv (ktrans K) g x * φ x = ∫ y, g y * kconv K φ y := by
  have hgm := hg.aestronglyMeasurable
  have hφm := hφ.aestronglyMeasurable
  have hP0 := hPP'.pos
  have hP'0 := hPP'.symm.pos
  set F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ :=
    fun y x => K (y - x) * g y * φ x with hF
  have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    ((hK.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).mul
      hgm.comp_fst).mul hφm.comp_snd
  have hkab : AEMeasurable (fun y => ∫⁻ x, ‖K (y - x)‖ₑ * ‖φ x‖ₑ) volume := by
    have : AEMeasurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        ‖K (q.1 - q.2)‖ₑ * ‖φ q.2‖ₑ) (volume.prod volume) :=
      (hK.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).eNorm.mul
        hφm.comp_snd.eNorm
    exact this.lintegral_prod_right'
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ⟨hFm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hFm.eNorm]
    have heq : ∀ y, ∫⁻ x, ‖Function.uncurry F (y, x)‖ₑ
        = ‖g y‖ₑ * ∫⁻ x, ‖K (y - x)‖ₑ * ‖φ x‖ₑ := by
      intro y
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun x => ?_
      simp only [Function.uncurry_apply_pair, hF, eNorm_mul]
      ring
    simp_rw [heq]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hPP'.symm hgm.eNorm hkab
    simp only [Pi.mul_apply] at hH
    refine hH.trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      rw [← eLpNorm_rpow_eq_lintegral hgm hP'0]
      exact (ENNReal.rpow_lt_top_of_nonneg hP'0.le hg.ne).ne
    · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      refine ((lintegral_kabs_rpow_le hK.1 hK.2.ne hφm hPP'.lt.le).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hP0.le hK.2.ne) ?_)).ne
      rw [← eLpNorm_rpow_eq_lintegral hφm hP0]
      exact ENNReal.rpow_lt_top_of_nonneg hP0.le hφ.ne
  calc ∫ x, kconv (ktrans K) g x * φ x = ∫ x, ∫ y, F y x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [kconv_apply, ktrans, hF]
        rw [← integral_mul_const]
        congr 1
        funext y
        rw [neg_sub]
    _ = ∫ y, ∫ x, F y x := (integral_integral_swap hFi).symm
    _ = ∫ y, g y * kconv K φ y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [kconv_apply, hF]
        rw [← integral_const_mul]
        congr 1
        funext x
        ring

/-- **Duality**: an `L^P` bound for `K ∗ ·` gives the same `L^{P'}` bound for `K̃ ∗ ·`. -/
theorem eLpNorm_kconv_ktrans_le {K : EuclideanSpace ℝ (Fin m) → ℂ} (hK : Integrable K volume)
    {P P' : ℝ} (hPP' : P.HolderConjugate P') {C : ℝ}
    (hT : ∀ φ, MemLp φ (ENNReal.ofReal P) volume →
      eLpNorm (kconv K φ) (ENNReal.ofReal P) volume
        ≤ ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal P) volume)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : MemLp g (ENNReal.ofReal P') volume) :
    eLpNorm (kconv (ktrans K) g) (ENNReal.ofReal P') volume
      ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal P') volume := by
  have := holderConjugate_ennreal_ofReal hPP'.symm
  have := holderConjugate_ennreal_ofReal hPP'
  refine eLpNorm_le_of_forall_simpleFunc (q := ENNReal.ofReal P') (q' := ENNReal.ofReal P)
    (aestronglyMeasurable_kconv (integrable_ktrans hK).1 hg.aestronglyMeasurable)
    fun φ hφ _ => ?_
  have hφP : MemLp φ (ENNReal.ofReal P) volume := eLpNorm_simpleFunc_lt_top hφ _
  rw [integral_kconv_ktrans_mul hK hPP' hg hφP]
  calc ‖∫ y, g y * kconv K φ y‖ₑ
      ≤ eLpNorm g (ENNReal.ofReal P') volume * eLpNorm (kconv K φ) (ENNReal.ofReal P) volume :=
        enorm_integral_mul_le hg.aestronglyMeasurable
          (aestronglyMeasurable_kconv hK.1 φ.aestronglyMeasurable)
    _ ≤ eLpNorm g (ENNReal.ofReal P') volume
          * (ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal P) volume) := by
        gcongr; exact hT _ hφP
    _ = ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal P') volume
          * eLpNorm φ (ENNReal.ofReal P) volume := by ring

/-- The Calderón–Zygmund `L^p` constant: `czLpConstLow` on `(1, 2)`, `A` at `2`, and the
constant of the dual exponent `p/(p − 1)` on `(2, ∞)`. -/
def czLpConst (m : ℕ) (A B p : ℝ) : ℝ :=
  if p < 2 then czLpConstLow m A B p else if p = 2 then A else czLpConstLow m A B (p / (p - 1))

/-- **The Calderón–Zygmund theorem, strong type `(p, p)`**, `1 < p < ∞`: under the hypotheses of
`calderon_zygmund_weak_one_one`, `‖K ∗ f‖_p ≤ C_p(m, A, B) ‖f‖_p` for `f ∈ L^p`, via
Marcinkiewicz interpolation between weak `(1, 1)` and `L²` for `p ≤ 2` and duality with the
transposed kernel `K̃(x) = K(−x)` for `p ≥ 2`. -/
theorem calderon_zygmund_Lp_bound {m : ℕ} (hm : 1 ≤ m) {K : EuclideanSpace ℝ (Fin m) → ℂ}
    (hK : Integrable K volume) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hL2 : ∀ h, MemLp h 2 volume →
      eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume)
    (hH : HormanderCondition K (ENNReal.ofReal B)) {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (kconv K f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (czLpConst m A B p) * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · simp only [czLpConst, hp2, ↓reduceIte]
    exact eLpNorm_kconv_le_low hm hK hA hB hL2 hH hp hp2 hf
  · simp only [czLpConst, lt_self_iff_false, ↓reduceIte]
    rw [ENNReal.ofReal_ofNat] at hf ⊢
    exact hL2 f hf
  · simp only [czLpConst, not_lt.2 hp2.le, hp2.ne', ↓reduceIte]
    have hpp' : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
    have hp'1 : 1 < p / (p - 1) := hpp'.symm.lt
    have hp'2 : p / (p - 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hK' := integrable_ktrans hK
    have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨one_lt_two, by norm_num⟩
    have hL2' : ∀ h, MemLp h 2 volume →
        eLpNorm (kconv (ktrans K) h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume := by
      intro h hh
      have := eLpNorm_kconv_ktrans_le hK h22 (C := A)
        (fun φ hφ => by rw [ENNReal.ofReal_ofNat] at hφ ⊢; exact hL2 φ hφ) (g := h)
        (by rwa [ENNReal.ofReal_ofNat])
      rwa [ENNReal.ofReal_ofNat] at this
    have hlow : ∀ φ, MemLp φ (ENNReal.ofReal (p / (p - 1))) volume →
        eLpNorm (kconv (ktrans K) φ) (ENNReal.ofReal (p / (p - 1))) volume
          ≤ ENNReal.ofReal (czLpConstLow m A B (p / (p - 1)))
            * eLpNorm φ (ENNReal.ofReal (p / (p - 1))) volume :=
      fun φ hφ => eLpNorm_kconv_le_low hm hK' hA hB hL2' (hormanderCondition_ktrans hH) hp'1 hp'2 hφ
    have := eLpNorm_kconv_ktrans_le hK' hpp'.symm hlow hf
    rwa [ktrans_ktrans] at this

end CZOperator

end VacuumTransport
