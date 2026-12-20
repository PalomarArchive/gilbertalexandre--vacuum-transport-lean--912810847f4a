module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The Hardy–Littlewood maximal operator (Section 2.4 of the paper)

For an additive Haar measure `μ` on a finite-dimensional real normed space `E` (in the paper
`E = ℝ^m` with Lebesgue measure) and any `f : E → F` into a normed group:

* `ballAvg μ f x r = μ(B(x,r))⁻¹ ∫_{B(x,r)} ‖f‖ₑ dμ` and the centred maximal function
  `hlMaximal μ f x = ⨆_{r>0} ballAvg μ f x r` (values in `ℝ≥0∞`); the uncentred maximal function
  `hlMaximalUnc` takes the supremum over all balls containing `x`, and
  `hlMaximal ≤ hlMaximalUnc ≤ 2^d hlMaximal` with `d = finrank ℝ E`;
* `lowerSemicontinuous_hlMaximal`: `hlMaximal μ f` is lower semicontinuous, hence measurable
  (`measurable_hlMaximal`);
* `hlMaximal_add_le`: subadditivity for a.e.-measurable `f`;
* `hlMaximal_le_eLpNormEssSup`, `eLpNorm_hlMaximal_top_le`: the `L^∞ → L^∞` bound with constant `1`;
* `hlMaximal_weak_one_one` (**weak `(1,1)` inequality**):
  `t · μ{x : t < M f(x)} ≤ 5^d ∫ ‖f‖ₑ dμ` for every `t : ℝ≥0∞`, proved from Mathlib's Vitali
  covering lemma `Vitali.exists_disjoint_subfamily_covering_enlargement` (with enlargement factor
  `τ = 2`, so each ball of the finite cover lies in the `5`-fold dilate of a chosen disjoint ball)
  and inner regularity of `μ` on the open superlevel set;
* `hlMaximal_weak_one_one_euclidean`: the same on `EuclideanSpace ℝ (Fin m)` with `volume` and the
  constant `5^m`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal

noncomputable section

namespace VacuumTransport

section Maximal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]

/-- The average of `‖f‖ₑ` over the open ball `B(x, r)`. -/
def ballAvg (f : E → F) (x : E) (r : ℝ) : ℝ≥0∞ :=
  (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ

/-- The centred **Hardy–Littlewood maximal function** `M f(x) = sup_{r>0} ⨍_{B(x,r)} ‖f‖`. -/
def hlMaximal (f : E → F) (x : E) : ℝ≥0∞ := ⨆ (r : ℝ) (_ : 0 < r), ballAvg μ f x r

/-- The uncentred maximal function: the supremum of the averages over all open balls containing
`x`. -/
def hlMaximalUnc (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (z : E) (r : ℝ) (_ : x ∈ ball z r), ballAvg μ f z r

/-! ### Measure of balls -/

lemma measure_ball_ne_zero (x : E) {r : ℝ} (hr : 0 < r) : μ (ball x r) ≠ 0 :=
  (measure_ball_pos μ x hr).ne'

lemma measure_ball_ne_top (x : E) (r : ℝ) : μ (ball x r) ≠ ∞ := measure_ball_lt_top.ne

/-- Balls of equal radius have equal measure. -/
lemma measure_ball_eq_of_pos (x z : E) {r : ℝ} (hr : 0 < r) : μ (ball x r) = μ (ball z r) := by
  rw [Measure.addHaar_ball_of_pos μ x hr, Measure.addHaar_ball_of_pos μ z hr]

/-- Dilating a ball by `k ≥ 1` multiplies its measure by `k^d`. -/
lemma measure_ball_mul (x : E) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    μ (ball x (k * r)) = ENNReal.ofReal k ^ finrank ℝ E * μ (ball x r) := by
  rw [Measure.addHaar_ball_of_pos μ x (mul_pos hk hr), Measure.addHaar_ball_of_pos μ x hr, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg hk.le _), ENNReal.ofReal_pow hk.le, mul_assoc]

/-- From `t < ⨍_B ‖f‖` to `t μ(B) ≤ ∫_B ‖f‖`. -/
lemma mul_measure_ball_le_of_lt_ballAvg (f : E → F) {x : E} {r : ℝ} (hr : 0 < r) {t : ℝ≥0∞}
    (ht : t < ballAvg μ f x r) : t * μ (ball x r) ≤ ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
  calc t * μ (ball x r) ≤ ballAvg μ f x r * μ (ball x r) := by gcongr
    _ = ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ := by
      rw [ballAvg, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel (measure_ball_ne_zero μ x hr)
        (measure_ball_ne_top μ x r), one_mul]

/-! ### Lower semicontinuity and measurability -/

/-- The open ball is the increasing union of the balls of radius `r - r/(n+2)`. -/
lemma iUnion_ball_shrink (x : E) {r : ℝ} (hr : 0 < r) :
    ⋃ n : ℕ, ball x (r - r / (n + 2)) = ball x r := by
  apply Subset.antisymm
  · exact iUnion_subset fun n => ball_subset_ball (by
      have : 0 ≤ r / (n + 2) := div_nonneg hr.le (by positivity)
      linarith)
  · intro z hz
    rw [mem_ball] at hz
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z x))
    have hpos : 0 < r - dist z x := sub_pos.mpr hz
    refine mem_iUnion.2 ⟨n, mem_ball.2 ?_⟩
    have h1 : r / (n + 2) < r - dist z x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
    linarith

lemma monotone_ball_shrink (x : E) {r : ℝ} (hr : 0 < r) :
    Monotone fun n : ℕ => ball x (r - r / (n + 2)) := by
  intro n n' hnn'
  apply ball_subset_ball
  have hn : (n : ℝ) ≤ n' := Nat.cast_le.mpr hnn'
  have : r / (n' + 2) ≤ r / (n + 2) :=
    div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
  linarith

/-- The ball average is lower semicontinuous in the centre. -/
theorem lowerSemicontinuous_ballAvg (f : E → F) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous fun x => ballAvg μ f x r := by
  intro x y hy
  set ν := μ.withDensity fun y => ‖f y‖ₑ
  set c := (μ (ball x r))⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.2 (measure_ball_ne_zero μ x hr)
  have hνball : ∀ z s, ∫⁻ y in ball z s, ‖f y‖ₑ ∂μ = ν (ball z s) := fun z s =>
    (withDensity_apply _ measurableSet_ball).symm
  have hlim : Tendsto (fun n : ℕ => c * ν (ball x (r - r / (n + 2)))) atTop
      (𝓝 (c * ν (ball x r))) := by
    have := tendsto_measure_iUnion_atTop (μ := ν) (monotone_ball_shrink x hr)
    rw [iUnion_ball_shrink x hr] at this
    exact ENNReal.Tendsto.const_mul this (Or.inr hc)
  have hy' : y < c * ν (ball x r) := by
    change y < ballAvg μ f x r at hy
    rwa [ballAvg, hνball] at hy
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hy')).exists
  have hpos : 0 < r / (n + 2) := div_pos hr (by positivity)
  filter_upwards [ball_mem_nhds x hpos] with x' hx'
  have hsub : ball x (r - r / (n + 2)) ⊆ ball x' r := by
    intro z hz
    rw [mem_ball] at hz hx' ⊢
    calc dist z x' ≤ dist z x + dist x x' := dist_triangle z x x'
      _ < (r - r / (n + 2)) + r / (n + 2) := by rw [dist_comm x x']; exact add_lt_add hz hx'
      _ = r := by ring
  calc y < c * ν (ball x (r - r / (n + 2))) := hn
    _ ≤ c * ν (ball x' r) := by gcongr
    _ = ballAvg μ f x' r := by rw [ballAvg, hνball, ← measure_ball_eq_of_pos μ x x' hr]

/-- **Lower semicontinuity of the maximal function.** -/
theorem lowerSemicontinuous_hlMaximal (f : E → F) : LowerSemicontinuous (hlMaximal μ f) :=
  lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun hr =>
    lowerSemicontinuous_ballAvg μ f hr

/-- **Measurability of the maximal function.** -/
theorem measurable_hlMaximal (f : E → F) : Measurable (hlMaximal μ f) :=
  (lowerSemicontinuous_hlMaximal μ f).measurable

/-- The superlevel sets `{t < M f}` are open. -/
theorem isOpen_setOf_lt_hlMaximal (f : E → F) (t : ℝ≥0∞) : IsOpen {x | t < hlMaximal μ f x} :=
  (lowerSemicontinuous_hlMaximal μ f).isOpen_preimage t

/-! ### Subadditivity and the `L^∞` bound -/

lemma ballAvg_add_le {f g : E → F} (hf : AEStronglyMeasurable f μ) (x : E) (r : ℝ) :
    ballAvg μ (f + g) x r ≤ ballAvg μ f x r + ballAvg μ g x r := by
  unfold ballAvg
  rw [← mul_add]
  gcongr
  calc ∫⁻ y in ball x r, ‖(f + g) y‖ₑ ∂μ ≤ ∫⁻ y in ball x r, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ :=
        lintegral_mono fun y => eNorm_add_le _ _
    _ = _ := lintegral_add_left' hf.restrict.eNorm _

/-- **Subadditivity** `M(f + g) ≤ M f + M g` (for a.e.-strongly measurable `f`). -/
theorem hlMaximal_add_le {f g : E → F} (hf : AEStronglyMeasurable f μ) (x : E) :
    hlMaximal μ (f + g) x ≤ hlMaximal μ f x + hlMaximal μ g x :=
  iSup₂_le fun r hr => (ballAvg_add_le μ hf x r).trans
    (add_le_add (le_iSup₂ (f := fun r (_ : 0 < r) => ballAvg μ f x r) r hr)
      (le_iSup₂ (f := fun r (_ : 0 < r) => ballAvg μ g x r) r hr))

/-- Each ball average is at most the essential supremum of `‖f‖`. -/
theorem ballAvg_le_eLpNormEssSup (f : E → F) (x : E) {r : ℝ} (hr : 0 < r) :
    ballAvg μ f x r ≤ eLpNormEssSup f μ := by
  have hint : ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ ∫⁻ _ in ball x r, eLpNormEssSup f μ ∂μ :=
    lintegral_mono_ae (ae_restrict_of_ae ae_le_eLpNormEssSup)
  rw [setLIntegral_const] at hint
  unfold ballAvg
  calc (μ (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ
      ≤ (μ (ball x r))⁻¹ * (eLpNormEssSup f μ * μ (ball x r)) := by gcongr
    _ = eLpNormEssSup f μ := by
      rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel (measure_ball_ne_zero μ x hr)
        (measure_ball_ne_top μ x r), mul_one]

/-- **The `L^∞` bound** `M f ≤ ‖f‖_∞` everywhere. -/
theorem hlMaximal_le_eLpNormEssSup (f : E → F) (x : E) : hlMaximal μ f x ≤ eLpNormEssSup f μ :=
  iSup₂_le fun _ hr => ballAvg_le_eLpNormEssSup μ f x hr

/-- **`M : L^∞ → L^∞` with norm at most `1`.** -/
theorem eLpNorm_hlMaximal_top_le (f : E → F) :
    eLpNorm (hlMaximal μ f) ∞ μ ≤ eLpNorm f ∞ μ := by
  rw [eLpNorm_exponent_top (measurable_hlMaximal μ f).aestronglyMeasurable]
  exact (eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x =>
    hlMaximal_le_eLpNormEssSup μ f x)).trans eLpNormEssSup_le_eLpNorm_top

/-! ### The weak `(1,1)` inequality -/

/-- The weak `(1,1)` bound on a compact subset of the superlevel set, by the finite Vitali lemma. -/
theorem hlMaximal_weak_compact (f : E → F) (t : ℝ≥0∞) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ {x | t < hlMaximal μ f x}) :
    t * μ K ≤ 5 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  classical
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ t < ballAvg μ f x r := by
    intro x hx
    have hx' : t < hlMaximal μ f x := hKU hx
    simp only [hlMaximal, lt_iSup_iff] at hx'
    obtain ⟨r, hr, h⟩ := hx'
    exact ⟨r, hr, h⟩
  choose! ρ hρpos hρ using hrad
  obtain ⟨s, hsK, hcover⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    fun x hx => ball_mem_nhds x (hρpos x hx)
  obtain ⟨u, hus, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x => ball x (ρ x)) (↑s : Set E) ρ 2 one_lt_two
    (fun a ha => (hρpos a (hsK a ha)).le) (∑ x ∈ s, ρ x)
    (fun a ha => Finset.single_le_sum (fun x hx => (hρpos x (hsK x hx)).le) ha)
    (fun a ha => nonempty_ball.2 (hρpos a (hsK a ha)))
  set v : Finset E := s.filter (· ∈ u) with hv
  have hvu : (↑v : Set E) = u := by
    ext x
    simp only [hv, Finset.coe_filter, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hx => hus hx
  have hvK : ∀ x ∈ v, x ∈ K := fun x hx => hsK x (Finset.mem_filter.1 hx).1
  -- `K` is covered by the five-fold dilates of the disjoint balls
  have hK5 : K ⊆ ⋃ x ∈ v, ball x (5 * ρ x) := by
    intro z hz
    obtain ⟨a, ha, hza⟩ : ∃ a ∈ s, z ∈ ball a (ρ a) := by
      simpa only [mem_iUnion, exists_prop] using hcover hz
    obtain ⟨b, hbu, ⟨w, hwa, hwb⟩, hab⟩ := hucov a ha
    have hbv : b ∈ v := by rw [← Finset.mem_coe, hvu]; exact hbu
    refine mem_iUnion₂.2 ⟨b, hbv, mem_ball.2 ?_⟩
    rw [mem_ball] at hza hwa hwb
    calc dist z b ≤ dist z a + dist a w + dist w b := dist_triangle4 z a w b
      _ < ρ a + ρ a + ρ b := by rw [dist_comm a w]; gcongr
      _ ≤ 5 * ρ b := by linarith
  have hdisj : (↑v : Set E).PairwiseDisjoint fun x => ball x (ρ x) := by rwa [hvu]
  have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by simp
  calc t * μ K ≤ t * ∑ x ∈ v, μ (ball x (5 * ρ x)) := by
        gcongr; exact (measure_mono hK5).trans (measure_biUnion_finset_le v _)
    _ = 5 ^ finrank ℝ E * ∑ x ∈ v, t * μ (ball x (ρ x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [measure_ball_mul μ x (by norm_num : (0 : ℝ) < 5) (hρpos x (hvK x hx)), ← h5]
        ring
    _ ≤ 5 ^ finrank ℝ E * ∑ x ∈ v, ∫⁻ y in ball x (ρ x), ‖f y‖ₑ ∂μ := by
        gcongr with x hx
        exact mul_measure_ball_le_of_lt_ballAvg μ f (hρpos x (hvK x hx)) (hρ x (hvK x hx))
    _ = 5 ^ finrank ℝ E * ∫⁻ y in ⋃ x ∈ v, ball x (ρ x), ‖f y‖ₑ ∂μ := by
        rw [lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    _ ≤ 5 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by gcongr; exact Measure.restrict_le_self

/-- **Hardy–Littlewood weak `(1,1)` inequality**:
`t · μ{x : t < M f(x)} ≤ 5^d ∫ ‖f‖ₑ dμ` with `d = finrank ℝ E`, for every `t ∈ [0, ∞]`. -/
theorem hlMaximal_weak_one_one (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < hlMaximal μ f x} ≤ 5 ^ finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [IsOpen.measure_eq_iSup_isCompact (isOpen_setOf_lt_hlMaximal μ f t) μ]
  simp only [ENNReal.mul_iSup]
  exact iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => hlMaximal_weak_compact μ f t hK hKU

/-! ### Centred versus uncentred -/

theorem hlMaximal_le_hlMaximalUnc (f : E → F) (x : E) : hlMaximal μ f x ≤ hlMaximalUnc μ f x :=
  iSup₂_le fun r hr => le_iSup₂_of_le (f := fun (z : E) (r : ℝ) =>
    ⨆ (_ : x ∈ ball z r), ballAvg μ f z r) x r (le_iSup_of_le (mem_ball_self hr) le_rfl)

/-- **Uncentred versus centred**: `M̃ f ≤ 2^d M f`. -/
theorem hlMaximalUnc_le (f : E → F) (x : E) :
    hlMaximalUnc μ f x ≤ 2 ^ finrank ℝ E * hlMaximal μ f x := by
  refine iSup₂_le fun z r => iSup_le fun hx => ?_
  have hr : 0 < r := pos_of_mem_ball hx
  have hsub : ball z r ⊆ ball x (2 * r) := by
    intro w hw
    rw [mem_ball] at hw hx ⊢
    calc dist w x ≤ dist w z + dist z x := dist_triangle w z x
      _ < r + r := by rw [dist_comm z x]; exact add_lt_add hw hx
      _ = 2 * r := by ring
  have hμ : μ (ball x (2 * r)) = 2 ^ finrank ℝ E * μ (ball z r) := by
    rw [measure_ball_mul μ x two_pos hr, measure_ball_eq_of_pos μ x z hr, ENNReal.ofReal_ofNat]
  have h2 : (2 : ℝ≥0∞) ^ finrank ℝ E ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ finrank ℝ E ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hinv : (μ (ball z r))⁻¹ = 2 ^ finrank ℝ E * (μ (ball x (2 * r)))⁻¹ := by
    rw [hμ, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'), ← mul_assoc, ENNReal.mul_inv_cancel h2 h2',
      one_mul]
  calc ballAvg μ f z r = 2 ^ finrank ℝ E * ((μ (ball x (2 * r)))⁻¹ *
        ∫⁻ y in ball z r, ‖f y‖ₑ ∂μ) := by rw [ballAvg, hinv, mul_assoc]
    _ ≤ 2 ^ finrank ℝ E * ballAvg μ f x (2 * r) := by
        unfold ballAvg; gcongr
    _ ≤ 2 ^ finrank ℝ E * hlMaximal μ f x := by
        gcongr
        exact le_iSup₂_of_le (f := fun r (_ : 0 < r) => ballAvg μ f x r) (2 * r)
          (mul_pos two_pos hr) le_rfl

end Maximal

/-! ### Lebesgue measure on `ℝ^m` -/

section Euclidean

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- **Weak `(1,1)` on `ℝ^m`**: `t · |{x : t < M f(x)}| ≤ 5^m ∫ ‖f‖ₑ`. -/
theorem hlMaximal_weak_one_one_euclidean (f : EuclideanSpace ℝ (Fin m) → F) (t : ℝ≥0∞) :
    t * volume {x | t < hlMaximal volume f x} ≤ 5 ^ m * ∫⁻ x, ‖f x‖ₑ := by
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using
    hlMaximal_weak_one_one (volume : Measure (EuclideanSpace ℝ (Fin m))) f t

end Euclidean

end VacuumTransport

end
