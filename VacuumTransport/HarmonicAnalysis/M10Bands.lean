module

public import VacuumTransport.HarmonicAnalysis.DyadicPackets

/-!
# A squared partition for the cubic decomposition

The smooth even profile is obtained from two complementary sine and cosine
factors. Its dyadic squares telescope exactly. The cyclic low–high weights
therefore leave a smooth dyadically invariant remainder supported where all
three frequencies are comparable.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

namespace FlatCubic

def bandAngle (ξ : E) : ℝ := Real.pi / 2 * lpBump m ξ

/-- A genuinely smooth even annular profile for the square partition.
The sine-cosine construction avoids taking a square root at a zero. -/
def band (ξ : E) : ℂ :=
  ((Real.sin (bandAngle ξ) * Real.cos (bandAngle ((2 : ℝ) • ξ)) : ℝ) : ℂ)

lemma band_even (ξ : E) : band (-ξ) = band ξ := by
  simp only [band, bandAngle, smul_neg, ContDiffBump.neg]

lemma band_eq_zero_small {ξ : E} (h : ‖ξ‖ ≤ 1 / 2) : band ξ = 0 := by
  have he : bandAngle ((2 : ℝ) • ξ) = Real.pi / 2 := by
    rw [bandAngle, lpBump_eq_one (by rw [norm_two_smul]; linarith), mul_one]
  rw [band, he, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]

lemma band_eq_zero_large {ξ : E} (h : 2 ≤ ‖ξ‖) : band ξ = 0 := by
  have he : bandAngle ξ = 0 := by rw [bandAngle, lpBump_eq_zero h, mul_zero]
  rw [band, he, Real.sin_zero, zero_mul, Complex.ofReal_zero]

lemma band_range {ξ : E} (h : band ξ ≠ 0) : 1 / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 :=
  ⟨lt_of_not_ge fun ht => h (band_eq_zero_small ht), lt_of_not_ge fun ht => h (band_eq_zero_large ht)⟩

lemma band_core (ξ : E) (h : band ξ ≠ 0) : 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 :=
  ⟨(band_range h).1.le, (band_range h).2.le⟩

lemma band_cs : IsCS (band (m := m)) := by
  have h : ContDiff ℝ ∞ (bandAngle (m := m)) := contDiff_const.mul (lpBump m).contDiff
  exact ⟨Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.comp h).mul
    (Real.contDiff_cos.comp (h.comp (contDiff_const_smul 2)))),
    hasCompactSupport_of_support_subset_closedBall (R := 2) (fun _ hξ =>
      mem_closedBall_zero_iff.mpr (band_range hξ).2.le)⟩

def gate (ξ : E) : ℂ := ((Real.sin (bandAngle ξ) ^ 2 : ℝ) : ℂ)

lemma gate_one {ξ : E} (h : ‖ξ‖ ≤ 1) : gate ξ = 1 := by
  rw [gate, bandAngle, lpBump_eq_one h, mul_one, Real.sin_pi_div_two, one_pow, Complex.ofReal_one]

lemma gate_zero {ξ : E} (h : 2 ≤ ‖ξ‖) : gate ξ = 0 := by
  rw [gate, bandAngle, lpBump_eq_zero h, mul_zero, Real.sin_zero, zero_pow (by decide),
    Complex.ofReal_zero]

lemma band_square (ξ : E) : band ξ ^ 2 = gate ξ - gate ((2 : ℝ) • ξ) := by
  rcases le_total ‖ξ‖ 1 with h | h
  · rw [gate_one h, band, bandAngle, lpBump_eq_one h, mul_one, Real.sin_pi_div_two, one_mul, gate,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal (by linarith [Real.sin_sq_add_cos_sq (bandAngle ((2 : ℝ) • ξ))])
  · have ht : 2 ≤ ‖(2 : ℝ) • ξ‖ := by rw [norm_two_smul]; linarith
    have he : bandAngle ((2 : ℝ) • ξ) = 0 := by rw [bandAngle, lpBump_eq_zero ht, mul_zero]
    rw [gate_zero ht, sub_zero, band, he, Real.cos_zero, mul_one, ← Complex.ofReal_pow, gate]

lemma band_square_scaled (j : ℤ) (ξ : E) :
    band ((2 : ℝ) ^ (-j) • ξ) ^ 2 =
      gate ((2 : ℝ) ^ (-j) • ξ) - gate ((2 : ℝ) ^ (-(j-1)) • ξ) := by
  rw [band_square, smul_smul, show (2 : ℝ) * 2 ^ (-j) = 2 ^ (-(j-1)) by
    rw [show -(j-1) = 1 + -j by ring, zpow_add₀ two_ne_zero, zpow_one]]

theorem band_partition {ξ : E} (hξ : ξ ≠ 0) :
    ∑' k : ℤ, band ((2 : ℝ) ^ (-k) • ξ) ^ 2 = 1 := by
  obtain ⟨n,hlo,hhi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hξ) one_lt_two
  have h0 : ∀ k ∉ Finset.Icc (n-1) (n+1), band ((2 : ℝ) ^ (-k) • ξ) ^ 2 = 0 := by
    intro k hk
    have hz : band ((2 : ℝ) ^ (-k) • ξ) = 0 := by
      by_contra h
      have hb := annular_range (r := 0) (L := 1) (k := k) hlo hhi (by
        simpa using band_core _ h)
      exact hk (by simpa using hb)
    rw [hz, zero_pow (by decide)]
  rw [tsum_eq_sum h0]
  simp_rw [band_square_scaled]
  rw [sum_Icc_telescope' (fun k => gate ((2 : ℝ) ^ (-k) • ξ)) (by omega)]
  have h₁ : ‖(2 : ℝ) ^ (-(n+1)) • ξ‖ ≤ 1 := by
    rw [norm_zpow_smul, zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hhi.le
  have h₂ : 2 ≤ ‖(2 : ℝ) ^ (-(n-1-1)) • ξ‖ := by
    rw [norm_zpow_smul, zpow_neg, le_inv_mul_iff₀ (by positivity)]
    refine le_trans ?_ hlo
    rw [show (2 : ℝ) ^ (n-1-1) * 2 = 2 ^ (n-1) by
      rw [zpow_sub₀ two_ne_zero (n-1) 1, zpow_one, div_mul_cancel₀ _ two_ne_zero]]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  rw [gate_one h₁, gate_zero h₂, sub_zero]

/-- The squared-annulus sector, before substituting the third-frequency factor. -/
def weight (K : ℤ) (ξ η : E) : ℂ :=
  ∑' k : ℤ, bumpC ((2 : ℝ) ^ (K-k) • ξ) * band ((2 : ℝ) ^ (-k) • η) ^ 2

lemma weight_one {K : ℤ} {ξ η : E} (hη : η ≠ 0)
    (h : ‖ξ‖ ≤ (2 : ℝ) ^ (-K-1) * ‖η‖) : weight K ξ η = 1 := by
  rw [weight, ← band_partition hη]
  refine tsum_congr fun k => ?_
  rcases eq_or_ne (band ((2 : ℝ) ^ (-k) • η)) 0 with h0 | h0
  · rw [h0, zero_pow (by decide), mul_zero]
  have hp := (band_range h0).2.le
  rw [norm_zpow_smul] at hp
  have h₁ : ‖(2 : ℝ) ^ (K-k) • ξ‖ ≤ 1 := by
    rw [norm_zpow_smul]
    refine (mul_le_mul_of_nonneg_left h (zpow_pos two_pos _).le).trans ?_
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero, show K-k + (-K-1) = -k - 1 by ring,
      zpow_sub₀ two_ne_zero, zpow_one]
    linarith
  rw [bumpC_eq_one h₁, one_mul]

lemma weight_support {K : ℤ} {ξ η : E} (h : weight K ξ η ≠ 0) :
    η ≠ 0 ∧ ‖ξ‖ < (2 : ℝ) ^ (2-K) * ‖η‖ := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, bumpC ((2 : ℝ) ^ (K-k) • ξ) *
      band ((2 : ℝ) ^ (-k) • η) ^ 2 ≠ 0 := by
    by_contra! h0
    exact h (by rw [weight]; simp only [h0, tsum_zero])
  have hl := bumpC_ne_zero_bound (left_ne_zero_of_mul hk)
  have hr := (band_range (show band ((2 : ℝ) ^ (-k) • η) ≠ 0 from
    fun hz => (right_ne_zero_of_mul hk) (by rw [hz, zero_pow (by decide)]))).1
  have hη : η ≠ 0 := by
    rintro rfl
    rw [smul_zero, norm_zero] at hr
    norm_num at hr
  rw [norm_zpow_smul] at hl hr
  refine ⟨hη, (mul_lt_mul_iff_right₀ (zpow_pos (by norm_num : (0:ℝ) < 2) (K-k))).mp ?_⟩
  rw [← mul_assoc _ (2 ^ (2-K)), ← zpow_add₀ two_ne_zero, show K-k + (2-K) = 2 + -k by ring,
    zpow_add₀ two_ne_zero]
  norm_num at hr ⊢
  linarith

lemma weight_dyadic (K j : ℤ) (ξ η : E) :
    weight K ((2 : ℝ) ^ j • ξ) ((2 : ℝ) ^ j • η) = weight K ξ η := by
  rw [weight, weight, ← (Equiv.addLeft j).tsum_eq
    (fun k : ℤ => bumpC ((2 : ℝ) ^ (K-k) • ((2 : ℝ) ^ j • ξ)) *
      band ((2 : ℝ) ^ (-k) • ((2 : ℝ) ^ j • η)) ^ 2)]
  refine tsum_congr fun k => ?_
  simp only [show Equiv.addLeft j k = j + k from rfl, smul_smul, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    show K - (j+k) + j = K-k by ring, show -(j+k) + j = -k by ring]

/-- Near any nonzero high frequency only a fixed finite interval of bands
can occur. This is also valid on a neighbourhood of a low-frequency zero. -/
lemma weight_smooth_high (K : ℤ) (p : E × E) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (weight K)) p := by
  obtain ⟨j, hlo, hhi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hp) one_lt_two
  let I := Finset.Icc (j-2) (j+2)
  let f := fun q : E × E => ∑ k ∈ I, bumpC ((2 : ℝ) ^ (K-k) • q.1) *
    band ((2 : ℝ) ^ (-k) • q.2) ^ 2
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun k _ =>
    (isCS_bumpC.smooth.comp (contDiff_fst.const_smul _)).mul
      ((band_cs.smooth.comp (contDiff_snd.const_smul _)).pow 2)
  refine hf.contDiffAt.congr_of_eventuallyEq ?_
  have hlt : (2 : ℝ) ^ (j-1) < ‖p.2‖ :=
    (zpow_lt_zpow_right₀ one_lt_two (by omega)).trans_le hlo
  have h₁ : ∀ᶠ q : E × E in 𝓝 p, (2 : ℝ) ^ (j-1) < ‖q.2‖ :=
    continuousAt_const.eventually_lt continuous_snd.norm.continuousAt hlt
  have h₂ : ∀ᶠ q : E × E in 𝓝 p, ‖q.2‖ < (2 : ℝ) ^ (j+1) :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hhi
  filter_upwards [h₁,h₂] with q hq hq'
  refine tsum_eq_sum (s := I) fun k hk => ?_
  have hz : band ((2 : ℝ) ^ (-k) • q.2) = 0 := by
    by_contra hn
    obtain ⟨h₃,h₄⟩ := band_range hn
    rw [norm_zpow_smul, zpow_neg, lt_inv_mul_iff₀ (by positivity)] at h₃
    rw [norm_zpow_smul, zpow_neg, inv_mul_lt_iff₀ (by positivity)] at h₄
    have h₅ : (2 : ℝ) ^ (k-1) < 2 ^ (j+1) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]; linarith
    have h₆ : (2 : ℝ) ^ (j-1) < 2 ^ (k+1) := by
      rw [zpow_add₀ two_ne_zero k, zpow_one]; linarith
    rw [zpow_lt_zpow_iff_right₀ one_lt_two] at h₅ h₆
    exact hk (by rw [Finset.mem_Icc]; omega)
  rw [hz, zero_pow (by decide), mul_zero]

lemma weight_smooth (K : ℤ) :
    ContDiffOn ℝ ∞ (Function.uncurry (weight (m := m) K)) {0}ᶜ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  rcases eq_or_ne p.2 0 with h | h
  · have h₁ : p.1 ≠ 0 := fun hz => hp (Prod.ext hz h)
    have he : ∀ᶠ q : E × E in 𝓝 p, (2 : ℝ) ^ (2-K) * ‖q.2‖ < ‖q.1‖ :=
      (continuous_const.mul continuous_snd.norm).continuousAt.eventually_lt
        continuous_fst.norm.continuousAt (by simp [h, norm_pos_iff.mpr h₁])
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [he] with q hq
    by_contra hn
    exact hq.not_ge (weight_support hn).2.le
  exact weight_smooth_high K p h

def rest (K : ℤ) (ξ η ζ : E) : ℂ :=
  1 - weight K ξ η - weight K η ζ - weight K ζ ξ

lemma rest_cycle (K : ℤ) (ξ η ζ : E) : rest K ξ η ζ = rest K η ζ ξ := by
  unfold rest
  ring

lemma rest_dyadic (K j : ℤ) (ξ η ζ : E) :
    rest K ((2 : ℝ) ^ j • ξ) ((2 : ℝ) ^ j • η) ((2 : ℝ) ^ j • ζ) = rest K ξ η ζ := by
  simp only [rest, weight_dyadic]

lemma rest_zero {K : ℤ} (hK : 8 ≤ K) {ξ η ζ : E} (h : ξ + η + ζ = 0)
    (hη : η ≠ 0) (hsmall : ‖ξ‖ ≤ (2 : ℝ) ^ (-K-1) * ‖η‖) : rest K ξ η ζ = 0 := by
  have hη' := norm_pos_iff.mpr hη
  have h1 : (2 : ℝ) ^ (-K-1) ≤ 1/4 := by
    refine (zpow_le_zpow_right₀ one_le_two (show -K-1 ≤ (-2 : ℤ) by omega)).trans ?_
    norm_num
  have h2 : (2 : ℝ) ^ (2-K) ≤ 1/4 := by
    refine (zpow_le_zpow_right₀ one_le_two (show 2-K ≤ (-2 : ℤ) by omega)).trans ?_
    norm_num
  have hξ := hsmall.trans (mul_le_mul_of_nonneg_right h1 hη'.le)
  have hζ : ‖ζ‖ ≤ ‖ξ‖ + ‖η‖ := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg]
    exact norm_add_le _ _
  have hζ' : ‖η‖ ≤ ‖ξ‖ + ‖ζ‖ := by
    have he : η = -(ξ+ζ) := by
      rw [eq_neg_of_add_eq_zero_right h]
      abel
    rw [he, norm_neg]
    exact norm_add_le _ _
  have hz₂ : weight K η ζ = 0 := by
    by_contra hn
    have := (weight_support hn).2.trans_le (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    linarith
  have hz₃ : weight K ζ ξ = 0 := by
    by_contra hn
    have := (weight_support hn).2.trans_le (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    linarith
  rw [rest, weight_one hη hsmall, hz₂, hz₃, sub_self, sub_zero, sub_zero]

def third (p : E × E) : E := -(p.1 + p.2)

lemma third_sum (p : E × E) : p.1 + p.2 + third p = 0 := add_neg_cancel _

lemma third_cycle (p : E × E) : p.2 + third p + p.1 = 0 := by unfold third; abel

lemma third_cycle' (p : E × E) : third p + p.1 + p.2 = 0 := by unfold third; abel

lemma third_dil (r : ℝ) (p : E × E) : third (r • p) = r • third p := by
  simp only [third, Prod.smul_fst, Prod.smul_snd, smul_neg, smul_add]

lemma third_smooth : ContDiff ℝ ∞ (third (m := m)) := (contDiff_fst.add contDiff_snd).neg

def regularPlane : Set (E × E) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ third p ≠ 0}

lemma regularPlane_open : IsOpen (regularPlane (m := m)) :=
  (isOpen_compl_singleton.preimage continuous_fst).inter
    ((isOpen_compl_singleton.preimage continuous_snd).inter
      (isOpen_compl_singleton.preimage third_smooth.continuous))

lemma regularPlane_smul {r : ℝ} (hr : 0 < r) {p : E × E} :
    r • p ∈ regularPlane ↔ p ∈ regularPlane := by
  simp only [regularPlane, mem_ofPred, third_dil, Prod.smul_fst, Prod.smul_snd,
    smul_ne_zero_iff]
  have h0 : r ≠ 0 := hr.ne'
  tauto

private lemma three_smooth (w : E → E → ℂ)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun p : E × E =>
      1 - w p.1 p.2 - w p.2 (third p) - w (third p) p.1) regularPlane := by
  have hu : MapsTo (fun p : E × E => (p.1,p.2)) regularPlane {0}ᶜ :=
    fun _ hp h => hp.1 (congrArg Prod.fst h)
  have hv : MapsTo (fun p : E × E => (p.2,third p)) regularPlane {0}ᶜ :=
    fun _ hp h => hp.2.1 (congrArg Prod.fst h)
  have hz : MapsTo (fun p : E × E => (third p,p.1)) regularPlane {0}ᶜ :=
    fun _ hp h => hp.2.2 (congrArg Prod.fst h)
  have h₁ : ContDiffOn ℝ ∞ (fun p : E × E => w p.1 p.2) regularPlane :=
    hw.comp (contDiffOn_fst.prodMk contDiffOn_snd) hu
  have h₂ : ContDiffOn ℝ ∞ (fun p : E × E => w p.2 (third p)) regularPlane :=
    hw.comp (contDiffOn_snd.prodMk third_smooth.contDiffOn) hv
  have h₃ : ContDiffOn ℝ ∞ (fun p : E × E => w (third p) p.1) regularPlane :=
    hw.comp (third_smooth.contDiffOn.prodMk contDiffOn_fst) hz
  exact ((contDiffOn_const (c := (1 : ℂ)) |>.sub h₁).sub h₂).sub h₃

lemma rest_smooth (K : ℤ) :
    ContDiffOn ℝ ∞ (fun p : E × E => rest K p.1 p.2 (third p)) regularPlane :=
  three_smooth (weight K) (weight_smooth K)

lemma rest_ratio {K : ℤ} (hK : 8 ≤ K) {ξ η ζ : E} (h : ξ + η + ζ = 0)
    (hr : rest K ξ η ζ ≠ 0) : ‖η‖ ≤ (2 : ℝ) ^ (K+1) * ‖ξ‖ := by
  rcases eq_or_ne η 0 with rfl | hη
  · rw [norm_zero]; positivity
  have h' : (2 : ℝ) ^ (-K-1) * ‖η‖ < ‖ξ‖ :=
    lt_of_not_ge fun hz => hr (rest_zero hK h hη hz)
  rw [show -K - 1 = -(K+1) by ring, zpow_neg, inv_mul_lt_iff₀ (by positivity)] at h'
  exact h'.le

lemma rest_ratios {K : ℤ} (hK : 8 ≤ K) {p : E × E}
    (hr : rest K p.1 p.2 (third p) ≠ 0) :
    ‖p.2‖ ≤ (2 : ℝ) ^ (K+1) * ‖p.1‖ ∧
    ‖third p‖ ≤ (2 : ℝ) ^ (K+1) * ‖p.2‖ ∧
    ‖p.1‖ ≤ (2 : ℝ) ^ (K+1) * ‖third p‖ := by
  have h₁ := rest_ratio hK (third_sum p) hr
  rw [rest_cycle] at hr
  have h₂ := rest_ratio hK (third_cycle p) hr
  rw [rest_cycle] at hr
  exact ⟨h₁, h₂, rest_ratio hK (third_cycle' p) hr⟩


/-- Closed ratio region containing the support of the remainder. -/
def ratioRegion (K : ℤ) : Set (E × E) :=
  {p | ‖p.2‖ ≤ (2 : ℝ) ^ (K+1) * ‖p.1‖ ∧
    ‖third p‖ ≤ (2 : ℝ) ^ (K+1) * ‖p.2‖ ∧ ‖p.1‖ ≤ (2 : ℝ) ^ (K+1) * ‖third p‖}

lemma ratioRegion_closed (K : ℤ) : IsClosed (ratioRegion (m := m) K) := by
  have h := (third_smooth (m := m)).continuous
  exact (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)).inter
    ((isClosed_le h.norm (continuous_const.mul continuous_snd.norm)).inter
      (isClosed_le continuous_fst.norm (continuous_const.mul h.norm)))

lemma ratioRegion_regular {K : ℤ} {p : E × E} (hp : p ≠ 0)
    (hr : p ∈ ratioRegion K) : p ∈ regularPlane := by
  obtain ⟨h₁, h₂, h₃⟩ := hr
  have hx : p.1 ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at h₁
    exact hp (Prod.ext h (norm_le_zero_iff.mp h₁))
  have hz : third p ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at h₃
    exact hx (norm_le_zero_iff.mp h₃)
  refine ⟨hx, fun h => ?_, hz⟩
  rw [h, norm_zero, mul_zero] at h₂
  exact hz (norm_le_zero_iff.mp h₂)

lemma rest_regular {K : ℤ} (hK : 8 ≤ K) {p : E × E} (hp : p ≠ 0)
    (hr : rest K p.1 p.2 (third p) ≠ 0) : p ∈ regularPlane :=
  ratioRegion_regular (K := K) hp (rest_ratios hK hr)

end FlatCubic

end VacuumTransport
end
