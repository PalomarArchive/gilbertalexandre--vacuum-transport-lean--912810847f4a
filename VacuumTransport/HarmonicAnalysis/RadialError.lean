module

public import VacuumTransport.HarmonicAnalysis.RadialFamily
public import VacuumTransport.HarmonicAnalysis.SepCapTest
public import VacuumTransport.HarmonicAnalysis.AngularPhases

/-!
# Separated radial Taylor remainders

The low-pass cutoff is expanded into its own annuli. After rescaling, the
coefficient depends smoothly on the scale ratio, and the uniform estimates of
`RadialFamily` and `DyadicShells` give the full inverse-gap gain. Values outside
the permitted parameter range do not enter a nonzero frequency pairing.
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

lemma bumpC_tsum_low {ξ : E} (hξ : ξ ≠ 0) (j : ℤ) :
    bumpC ((2 : ℝ) ^ (-j) • ξ) =
      ∑' n : ℕ, lpPsiC ((2 : ℝ) ^ (-(j-n)) • ξ) := by
  let g := fun n : ℕ => bumpC ((2 : ℝ) ^ (-(j-n)) • ξ)
  have he : ∀ n : ℕ, lpPsiC ((2 : ℝ) ^ (-(j-n)) • ξ) = g n - g (n+1) := by
    intro n
    rw [lpPsiC_dyadic]
    simp only [g, show j - ((n+1 : ℕ) : ℤ) = j - n - 1 by omega]
  have hp : 0 < (2 : ℝ) ^ (-j) * ‖ξ‖ := mul_pos (zpow_pos two_pos _) (norm_pos_iff.mpr hξ)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (2 ^ (-j) * ‖ξ‖)) (one_lt_two : (1 : ℝ) < 2)
  have hzero : ∀ n : ℕ, N ≤ n → g n = 0 := by
    intro n hn
    apply bumpC_eq_zero
    rw [norm_zpow_smul, show -(j - (n : ℤ)) = (n : ℤ) + -j by ring,
      zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc, ← div_le_iff₀ hp]
    exact hN.le.trans (pow_le_pow_right₀ (by norm_num) hn)
  have hn : ∀ n ∉ Finset.range N, g n - g (n+1) = 0 := fun n h => by
    have h' : N ≤ n := not_lt.mp (mt Finset.mem_range.mpr h)
    rw [hzero _ h', hzero _ (h'.trans (Nat.le_succ n)), sub_zero]
  simp_rw [he]
  rw [tsum_eq_sum hn, Finset.sum_range_sub', hzero _ le_rfl, sub_zero]
  simp [g]

/-- Annuli on the fixed normalized scales. -/
def coreAnnulus : Set E := {ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}

lemma coreAnnulus_closed : IsClosed (coreAnnulus (m := m)) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma coreAnnulus_ne_zero {x : E} (hx : x ∈ coreAnnulus) : x ≠ 0 := by
  exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1)

lemma lpPsiC_core {x : E} (hx : lpPsiC x ≠ 0) : x ∈ coreAnnulus :=
  ⟨(lpPsiC_ne_zero_bounds hx).1.le, (lpPsiC_ne_zero_bounds hx).2.le⟩

lemma dirN_ne_zero {x : E} (hx : x ≠ 0) : dirN x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_dirN hx]; exact one_ne_zero)

lemma dirN_contDiffAt {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ dirN x :=
  contDiffOn_phaseDirection.contDiffAt (isOpen_compl_singleton.mem_nhds hx)

lemma small_ratio {t : ℝ} (ht : t ∈ Ioo (-(1/32)) (1/32)) {u v : E}
    (hu : u ∈ coreAnnulus) (hv : v ∈ coreAnnulus) :
    t * ‖u‖ / ‖v‖ ∈ Ioo (-(1/4)) (1/4) := by
  have hp := norm_pos_iff.mpr (coreAnnulus_ne_zero hv)
  rw [mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · nlinarith [ht.1, hu.1, hu.2, hv.1]
  · nlinarith [ht.2, hu.1, hu.2, hv.1]

/-- A smooth remainder in the ratio of the two lengths and their directions. -/
def radialTest (H : ℝ → E → E → ℂ) (ξ η : E) : ℂ :=
  H (‖ξ‖ / ‖η‖) (dirN ξ) (dirN η)

def radialBand (d : E → ℂ) (H : ℝ → E → E → ℂ) (t : ℝ) (z : E2) : ℂ :=
  lpPsiC (pr₁ z) * d (pr₂ z) * d (-(t • pr₁ z + pr₂ z)) *
    H (t * ‖pr₁ z‖ / ‖pr₂ z‖) (dirN (pr₁ z)) (dirN (pr₂ z))

lemma radialBand_support {d : E → ℂ} (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {H : ℝ → E → E → ℂ} {t : ℝ} {z : E2} (h : radialBand d H t z ≠ 0) :
    pr₁ z ∈ coreAnnulus ∧ pr₂ z ∈ coreAnnulus := by
  constructor
  · exact lpPsiC_core fun h0 => h (by rw [radialBand, h0, zero_mul, zero_mul, zero_mul])
  · exact ha _ fun h0 => h (by rw [radialBand, h0, mul_zero, zero_mul, zero_mul])

/-- The two annuli keep both normalizations away from the axes. The ratio
parameter is restricted only where the cutoff product can be nonzero. -/
lemma radialBand_regular {N : ℕ} {d : E → ℂ} (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) {H : ℝ → E → E → ℂ}
    (hH : ContDiffOn ℝ N (fun p : ℝ × E × E => H p.1 p.2.1 p.2.2)
      (Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ)) :
    ContDiffOn ℝ N (Function.uncurry (radialBand d H)) (Ioo (-(1/32)) (1/32) ×ˢ univ) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  let U := fun q : ℝ × E2 => pr₁ q.2
  let V := fun q : ℝ × E2 => pr₂ q.2
  have hu : ContDiff ℝ ∞ U := pr₁_contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ V := pr₂_contDiff.comp contDiff_snd
  let S := {q : ℝ × E2 | U q ∈ coreAnnulus ∧ V q ∈ coreAnnulus}
  have hs : IsClosed S := (coreAnnulus_closed.preimage hu.continuous).inter
    (coreAnnulus_closed.preimage hv.continuous)
  by_cases h : p ∈ S
  · have hu' := coreAnnulus_ne_zero h.1
    have hv' := coreAnnulus_ne_zero h.2
    let G := fun q : ℝ × E2 => (q.1 * ‖U q‖ / ‖V q‖, dirN (U q), dirN (V q))
    have hG : ContDiffAt ℝ ∞ G p :=
      (((contDiffAt_fst.mul (hu.contDiffAt.norm ℝ hu')).div (hv.contDiffAt.norm ℝ hv')
        (norm_ne_zero_iff.mpr hv')).prodMk (((dirN_contDiffAt hu').comp p hu.contDiffAt).prodMk
          ((dirN_contDiffAt hv').comp p hv.contDiffAt)))
    have hs' : IsOpen (Ioo (-((1 : ℝ)/4)) (1/4) ×ˢ ({0}ᶜ : Set E) ×ˢ ({0}ᶜ : Set E)) :=
      isOpen_Ioo.prod (isOpen_compl_singleton.prod isOpen_compl_singleton)
    have hp' : G p ∈ Ioo (-(1/4)) (1/4) ×ˢ ({0}ᶜ : Set E) ×ˢ ({0}ᶜ : Set E) :=
      ⟨small_ratio hp.1 h.1 h.2, dirN_ne_zero hu', dirN_ne_zero hv'⟩
    have hc := (hH.contDiffAt (hs'.mem_nhds hp')).comp p (hG.of_le (by simp))
    exact ((((isCS_lpPsiC.smooth.comp hu).mul (hd.smooth.comp hv)).mul
      (hd.smooth.comp (((contDiff_fst.smul hu).add hv).neg))).of_le (by simp)).contDiffAt.mul hc
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hs.isOpen_compl.mem_nhds h] with q hq
    exact by_contra fun hn => hq (radialBand_support ha hn)

theorem radialBand_profiles {d : E → ℂ} (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) {H : ℝ → E → E → ℂ}
    (hH : ContDiffOn ℝ ∞ (fun p : ℝ × E × E => H p.1 p.2.1 p.2.2)
      (Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ)) (h0 : ∀ e n, H 0 e n = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc 0 ((2 : ℝ) ^ (-(8 : ℤ))),
      DoubleAnnulus (normalizeFamily (radialBand d H) t) B := by
  refine normalizeFamily_bound isOpen_Ioo (radialBand_regular hd ha (hH.of_le (by simp))) ?_
    (by positivity) ?_ (fun _ _ u v h => ?_)
  · funext z
    simp only [radialBand, zero_mul, zero_div, h0, mul_zero, Pi.zero_apply]
  · intro t ht
    norm_num at ht ⊢
    constructor <;> linarith
  · have h' := radialBand_support ha h
    rw [pr₁_jn, pr₂_jn] at h'
    exact h'

/-- Exact dyadic ratio for a fixed pair of indices. -/
lemma radialBand_eval (d : E → ℂ) (H : ℝ → E → E → ℂ) (k l : ℤ) (ξ η : E) :
    radialBand d H ((2 : ℝ) ^ (l-k))
      (jn ((2 : ℝ) ^ (-l) • ξ) ((2 : ℝ) ^ (-k) • η)) =
    lpPsiC ((2 : ℝ) ^ (-l) • ξ) * radialTest H ξ η *
      d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ+η))) := by
  have hp : (2 : ℝ) ^ (l-k) * 2 ^ (-l) = 2 ^ (-k) := by
    rw [← zpow_add₀ two_ne_zero, show l-k + -l = -k by ring]
  rw [radialBand, pr₁_jn, pr₂_jn, smul_smul, hp, ← smul_add, ← smul_neg,
    norm_zpow_smul, norm_zpow_smul, ← mul_assoc _ _ ‖ξ‖, hp,
    mul_div_mul_left _ _ (zpow_pos two_pos _).ne',
    dirN_smul (zpow_pos two_pos _), dirN_smul (zpow_pos two_pos _), radialTest]
  ring

def radialProfiles (d : E → ℂ) (H : ℝ → E → E → ℂ) (k l : ℤ) : E2 → ℂ :=
  normalizeFamily (radialBand d H) ((2 : ℝ) ^ (l-k))

/-- The paper's low-pass form is the sum of its normalized separated errors.
The low-frequency axis is included using the prescribed value at ratio zero. -/
theorem sepSym_radial_eq (d : E → ℂ) {H : ℝ → E → E → ℂ} (h0 : ∀ e n, H 0 e n = 0) (K : ℤ) :
    sepSym bumpC d K (radialTest H) = separatedError K (radialProfiles d H) := by
  funext ξ η
  rw [sepSym, separatedError]
  refine tsum_congr fun k => ?_
  have he : ∀ n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-K - n)) *
      radialProfiles d H k (k - K - n)
        (jn ((2 : ℝ) ^ (-(k - K - n)) • ξ) ((2 : ℝ) ^ (-k) • η)) =
        lpPsiC ((2 : ℝ) ^ (-(k - K - n)) • ξ) * radialTest H ξ η *
        d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ+η))) := by
    intro n
    rw [radialProfiles, show -K - (n : ℤ) = k - K - n - k by ring,
      normalizeFamily_cancel (zpow_pos two_pos _), radialBand_eval]
  simp_rw [he]
  rcases eq_or_ne ξ 0 with hξ | hξ
  · simp [hξ, radialTest, h0]
  rw [show K - k = -(k-K) by ring, bumpC_tsum_low hξ (k-K),
    ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]

/-- A smooth direction-dependent Taylor remainder in the ratio, summed over
every low shell. The constant is uniform in the lower bound for the gap. -/
theorem radialError_trilinear (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) {H : ℝ → E → E → ℂ}
    (hH : ContDiffOn ℝ ∞ (fun p : ℝ × E × E => H p.1 p.2.1 p.2.2)
      (Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ)) (h0 : ∀ e n, H 0 e n = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K →
      (∃ A : ℝ, TriSymbol (sepSym bumpC d K (radialTest H)) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (sepSym bumpC d K (radialTest H)) f g h‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  obtain ⟨B, hB, hb⟩ := radialBand_profiles hd ha hH h0
  obtain ⟨C, hC, hc⟩ := separated_error_trilinear hm
  refine ⟨C * B, mul_nonneg hC hB, fun K hK => ?_⟩
  have hρ : ∀ k l, l ≤ k - K → DoubleAnnulus (radialProfiles d H k l) B := by
    intro k l hl
    exact hb _ ⟨zpow_pos two_pos _, zpow_le_zpow_right₀ (by norm_num) (by omega)⟩
  rw [sepSym_radial_eq d h0]
  exact ⟨⟨_, (hc K _ B hρ).1⟩, (hc K _ B hρ).2⟩

/-- Real coefficient version, in the normalization used by (M21). -/
theorem sepRadialError_bound (hm : 3 ≤ m) {d : E → ℂ} (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) {H : ℝ → E → E → ℝ}
    (hH : ContDiffOn ℝ ∞ (fun p : ℝ × E × E => H p.1 p.2.1 p.2.2)
      (Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ)) (h0 : ∀ e n, H 0 e n = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K →
      (∃ A : ℝ, TriSymbol (sepSym bumpC d K
        (fun ξ η => (H (‖ξ‖ / ‖η‖) (dirN ξ) (dirN η) : ℂ))) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (sepSym bumpC d K
        (fun ξ η => (H (‖ξ‖ / ‖η‖) (dirN ξ) (dirN η) : ℂ))) f g h‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume :=
  radialError_trilinear (by omega) hd ha (H := fun r e n => (H r e n : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hH)
    (fun e n => by rw [h0, Complex.ofReal_zero])

end VacuumTransport
end
