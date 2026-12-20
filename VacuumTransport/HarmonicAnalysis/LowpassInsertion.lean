module

public import VacuumTransport.HarmonicAnalysis.RadialError

/-!
# General low-pass cutoffs in the dyadic remainder

The low-pass symbol may have an arbitrary smooth compact profile supported
in the radius-two ball. An auxiliary partition one scale above its support
restores a low annulus. The resulting rescalings are all bounded by two.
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

/-- Leibniz bound at one point, in an arbitrary finite derivative order. -/
lemma joint_leibniz {ρ τ : E2 → ℂ} {A B : ℝ} {N n : ℕ} {z : E2}
    (hρ : ContDiff ℝ N ρ) (hτ : ContDiff ℝ N τ)
    (ha : ∀ i ≤ N, ‖iteratedFDeriv ℝ i ρ z‖ ≤ A)
    (hb : ∀ i ≤ N, ‖iteratedFDeriv ℝ i τ z‖ ≤ B) (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun w => ρ w * τ w) z‖ ≤ 2 ^ N * A * B := by
  have hA := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hB := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_mul_le (n := n) hρ hτ z (by exact_mod_cast hn)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact ha i (hi'.trans hn)
      · exact hb _ ((Nat.sub_le _ _).trans hn)
    _ = 2 ^ n * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

lemma IsCS.linear_bound {χ : E → ℂ} (hχ : IsCS χ) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : E2 →L[ℝ] E, ‖T‖ ≤ 2 →
      ∀ i ≤ N, ∀ z, ‖iteratedFDeriv ℝ i (χ ∘ T) z‖ ≤ A := by
  obtain ⟨B, hB, hb⟩ := hχ.cpt.exists_bound_iteratedFDeriv hχ.smooth N
  refine ⟨B * 2 ^ N, by positivity, fun T hT i hi z => ?_⟩
  rw [T.iteratedFDeriv_comp_right hχ.smooth _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hb i hi _) ((pow_le_pow_left₀ (norm_nonneg _) hT _).trans
    (pow_le_pow_right₀ (by norm_num) hi)) (by positivity) hB

/-- A low-pass cutoff composed with any bounded linear rescaling of the first
slot costs a fixed constant, even when the rescaling tends to zero. -/
theorem DoubleAnnulus.mul_low {χ : E → ℂ} (hχ : IsCS χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), ‖r‖ ≤ 2 → ∀ (ρ : E2 → ℂ) (B : ℝ), DoubleAnnulus ρ B →
      DoubleAnnulus (fun z => χ (r • pr₁ z) * ρ z) (C * B) := by
  obtain ⟨A, hA, h⟩ := hχ.linear_bound (m + 1 + (m + 1))
  refine ⟨2 ^ (m + 1 + (m + 1)) * A, by positivity, fun r hr ρ B hρ => ?_⟩
  let T := r • jointFst (m := m)
  have ht : ‖T‖ ≤ 2 := by
    refine T.opNorm_le_bound (by norm_num) (fun z => ?_)
    change ‖r • pr₁ z‖ ≤ 2 * ‖z‖
    rw [norm_smul]
    exact mul_le_mul hr (pr₁_norm_le _) (norm_nonneg _) two_pos.le
  have hc : ContDiff ℝ (m + 1 + (m + 1) : ℕ) (χ ∘ T) :=
    (hχ.smooth.comp T.contDiff).of_le (by simp)
  refine ⟨hc.mul hρ.smooth, fun u v hne => hρ.support _ _ (fun hz => ?_),
    fun n hn z => ?_⟩
  · exact hne (by rw [hz, mul_zero])
  · exact joint_leibniz hc hρ.smooth (fun i hi => h T ht i hi z)
      (fun i hi => hρ.bound i hi z) hn

/-- General low-pass series, in which the high-frequency weight may itself
depend on the low frequency. -/
def lowSeries (χ : E → ℂ) (K : ℤ) (W : ℤ → E → E → ℂ) (ξ η : E) : ℂ :=
  ∑' k : ℤ, χ ((2 : ℝ) ^ (K-k) • ξ) * W k ξ η

def lowProfile (χ : E → ℂ) (K : ℤ) (ρ : ℤ → ℤ → E2 → ℂ) (k l : ℤ) (z : E2) : ℂ :=
  χ ((2 : ℝ) ^ (K+l-k) • pr₁ z) * ρ k l z

/-- Insert a partition at most one dyadic scale above the cutoff. The
additional index is needed for a general supported lowpass. -/
lemma lowSeries_eq {χ : E → ℂ} (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2) (K : ℤ)
    {W : ℤ → E → E → ℂ} (hW : ∀ k η, W k 0 η = 0) {ρ : ℤ → ℤ → E2 → ℂ}
    (he : ∀ k l, l ≤ k - (K-1) → ∀ ξ η,
      Complex.ofReal ((2 : ℝ) ^ (l-k)) *
        ρ k l (jn ((2 : ℝ) ^ (-l) • ξ) ((2 : ℝ) ^ (-k) • η)) =
        lpPsiC ((2 : ℝ) ^ (-l) • ξ) * W k ξ η) :
    lowSeries χ K W = separatedError (K-1) (lowProfile χ K ρ) := by
  funext ξ η
  rw [lowSeries, separatedError]
  refine tsum_congr fun k => ?_
  let j := k - (K-1)
  have ht : ∀ n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-(K-1) - n)) *
      lowProfile χ K ρ k (j-n)
        (jn ((2 : ℝ) ^ (-(j-n)) • ξ) ((2 : ℝ) ^ (-k) • η)) =
      χ ((2 : ℝ) ^ (K-k) • ξ) * (lpPsiC ((2 : ℝ) ^ (-(j-n)) • ξ) * W k ξ η) := by
    intro n
    rw [lowProfile, pr₁_jn, smul_smul, ← zpow_add₀ two_ne_zero,
      show K + (j-n) - k + -(j-n) = K-k by ring, mul_left_comm,
      show -(K-1) - (n : ℤ) = (j-n) - k by unfold j; ring, he _ _ (by unfold j; omega)]
  change _ = ∑' n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-(K-1)-n)) *
    lowProfile χ K ρ k (j-n) (jn ((2 : ℝ) ^ (-(j-n)) • ξ) ((2 : ℝ) ^ (-k) • η))
  simp_rw [ht]
  rw [tsum_mul_left, tsum_mul_right]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [hW, mul_zero, mul_zero, mul_zero]
  rw [← bumpC_tsum_low hξ]
  rcases eq_or_ne (χ ((2 : ℝ) ^ (K-k) • ξ)) 0 with hz | hz
  · rw [hz, zero_mul, zero_mul]
  have hχ := hc _ hz
  have h1 : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ 1 := by
    rw [norm_zpow_smul] at hχ ⊢
    rw [show -j = (-1:ℤ) + (K-k) by unfold j; ring, zpow_add₀ two_ne_zero,
      zpow_neg, zpow_one]
    linarith
  rw [bumpC_eq_one h1, one_mul]

theorem lowSeries_trilinear (hm : 1 ≤ m) {χ : E → ℂ}
    (hχ : IsCS χ) (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℤ) (W : ℤ → E → E → ℂ) (ρ : ℤ → ℤ → E2 → ℂ) (B : ℝ),
      (∀ k η, W k 0 η = 0) →
      (∀ k l, l ≤ k - (K-1) → DoubleAnnulus (ρ k l) B) →
      (∀ k l, l ≤ k - (K-1) → ∀ ξ η, Complex.ofReal ((2 : ℝ) ^ (l-k)) *
        ρ k l (jn ((2 : ℝ) ^ (-l) • ξ) ((2 : ℝ) ^ (-k) • η)) =
        lpPsiC ((2 : ℝ) ^ (-l) • ξ) * W k ξ η) →
      (∃ A : ℝ, TriSymbol (lowSeries χ K W) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (lowSeries χ K W) f g h‖ₑ ≤
        ENNReal.ofReal (C * B * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  obtain ⟨D, hD, hd⟩ := DoubleAnnulus.mul_low hχ
  obtain ⟨C, hC, h⟩ := separated_error_trilinear hm
  refine ⟨2 * C * D, by positivity, fun K W ρ B hW hρ he => ?_⟩
  have hl : ∀ k l, l ≤ k - (K-1) → DoubleAnnulus (lowProfile χ K ρ k l) (D * B) := by
    intro k l hkl
    refine hd _ ?_ _ _ (hρ k l hkl)
    rw [Real.norm_of_nonneg (zpow_pos two_pos _).le]
    exact (zpow_le_zpow_right₀ one_le_two (show K + l - k ≤ (1 : ℤ) by omega)).trans_eq (zpow_one _)
  rw [lowSeries_eq hc K hW he, show 2 * C * D * B * 2 ^ (-K) = C * (D * B) * 2 ^ (-(K-1)) by
    rw [show -(K-1) = 1 + -K by ring, zpow_add₀ two_ne_zero, zpow_one]; ring]
  exact ⟨⟨_, (h _ _ _ hl).1⟩, (h _ _ _ hl).2⟩

/-- Rescaled coefficients with one joint derivative beyond `2m+2`, vanishing at ratio zero give a
first-order error for every compact smooth low-pass function. -/
theorem lowSeries_regular (hm : 1 ≤ m) {χ : E → ℂ}
    (hχ : IsCS χ) (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    {W : ℤ → E → E → ℂ} (hW : ∀ k η, W k 0 η = 0)
    {F : ℝ → E2 → ℂ} (hF : ContDiffOn ℝ (m + 1 + (m + 1) + 1 : ℕ) (Function.uncurry F) (Ioo (-(1/32)) (1/32) ×ˢ univ))
    (h0 : F 0 = 0)
    (hS : ∀ t ∈ Icc 0 ((2 : ℝ) ^ (-(7 : ℤ))), ∀ u v, F t (jn u v) ≠ 0 →
      u ∈ coreAnnulus ∧ v ∈ coreAnnulus)
    (he : ∀ k l : ℤ, l ≤ k - 7 → ∀ ξ η, F ((2 : ℝ) ^ (l-k))
        (jn ((2 : ℝ) ^ (-l) • ξ) ((2 : ℝ) ^ (-k) • η)) =
        lpPsiC ((2 : ℝ) ^ (-l) • ξ) * W k ξ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K → (∃ A : ℝ, TriSymbol (lowSeries χ K W) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (lowSeries χ K W) f g h‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  have hr : Icc 0 ((2 : ℝ) ^ (-(7 : ℤ))) ⊆ Ioo (-(1/32)) (1/32) := by
    intro t ht
    norm_num at ht ⊢
    constructor <;> linarith
  obtain ⟨B, hB, hb⟩ := normalizeFamily_bound isOpen_Ioo hF h0 (by positivity) hr hS
  obtain ⟨C, hC, h⟩ := lowSeries_trilinear hm hχ hc
  refine ⟨C * B, mul_nonneg hC hB, fun K hK => ?_⟩
  refine h K W (fun k l => normalizeFamily F ((2 : ℝ) ^ (l-k))) B hW
    (fun k l hkl => hb _ ⟨zpow_pos two_pos _, zpow_le_zpow_right₀ one_le_two (by omega)⟩)
    (fun k l hkl ξ η => ?_)
  rw [normalizeFamily_cancel (zpow_pos two_pos _), he k l (by omega)]

/-- Smooth specialization for families obtained from the trilinear symbol. -/
theorem lowSeries_smooth (hm : 1 ≤ m) {χ : E → ℂ}
    (hχ : IsCS χ) (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    {W : ℤ → E → E → ℂ} (hW : ∀ k η, W k 0 η = 0)
    {F : ℝ → E2 → ℂ} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-(1/32)) (1/32) ×ˢ univ))
    (h0 : F 0 = 0)
    (hS : ∀ t ∈ Icc 0 ((2 : ℝ) ^ (-(7 : ℤ))), ∀ u v, F t (jn u v) ≠ 0 →
      u ∈ coreAnnulus ∧ v ∈ coreAnnulus)
    (he : ∀ k l : ℤ, l ≤ k - 7 → ∀ ξ η, F ((2 : ℝ) ^ (l-k))
        (jn ((2 : ℝ) ^ (-l) • ξ) ((2 : ℝ) ^ (-k) • η)) =
        lpPsiC ((2 : ℝ) ^ (-l) • ξ) * W k ξ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K → (∃ A : ℝ, TriSymbol (lowSeries χ K W) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (lowSeries χ K W) f g h‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  exact lowSeries_regular hm hχ hc hW (hF.of_le (by simp)) h0 hS he

/-- General low-pass version of the radial remainder theorem. -/
theorem sepRadial_trilinear (hm : 1 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) {H : ℝ → E → E → ℂ}
    (hH : ContDiffOn ℝ (m + 1 + (m + 1) + 1 : ℕ) (fun p : ℝ × E × E => H p.1 p.2.1 p.2.2)
      (Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ)) (h0 : ∀ e n, H 0 e n = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K →
      (∃ A : ℝ, TriSymbol (sepSym χ d K (radialTest H)) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (sepSym χ d K (radialTest H)) f g h‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  let W := fun (k : ℤ) (ξ η : E) => radialTest H ξ η *
    d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ+η)))
  have he : ∀ K, sepSym χ d K (radialTest H) = lowSeries χ K W := fun K => by
    funext ξ η
    simp only [sepSym, lowSeries, W, mul_assoc]
  simp_rw [he]
  refine lowSeries_regular hm hχ hc (fun k η => ?_) (radialBand_regular hd ha hH) ?_
    (fun t ht u v h => ?_) (fun k l _ ξ η => ?_)
  · simp [W, radialTest, h0]
  · funext z
    simp only [radialBand, zero_mul, zero_div, h0, mul_zero, Pi.zero_apply]
  · have h' := radialBand_support ha h
    rw [pr₁_jn, pr₂_jn] at h'
    exact h'
  · simp only [radialBand_eval, W, mul_assoc]

end VacuumTransport
end
