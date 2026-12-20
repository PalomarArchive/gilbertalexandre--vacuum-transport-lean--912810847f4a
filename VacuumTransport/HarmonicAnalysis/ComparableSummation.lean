module

public import VacuumTransport.HarmonicAnalysis.ComparableDerivatives

/-!
# Comparable bands of Lemma 17

Both annular partitions telescope. The ratio bound restricts the relative
index to an interval of cardinality `2L+5`. The two-square-function estimate
at each shift controls the entire series in the absolute dyadic scale.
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

def comparableOffsets (L : ℕ) : Finset ℤ := Finset.Icc (-((L : ℤ) + 2)) ((L : ℤ) + 2)

lemma comparableOffsets_card (L : ℕ) : (comparableOffsets L).card = 2 * L + 5 := by
  rw [comparableOffsets, Int.card_Icc]
  omega

lemma lpPsiC_scale_bound {ξ : E} {k : ℤ} (h : lpPsiC ((2 : ℝ) ^ (-k) • ξ) ≠ 0) :
    (2 : ℝ) ^ (k-1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (k+1) := by
  obtain ⟨hl,hu⟩ := lpPsiC_ne_zero_bounds h
  rw [norm_zpow_smul, zpow_neg] at hl hu
  rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_add₀ two_ne_zero, zpow_one]
  rw [lt_inv_mul_iff₀ (zpow_pos two_pos _)] at hl
  rw [inv_mul_lt_iff₀ (zpow_pos two_pos _)] at hu
  exact ⟨by linarith, hu.le⟩

lemma lpPsiC_offset_bound {ξ η : E} {k l : ℤ} {L : ℕ}
    (hξ : lpPsiC ((2 : ℝ) ^ (-k) • ξ) ≠ 0)
    (hη : lpPsiC ((2 : ℝ) ^ (-l) • η) ≠ 0)
    (h : ‖ξ‖ ≤ 2 ^ L * ‖η‖) : k ≤ l + (L:ℤ) + 2 := by
  have h' := (lpPsiC_scale_bound hξ).1.trans
    (h.trans (mul_le_mul_of_nonneg_left (lpPsiC_scale_bound hη).2 (by positivity)))
  rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, zpow_le_zpow_iff_right₀ one_lt_two] at h'
  omega

lemma lpPsiC_partition {ξ : E} (hξ : ξ ≠ 0) :
    ∑' k : ℤ, lpPsiC ((2 : ℝ) ^ (-k) • ξ) = 1 := by
  have h := Complex.hasSum_ofReal.mpr (lp_partition hξ)
  simpa only [lpPsiC, Complex.ofReal_one] using h.tsum_eq

def comparableBand (σ : E → E → ℂ) (n : ℤ) : E → E → ℂ :=
  jointBandSym 0 n (fun k => comparableProfile σ ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k+n)))

lemma comparableBand_eq (σ : E → E → ℂ) (n : ℤ) (ξ η : E) :
    comparableBand σ n ξ η =
      ∑' k : ℤ, σ ξ η * (lpPsiC ((2 : ℝ) ^ (-k) • ξ) * lpPsiC ((2 : ℝ) ^ (-(k+n)) • η)) := by
  rw [comparableBand, jointBandSym]
  refine tsum_congr fun k => ?_
  simp only [comparableProfile, Function.comp_apply, blockScale_apply, Function.uncurry_apply_pair,
    comparableCutoff, pr₁_jn, pr₂_jn, add_zero, smul_smul, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero, one_smul]

/-- Exact decomposition into the `2L+5` shifts. Both dyadic partitions are
locally finite at every pair of nonzero frequencies. -/
theorem ComparableSymbol.decompose {σ : E → E → ℂ} {L : ℕ} {A : ℝ}
    (h : ComparableSymbol σ L A) :
    σ = fun ξ η => ∑ n ∈ comparableOffsets L, comparableBand σ n ξ η := by
  funext ξ η
  simp_rw [comparableBand_eq]
  rcases eq_or_ne (σ ξ η) 0 with hz | hz
  · simp [hz]
  obtain ⟨hξ, hη, h₁, h₂⟩ := h.support ξ η hz
  let G := fun (n k : ℤ) =>
    σ ξ η * (lpPsiC ((2 : ℝ) ^ (-k) • ξ) * lpPsiC ((2 : ℝ) ^ (-(k+n)) • η))
  have hs : ∀ n ∈ comparableOffsets L, Summable (G n) := by
    obtain ⟨j, hlow, hhigh⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hξ) one_lt_two
    intro n _
    refine summable_of_ne_finset_zero (s := Finset.Icc (j-1) (j+1)) fun k hk => ?_
    have h0 : lpPsiC ((2 : ℝ) ^ (-k) • ξ) = 0 := by
      by_contra hne
      have h' := annular_range (r := 0) (L := 1) (k := k) hlow hhigh (by
        obtain ⟨ha,hb⟩ := lpPsiC_ne_zero_bounds hne
        simpa using And.intro ha.le hb.le)
      exact hk (by simpa using h')
    simp only [G, h0, zero_mul, mul_zero]
  have he : ∀ k, ∑ n ∈ comparableOffsets L, G n k = σ ξ η * lpPsiC ((2 : ℝ) ^ (-k) • ξ) := by
    intro k
    have h0 : ∀ n ∉ comparableOffsets L, G n k = 0 := by
      intro n hn
      by_contra hne
      have h' := right_ne_zero_of_mul (show σ ξ η *
          (lpPsiC ((2 : ℝ) ^ (-k) • ξ) * lpPsiC ((2 : ℝ) ^ (-(k+n)) • η)) ≠ 0 from hne)
      have h₃ := lpPsiC_offset_bound (left_ne_zero_of_mul h') (right_ne_zero_of_mul h') h₁
      have h₄ := lpPsiC_offset_bound (right_ne_zero_of_mul h') (left_ne_zero_of_mul h') h₂
      exact hn (by rw [comparableOffsets, Finset.mem_Icc]; omega)
    have ht : ∑' n : ℤ, lpPsiC ((2 : ℝ) ^ (-(k+n)) • η) = 1 :=
      ((Equiv.addLeft k).tsum_eq (fun i : ℤ => lpPsiC ((2 : ℝ) ^ (-i) • η))).trans
        (lpPsiC_partition hη)
    rw [← show (∑' n, G n k) = ∑ n ∈ comparableOffsets L, G n k from tsum_eq_sum h0]
    simp only [G, tsum_mul_left, ht, mul_one]
  change σ ξ η = ∑ n ∈ comparableOffsets L, ∑' k, G n k
  rw [← Summable.tsum_finsetSum hs]
  simp only [he, tsum_mul_left, lpPsiC_partition hξ, mul_one]

lemma triSymbol_finite {ι : Type*} (s : Finset ι) {σ : ι → E → E → ℂ} {A : ℝ}
    (h : ∀ i ∈ s, TriSymbol (σ i) A) :
    TriSymbol (fun ξ η => ∑ i ∈ s, σ i ξ η) (s.card * A) where
  meas := s.measurable_sum (fun i hi => (h i hi).meas)
  bound := fun ξ η => by
    exact (norm_sum_le s _).trans
      ((s.sum_le_card_nsmul _ _ (fun i hi => (h i hi).bound ξ η)).trans_eq (nsmul_eq_mul _ _))

lemma triForm_finite {ι : Type*} (s : Finset ι) {σ : ι → E → E → ℂ} {A : ℝ}
    (h : ∀ i ∈ s, TriSymbol (σ i) A) (f g k : 𝓢(E, ℂ)) :
    triForm (fun ξ η => ∑ i ∈ s, σ i ξ η) f g k = ∑ i ∈ s, triForm (σ i) f g k := by
  simp only [triForm_eq, Finset.sum_mul]
  exact integral_finsetSum s (fun i hi => (h i hi).integrable f g k)

theorem triForm_finite_bound {ι : Type*} (s : Finset ι) {σ : ι → E → E → ℂ} {A B : ℝ}
    (h : ∀ i ∈ s, TriSymbol (σ i) A)
    (hb : ∀ i ∈ s, ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm (σ i) f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal B * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
        eLpNorm (⇑f₃) 3 volume) (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    ‖triForm (fun ξ η => ∑ i ∈ s, σ i ξ η) f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal (s.card * B) * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
        eLpNorm (⇑f₃) 3 volume := by
  rw [triForm_finite s h]
  refine (eNorm_sum_le _ _).trans
    ((s.sum_le_card_nsmul _ _ (fun i hi => hb i hi f₁ f₂ f₃)).trans_eq ?_)
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  ring

/-- Lemma 17(1). This proves a uniform trilinear bound directly from the
Cartesian mixed partial derivative estimates, with the linear offset count. -/
theorem comparable_trilinear (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : E → E → ℂ} {L : ℕ} {A : ℝ}, ComparableSymbol σ L A →
      (∃ M : ℝ, TriSymbol σ M) ∧ ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm σ f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal (C * (2 * (L : ℝ) + 5) * A) *
          eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  obtain ⟨V,hV,hv⟩ := comparableProfile_bound hm
  obtain ⟨D,hD,hd⟩ := doubleAnnulus_bound hm
  refine ⟨D * V, mul_nonneg hD hV, fun {σ L A} h => ?_⟩
  have hf := fun n : ℤ => hd 0 n
    (fun k => comparableProfile σ ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k+n))) (V * A)
    (fun _ => hv h (zpow_pos two_pos _) (zpow_pos two_pos _))
  have hs : ∀ n ∈ comparableOffsets L,
      TriSymbol (comparableBand σ n) (7 * (2 ^ (m + 1 + (m + 1)) * (V * A))) :=
    fun n _ => (hf n).1
  rw [h.decompose]
  refine ⟨⟨_, triSymbol_finite _ hs⟩, fun f₁ f₂ f₃ => ?_⟩
  rw [show D * V * (2 * (L : ℝ) + 5) * A = (comparableOffsets L).card * (D * (V * A)) by
    rw [comparableOffsets_card]; push_cast; ring]
  exact triForm_finite_bound _ hs (fun n _ => (hf n).2) _ _ _

end VacuumTransport
end
