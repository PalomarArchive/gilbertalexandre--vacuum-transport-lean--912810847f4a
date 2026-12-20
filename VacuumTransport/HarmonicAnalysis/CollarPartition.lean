module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCollarCaps

/-!
# Signed diagonal partition

The collar and every localized angular test here are functions on the actual
frequencies. Masking out zero in either slot makes the partition identity
pointwise. On the collar support only pairs of centres at distance at most
`6δ` from one another or one another's antipodes contribute.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Smooth two-sided collar evaluated on directions. -/
def collarCut (δ : ℝ) (u v : E) : ℝ :=
  bumpSq (δ⁻¹ • (u - v)) + bumpSq (δ⁻¹ • (u + v))

/-- Test with angular coefficient `Ψ` on the two nonzero frequencies. -/
def collarTest (δ : ℝ) (Ψ : E → E → ℝ) (ξ η : E) : ℂ :=
  if ξ ≠ 0 ∧ η ≠ 0 then ((collarCut δ (dirN ξ) (dirN η) * Ψ (dirN ξ) (dirN η) : ℝ) : ℂ) else 0

/-- Localized test for a pair of centres. -/
def collarPiece (δ : ℝ) (s : Finset E) (Ψ : E → E → ℝ) (ν ω₁ ξ η : E) : ℂ :=
  capSym δ ν (capProf δ s ν) ξ * capSym δ ω₁ (capProf δ s ω₁) η * collarTest δ Ψ ξ η

/-- Matched pairs of centres. -/
def activePairs (δ : ℝ) (s : Finset E) : Finset (E × E) :=
  (s ×ˢ s).filter fun t => dist t.1 t.2 ≤ 6 * δ ∨ dist t.1 (-t.2) ≤ 6 * δ

theorem activePairs_subset (δ : ℝ) (s : Finset E) : activePairs δ s ⊆ s ×ˢ s :=
  Finset.filter_subset _ _

theorem activePairs_snd {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s) (ω₁ : E) :
    ((activePairs δ s).filter fun t => t.2 = ω₁).card ≤ 2 * 13 ^ m := by
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_)
    (collar_partner_count_euclidean hδ hs.chord_separation ω₁)
  · rintro ⟨ν, v⟩ ht
    simp only [Finset.mem_coe, activePairs, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨⟨⟨hν, -⟩, h⟩, rfl⟩ := ht
    exact ⟨hν, h⟩
  · exact fun _ hx _ hy h => Prod.ext h
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem activePairs_fst {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s) (ν : E) :
    ((activePairs δ s).filter fun t => t.1 = ν).card ≤ 2 * 13 ^ m := by
  refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_)
    (collar_partner_count_euclidean hδ hs.chord_separation ν)
  · rintro ⟨u, v⟩ ht
    simp only [Finset.mem_coe, activePairs, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨⟨⟨-, hv⟩, h⟩, rfl⟩ := ht
    refine ⟨hv, ?_⟩
    rcases h with h | h
    · exact Or.inl ((dist_comm _ _).trans_le h)
    · right
      rw [dist_eq_norm, sub_neg_eq_add, add_comm]
      rwa [dist_eq_norm, sub_neg_eq_add] at h
  · exact fun _ hx _ hy h => Prod.ext
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h

private lemma eq_zero_bump_of_far {δ : ℝ} (hδ : 0 < δ) {x : E} (h : 2 * δ ≤ ‖x‖) :
    bumpSq (δ⁻¹ • x) = 0 := by
  refine sbump_eq_zero ?_
  rw [norm_smul_inv_sq hδ, le_div_iff₀ (by positivity)]
  nlinarith

theorem collarCut_support {δ : ℝ} (hδ : 0 < δ) {u v : E} (h : collarCut δ u v ≠ 0) :
    ‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ := by
  by_contra! hf
  exact h (by rw [collarCut, eq_zero_bump_of_far hδ hf.1.le, eq_zero_bump_of_far hδ hf.2.le,
    zero_add])

theorem collarCut_eq_one {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) {u v : E}
    (hu : ‖u‖ = 1) (h : ‖u - v‖ ≤ δ ∨ ‖u + v‖ ≤ δ) : collarCut δ u v = 1 := by
  have hsum : 2 ≤ ‖u - v‖ + ‖u + v‖ := by
    have hle := norm_add_le (u - v) (u + v)
    rwa [show u - v + (u + v) = (2:ℝ) • u by rw [two_smul]; abel, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), hu, mul_one] at hle
  have hone : ∀ x : E, ‖x‖ ≤ δ → bumpSq (δ⁻¹ • x) = 1 := by
    intro x hx
    refine sbump_eq_one ?_
    rw [norm_smul_inv_sq hδ, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  rcases h with h | h
  · rw [collarCut, hone _ h, eq_zero_bump_of_far hδ (by linarith : 2 * δ ≤ ‖u + v‖), add_zero]
  · rw [collarCut, hone _ h, eq_zero_bump_of_far hδ (by linarith : 2 * δ ≤ ‖u - v‖), zero_add]

private theorem active_of_near {δ : ℝ} {u v ν ω₁ : E}
    (hu : ‖u - ν‖ < 2 * δ) (hv : ‖v - ω₁‖ < 2 * δ)
    (h : ‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) :
    dist ν ω₁ ≤ 6 * δ ∨ dist ν (-ω₁) ≤ 6 * δ := by
  have hu' : dist ν u < 2 * δ := by rwa [dist_comm, dist_eq_norm]
  have hv' : dist v ω₁ < 2 * δ := by rwa [dist_eq_norm]
  rcases h with h | h
  · left
    rw [← dist_eq_norm] at h
    linarith [dist_triangle ν u ω₁, dist_triangle u v ω₁]
  · right
    have h' : dist u (-v) ≤ 2 * δ := by rwa [dist_eq_norm, sub_neg_eq_add]
    have hv'' : dist (-v) (-ω₁) < 2 * δ := by rwa [dist_neg_neg]
    linarith [dist_triangle ν u (-ω₁), dist_triangle u (-v) (-ω₁)]

theorem collarPiece_active {δ : ℝ} (hδ : 0 < δ) {s : Finset E} {Ψ : E → E → ℝ}
    (hloc : ∀ ν ∈ s, ∀ ξ, capSym δ ν (capProf δ s ν) ξ ≠ 0 → ‖dirN ξ - ν‖ < 2 * δ)
    {ν ω₁ ξ η : E} (hν : ν ∈ s) (hω : ω₁ ∈ s)
    (h : collarPiece δ s Ψ ν ω₁ ξ η ≠ 0) : (ν, ω₁) ∈ activePairs δ s := by
  simp only [collarPiece, ne_eq, mul_eq_zero, not_or] at h
  have hcut : collarCut δ (dirN ξ) (dirN η) ≠ 0 :=
    fun h0 => h.2 (by simp [collarTest, h0])
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hν, hω⟩,
    active_of_near (hloc ν hν ξ h.1.1) (hloc ω₁ hω η h.1.2) (collarCut_support hδ hcut)⟩

/-- Exact decomposition of the homogeneous angular multiplier, including at both axes. -/
theorem collarTest_eq_sum {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (Ψ : E → E → ℝ)
    (hloc : ∀ ν ∈ s, ∀ ξ, capSym δ ν (capProf δ s ν) ξ ≠ 0 → ‖dirN ξ - ν‖ < 2 * δ)
    (hsum : ∀ ξ : E, ξ ≠ 0 → ∑ ν ∈ s, capSym δ ν (capProf δ s ν) ξ = 1)
    (ξ η : E) : collarTest δ Ψ ξ η =
      ∑ t ∈ activePairs δ s, collarPiece δ s Ψ t.1 t.2 ξ η := by
  rw [Finset.sum_subset (activePairs_subset δ s) (fun t ht hnt =>
    by_contra fun h => hnt (collarPiece_active hδ hloc (Finset.mem_product.mp ht).1
      (Finset.mem_product.mp ht).2 h)), Finset.sum_product]
  by_cases h : ξ ≠ 0 ∧ η ≠ 0
  · simp only [collarPiece, ← Finset.sum_mul, ← Finset.mul_sum, hsum ξ h.1, hsum η h.2, one_mul]
  · simp [collarPiece, collarTest, h]

end VacuumTransport
