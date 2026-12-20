module

public import VacuumTransport.HarmonicAnalysis.MultiplierCompletion
public import VacuumTransport.HarmonicAnalysis.SepCapTest

/-!
# The enlarged and opposite cap families in the diagonal collar

Use the same separated net as the partition. In the gnomonic coordinate the enlarged
profile has radii `7.5` and `8`, so at the scales `0 < δ ≤ 1/100` it equals one within
chordal distance `7δ` and vanishes outside distance `8δ`. The third slot takes the
reflected multiplier. Packing and Proposition 19 control both families on `L³`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L3" => Lp ℂ 3 (volume : Measure E)

/-- Smooth normalized profile for the two enlarged families. -/
def sharpBump : ContDiffBump (0 : E) := ⟨15/2, 8, by norm_num, by norm_num⟩

def sharpProfile (u : E) : ℂ := (sharpBump u : ℝ)

/-- `χ♯_ν`, homogeneous of degree zero. -/
def sharpCap (δ : ℝ) (ν : E) : E → ℂ := capSym δ ν sharpProfile

/-- `χ♭_ν` on the third frequency, with the opposite centre. -/
def flatCap (δ : ℝ) (ν : E) : E → ℂ := sharpCap δ (-ν)

theorem exists_sharpProfile_bound (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ CapProfile (sharpProfile (m := m)) B := by
  have hc : ContDiff ℝ ∞ (sharpProfile (m := m)) := Complex.ofRealCLM.contDiff.comp
    sharpBump.contDiff
  have hs : Function.support (sharpProfile (m := m)) ⊆ closedBall 0 capR := by
    intro u hu
    have h : u ∈ Function.support (sharpBump (m := m)) := fun heq =>
      hu (by simp [sharpProfile, heq])
    rw [ContDiffBump.support_eq, mem_ball, dist_zero_right] at h
    rw [mem_closedBall, dist_zero_right]
    exact h.le.trans (by norm_num [sharpBump, capR])
  have hcompact : HasCompactSupport (sharpProfile (m := m)) :=
    HasCompactSupport.intro (isCompact_closedBall 0 capR) fun u hu =>
      by_contra fun h => hu (hs h)
  obtain ⟨C, hC, hb⟩ := hcompact.exists_bound_iteratedFDeriv hc (m + 2)
  exact ⟨C + 1, by linarith, hc, hs, fun k hk u => (hb k hk u).trans (by linarith)⟩

theorem flatCap_eq (δ : ℝ) (ν ξ : E) : flatCap δ ν ξ = sharpCap δ ν (-ξ) := by
  have h : capChart ν (-ξ) = -capChart (-ν) ξ := by
    simp only [capChart, inner_neg_left, inner_neg_right, smul_neg]; abel
  simp only [flatCap, sharpCap, capSym, inner_neg_left, inner_neg_right, h, smul_neg,
    sharpProfile, ContDiffBump.neg]

lemma norm_sharpCap_le (δ : ℝ) (ν ξ : E) : ‖sharpCap δ ν ξ‖ ≤ 1 := by
  unfold sharpCap capSym
  split
  · rw [sharpProfile, Complex.norm_real, Real.norm_of_nonneg sharpBump.nonneg]
    exact sharpBump.le_one
  · simp

private lemma chord_sq {u ν : E} (hu : ‖u‖ = 1) (hν : ‖ν‖ = 1) :
    ‖u - ν‖ ^ 2 = 2 - 2 * ⟪u, ν⟫ := by
  rw [norm_sub_sq_real, hu, hν]
  ring

private lemma chart_sq {u ν : E} (hu : ‖u‖ = 1) (hν : ‖ν‖ = 1) (h : 0 < ⟪u, ν⟫) :
    ‖capChart ν u‖ ^ 2 * ⟪u, ν⟫ ^ 2 = 1 - ⟪u, ν⟫ ^ 2 := by
  rw [capChart_eq ν u h.ne', norm_smul, norm_inv, Real.norm_of_nonneg h.le, mul_pow,
    norm_sub_inner_smul_sq ν u hν, hu]
  field_simp

private lemma chart_le_of_chord {u ν : E} (hu : ‖u‖ = 1) (hν : ‖ν‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) (h : ‖u - ν‖ ≤ 7 * δ) :
    0 < ⟪u, ν⟫ ∧ ‖capChart ν u‖ ≤ 15/2 * δ := by
  have hc := chord_sq hu hν
  have hhi : ⟪u, ν⟫ ≤ 1 := by nlinarith [sq_nonneg ‖u - ν‖]
  have hlo : (49:ℝ)/50 ≤ ⟪u, ν⟫ := by nlinarith [norm_nonneg (u - ν)]
  have hp : 0 < ⟪u, ν⟫ := by linarith
  have hcmp : ‖capChart ν u‖ * ⟪u, ν⟫ ≤ ‖u - ν‖ := by
    have hh : (‖capChart ν u‖ * ⟪u, ν⟫) ^ 2 ≤ ‖u - ν‖ ^ 2 := by
      rw [mul_pow, chart_sq hu hν hp, hc]
      nlinarith [sq_nonneg (1 - ⟪u, ν⟫)]
    nlinarith [norm_nonneg (u - ν)]
  exact ⟨hp, by nlinarith [mul_le_mul_of_nonneg_left hlo (norm_nonneg (capChart ν u))]⟩

private lemma chord_le_chart {u ν : E} (hu : ‖u‖ = 1) (hν : ‖ν‖ = 1) (h : 0 < ⟪u, ν⟫) :
    ‖u - ν‖ ≤ ‖capChart ν u‖ := by
  have hc := chord_sq hu hν
  have hhi : ⟪u, ν⟫ ≤ 1 := by nlinarith [sq_nonneg ‖u - ν‖]
  have hsq : ‖u - ν‖ ^ 2 * ⟪u, ν⟫ ^ 2 ≤ ‖capChart ν u‖ ^ 2 * ⟪u, ν⟫ ^ 2 := by
    rw [hc, chart_sq hu hν h]
    nlinarith [mul_nonneg (sq_nonneg (1 - ⟪u, ν⟫)) (show 0 ≤ 1 + 2 * ⟪u, ν⟫ by positivity)]
  have := le_of_mul_le_mul_right hsq (sq_pos_of_pos h)
  nlinarith [norm_nonneg (capChart ν u)]

theorem sharpCap_eq_one {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    {ν : E} (hν : ‖ν‖ = 1) {ξ : E} (hξ : ξ ≠ 0) (h : ‖dirN ξ - ν‖ ≤ 7 * δ) :
    sharpCap δ ν ξ = 1 := by
  obtain ⟨hpos, hle⟩ := chart_le_of_chord (norm_dirN hξ) hν hδ hd h
  have hr : capSym δ ν sharpProfile (dirN ξ) = capSym δ ν sharpProfile ξ :=
    capSym_smul _ _ _ (inv_pos.mpr (norm_pos_iff.2 hξ)) _
  rw [sharpCap, ← hr, capSym, ite_eq_left hpos, sharpProfile,
    sharpBump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
    inv_mul_le_iff₀ hδ, mul_comm]
  exact hle

theorem sharpCap_localized {δ : ℝ} (hδ : 0 < δ) {ν : E} (hν : ‖ν‖ = 1)
    {ξ : E} (h : sharpCap δ ν ξ ≠ 0) : ‖dirN ξ - ν‖ < 8 * δ := by
  have hξ : ξ ≠ 0 := by rintro rfl; simp [sharpCap, capSym] at h
  have hr : capSym δ ν sharpProfile (dirN ξ) = capSym δ ν sharpProfile ξ :=
    capSym_smul _ _ _ (inv_pos.mpr (norm_pos_iff.2 hξ)) _
  rw [sharpCap, ← hr, capSym] at h
  split at h
  next hpos =>
    refine (chord_le_chart (norm_dirN hξ) hν hpos).trans_lt ?_
    have hs : δ⁻¹ • capChart ν (dirN ξ) ∈ Function.support sharpBump :=
      fun h0 => h (by rw [sharpProfile, h0, Complex.ofReal_zero])
    rw [ContDiffBump.support_eq, mem_ball, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hδ.le, inv_mul_lt_iff₀ hδ, mul_comm] at hs
    exact hs
  next => exact False.elim (h rfl)

lemma sharpCap_enlarged (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    {ν : E} (hν : ‖ν‖ = 1) : IsEnlargedCap δ ν (sharpCap δ ν) := by
  obtain ⟨B, hB, hp⟩ := exists_sharpProfile_bound m
  obtain ⟨T, hT, -⟩ := exists_cap_multiplier_three hm hδ hν hB hp
  exact ⟨contDiffOn_capSym hδ ν hp.smooth hp.support, ⟨1, norm_sharpCap_le _ _⟩, hT.memLp,
    fun _ hξ h => sharpCap_eq_one hδ hd hν hξ h⟩

lemma flatCap_enlarged (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    {ν : E} (hν : ‖ν‖ = 1) : IsEnlargedCap δ (-ν) (flatCap δ ν) :=
  sharpCap_enlarged hm hδ hd (by rwa [norm_neg])

lemma IsCapNet.chord_separation {δ : ℝ} {s : Finset E} (hs : IsCapNet δ s) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y := by
  simpa only [dist_eq_norm] using hs.2

/-- Overlap for any of the two enlarged families, including the constant
independent of the angular resolution. -/
theorem sharpCap_overlap {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s) (ξ : E) :
    ∑ ν ∈ s, ‖sharpCap δ ν ξ‖ ^ 2 ≤ (17:ℝ) ^ m := by
  classical
  let t := s.filter fun ν => dist ν (dirN ξ) ≤ 8 * δ
  have hcount := card_le_of_separated (s := t) (x₀ := dirN ξ) hδ
    (by positivity : (0:ℝ) ≤ 8 * δ)
    (fun y hy z hz h => hs.chord_separation y (Finset.mem_filter.mp hy).1 z
      (Finset.mem_filter.mp hz).1 h) (fun y hy => (Finset.mem_filter.mp hy).2)
  rw [show (2 * (8 * δ) + δ) / δ = 17 by field_simp; ring,
    finrank_euclideanSpace_fin] at hcount
  calc ∑ ν ∈ s, ‖sharpCap δ ν ξ‖ ^ 2 = ∑ ν ∈ t, ‖sharpCap δ ν ξ‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro ν hν hnt
        have hz : sharpCap δ ν ξ = 0 := by
          by_contra hn
          exact hnt (Finset.mem_filter.mpr ⟨hν, by
            rw [dist_comm, dist_eq_norm]
            exact (sharpCap_localized hδ (hs.1 ν hν) hn).le⟩)
        simp [hz]
    _ ≤ ∑ _ν ∈ t, (1:ℝ) :=
        Finset.sum_le_sum fun ν _ => pow_le_one₀ (norm_nonneg _) (norm_sharpCap_le _ _ _)
    _ = (t.card : ℝ) := by simp
    _ ≤ _ := hcount

theorem flatCap_overlap {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s) (ξ : E) :
    ∑ ν ∈ s, ‖flatCap δ ν ξ‖ ^ 2 ≤ (17:ℝ) ^ m := by
  simp only [flatCap_eq]
  exact sharpCap_overlap hδ hs _

/-- A completed family with the simultaneous cap interpolation estimate. -/
def CapEstimate (s : Finset E) (σ : E → E → ℂ) (A : ℝ) (T : E → L3 →L[ℂ] L3) : Prop :=
  (∀ ν ∈ s, RealizesMultiplier (σ ν) (T ν)) ∧
    ∀ f : L3, ∑ ν ∈ s, ‖T ν f‖ ^ 3 ≤ A * ‖f‖ ^ 3

lemma CapEstimate.mono {s : Finset E} {σ : E → E → ℂ} {A A' : ℝ}
    {T : E → L3 →L[ℂ] L3} (h : CapEstimate s σ A T) (hle : A ≤ A') : CapEstimate s σ A' T :=
  ⟨h.1, fun f => (h.2 f).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

private theorem capEstimate_of_schwartz (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {s : Finset E}
    {ν : E → E} (hν : ∀ γ ∈ s, ‖ν γ‖ = 1) {ρ : E → E → ℂ}
    {B : ℝ} (hB : 0 < B) (hρ : ∀ γ ∈ s, CapProfile (ρ γ) B) {C : ℝ}
    (h : ∀ f : 𝓢(E, ℂ), ∑ γ ∈ s,
      (eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) f) 3 volume).toReal ^ 3
        ≤ C * (eLpNorm (⇑f) 3 volume).toReal ^ 3) :
    ∃ T, CapEstimate s (fun γ => capSym δ (ν γ) (ρ γ)) C T := by
  choose! T hT using fun γ hγ =>
    exists_cap_multiplier_three hm hδ (hν γ hγ) hB (hρ γ hγ)
  exact ⟨T, fun γ hγ => (hT γ hγ).1,
    cubic_bound_of_schwartz (s := s) (fun γ hγ => (hT γ hγ).1) h⟩

theorem enlarged_cap_estimates (hm : 1 ≤ m) {q N₀ : ℝ} (hq : 3 ≤ q) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ s : Finset E, IsCapNet δ s →
      (s.card : ℝ) ≤ N₀ * δ ^ (-((m : ℝ) - 1)) →
      ∃ S F, CapEstimate s (sharpCap δ) (C * δ ^ (-((m : ℝ) - 1) / (q - 2))) S ∧
        CapEstimate s (flatCap δ) (C * δ ^ (-((m : ℝ) - 1) / (q - 2))) F := by
  obtain ⟨B, hB, hp⟩ := exists_sharpProfile_bound m
  let A := (17:ℝ) ^ m
  have hA : 0 < A := by unfold A; positivity
  let C := Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
    * N₀ ^ (1 / (q - 2))
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun δ hδ s hs hcard => ?_⟩
  have aux : ∀ ν : E → E, (∀ γ ∈ s, ‖ν γ‖ = 1) →
      (∀ ξ, ∑ γ ∈ s, ‖sharpCap δ (ν γ) ξ‖ ^ 2 ≤ A) →
      ∃ T, CapEstimate s (fun γ => sharpCap δ (ν γ))
        (max C 1 * δ ^ (-((m : ℝ) - 1) / (q - 2))) T := by
    intro ν hν ho
    refine capEstimate_of_schwartz hm hδ hν (ρ := fun _ => sharpProfile) hB (fun _ _ => hp) ?_
    intro f
    have h := (prop19_homogeneous_M13 hm s.attach hδ (fun γ => ν γ) (fun γ => hν γ γ.2)
      (fun _ => sharpProfile) hB (fun _ => hp) hq hA (fun ξ => by
        rw [Finset.sum_attach s (fun γ => ‖capSym δ (ν γ) sharpProfile ξ‖ ^ 2)]
        exact ho ξ) hN₀ (by rw [Finset.card_attach]; exact hcard) f).2
    rw [Finset.sum_attach s (fun γ =>
      (eLpNorm (symbolOp (capSym δ (ν γ) sharpProfile) f) 3 volume).toReal ^ 3)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)) (by positivity))
  obtain ⟨S, hS⟩ := aux id hs.1 (sharpCap_overlap hδ hs)
  obtain ⟨F, hF⟩ := aux (fun γ => -γ) (fun γ hγ => by rw [norm_neg, hs.1 γ hγ])
    (flatCap_overlap hδ hs)
  exact ⟨S, F, hS, hF⟩

/-- The three families in the collar on a single, covering net. The operator
`H` realizes the explicit partition and `S`, `F` its two enlarged families. -/
structure CollarCaps (δ C : ℝ) (s : Finset E) (H S F : E → L3 →L[ℂ] L3) : Prop where
  net : IsCapNet δ s
  cover : ∀ x : E, ‖x‖ = 1 → ∃ ν ∈ s, ‖x - ν‖ < δ
  partition : ∀ ξ : E, ξ ≠ 0 → ∑ ν ∈ s, capSym δ ν (capProf δ s ν) ξ = 1
  localized : ∀ ν ∈ s, ∀ ξ, capSym δ ν (capProf δ s ν) ξ ≠ 0 → ‖dirN ξ - ν‖ < 2 * δ
  basic : CapEstimate s (fun ν => capSym δ ν (capProf δ s ν)) C H
  sharp : CapEstimate s (sharpCap δ) C S
  flat : CapEstimate s (flatCap δ) C F
  resolution : ∀ f : L3, ∑ ν ∈ s, H ν f = f
  enlarged : ∀ ν ∈ s, IsEnlargedCap δ ν (sharpCap δ ν) ∧ IsEnlargedCap δ (-ν) (flatCap δ ν)

/-- **Proposition 19 on all three families and all `L³` inputs.** The constant
is uniform in the resolution. Both the net and the simultaneous estimate for
the original partition come from `prop19_homogeneous_M13_cap_partition`. -/
theorem exists_homogeneous_collar_caps (hm : 1 ≤ m) {q : ℝ} (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 →
      ∃ s : Finset E, ∃ H S F, CollarCaps δ (C * δ ^ (-((m : ℝ) - 1) / (q - 2))) s H S F := by
  obtain ⟨Cn, Bp, C, hCn, hBp, hC, hpart⟩ := prop19_homogeneous_M13_cap_partition hm hq
  obtain ⟨C', hC', he⟩ := enlarged_cap_estimates hm hq hCn.le
  refine ⟨C + C', by positivity, fun δ hδ hd => ?_⟩
  obtain ⟨s, hs, hcov, hcard, hp, hloc, hsum, hbound⟩ := hpart δ hδ (by linarith)
  obtain ⟨H, hH⟩ := capEstimate_of_schwartz hm hδ (ν := id) hs.1 hBp hp (fun f => (hbound f).2)
  obtain ⟨S, F, hS, hF⟩ := he δ hδ s hs hcard
  have hle : C' * δ ^ (-((m : ℝ) - 1) / (q - 2)) ≤
      (C + C') * δ ^ (-((m : ℝ) - 1) / (q - 2)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)
  exact ⟨s, H, S, F, hs, hcov, hsum, hloc,
    hH.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC'.le) (by positivity)),
    hS.mono hle, hF.mono hle, RealizesMultiplier.sum_eq_id hm ENNReal.ofNat_ne_top hH.1 hsum,
    fun ν hν => ⟨sharpCap_enlarged hm hδ hd (hs.1 ν hν), flatCap_enlarged hm hδ hd (hs.1 ν hν)⟩⟩

/-! ### Proposition 19 for arbitrary separated families -/

lemma CapProfile.localization {δ : ℝ} (hδ : 0 < δ) {ν : E} (hν : ‖ν‖ = 1)
    {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B)
    {ξ : E} (h : capSym δ ν ρ ξ ≠ 0) : ‖dirN ξ - ν‖ ≤ 32 * δ := by
  have hξ : ξ ≠ 0 := by rintro rfl; simp [capSym] at h
  have hr : capSym δ ν ρ (dirN ξ) = capSym δ ν ρ ξ :=
    capSym_smul _ _ _ (inv_pos.mpr (norm_pos_iff.2 hξ)) _
  rw [← hr, capSym] at h
  split at h
  next hpos =>
    refine (chord_le_chart (norm_dirN hξ) hν hpos).trans ?_
    have hs := hρ.support (show δ⁻¹ • capChart ν (dirN ξ) ∈ Function.support ρ from h)
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, capR,
      Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_comm] at hs
    exact hs
  next => exact False.elim (h rfl)

theorem IsCapNet.profile_overlap {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s)
    (ρ : E → E → ℂ) {B : ℝ} (hρ : ∀ ν ∈ s, CapProfile (ρ ν) B) (ξ : E) :
    ∑ ν ∈ s, ‖capSym δ ν (ρ ν) ξ‖ ^ 2 ≤ (65:ℝ) ^ m * B ^ 2 := by
  classical
  let t := s.filter fun ν => dist ν (dirN ξ) ≤ 32 * δ
  have hcount := card_le_of_separated (s := t) (x₀ := dirN ξ) hδ
    (by positivity : (0:ℝ) ≤ 32 * δ)
    (fun y hy z hz h => hs.chord_separation y (Finset.mem_filter.mp hy).1 z
      (Finset.mem_filter.mp hz).1 h) (fun y hy => (Finset.mem_filter.mp hy).2)
  rw [show (2 * (32 * δ) + δ) / δ = 65 by field_simp; ring,
    finrank_euclideanSpace_fin] at hcount
  calc ∑ ν ∈ s, ‖capSym δ ν (ρ ν) ξ‖ ^ 2 = ∑ ν ∈ t, ‖capSym δ ν (ρ ν) ξ‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro ν hν hnt
        have hz : capSym δ ν (ρ ν) ξ = 0 := by
          by_contra hn
          exact hnt (Finset.mem_filter.mpr ⟨hν, by
            rw [dist_comm, dist_eq_norm]
            exact (hρ ν hν).localization hδ (hs.1 ν hν) hn⟩)
        simp [hz]
    _ ≤ ∑ _ν ∈ t, B ^ 2 := Finset.sum_le_sum fun ν hν =>
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_capSym_le (hρ ν (Finset.mem_filter.mp hν).1) ξ) _
    _ = (t.card : ℝ) * B ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)

/-- Uniform constant for all profile families with any fixed profile bound. -/
theorem separated_M13 (hm : 1 ≤ m) {q B : ℝ} (hq : 3 < q) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {s : Finset E}, IsCapNet δ s → ∀ ρ : E → E → ℂ,
      (∀ ν ∈ s, CapProfile (ρ ν) B) → ∀ u : 𝓢(E, ℂ),
      (∀ ν ∈ s, eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume ≠ ⊤) ∧
      ∑ ν ∈ s, (eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume).toReal ^ 3
        ≤ C * δ ^ (-((m : ℝ) - 1) / (q - 2)) * (eLpNorm (⇑u) 3 volume).toReal ^ 3 := by
  have hCq : 0 ≤ capLqConst hm q * B := by
    have := capMikhlin_pos hm
    have := truncA_pos (m := m)
    have := mikhlinConst_pos (m := m) (show 1 < q by linarith)
    unfold capLqConst
    positivity
  let A := (65 : ℝ) ^ m * B ^ 2
  let N := 2 * (m:ℝ) * 3 ^ (m - 1)
  have hA : 0 < A := by unfold A; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
      * N ^ (1 / (q - 2)), by positivity, fun {δ} hδ hd {s} hs ρ hρ u => ?_⟩
  have h := prop19_homogeneous_M13 hm s.attach hδ (fun γ => (γ : E)) (fun γ => hs.1 γ γ.2)
    (fun γ => ρ γ) hB (fun γ => hρ γ γ.2) hq.le hA
    (fun ξ => by
      rw [Finset.sum_attach s (fun ν => ‖capSym δ ν (ρ ν) ξ‖ ^ 2)]
      exact hs.profile_overlap hδ ρ hρ ξ) hN (by
        rw [Finset.card_attach, rpow_neg_dim_eq hδ hm, ← div_eq_mul_inv,
          le_div_iff₀ (show 0 < δ ^ (m - 1) by positivity)]
        exact hs.card_mul_pow_le hm hδ hd) u
  refine ⟨fun ν hν => h.1 ⟨ν, hν⟩, ?_⟩
  have h2 := h.2
  rw [Finset.sum_attach s
    (fun ν => (eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume).toReal ^ 3)] at h2
  exact h2

end VacuumTransport
