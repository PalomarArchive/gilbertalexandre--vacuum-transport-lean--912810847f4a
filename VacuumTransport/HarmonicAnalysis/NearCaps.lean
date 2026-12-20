module

public import VacuumTransport.HarmonicAnalysis.NearTriples
public import VacuumTransport.HarmonicAnalysis.AngularDensity

/-!
# One power of aperture after the Ward subtraction

The linear correction vanishes at both signed copies of the chosen
centre. We work in each partner's projective chart. A smooth compact
extension in both variables gives bounds uniform in the two centres,
and the cap multiplier estimate retains the vanishing factor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.FlatCubic

open Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m+m))
local notation "L" => L3Field m

private def ward (a : Angular m) (l x : E) := a (dirN x) - a l * ⟪l, dirN x⟫

private lemma ward_smooth (a : Angular m) :
    ContDiffOn ℝ ∞ (Function.uncurry (ward a)) (angularDomain m) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hd : ContDiffAt ℝ ∞ dirN p.2 :=
    contDiffOn_phaseDirection.contDiffAt (isOpen_compl_singleton.mem_nhds hp.2)
  have he : dirN p.2 ≠ 0 := norm_ne_zero_iff.mp
    ((norm_dirN (show p.2 ≠ 0 from hp.2)).trans_ne one_ne_zero)
  have hl := a.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hp.1)
  have hx := a.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds he)
  have hg : ContDiffAt ℝ ∞ (fun q : E × E => dirN q.2) p := hd.comp p contDiffAt_snd
  exact (hx.comp p hg).sub ((hl.comp p contDiffAt_fst).mul (contDiffAt_fst.inner ℝ hg))

private def embSnd : E →L[ℝ] E2 :=
  jointCombine.comp (ContinuousLinearMap.inr ℝ E E)

private lemma embSnd_le : ‖(embSnd (m := m))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖jn 0 x‖ ≤ 1 * ‖x‖
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_jn_sq]
  simp

private def wardChart (a : Angular m) (l ν z : E) : ℂ :=
  angularExtension (ward a) (jn l (z + ν))

private lemma wardChart_eq (a : Angular m) (l ν z : E) :
    wardChart a l ν z = angularExtension (ward a) (embSnd z + jn l ν) := by
  have h : jn l (z+ν) = embSnd z + jn l ν := by
    change jointCombine (l, z+ν) = jointCombine (0,z) + jointCombine (l,ν)
    rw [← map_add]
    simp
  rw [wardChart, h]

private theorem wardChart_bounds (a : Angular m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l ν : E, ContDiff ℝ ∞ (wardChart a l ν) ∧
      ∀ i ≤ m / 2 + 1 + 1, ∀ z, ‖iteratedFDeriv ℝ i (wardChart a l ν) z‖ ≤ M := by
  have hs := angularExtension_smooth (ward_smooth a)
  obtain ⟨M, hM, h⟩ := (hasCompactSupport_of_support_subset_closedBall
    (angularExtension_support (ward a))).exists_bound_iteratedFDeriv hs (m / 2 + 1 + 1)
  refine ⟨M, hM, fun l ν => ?_⟩
  have he : wardChart a l ν =
      fun z => angularExtension (ward a) (embSnd z + jn l ν) :=
    funext (wardChart_eq a l ν)
  rw [he]
  refine ⟨hs.comp (embSnd.contDiff.add contDiff_const), fun i hi z => ?_⟩
  have hF : ContDiff ℝ ∞ (fun y => angularExtension (ward a) (y + jn l ν)) :=
    hs.comp (contDiff_id.add contDiff_const)
  refine (norm_iteratedFDeriv_comp_clm_le hF embSnd z i).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) embSnd_le)).trans (h i hi _)

private lemma wardChart_zero (a : Angular m) {l : E} (hl : ‖l‖ = 1) (ν : E) :
    wardChart a l ν (l-ν) = 0 ∧ wardChart a l ν (-l-ν) = 0 := by
  have hi : ⟪l,l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl, one_pow]
  simp only [wardChart, sub_add_cancel, angularExtension, pr₁_jn, pr₂_jn, ward, dirN,
    norm_neg, hl, inv_one, one_smul, inner_neg_right, hi, a.odd]
  constructor <;> rw [Complex.ofReal_eq_zero] <;> ring

private lemma wardChart_vanish (a : Angular m) {δ : ℝ} (hδ : 0 < δ) {l ν : E}
    (hl : ‖l‖ = 1) (hnear : ‖l - ν‖ ≤ 4*δ ∨ ‖l + ν‖ ≤ 4*δ) :
    ∃ θ : E, ‖θ‖ ≤ capR * δ ∧ ∀ i < 1, iteratedFDeriv ℝ i (wardChart a l ν) θ = 0 := by
  have hle : 4*δ ≤ capR * δ := by unfold capR; linarith
  have h (θ : E) (hz : wardChart a l ν θ = 0) : ∀ i < 1,
      iteratedFDeriv ℝ i (wardChart a l ν) θ = 0 := by
    intro i hi
    rw [show i = 0 by omega, ← norm_eq_zero, norm_iteratedFDeriv_zero, hz, norm_zero]
  rcases hnear with h₁ | h₂
  · exact ⟨l - ν, h₁.trans hle, h _ (wardChart_zero a hl ν).1⟩
  · exact ⟨-l - ν, by rw [show -l - ν = -(l+ν) by abel, norm_neg]; exact h₂.trans hle,
      h _ (wardChart_zero a hl ν).2⟩

private lemma unitShell_near {z ν : E} (hν : ‖ν‖ = 1) (hz : ‖z‖ ≤ 3/100) :
    unitShell (z+ν) = 1 := by
  have hu : ‖z+ν‖ ≤ 103/100 := by linarith [norm_add_le z ν]
  have hl : 97/100 ≤ ‖z+ν‖ := by
    have he := norm_sub_le (z+ν) z
    rw [add_sub_cancel_left] at he
    linarith
  apply unitShellBump.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, abs_le]
  change -((1:ℝ)/4) ≤ ‖z+ν‖ ^ 2 - 1 ∧ ‖z+ν‖ ^ 2 - 1 ≤ 1/4
  constructor <;> nlinarith

private theorem gainCap_eq (a : Angular m) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    {s : Finset E} {l ν : E} (hl : ‖l‖ = 1) (hν : ‖ν‖ = 1)
    (hs : ∀ u, capProfR δ s ν u ≠ 0 → ‖u‖ ≤ 3) :
    gainCap a δ s l ν = fun ξ => wardChart a l ν (capChart ν ξ) * baseCap δ s ν ξ := by
  funext ξ
  by_cases hx : baseCap δ s ν ξ = 0
  · simp only [gainCap, hx, mul_zero]
  have hi : 0 < ⟪ξ,ν⟫ := by
    by_contra h
    exact hx (by simp only [baseCap, capSym, ite_eq_right h])
  have hp : capProfR δ s ν (δ⁻¹ • capChart ν ξ) ≠ 0 := fun h =>
    hx (by simp only [baseCap, capSym, ite_eq_left hi, capProf, h, Complex.ofReal_zero])
  have hz : ‖capChart ν ξ‖ ≤ 3/100 := by
    have h := hs _ hp
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le,
      inv_mul_le_iff₀ hδ] at h
    linarith
  have hdir : dirN (capChart ν ξ + ν) = dirN ξ := by
    rw [capChart, sub_add_cancel, dirN_smul (inv_pos.mpr hi)]
  simp only [gainCap, wardChart, angularExtension, pr₁_jn, pr₂_jn,
    unitShell_one hl, unitShell_near hν hz, one_mul, ward, hdir]

private lemma localized_mono {f χ : E → ℂ} {B C : ℝ} (h : LocalizedCap f χ B)
    (hle : B ≤ C) : LocalizedCap f χ C := by
  obtain ⟨δ, ν, ρ, hδ, hν, hρ, he⟩ := h.profile
  exact ⟨⟨δ, ν, ρ, hδ, hν, ⟨hρ.smooth, hρ.support,
    fun i hi z => (hρ.bound i hi z).trans hle⟩, he⟩, h.outer, h.one⟩

/-- The enlarged homogeneous multipliers localize both the partition
and the signed linear-subtraction term. The latter gains a power of the
aperture uniformly in both centres. -/
theorem gainCap_localized (a : Angular m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ C : ℝ} {s : Finset E} {H S F : E → L →L[ℂ] L},
      0 < δ → δ ≤ 1/100 → CollarCaps δ C s H S F → ∀ ν ∈ s,
      LocalizedCap (baseCap δ s ν) (sharpCap δ ν) B ∧ ∀ l ∈ s,
      (‖l - ν‖ ≤ 4 * δ ∨ ‖l + ν‖ ≤ 4 * δ) →
      LocalizedCap (gainCap a δ s l ν) (sharpCap δ ν) (B * δ) := by
  obtain ⟨Bp, hBp, hb⟩ := capProfR_bounds (m := m) (m+2)
  obtain ⟨M, _, h⟩ := wardChart_bounds a
  let B := max Bp (vanConst m * M * Bp)
  refine ⟨B, hBp.le.trans (le_max_left _ _), ?_⟩
  intro δ C s H S F hδ hd hc ν hν
  have hv := hc.net.1 ν hν
  obtain ⟨hsm, hs, hbd⟩ := hb hδ (by linarith) hc.net hc.cover hv
  have hprof := (capProfile_capProf hsm hs hbd).sharp
  have hsharp := (hc.enlarged ν hν).1
  have hone : ∀ ξ, capSym δ ν (capProf δ s ν) ξ ≠ 0 → sharpCap δ ν ξ = 1 := by
    intro ξ hξ
    have hξ' : ξ ≠ 0 := fun hz => hξ (by simp [hz, capSym])
    have hnear := hc.localized ν hν ξ hξ
    exact hsharp.one ξ hξ' (by linarith)
  have hlocal : LocalizedCap (baseCap δ s ν) (sharpCap δ ν) Bp :=
    ⟨⟨δ, ν, _, hδ, hv, hprof, rfl⟩, hsharp.slot, hone⟩
  refine ⟨localized_mono hlocal (le_max_left _ _), fun l hl hnear => ?_⟩
  obtain ⟨θ, hθ, hvan⟩ := wardChart_vanish a hδ (hc.net.1 l hl) hnear
  rw [gainCap_eq a hδ hd (hc.net.1 l hl) hv hs]
  refine localized_mono (localizedCap_vanishing hδ (by linarith) hv hprof
    hsharp.slot hone (h l ν).1 (Or.inl rfl) hθ hvan (h l ν).2) ?_
  rw [pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le

end VacuumTransport.FlatCubic
