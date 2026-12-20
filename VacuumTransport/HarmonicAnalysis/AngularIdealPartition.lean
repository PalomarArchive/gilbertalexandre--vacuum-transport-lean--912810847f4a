module

public import VacuumTransport.HarmonicAnalysis.AngularVariation
public import VacuumTransport.FidelityRepairs

/-!
# A smooth partition for the off-diagonal ideal

The complement of the signed collar on the product of spheres is closed.
The three regions carrying Lemma 31 cover this closed set since orthogonal
null covectors of unit Euclidean norm agree up to sign. A smooth partition
with topological supports inside the regions allows each local coefficient
to be extended by zero.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section
namespace VacuumTransport

open Microlocal

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Y" => (Cov m × Cov m)

namespace AngularIdeal

def covPair (p : E × E) := (toCov p.1, toCov p.2)

lemma covPair_smooth : ContDiff ℝ ∞ (covPair (m := m)) :=
  (contDiff_toCov.comp contDiff_fst).prodMk (contDiff_toCov.comp contDiff_snd)

omit [NeZero m] in
lemma dot_toCov (x : E) : toCov x ⬝ᵥ toCov x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  rfl

/-- Unit pairs outside an open signed collar. -/
def outside (m : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ δ ≤ ‖p.1 - p.2‖ ∧ δ ≤ ‖p.1 + p.2‖}

omit [NeZero m] in
lemma outside_closed (δ : ℝ) : IsClosed (outside m δ) :=
  (isClosed_eq continuous_fst.norm continuous_const).inter
    ((isClosed_eq continuous_snd.norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd).norm)))

/-- Smooth weights with closed supports in the three domains of Lemma 31. -/
theorem outside_partition (b : LorentzMetric m) (hdim : (m:ℝ) ≠ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (U : Fin 3 → Set Y) (χ : Fin 3 → E × E → ℝ),
      (∀ i, IsOpen (U i)) ∧ (∀ i, Nonempty (SmoothIdealCoeffs b 1 0 (U i))) ∧
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ covPair ⁻¹' U i) ∧
      ∀ p ∈ outside m δ, ∑ i, χ i p = 1 := by
  obtain ⟨h₁, h₂, h₃, hT₁, hT₂, hT₃, hcover⟩ := lemma31_geometric_coverage b hdim 1 0
  let U : Fin 3 → Set Y := ![region₁ b, region₂ b, region₃ b]
  have hu : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
  have ht : ∀ i, Nonempty (SmoothIdealCoeffs b 1 0 (U i)) := by
    intro i
    fin_cases i
    · exact hT₁
    · exact hT₂
    · exact hT₃
  have hcov : outside m δ ⊆ ⋃ i, covPair ⁻¹' U i := by
    rintro ⟨e,n⟩ ⟨he, hn, hm, hp⟩
    have he' : toCov e ⬝ᵥ toCov e = 1 := by rw [dot_toCov, he, one_pow]
    have hn' : toCov n ⬝ᵥ toCov n = 1 := by rw [dot_toCov, hn, one_pow]
    have hne : ¬ (qb_g b (toCov n) = 0 ∧ (toCov e = toCov n ∨ toCov e = -toCov n)) := by
      rintro ⟨_, h | h⟩
      · have heq : e = n := PiLp.ext fun i => congrFun h i
        exact (hδ.trans_le hm).ne (by simp [heq])
      · have heq : e = -n := PiLp.ext fun i => congrFun h i
        exact (hδ.trans_le hp).ne (by simp [heq])
    apply mem_iUnion.mpr
    rcases hcover _ _ he' hn' hne with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (E × E)) (outside_closed δ)
    (fun i => covPair ⁻¹' U i) (fun i => (hu i).preimage covPair_smooth.continuous) hcov
  exact ⟨U, fun i => p i, hu, ht, fun i => contMDiff_iff_contDiff.mp (p i).contMDiff,
    hp, fun z hz => by simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hz⟩

/-- Zero extension of a local function multiplied by an interior smooth weight. -/
def extend (U : Set Y) (χ : E × E → ℝ) (F : Y → ℝ) (p : E × E) : ℝ := by
  classical
  exact if covPair p ∈ U then χ p * F (covPair p) else 0

omit [NeZero m] in
lemma extend_eq {U : Set Y} {χ : E × E → ℝ} (hs : tsupport χ ⊆ covPair ⁻¹' U)
    (F : Y → ℝ) (p : E × E) : extend U χ F p = χ p * F (covPair p) := by
  by_cases h : covPair p ∈ U
  · simp only [extend, ite_eq_left h]
  have hz : χ p = 0 := by
    by_contra hn
    exact h (hs (subset_tsupport χ hn))
  simp only [extend, ite_eq_right h, hz, zero_mul]

lemma extend_smooth {U : Set Y} {χ : E × E → ℝ} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ covPair ⁻¹' U)
    {F : Y → ℝ} (hF : ContDiffOn ℝ ∞ F U) : ContDiff ℝ ∞ (extend U χ F) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p ∈ tsupport χ
  · have h' := hF.contDiffAt (hU.mem_nhds (hs h))
    rw [show extend U χ F = fun q => χ q * F (covPair q) from funext (extend_eq hs F)]
    exact hχ.contDiffAt.mul (h'.comp p covPair_smooth.contDiffAt)
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with q hq
    rw [extend_eq hs, hq, Pi.zero_apply, zero_mul]

/-- The weight for the complement of the signed collar in (M15). -/
def exteriorWeight {a : Cov m → ℝ} (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (δ : ℝ) : AngularFn m :=
  ⟨fun e n => (1 - collarCut δ e n) * sepWeight a (toCov e) (toCov n), by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have h₁ := ha.contDiffAt (isOpen_ne.mem_nhds (toCov_ne (show p.1 ≠ 0 from hp.1)))
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ a) (toCov p.2) :=
      (ha.contDiffAt (isOpen_ne.mem_nhds (toCov_ne (show p.2 ≠ 0 from hp.2)))).fderiv_right
        (by simp)
    have he : ContDiffAt ℝ ∞ (fun q : E × E => toCov q.1) p :=
      (contDiff_toCov.comp contDiff_fst).contDiffAt
    have hn : ContDiffAt ℝ ∞ (fun q : E × E => toCov q.2) p :=
      (contDiff_toCov.comp contDiff_snd).contDiffAt
    exact (contDiffAt_const.sub (angular_cut_smooth δ).contDiffAt).mul
      ((h₁.comp p he).sub ((h₂.comp p hn).clm_apply he))⟩

lemma exteriorWeight_zero {a : Cov m → ℝ} (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hout : (e,n) ∉ outside m δ) : (exteriorWeight ha δ).val e n = 0 := by
  have hnear : ‖e - n‖ ≤ δ ∨ ‖e + n‖ ≤ δ := by
    by_contra! h
    exact hout ⟨he, hn, h.1.le, h.2.le⟩
  simp only [exteriorWeight, collarCut_eq_one hδ hd he hnear, sub_self, zero_mul]

end AngularIdeal

end VacuumTransport
