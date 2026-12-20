module

public import VacuumTransport.HarmonicAnalysis.M10Bands
public import VacuumTransport.HarmonicAnalysis.ComparableSummation

/-!
# Homogeneous amplitudes give comparable symbols

The cyclic remainder suppresses every frequency axis, including the
third one. Shrinking a nonzero pair dyadically into a fixed compact annulus
gives each Cartesian derivative bound required for summed trilinear control.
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

local notation "Ax" => (Fin m ⊕ Fin m)

lemma dyadic_reduction {p : E × E} (hp : p ≠ 0) :
    ∃ j : ℤ, 1 ≤ ‖(2 : ℝ) ^ j • p‖ ∧ ‖(2 : ℝ) ^ j • p‖ ≤ 2 := by
  obtain ⟨j, hlo, hhi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hp) one_lt_two
  refine ⟨-j, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg,
    le_inv_mul_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
  rw [zpow_add₀ two_ne_zero, zpow_one] at hhi
  exact ⟨hlo,hhi.le⟩

/-- Smoothness away from zero yields uniform bounds for derivatives on a
fixed compact annulus, including the axes of both frequency variables. -/
lemma annular_bound {f : E × E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ N, ∀ p, 1 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      ‖iteratedFDeriv ℝ i f p‖ ≤ C := by
  let S : Set (E × E) := closedBall 0 2 ∩ {p | 1 ≤ ‖p‖}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have ht : S ⊆ {0}ᶜ := by
    intro p hp h
    have := hp.2
    change (1 : ℝ) ≤ ‖p‖ at this
    change p = 0 at h
    norm_num [h] at this
  have h (i : Fin (N+1)) : ∃ c : ℝ, ∀ p ∈ S, ‖iteratedFDeriv ℝ i.val f p‖ ≤ c :=
    hs.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hf isOpen_compl_singleton (by simp)).mono ht)
  choose c hc using h
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  refine ⟨max 0 C, le_max_left _ _, fun i hi p hp hp' => ?_⟩
  let j : Fin (N+1) := ⟨i,by omega⟩
  exact (hc j p ⟨mem_closedBall_zero_iff.mpr hp',hp⟩).trans
    ((hC (mem_range_self j)).trans (le_max_right _ _))

lemma homogeneous_D {f : E × E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    {r : ℝ} (hr : 0 < r) (he : ∀ p, f (r • p) = f p) (i : ℕ) {p : E × E} (hp : p ≠ 0)
    (x : Fin i → E × E) :
    ‖iteratedFDeriv ℝ i f p x‖ = r ^ i * ‖iteratedFDeriv ℝ i f (r • p) x‖ := by
  let T : (E × E) →L[ℝ] (E × E) := r • ContinuousLinearMap.id ℝ _
  have hu : IsOpen ({0}ᶜ : Set (E × E)) := isOpen_compl_singleton
  have hv := hu.preimage T.continuous
  have hmem : T p ∈ ({0}ᶜ : Set (E × E)) := smul_ne_zero hr.ne' hp
  have h := T.iteratedFDerivWithin_comp_right hf hu.uniqueDiffOn hv.uniqueDiffOn hmem
    (i := i) (by simp)
  rw [iteratedFDerivWithin_of_isOpen i hv (show p ∈ _ from hmem),
    iteratedFDerivWithin_of_isOpen i hu hmem, show f ∘ T = f from funext he] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change ‖iteratedFDeriv ℝ i f (r • p) (fun j => r • x j)‖ = _
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => r) x, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma mixAxis_unit (a : Ax) : ‖mixAxis a‖ = 1 := by
  cases a <;> simp [mixAxis, Prod.norm_def]

lemma mixWeight_le (p : E × E) (a : Ax) : 0 ≤ mixWeight p.1 p.2 a ∧
    mixWeight p.1 p.2 a ≤ ‖p‖ := by
  cases a <;> simp [mixWeight, Prod.norm_def]


theorem dyadic_mixed {σ : E → E → ℂ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry σ) {0}ᶜ)
    (hdy : ∀ j : ℤ, ∀ p : E × E, σ ((2 : ℝ) ^ j • p.1) ((2 : ℝ) ^ j • p.2) = σ p.1 p.2)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ MixedSymbolBounds σ N C := by
  obtain ⟨B,hB,hb⟩ := annular_bound hf N
  refine ⟨2 ^ N * B, by positivity, fun i hi ξ η hξ _ α => ?_⟩
  let p := (ξ,η)
  have hp : p ≠ 0 := fun h => hξ (congrArg Prod.fst h)
  obtain ⟨j,hlo,hhi⟩ := dyadic_reduction hp
  let r := (2 : ℝ) ^ j
  have hr : 0 < r := by unfold r; positivity
  let x : Fin i → E × E := fun a => mixAxis (α a)
  have h₁ := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun a _ => (mixWeight_le p (α a)).1) (fun a _ => (mixWeight_le p (α a)).2)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h₁
  have h₂ := (iteratedFDeriv ℝ i (Function.uncurry σ) (r • p)).le_opNorm x
  simp only [x, mixAxis_unit, Finset.prod_const_one, mul_one] at h₂
  have h₃ := h₂.trans (hb i hi _ hlo hhi)
  rw [homogeneous_D hf hr (hdy j) i hp x, ← mul_assoc]
  refine mul_le_mul ?_ h₃ (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ r ^ i)).trans ?_
  rw [← mul_pow, mul_comm, ← Real.norm_of_nonneg hr.le, ← norm_smul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hhi i).trans (pow_le_pow_right₀ one_le_two hi)


/-- Homogeneous amplitudes on the open part of the conservation plane.
No value on a frequency axis is used. -/
structure PlaneSymbol (σ : E × E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ σ regularPlane
  scale : ∀ r : ℝ, 0 < r → ∀ p ∈ regularPlane, σ (r • p) = σ p

open Classical in
def cut (K : ℤ) (σ : E × E → ℂ) (ξ η : E) : ℂ :=
  if (ξ,η) ∈ regularPlane then rest K ξ η (third (ξ,η)) * σ (ξ,η) else 0

lemma cut_regular {K : ℤ} {σ : E × E → ℂ} {p : E × E}
    (h : cut K σ p.1 p.2 ≠ 0) :
    p ∈ regularPlane ∧ rest K p.1 p.2 (third p) ≠ 0 := by
  by_cases hp : p ∈ regularPlane
  · rw [cut,Prod.mk.eta,ite_eq_left hp] at h
    exact ⟨hp,left_ne_zero_of_mul h⟩
  exact (h (by rw [cut, Prod.mk.eta, ite_eq_right hp])).elim

lemma cut_regular' {K : ℤ} {σ : E × E → ℂ} {ξ η : E}
    (h : cut K σ ξ η ≠ 0) :
    (ξ,η) ∈ regularPlane ∧ rest K ξ η (third (ξ,η)) ≠ 0 :=
  cut_regular (p := (ξ,η)) h

lemma PlaneSymbol.cut_smooth {σ : E × E → ℂ} (h : PlaneSymbol σ)
    {K : ℤ} (hK : 8 ≤ K) :
    ContDiffOn ℝ ∞ (Function.uncurry (cut K σ)) {0}ᶜ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hr : p ∈ regularPlane
  · have hm := regularPlane_open.mem_nhds hr
    refine (((rest_smooth K).mul h.smooth).contDiffAt hm).congr_of_eventuallyEq ?_
    filter_upwards [hm] with q hq
    change cut K σ q.1 q.2 = _
    rw [cut, Prod.mk.eta, ite_eq_left hq]
  have h' : p ∉ ratioRegion K := fun h₀ => hr (ratioRegion_regular hp h₀)
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [(ratioRegion_closed K).isOpen_compl.mem_nhds h'] with q hq
  by_contra hq'
  exact hq (rest_ratios hK (cut_regular (p := q) hq').2)

lemma PlaneSymbol.cut_dyadic {σ : E × E → ℂ} (h : PlaneSymbol σ)
    (K j : ℤ) (p : E × E) :
    cut K σ ((2 : ℝ) ^ j • p.1) ((2 : ℝ) ^ j • p.2) = cut K σ p.1 p.2 := by
  let r := (2 : ℝ) ^ j
  have hr : 0 < r := by unfold r; positivity
  rw [cut, cut, Prod.mk.eta, show (r • p.1, r • p.2) = r • p from rfl]
  by_cases h' : p ∈ regularPlane
  · rw [ite_eq_left ((regularPlane_smul hr).mpr h'), ite_eq_left h', third_dil,
      h.scale r hr p h', rest_dyadic]
  rw [ite_eq_right (mt (regularPlane_smul hr).mp h'), ite_eq_right h']

lemma ratioRegion_support {K : ℤ} (hK : 8 ≤ K) {p : E × E}
    (h : p ∈ ratioRegion K) :
    ‖p.1‖ ≤ 2 ^ (2*K+2).toNat * ‖p.2‖ ∧ ‖p.2‖ ≤ 2 ^ (2*K+2).toNat * ‖p.1‖ := by
  obtain ⟨ha,hb,hc⟩ := h
  have he : (2 : ℝ) ^ (2*K+2).toNat = 2 ^ (K+1) * 2 ^ (K+1) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
    congr 1; omega
  rw [he]
  refine ⟨?_,ha.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · rw [mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  · exact le_mul_of_one_le_left (by positivity) (one_le_zpow₀ one_le_two (by omega))

lemma cut_support {σ : E × E → ℂ} {K : ℤ} (hK : 8 ≤ K) {ξ η : E}
    (h : cut K σ ξ η ≠ 0) :
    ξ ≠ 0 ∧ η ≠ 0 ∧ ‖ξ‖ ≤ 2 ^ (2*K+2).toNat * ‖η‖ ∧ ‖η‖ ≤ 2 ^ (2*K+2).toNat * ‖ξ‖ := by
  obtain ⟨h₁,h₂⟩ := cut_regular' h
  exact ⟨h₁.1, h₁.2.1, ratioRegion_support (p := (ξ,η)) hK (rest_ratios hK h₂)⟩

/-- A smooth homogeneous amplitude multiplied by the comparable remainder
satisfies all hypotheses of the summed comparable trilinear estimate. -/
theorem PlaneSymbol.comparable {σ : E × E → ℂ} (h : PlaneSymbol σ)
    {K : ℤ} (hK : 8 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ComparableSymbol (cut K σ) (2*K+2).toNat A := by
  obtain ⟨A,hA,ha⟩ := dyadic_mixed (h.cut_smooth hK) (h.cut_dyadic K) (triOrder m)
  exact ⟨A,hA, ((h.cut_smooth hK).of_le (by simp)).mono (fun _ hp h => hp.1 (congrArg Prod.fst h)),
    fun _ _ h' => cut_support hK h', ha⟩

end FlatCubic

end VacuumTransport
end
