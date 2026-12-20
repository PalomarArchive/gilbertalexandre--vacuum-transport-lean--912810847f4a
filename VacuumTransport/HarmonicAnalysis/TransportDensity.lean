module

public import VacuumTransport.HarmonicAnalysis.TransportParity
public import VacuumTransport.HarmonicAnalysis.TransportExchange

/-!
# From separated tests to the full transport identity

Spatially translated smooth cutoffs and the frozen angular symbols give
separated probes. Pairing against every sufficiently small cutoff forces
the continuous spatial average to vanish at zero. Direction reversal
then removes the parity restriction using evenness of the measure.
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

namespace Microlocal
open VacuumSequence


namespace TransportSymbolOn

/-- A continuous value at the centre is determined by its averages
against smooth test functions supported in any fixed small ball. -/
lemma value_zero {J : Rm m → ℝ} (hc : ContinuousAt J 0) {r : ℝ} (hr : 0 < r)
    (hz : ∀ φ : Cut m, tsupport φ.fn ⊆ closedBall 0 r →
      Integrable (fun t => φ t * J t) ∧ (∫ t, φ t * J t) = 0) : J 0 = 0 := by
  by_contra h
  let c := J 0 * J 0 / 2
  have hc' : 0 < c := half_pos (mul_self_pos.mpr h)
  have hnear : ∀ᶠ t in 𝓝 (0 : Rm m), c < J t * J 0 :=
    (hc.mul_const (J 0)).eventually (lt_mem_nhds (half_lt_self (mul_self_pos.mpr h)))
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let R := min d r
  have hR : 0 < R := lt_min hd hr
  let u : ContDiffBump (0 : Rm m) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let φ : Cut m := ⟨u,u.contDiff,u.hasCompactSupport⟩
  have hφ : tsupport φ.fn ⊆ closedBall 0 r := by
    change tsupport u ⊆ _
    rw [u.tsupport_eq]
    exact closedBall_subset_closedBall (min_le_right d r)
  obtain ⟨hi,hz'⟩ := hz φ hφ
  have hbound (x : Rm m) : φ x * c ≤ φ x * J x * J 0 := by
    rw [mul_assoc]
    rcases eq_or_ne (φ x) 0 with hx | hx
    · simp [hx]
    have hu : x ∈ Function.support u := hx
    rw [u.support_eq] at hu
    have hx' : c < J x * J 0 := hsub (ball_subset_ball (min_le_left d r) hu)
    exact mul_le_mul_of_nonneg_left hx'.le u.nonneg
  have hmono := integral_mono ((φ.smooth.continuous.integrable_of_hasCompactSupport
    φ.compact).mul_const c) (hi.mul_const (J 0)) hbound
  rw [integral_mul_const, integral_mul_const, hz', zero_mul] at hmono
  exact (mul_pos (u.integral_pos (μ := volume)) hc').not_ge hmono

def shiftedCut (φ : Cut m) (y : Rm m) : Cut m where
  fn x := φ (x-y)
  smooth := φ.smooth.comp (contDiff_id.sub contDiff_const)
  compact := φ.compact.comp_homeomorph (Homeomorph.subRight y)

lemma shiftedCut_support {φ : Cut m} {r : ℝ} (hφ : tsupport φ.fn ⊆ closedBall 0 r)
    {K : Set (Rm m)} {y : Rm m} (hy : y ∈ K) :
    tsupport (shiftedCut φ y).fn ⊆ cthickening r K := by
  intro x hx
  have hx' : x-y ∈ tsupport φ.fn :=
    tsupport_comp_subset_preimage (f := fun x => x-y) φ.fn (by fun_prop) hx
  refine Metric.mem_cthickening_of_dist_le x y r K hy ?_
  rw [dist_eq_norm]
  exact mem_closedBall_zero_iff.mp (hφ hx')

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

def angularAt (ha : TransportSymbolOn U a) (hodd : ∀ x ξ, a (x,-ξ) = -a (x,ξ))
    (y : Rm m) : Angular m where
  fn ξ := a (y,ξ)
  smooth := ha.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => hx)
  hom t ht ξ := ha.homog y ξ t ht
  odd := hodd y

variable [NeZero m] {g : Rm m → LorentzMetric m} {μ : Measure (Xs m)}

lemma tensor_vanish (ha : TransportSymbolOn U a)
    (hodd : ∀ x ξ, a (x,-ξ) = -a (x,ξ)) (hsep : SeparatedTransport g μ U)
    {K : Set (Rm m)} (hzero : ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0)
    {r : ℝ} (hr : cthickening r K ⊆ U) {φ : Cut m}
    (hφ : tsupport φ.fn ⊆ closedBall 0 r) (y : Rm m) :
    (∫ z, exactBracket g (tensor φ a y) z ∂μ) = 0 := by
  by_cases hy : y ∈ K
  · exact hsep (shiftedCut φ y) ((shiftedCut_support hφ hy).trans hr) (ha.angularAt hodd y)
  have hz : tensor φ a y = fun _ => 0 := by
    funext p
    rw [tensor, hzero _ hy, mul_zero]
  simp [hz, exactBracket_apply]

variable [IsLocallyFiniteMeasure μ]

/-- Remove separability for odd degree-one symbols directly by convolution
in the spatial variables. The open set enters through a positive margin
between the compact support and the complement. -/
theorem odd_transport (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j)
    (hU : IsOpen U) (hsep : SeparatedTransport g μ U)
    (hodd : ∀ x ξ, a (x,-ξ) = -a (x,ξ)) :
    (∫ z, exactBracket g a z ∂μ) = 0 := by
  obtain ⟨K,hK,hku,hzero⟩ := ha.compact_x
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open hU hku
  rw [← shiftedBracket_zero]
  refine value_zero (ha.shifted_continuousAt hinv hg) hr (fun φ hφ => ?_)
  refine ⟨ha.shifted_product_integrable hinv hg φ,?_⟩
  rw [← ha.exchange hinv hg φ]
  simp_rw [ha.tensor_vanish hodd hsep hzero hsub hφ]
  exact integral_zero _ _

end TransportSymbolOn

/-- The transport law for every spatially compact degree-one symbol,
with no parity or product assumption on the test. -/
theorem transport_of_separated [NeZero m] {μ : Measure (Xs m)} [IsLocallyFiniteMeasure μ]
    {g : Rm m → LorentzMetric m} (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j)
    {U : Set (Rm m)} (hU : IsOpen U) (heven : μ.map reverseDirection = μ)
    (hsep : SeparatedTransport g μ U)
    {a : Rm m × Rm m → ℝ} (ha : TransportSymbolOn U a) :
    Integrable (exactBracket g a) μ ∧ (∫ z, exactBracket g a z ∂μ) = 0 := by
  have hi := ha.integrable_bracket hinv hg μ
  have h := ha.antisym_symbol.odd_transport hinv hg hU hsep (TransportSymbolOn.antisym_odd a)
  rw [ha.integral_antisym heven hi] at h
  exact ⟨hi,(mul_eq_zero.mp h).resolve_left two_ne_zero⟩

end Microlocal

end VacuumTransport
end
