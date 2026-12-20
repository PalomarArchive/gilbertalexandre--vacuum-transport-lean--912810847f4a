module

public import VacuumTransport.HarmonicAnalysis.M10Ward
public import VacuumTransport.HarmonicAnalysis.M10Separated

/-!
# Cancellation on the nonaligned sectors

Exact Lorentzian geometry separates every nonaligned sector from simultaneous
characteristic frequencies. The sum of wave squares can therefore be divided
out smoothly on its support. The finite cap partition splits the full
comparable contraction without any convergence assumption on its pieces.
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

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

open Principal

local notation "Triple" => (E × E × E)

variable [NeZero m] (b : LorentzMetric m) (a : Angular m)

/-- Division by the sum of wave squares is used only on the support of a
smooth cutoff contained in the noncharacteristic region. -/
def farAmplitude (φ : E × E → ℂ) (p : E × E) : ℂ :=
  φ p * ((testSum a p / (mass p * Qsum b p) : ℝ) : ℂ)

lemma far_degree {φ : E × E → ℂ} (hφ : PlaneSymbol φ)
    (hQ : ∀ p ∈ regularPlane, p ∈ tsupport φ → Qsum b p ≠ 0) :
    InverseDegree 6 (farAmplitude b a φ) where
  smooth := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    by_cases h : p ∈ tsupport φ
    · have hr := regularPlane_open.mem_nhds hp
      have hn := mul_ne_zero (mass_ne_zero hp) (hQ p hp h)
      have hd := (mass_smooth.contDiffAt hr).mul (Qsum_smooth b).contDiffAt
      have hu := ((testSum_smooth a).contDiffAt hr).div hd hn
      exact (hφ.smooth.contDiffAt hr).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p hu)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with q hq
    rw [farAmplitude, show φ q = 0 from hq, zero_mul]
  dil r hr p hp := by
    have he : (r * testSum a p / (r ^ 3 * mass p * (r ^ 4 * Qsum b p))) * r ^ 6 =
        testSum a p / (mass p * Qsum b p) := by
      rw [div_mul_eq_mul_div, show r * testSum a p * r ^ 6 = r ^ 7 * testSum a p by ring,
        show r ^ 3 * mass p * (r ^ 4 * Qsum b p) = r ^ 7 * (mass p * Qsum b p) by ring,
        mul_div_mul_left _ _ (by positivity : r ^ 7 ≠ 0)]
    rw [farAmplitude,farAmplitude,hφ.scale r hr p hp, testSum_dil a hr, mass_dil hr,
      Qsum_smul, mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, he]

def sector (K : ℤ) (φ : E × E → ℂ) : TriFamily m :=
  fun A B C ξ η => regular b a A B C K ξ η * φ (ξ,η)

lemma sector_eq (K : ℤ) {φ : E × E → ℂ}
    (hQ : ∀ p ∈ regularPlane, p ∈ tsupport φ → Qsum b p ≠ 0) :
    sector b a K φ = weighted b K (fun q => farAmplitude b a φ q * (Qsum b q : ℂ)) := by
  funext A B C ξ η
  let p := (ξ,η)
  rw [sector, regular, weighted, cut, cut]
  by_cases hp : p ∈ regularPlane
  · rw [ite_eq_left hp,ite_eq_left hp]
    change rest K ξ η (third p) * m14 b a A B C p.1 p.2 * φ p =
      rest K ξ η (third p) * (farAmplitude b a φ p * (Qsum b p : ℂ) *
        (vertex b A B C p.1 p.2 (third p) : ℂ))
    rw [farAmplitude,m14_eq]
    rcases eq_or_ne (φ p) 0 with hz | hz
    · rw [hz, mul_zero, zero_mul, zero_mul, zero_mul, mul_zero]
    have h := hQ p hp (subset_tsupport _ hz)
    rw [mul_assoc (φ p), ← Complex.ofReal_mul, ← div_div,
      div_mul_cancel₀ _ h]
    push_cast
    ring
  rw [ite_eq_right hp,ite_eq_right hp,zero_mul]

def capSector (K : ℤ) (δ : ℝ) (s : Finset E) (t : Triple) : TriFamily m :=
  sector b a K (Function.uncurry (capTriple δ s t))

lemma capSector_apply (K : ℤ) (δ : ℝ) (s : Finset E) (t : Triple)
    (A B C : FI m) (ξ η : E) :
    capSector b a K δ s t A B C ξ η =
      regular b a A B C K ξ η * capTriple δ s t ξ η := rfl

open Classical in
def farTriples (δ : ℝ) (s : Finset E) := (s ×ˢ s ×ˢ s) \ nearTriples δ s

omit [NeZero m] in
lemma mem_farTriples {δ : ℝ} {s : Finset E} {t : Triple} :
    t ∈ farTriples δ s ↔ t ∈ s ×ˢ s ×ˢ s ∧ t ∉ nearTriples δ s := by
  classical
  exact Finset.mem_sdiff

/-- On a nonaligned triple, division by the sum of characteristic squares
is smooth on a neighbourhood of the whole amplitude support. -/
theorem far_vanish (hm : (m : ℝ) ≠ 2)
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K)
    {δ R : ℝ} {s : Finset E} {M U V : E → L →L[ℂ] L}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hc : CollarCaps δ R s M U V) :
    Vanishes w (∑ t ∈ farTriples δ s, capSector b a K δ s t) := by
  refine Vanishes.sum fun t ht => ?_
  obtain ⟨ht,hfar⟩ := mem_farTriples.mp ht
  have hφ : PlaneSymbol (Function.uncurry (capTriple δ s t)) :=
    ⟨capTriple_smooth hδ hd hc ht, fun r hr _ _ => capTriple_smul δ s t r hr _ _⟩
  have hQ := fun p hp => far_Qsum b hδ hd hc ht hfar (p := p) hp
  rw [capSector,sector_eq b a K hQ]
  exact weighted_Qsum_vanish b hm H hK (far_degree b a hφ hQ)

def regularFamily (K : ℤ) : TriFamily m := fun A B C => regular b a A B C K

lemma regular_bounded {K : ℤ} (hK : 8 ≤ K) : BoundedFamily (regularFamily b a K) :=
  fun A B C => (cut_action (m14_plane b a A B C) hK).1

lemma capSector_bounded {K : ℤ} (hK : 8 ≤ K)
    {δ R : ℝ} {s : Finset E} {M U V : E → L →L[ℂ] L}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hc : CollarCaps δ R s M U V)
    {t : Triple} (ht : t ∈ s ×ˢ s ×ˢ s) : BoundedFamily (capSector b a K δ s t) := by
  obtain ⟨_,_,h⟩ := gainCap_localized a
  have hh := fun ν hν => (h hδ hd hc ν hν).1.slot
  simp only [Finset.mem_product] at ht
  exact fun A B C => (regular_bounded b a hK A B C).mul
    (BoundedTri.factors (hh _ ht.1) (hh _ ht.2.1) (hh _ ht.2.2))

lemma capSector_partition (K : ℤ)
    {δ R : ℝ} {s : Finset E} {M U V : E → L →L[ℂ] L}
    (hc : CollarCaps δ R s M U V) :
    regularFamily b a K = ∑ t ∈ s ×ˢ s ×ˢ s, capSector b a K δ s t := by
  funext A B C ξ η
  simp only [regularFamily, Finset.sum_apply,capSector_apply,← Finset.mul_sum]
  rcases eq_or_ne (regular b a A B C K ξ η) 0 with h | h
  · rw [h,zero_mul]
  obtain ⟨hξ,hη,hζ⟩ := (cut_regular' h).1
  rw [Finset.sum_product]
  simp only [Finset.sum_product, capTriple, triFactors, baseCap,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hc.partition ξ hξ, hc.partition η hη, hc.partition (-(ξ+η)) hζ]
  simp

omit [NeZero m] in
lemma near_subset (δ : ℝ) (s : Finset E) : nearTriples δ s ⊆ s ×ˢ s ×ˢ s :=
  Finset.filter_subset _ _

lemma regular_split (K : ℤ)
    {δ R : ℝ} {s : Finset E} {M U V : E → L →L[ℂ] L}
    (hc : CollarCaps δ R s M U V) :
    regularFamily b a K =
      (∑ t ∈ farTriples δ s, capSector b a K δ s t) +
      (∑ t ∈ nearTriples δ s, capSector b a K δ s t) := by
  classical
  rw [capSector_partition b a K hc]
  exact (Finset.sum_sdiff (near_subset δ s)).symm

end FlatCubic

end VacuumTransport
end
