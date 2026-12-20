module

public import VacuumTransport.HarmonicAnalysis.M15Witness

/-!
# A nonzero active cap pair on the homogeneous partition

For the Minkowski transverse-traceless test, every admissible net
has an active pair with nonzero signed Fourier integral. All three
enlarged-cap projections are nonzero on the very same normalized
compact real inputs as for the full collar.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace
  ComplexConjugate

noncomputable section
namespace VacuumTransport

open Microlocal

open FlatCubic Microlocal.VacuumSequence

namespace CollarWitness

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => 𝓢(E, ℂ)

local notation "L" => L3Field 4

abbrev channels := bands (show 3 ≤ 4 by decide)

/-- The actual separated symbol for a single cap pair. -/
def piece (δ : ℝ) (s : Finset E) (K : ℤ) (p : E × E) :=
  sepSym bumpC band K (collarPiece δ s test.val p.1 p.2)

/-- A resolution retaining every summand and its projected bound. -/
theorem resolve :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ C : ℝ} {s : Finset E} {H P Q : E → L →L[ℂ] L},
      0 < δ → δ ≤ 1/100 → CollarCaps δ C s H P Q →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ →
        ∃ T : E × E → L3Tri 4, channels.action K (test.collar δ) = ∑ p ∈ activePairs δ s, T p ∧
          ∀ p ∈ activePairs δ s, (∃ A, TriSymbol (piece δ s K p) A) ∧
            RealizesTri (piece δ s K p) (T p) ∧
            ∀ f g h : L, ‖T p f g h‖ ≤ B * δ * ‖P p.1 f‖ * ‖P p.2 g‖ * ‖Q p.2 h‖ := by
  obtain ⟨M,hM,hm⟩ := (psiAngular_bounds minkowskiMetric (onCov_smooth cubic)
    (onCov_hom cubic) (onCov_odd cubic) 1 ETT ETT).2
  obtain ⟨R,hR,hr⟩ := collarPiece_seminorm test.smooth hM hm
  obtain ⟨D,hD,hd⟩ := sep_caploc_trilinear channels.dim channels.lowCS channels.bandCS
    channels.lowSupport channels.bandSupport
  refine ⟨D * R, by positivity, fun {δ C s H P Q} hδ hδ' hc K hK => ?_⟩
  have h (p : E × E) (hp : p ∈ activePairs δ s) :
      ∃ T : L3Tri 4, (∃ A, TriSymbol (piece δ s K p) A) ∧
        RealizesTri (piece δ s K p) T ∧
        ∀ f g h : L, ‖T f g h‖ ≤ D * R * δ * ‖P p.1 f‖ * ‖P p.2 g‖ * ‖Q p.2 h‖ := by
    obtain ⟨hν,hη⟩ := Finset.mem_product.mp (activePairs_subset δ s hp)
    have hu := hc.net.1 _ hν
    have hv := hc.net.1 _ hη
    have hΦ := hr hδ hδ' hc.net hc.cover hc.localized _ hν _ hη
    obtain ⟨A,hA⟩ := sep_caploc_triSymbol channels.dim channels.lowCS channels.bandCS
      channels.bandSupport K hδ hu hv hΦ
    have hb := hd K δ hK hδ' _ _ hu hv _ _ hΦ _ _ _
      (hc.enlarged _ hν).1 (hc.enlarged _ hη).1 (hc.enlarged _ hη).2
    rw [← mul_assoc D R δ] at hb
    obtain ⟨T,hT⟩ := exists_localized_trilinear_completion hA (hc.sharp.1 _ hν)
      (hc.sharp.1 _ hη) (hc.flat.1 _ hη) (by positivity : 0 ≤ D * R * δ) hb
    exact ⟨T, ⟨A,hA⟩, hT⟩
  choose! T hT using h
  refine ⟨T, (channels.realizes K (test.collar δ)).unique ?_, hT⟩
  let Φ := fun p : E × E => collarPiece δ s test.val p.1 p.2
  have he : collarTest δ test.val = fun ξ η => ∑ p ∈ activePairs δ s, Φ p ξ η :=
    funext fun ξ => funext (collarTest_eq_sum hδ test.val hc.localized hc.partition ξ)
  rw [SepBands.symbol, angularTest_collar, he, sepSym_finset_sum]
  exact RealizesTri.sum (φ := piece δ s K) (fun p hp => (hT p hp).2.1)

/-- The whole collar and a single active cap pair both respond to the same
three compact, real packets. The Fourier integral is absolutely convergent. -/
def DetectsPair (δ : ℝ) (s : Finset E) (K : ℤ) (P Q : E → L →L[ℂ] L) : Prop :=
  ∃ u v w : S, RealPacket u ∧ RealPacket v ∧ RealPacket w ∧
    (Complex.I * channels.action K (test.collar δ) (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re ≠ 0 ∧
    ∃ p ∈ activePairs δ s,
      P p.1 (LambdaL3 u) ≠ 0 ∧ P p.2 (LambdaL3 v) ≠ 0 ∧ Q p.2 (LambdaL3 w) ≠ 0 ∧
      Integrable (fun z : E × E => piece δ s K p z.1 z.2 * lamDensity u z.1 *
        lamDensity v z.2 * lamDensity w (third z)) ∧
      (Complex.I * act (piece δ s K p) u v w).re ≠ 0

theorem detects_pair {δ C : ℝ} {s : Finset E} {H P Q : E → L →L[ℂ] L}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hc : CollarCaps δ C s H P Q)
    {K : ℤ} (hK : (2 : ℝ) ^ (3 - K) ≤ δ) : DetectsPair δ s K P Q := by
  obtain ⟨B,_,hb⟩ := resolve
  obtain ⟨T,he,ht⟩ := hb hδ hd hc K hK
  obtain ⟨_,u,v,w,hu,hv,hw,_,hn⟩ := detects hδ hd K
  refine ⟨u,v,w,hu,hv,hw,hn,?_⟩
  have h : ∃ p ∈ activePairs δ s,
      (Complex.I * T p (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re ≠ 0 := by
    by_contra! hz
    apply hn
    change (Complex.I * channels.action K (test.collar δ)
      (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re = 0
    rw [he]
    simp only [sum_apply, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_eq_zero hz
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨⟨A,hA⟩,hT,hb'⟩ := ht p hp
  obtain ⟨hi,heq⟩ := hT.apply_LambdaL3 hA u v w
  have hpos : 0 < B * δ * ‖P p.1 (LambdaL3 u)‖ * ‖P p.2 (LambdaL3 v)‖ * ‖Q p.2 (LambdaL3 w)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (fun he => hp' (by rw [he]; simp))) (hb' _ _ _)
  refine ⟨p,hp, ?_, ?_, ?_, hi, ?_⟩
  · intro h0; simp [h0] at hpos
  · intro h0; simp [h0] at hpos
  · intro h0; simp [h0] at hpos
  · rw [heq] at hp'
    exact hp'

/-- Nonvanishing on the simultaneous families constructed from Proposition 19. -/
theorem homogeneous_detection :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 →
      ∃ s : Finset E, ∃ H P Q, CollarCaps δ (C * δ ^ (-1/2 : ℝ)) s H P Q ∧
        ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ → DetectsPair δ s K P Q := by
  obtain ⟨C,hC,h⟩ := exists_homogeneous_collar_caps (show 1 ≤ 4 by decide)
    (q := 8) (by norm_num)
  refine ⟨C,hC,fun δ hδ hd => ?_⟩
  obtain ⟨s,H,P,Q,hc⟩ := h δ hδ hd
  refine ⟨s,H,P,Q,?_,fun _ hK => detects_pair hδ hd hc hK⟩
  convert hc using 3
  norm_num

end CollarWitness
end VacuumTransport
