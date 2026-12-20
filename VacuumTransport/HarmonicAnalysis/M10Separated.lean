module

public import VacuumTransport.HarmonicAnalysis.M10Radial

/-!
# Separation of the normalized cubic

The high square in the conic weight and the two different high cutoffs
in the angular pairing are compared inside one smooth family. The error
vanishes at ratio zero, so the entire dyadic sum costs at most `C 2⁻ᴷ`.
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

local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

open Mixed
variable [NeZero m] (b : LorentzMetric m) (a : Angular m) (A B C : FI m)

/-- High-band error. The two cutoffs on the separated main term are
both kept, including the high slot translated by the low frequency. -/
def piece (k : ℤ) (ξ η : E) : ℂ :=
  band ((2 : ℝ) ^ (-k) • η) *
    (band ((2 : ℝ) ^ (-k) • η) * m14 b a A B C ξ η -
      band ((2 : ℝ) ^ (-k) • third (ξ,η)) * angularTest (leadingTest b a A B C).val ξ η)

lemma piece_zero (k : ℤ) (η : E) : piece b a A B C k 0 η = 0 := by
  have hz := m14_zero b a A B C (p := (0,η)) (fun h => h.1 rfl)
  simp only at hz
  simp [piece, hz, angularTest]

def errBand (t : ℝ) (z : E2) : ℂ :=
  lpPsiC (pr₁ z) * band (pr₂ z) *
    (band (pr₂ z) * ampDir b a A B C (t * ‖pr₁ z‖ / ‖pr₂ z‖) (pr₁ z) (pr₂ z) -
      band (-(t • pr₁ z + pr₂ z)) * ampDir b a A B C 0 (pr₁ z) (pr₂ z))

lemma errBand_core {t : ℝ} {z : E2} (h : errBand b a A B C t z ≠ 0) : z ∈ corePair := by
  unfold errBand at h
  exact ⟨lpPsiC_core (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    band_core _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

lemma errBand_zero : errBand b a A B C 0 = 0 := by
  funext z
  simp [errBand, band_even]

lemma errBand_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry (errBand b a A B C))
      (Ioo (-(1/32)) (1/32) ×ˢ univ) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  let U := fun q : ℝ × E2 => pr₁ q.2
  let V := fun q : ℝ × E2 => pr₂ q.2
  have hu : ContDiff ℝ ∞ U := pr₁_contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ V := pr₂_contDiff.comp contDiff_snd
  have hs : IsClosed {q : ℝ × E2 | q.2 ∈ corePair} := corePair_closed.preimage continuous_snd
  by_cases h : p.2 ∈ corePair
  · have hu' : U p ≠ 0 := coreAnnulus_ne_zero h.1
    have hv' : V p ≠ 0 := coreAnnulus_ne_zero h.2
    let G := fun q : ℝ × E2 => (q.1 * ‖U q‖ / ‖V q‖, U q, V q)
    let G₀ := fun q : ℝ × E2 => ((0:ℝ), U q, V q)
    have hG : ContDiffAt ℝ ∞ G p :=
      (((contDiffAt_fst.mul (hu.contDiffAt.norm ℝ hu')).div (hv.contDiffAt.norm ℝ hv')
        (norm_ne_zero_iff.mpr hv')).prodMk (hu.contDiffAt.prodMk hv.contDiffAt))
    have hG₀ : ContDiffAt ℝ ∞ G₀ p :=
      contDiffAt_const.prodMk (hu.contDiffAt.prodMk hv.contDiffAt)
    have hs' : IsOpen (variationDomain m) :=
      isOpen_Ioo.prod (isOpen_compl_singleton.prod isOpen_compl_singleton)
    have hp' : G p ∈ variationDomain m := ⟨small_ratio hp.1 h.1 h.2, hu', hv'⟩
    have hp₀ : G₀ p ∈ variationDomain m := ⟨by change (0:ℝ) ∈ Ioo _ _; norm_num, hu', hv'⟩
    have hT := ampDir_smooth b a A B C
    have hc := (hT.contDiffAt (hs'.mem_nhds hp')).comp p hG
    have hc₀ := (hT.contDiffAt (hs'.mem_nhds hp₀)).comp p hG₀
    have hb := (band_cs.smooth.comp hv).contDiffAt (x := p)
    have hz := (band_cs.smooth.comp (((contDiff_fst.smul hu).add hv).neg)).contDiffAt (x := p)
    have hw := ((isCS_lpPsiC.smooth.comp hu).contDiffAt.mul hb).mul
      ((hb.mul hc).sub (hz.mul hc₀))
    exact hw
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hn : p ∉ {q : ℝ × E2 | q.2 ∈ corePair} := h
    filter_upwards [hs.isOpen_compl.mem_nhds hn] with q hq
    exact by_contra fun h' => hq (errBand_core b a A B C h')

omit [NeZero m] in
lemma small_rescaled {k l : ℤ} (h : l ≤ k - 7) {ξ η : E}
    (hx : (2 : ℝ) ^ (-l) • ξ ∈ coreAnnulus) (hy : (2 : ℝ) ^ (-k) • η ∈ coreAnnulus) :
    ‖ξ‖ / ‖η‖ < 1/4 := by
  have ht : (2 : ℝ) ^ (l-k) ∈ Ioo (-(1/32)) (1/32) := by
    refine ⟨by linarith [zpow_pos two_pos (l-k) (G₀ := ℝ)], ?_⟩
    exact (zpow_le_zpow_right₀ one_le_two (show l-k ≤ (-7:ℤ) by omega)).trans_lt (by norm_num)
  have h' := (small_ratio ht hx hy).2
  rw [norm_zpow_smul, norm_zpow_smul, ← mul_assoc, ← zpow_add₀ two_ne_zero,
    show l-k + -l = -k by ring, mul_div_mul_left _ _ (zpow_pos two_pos _).ne'] at h'
  exact h'


lemma errBand_eval (k l : ℤ) (h : l ≤ k - 7) (ξ η : E) :
    errBand b a A B C ((2 : ℝ) ^ (l-k))
      (jn ((2 : ℝ) ^ (-l) • ξ) ((2 : ℝ) ^ (-k) • η)) =
      lpPsiC ((2 : ℝ) ^ (-l) • ξ) * piece b a A B C k ξ η := by
  have hp : (2 : ℝ) ^ (l-k) * 2 ^ (-l) = 2 ^ (-k) := by
    rw [← zpow_add₀ two_ne_zero, show l-k + -l = -k by ring]
  rw [errBand, pr₁_jn, pr₂_jn, piece, mul_assoc]
  rcases eq_or_ne (lpPsiC ((2 : ℝ) ^ (-l) • ξ)) 0 with hx | hx
  · rw [hx, zero_mul, zero_mul]
  rcases eq_or_ne (band ((2 : ℝ) ^ (-k) • η)) 0 with hy | hy
  · rw [hy, zero_mul, zero_mul]
  have hxl := lpPsiC_core hx
  have hyk := band_core _ hy
  have hξ : ξ ≠ 0 := fun h => coreAnnulus_ne_zero hxl (by rw [h, smul_zero])
  have hη : η ≠ 0 := fun h => coreAnnulus_ne_zero hyk (by rw [h, smul_zero])
  have he := ampDir_exact b a A B C hξ hη (small_rescaled h hxl hyk)
  have hl := ampDir_limit b a A B C hξ hη
  rw [smul_smul, hp, ← smul_add, ← smul_neg, norm_zpow_smul, norm_zpow_smul,
    ← mul_assoc _ _ ‖ξ‖, hp, mul_div_mul_left _ _ (zpow_pos two_pos _).ne']
  simp only [← he, ← hl, ampDir, dirN_smul (zpow_pos two_pos _), third]

def correction (K : ℤ) := lowSeries bumpC K (piece b a A B C)

theorem correction_bound (hm : 1 ≤ m) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ K : ℤ, 8 ≤ K → (∃ A₀ : ℝ, TriSymbol (correction b a A B C K) A₀) ∧
      ∀ f g h : S, ‖triForm (correction b a A B C K) f g h‖ₑ ≤
        ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  refine lowSeries_smooth hm isCS_bumpC (fun _ h => (bumpC_ne_zero_bound h).le)
    (piece_zero b a A B C) (errBand_smooth b a A B C) (errBand_zero b a A B C)
    (fun _ _ u v h => ?_) (errBand_eval b a A B C)
  have hc := errBand_core b a A B C h
  simpa only [corePair, mem_ofPred, pr₁_jn, pr₂_jn] using hc

omit [NeZero m] in
lemma finite_bands (η : E) :
    ∃ I : Finset ℤ, ∀ k ∉ I, band ((2 : ℝ) ^ (-k) • η) = 0 := by
  rcases eq_or_ne η 0 with rfl | hη
  · exact ⟨∅, fun _ _ => band_eq_zero_small (by simp)⟩
  obtain ⟨n,hlo,hhi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hη) one_lt_two
  refine ⟨Finset.Icc (n-1) (n+1), fun k hk => ?_⟩
  by_contra h
  have hb := annular_range (r := 0) (L := 1) (k := k) hlo hhi (by
    simpa using band_core _ h)
  exact hk (by simpa using hb)

/-- Exact separation. No approximate identity is used to replace the
high-frequency square by a cutoff on each high slot. -/
lemma correction_eq (hm : 3 ≤ m) (K : ℤ) (ξ η : E) :
    weight K ξ η * m14 b a A B C ξ η =
      (bands hm).symbol K (leadingTest b a A B C) ξ η + correction b a A B C K ξ η := by
  obtain ⟨I,hI⟩ := finite_bands η
  change _ = sepSym bumpC band K (angularTest (leadingTest b a A B C).val) ξ η + _
  rw [weight, sepSym, correction, lowSeries]
  rw [tsum_eq_sum (s := I) (fun k hk => by rw [hI k hk, zero_pow (by decide), mul_zero]),
    tsum_eq_sum (s := I) (fun k hk => by rw [hI k hk, mul_zero, zero_mul]),
    tsum_eq_sum (s := I) (fun k hk => by rw [piece,hI k hk,zero_mul,mul_zero]),
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [piece,third]; ring

def low (K : ℤ) (ξ η : E) : ℂ := weight K ξ η * m14 b a A B C ξ η

def regular (K : ℤ) : E → E → ℂ := cut K (Function.uncurry (m14 b a A B C))

theorem split_symbol (K : ℤ) (p : E × E) :
    m14 b a A B C p.1 p.2 =
      regular b a A B C K p.1 p.2 + low b a A B C K p.1 p.2 +
        low b a B C A K p.2 (third p) + low b a C A B K (third p) p.1 := by
  have he₁ : m14 b a B C A p.2 (third p) = m14 b a A B C p.1 p.2 :=
    (m14_cycle b a A B C p).symm
  have he₂ : m14 b a C A B (third p) p.1 = m14 b a A B C p.1 p.2 := by
    rw [← he₁, m14_cycle b a B C A (p.2, third p), third_rot]
  rw [regular,cut,Prod.mk.eta,low,low,low,he₁,he₂]
  by_cases hp : p ∈ regularPlane
  · rw [ite_eq_left hp]
    change _ = rest K p.1 p.2 (third p) * m14 b a A B C p.1 p.2 + _ + _ + _
    unfold rest
    ring
  rw [ite_eq_right hp, m14_zero b a A B C hp]
  ring

end FlatCubic

end VacuumTransport
end
