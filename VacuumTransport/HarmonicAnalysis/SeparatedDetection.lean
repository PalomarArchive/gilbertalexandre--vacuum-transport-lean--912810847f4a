module

public import VacuumTransport.HarmonicAnalysis.PositivePatches

/-!
# Detecting a separated angular test on normalized compact real packets

The dyadic separator is continuous across a low-frequency zero and
equals one there by the square partition. Every pair of directions
therefore occurs on a regular frequency patch, for every separation.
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

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(E, ℂ)
local notation "L" => L3Field m


namespace FlatCubic

/-- The complete low–high–high weight before multiplying by the angular test. -/
def separator (K : ℤ) : E → E → ℂ := sepSym bumpC band K (fun _ _ => 1)

omit [NeZero m] in
lemma separator_zero_low (K : ℤ) {n : E} (hn : n ≠ 0) :
    separator K 0 n = 1 := by
  refine Eq.trans ?_ (band_partition hn)
  rw [separator, sepSym]
  refine tsum_congr fun k => ?_
  simp only [smul_zero, bumpC_eq_one (show ‖(0 : E)‖ ≤ 1 by simp),
    zero_add, smul_neg, band_even, one_mul, sq]

omit [NeZero m] in
lemma separator_neg (K : ℤ) (ξ η : E) :
    conj (separator K (-ξ) (-η)) = separator K ξ η := by
  simp only [separator, sepSym, Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  simp only [smul_neg, ← neg_add, neg_neg, band_even, bumpC, ContDiffBump.neg]
  simp only [band, map_mul, map_one, Complex.conj_ofReal]

omit [NeZero m] in
lemma separator_continuous_high (K : ℤ) {p : E × E} (hp : ‖p.2‖ = 1) :
    ContinuousAt (Function.uncurry (separator K)) p := by
  let I := Finset.Icc (-1 : ℤ) 1
  let f := fun q : E × E => ∑ k ∈ I, bumpC ((2 : ℝ) ^ (K-k) • q.1) * (1 : ℂ) *
    band ((2 : ℝ) ^ (-k) • q.2) * band ((2 : ℝ) ^ (-k) • third q)
  have hf : Continuous f := by
    have hc := (isCS_bumpC (m := m)).smooth.continuous
    have hb := (band_cs (m := m)).smooth.continuous
    have ht := (third_smooth (m := m)).continuous
    unfold f
    refine continuous_finsetSum I fun k _ => ?_
    fun_prop
  refine hf.continuousAt.congr ?_
  have h₁ : ∀ᶠ q : E × E in 𝓝 p, 1/2 < ‖q.2‖ :=
    continuousAt_const.eventually_lt continuous_snd.norm.continuousAt (by rw [hp]; norm_num)
  have h₂ : ∀ᶠ q : E × E in 𝓝 p, ‖q.2‖ < 2 :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by rw [hp]; norm_num)
  filter_upwards [h₁,h₂] with q hq hq'
  symm
  refine tsum_eq_sum (s := I) fun k hk => ?_
  have hz : band ((2 : ℝ) ^ (-k) • q.2) = 0 := by
    by_contra hn
    obtain ⟨ha,hb⟩ := band_range hn
    rw [norm_zpow_smul, zpow_neg, lt_inv_mul_iff₀ (by positivity)] at ha
    rw [norm_zpow_smul, zpow_neg, inv_mul_lt_iff₀ (by positivity)] at hb
    have hc : (2 : ℝ) ^ k < 2 ^ (2 : ℤ) := by norm_num; linarith
    have hd : (2 : ℝ) ^ (-2 : ℤ) < 2 ^ k := by norm_num; linarith
    rw [zpow_lt_zpow_iff_right₀ one_lt_two] at hc hd
    exact hk (by rw [Finset.mem_Icc]; omega)
  rw [hz, mul_zero, zero_mul]

omit [NeZero m] in
lemma bands_symbol_neg (hm : 3 ≤ m) (K : ℤ) {Ψ : AngularFn m}
    (hodd : ∀ e n, ‖e‖ = 1 → ‖n‖ = 1 → Ψ.val (-e) (-n) = - Ψ.val e n) (ξ η : E) :
    conj ((bands hm).symbol K Ψ (-ξ) (-η)) = -(bands hm).symbol K Ψ ξ η := by
  have h : conj (angularTest Ψ.val (-ξ) (-η)) = -angularTest Ψ.val ξ η := by
    simp only [angularTest, neg_ne_zero, dirN_negate]
    split
    · next h =>
      rw [hodd _ _ (norm_dirN h.1) (norm_dirN h.2), Complex.conj_ofReal, Complex.ofReal_neg]
    · simp
  simp only [SepBands.symbol, sepSym_eq_mul (bands hm).low (bands hm).band K (angularTest Ψ.val),
    map_mul, h]
  change conj (separator K (-ξ) (-η)) * _ = -(separator K ξ η * _)
  rw [separator_neg, mul_neg]

omit [NeZero m] in
lemma bands_symbol_pos (hm : 3 ≤ m) (K : ℤ) {Ψ : AngularFn m}
    {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hp : 0 < Ψ.val e n) :
    ∃ p ∈ regularPlane, ∀ᶠ q : E × E in 𝓝 p, 0 < ((bands hm).symbol K Ψ q.1 q.2).re := by
  have hn0 := norm_pos_iff.mp (show 0 < ‖n‖ by rw [hn]; exact one_pos)
  have he0 := norm_pos_iff.mp (show 0 < ‖e‖ by rw [he]; exact one_pos)
  let γ := fun t : ℝ => (t • e,n)
  have hc : Continuous γ := (continuous_id.smul continuous_const).prodMk continuous_const
  have hsep := (separator_continuous_high K (p := γ 0) hn).comp hc.continuousAt
  have hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (separator K (t • e) n).re := by
    refine (continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hsep)
      ?_).filter_mono nhdsWithin_le_nhds
    simp [γ, separator_zero_low K hn0]
  have hthird : ∀ᶠ t in 𝓝[>] (0 : ℝ), third (γ t) ≠ 0 :=
    ((third_smooth.continuous.comp hc).continuousAt.eventually_ne
      (by simp [γ, third, hn0])).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hg',hth⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    (hg.and hthird)).exists
  have ht' : 0 < t := ht
  have ht0 := smul_ne_zero ht'.ne' he0
  refine ⟨γ t, ⟨ht0, hn0, hth⟩, ?_⟩
  have hdir {v : E} (hv : v ≠ 0) : ContinuousAt dirN v :=
    contDiffOn_phaseDirection.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hv)
  have hang : ContinuousAt (Function.uncurry (angularTest Ψ.val)) (γ t) := by
    have hd : ContinuousAt (fun p : E × E => (dirN p.1, dirN p.2)) (γ t) :=
      ((hdir (v := (γ t).1) ht0).comp (continuous_fst.continuousAt (x := γ t))).prodMk
        ((hdir (v := (γ t).2) hn0).comp (continuous_snd.continuousAt (x := γ t)))
    have hj := (angularExtension_smooth Ψ.smooth).continuous.comp continuous_jn
    simpa only [Function.comp_def, angularExtension_apply, Function.uncurry_def] using
      hj.continuousAt.comp hd
  have hσ : ContinuousAt (Function.uncurry ((bands hm).symbol K Ψ)) (γ t) := by
    simp only [Function.uncurry_def, SepBands.symbol,
      sepSym_eq_mul (bands hm).low (bands hm).band K (angularTest Ψ.val)]
    exact (separator_continuous_high K (p := γ t) hn).mul hang
  refine continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hσ) ?_
  change 0 < (sepSym bumpC band K (angularTest Ψ.val) (t • e) n).re
  rw [sepSym_eq_mul, angularTest, ite_eq_left ⟨ht0, hn0⟩, dirN_smul ht',
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show dirN e = e by simp [dirN, he], show dirN n = n by simp [dirN, hn]]
  exact mul_pos hg' hp

/-- A nontrivial imaginary response for a real odd test. The raw real part vanishes. -/
theorem bands_detect (hm : 3 ≤ m) (K : ℤ) {Ψ : AngularFn m}
    (hodd : ∀ e n, ‖e‖ = 1 → ‖n‖ = 1 → Ψ.val (-e) (-n) = - Ψ.val e n)
    {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hp : 0 < Ψ.val e n) :
    0 < ‖(bands hm).action K Ψ‖ ∧
    ∃ u v w : S, RealPacket u ∧ RealPacket v ∧ RealPacket w ∧
      ((bands hm).action K Ψ (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re = 0 ∧
      (Complex.I * (bands hm).action K Ψ (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re ≠ 0 := by
  obtain ⟨p,hp',hpos⟩ := bands_symbol_pos hm K he hn hp
  have hneg := bands_symbol_neg hm K hodd
  have hT := (bands hm).realizes K Ψ
  obtain ⟨A,hA⟩ := (bands hm).triSymbol K Ψ
  obtain ⟨u,v,w,hu,hv,hw,hnz⟩ := hT.detect_odd_positive hA hneg hp' hpos
  refine ⟨norm_pos_iff.mpr fun hz => hnz ?_, u, v, w, hu, hv, hw,
    hT.re_LambdaL3_zero hA hneg hu hv hw, hnz⟩
  simp [hz]

end FlatCubic
end VacuumTransport
