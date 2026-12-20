module

public import VacuumTransport.HarmonicAnalysis.NormalizedRealPackets

/-!
# Nonzero frequency patches give nonzero physical pairings

A regular point with a strictly positive real part of the symbol
admits three smooth spectral packets whose normalized pairing has
positive real part. For an odd real symbol this detects a nonzero
physical pairing on real compactly supported fields.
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

open FlatCubic

omit [NeZero m] in
private lemma spectral_packet {x : E} (hx : x ≠ 0) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ (f : S) (F : E → ℝ), Continuous F ∧ 0 ≤ F ∧ 0 < F x ∧
      Function.support F ⊆ U ∧ ∀ ξ, lamDensity f ξ = F ξ := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let B : S := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let F := fun ξ : E => 2 * Real.pi * ‖ξ‖ * b ξ
  have hpos := Real.pi_pos
  refine ⟨𝓕⁻ B, F, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_norm).mul b.continuous)
  · exact fun ξ => mul_nonneg (by positivity) b.nonneg
  · unfold F
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), mul_one]
    exact mul_pos (by positivity) (norm_pos_iff.mpr hx)
  · intro ξ hξ
    refine hsub ?_
    have hv : ξ ∈ Function.support ⇑b := right_ne_zero_of_mul (show F ξ ≠ 0 from hξ)
    rwa [b.support_eq] at hv
  · intro ξ
    rw [lamDensity, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    change _ * ((b ξ : ℝ) : ℂ) = _
    simp only [F, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- A positive patch determines a positive real part for some complex spectral data. -/
theorem RealizesTri.detect_positive {σ : E → E → ℂ} {T : L3Tri m} {A : ℝ}
    (hT : RealizesTri σ T) (hσ : TriSymbol σ A)
    {p : E × E} (hp : p ∈ regularPlane)
    (hpos : ∀ᶠ q : E × E in 𝓝 p, 0 < (σ q.1 q.2).re) :
    ∃ f g h : S, 0 < (T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h)).re := by
  obtain ⟨U, hU, V, hV, hpos'⟩ := mem_nhds_prod_iff (x := p.1) (y := p.2) |>.mp hpos
  obtain ⟨f, F, cF, nF, pF, sF, hf⟩ := spectral_packet hp.1 hU
  obtain ⟨g, G, cG, nG, pG, sG, hg⟩ := spectral_packet hp.2.1 hV
  obtain ⟨h, H, cH, nH, pH, _, hh⟩ := spectral_packet hp.2.2 univ_mem
  let Z := fun q : E × E => σ q.1 q.2 * lamDensity f q.1 * lamDensity g q.2 *
    lamDensity h (third q)
  have hZ (q : E × E) : (Z q).re =
      (σ q.1 q.2).re * F q.1 * G q.2 * H (third q) := by
    simp only [Z, hf, hg, hh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hn : 0 ≤ fun q => (Z q).re := by
    intro q
    change 0 ≤ (Z q).re
    rw [hZ]
    by_cases hu : F q.1 = 0
    · simp [hu]
    by_cases hv : G q.2 = 0
    · simp [hv]
    have hq : 0 < (σ q.1 q.2).re := hpos' (a := q) ⟨sF hu, sG hv⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg hq.le (nF _)) (nG _)) (nH _)
  have hn' : Function.support (fun q => (Z q).re) ∈ 𝓝 p := by
    have hu := (cF.comp (continuous_fst (Y := E))).continuousAt (x := p)
    have hv := (cG.comp (continuous_snd (X := E))).continuousAt (x := p)
    have hw := (cH.comp third_smooth.continuous).continuousAt (x := p)
    filter_upwards [hpos, hu.eventually_ne pF.ne', hv.eventually_ne pG.ne',
      hw.eventually_ne pH.ne'] with q hq h₁ h₂ h₃
    rw [Function.mem_support, hZ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq.ne' h₁) h₂) h₃
  have hi : Integrable Z := (hT.apply_LambdaL3 hσ f g h).1
  refine ⟨f, g, h, ?_⟩
  rw [(hT.apply_LambdaL3 hσ f g h).2]
  change 0 < RCLike.re (∫ q, Z q)
  rw [← integral_re hi]
  exact (integral_pos_iff_support_of_nonneg hn hi.re).mpr (volume.measure_pos_of_mem_nhds hn')

/-- A nonzero physical response, on the same class of fields as in (M9). -/
theorem RealizesTri.detect_odd_positive {σ : E → E → ℂ} {T : L3Tri m} {A : ℝ}
    (hT : RealizesTri σ T) (hσ : TriSymbol σ A)
    (hodd : ∀ ξ η, conj (σ (-ξ) (-η)) = -σ ξ η)
    {p : E × E} (hp : p ∈ regularPlane)
    (hpos : ∀ᶠ q : E × E in 𝓝 p, 0 < (σ q.1 q.2).re) :
    ∃ u v w : S, RealPacket u ∧ RealPacket v ∧ RealPacket w ∧
      (Complex.I * T (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re ≠ 0 := by
  obtain ⟨f,g,h,he⟩ := hT.detect_positive hσ hp hpos
  exact hT.detect_physical hσ hodd (f := f) (g := g) (h := h)
    (fun hz => he.ne' (congrArg Complex.re hz))

end VacuumTransport
