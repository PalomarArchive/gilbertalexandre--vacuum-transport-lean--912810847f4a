module

public import VacuumTransport.HarmonicAnalysis.MixedPulse
public import VacuumTransport.HarmonicAnalysis.MixedM21
public import VacuumTransport.HarmonicAnalysis.M10Bands

/-!
# Nonzero dyadic testing for a fixed real polarization

For the squared-partition profile itself, each symmetrized Fourier
integral is nonnegative. Near zero both high factors can lie in the
interior of the same annulus on an open set of nonzero low frequencies.
This gives strictly positive integrals on an entire tail of bands.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


open Microlocal
namespace Pulse

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J4" => (Fin 4 × FI 4)

lemma angle_range (ξ : E4) :
    0 ≤ FlatCubic.bandAngle ξ ∧ FlatCubic.bandAngle ξ ≤ Real.pi / 2 := by
  rw [FlatCubic.bandAngle]
  exact ⟨mul_nonneg (by positivity) ((lpBump 4).nonneg' _),
    mul_le_of_le_one_right (by positivity) (lpBump 4).le_one⟩

def radial (ξ : E4) :=
  Real.sin (FlatCubic.bandAngle ξ) * Real.cos (FlatCubic.bandAngle ((2 : ℝ) • ξ))

lemma radial_nonneg (ξ : E4) : 0 ≤ radial ξ := by
  obtain ⟨a, b⟩ := angle_range ξ
  obtain ⟨c, d⟩ := angle_range ((2 : ℝ) • ξ)
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith [Real.pi_pos]))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], d⟩)

lemma radial_continuous : Continuous radial :=
  Complex.continuous_re.comp (FlatCubic.band_cs (m := 4)).smooth.continuous

lemma radial_one {ξ : E4} (hξ : ‖ξ‖ = 1) : radial ξ = 1 := by
  rw [radial, FlatCubic.bandAngle, FlatCubic.bandAngle, lpBump_eq_one hξ.le,
    lpBump_eq_zero (by rw [norm_two_smul, hξ, mul_one]), mul_one,
    mul_zero, Real.cos_zero, Real.sin_pi_div_two, one_mul]

def weight (K k : ℤ) (p : E4 × E4) :=
  lpBump 4 ((2 : ℝ) ^ (-(k-K)) • p.1) * radial ((2 : ℝ) ^ (-k) • p.2) *
    radial ((2 : ℝ) ^ (-k) • (-(p.1+p.2)))

lemma weight_cast (K k : ℤ) (p : E4 × E4) :
    (weight K k p : ℂ) = sepBand bumpC FlatCubic.band K k p.1 p.2 := by
  simp only [weight, Complex.ofReal_mul]
  rfl

lemma weight_nonneg (K k : ℤ) (p : E4 × E4) : 0 ≤ weight K k p :=
  mul_nonneg (mul_nonneg ((lpBump 4).nonneg' _) (radial_nonneg _)) (radial_nonneg _)

lemma weight_continuous (K k : ℤ) : Continuous (weight K k) := by
  have h := radial_continuous
  have h' := (lpBump 4).continuous
  unfold weight
  fun_prop

/-- The real density after combining the paired indices and symmetrizing. -/
def integrand (t : ℝ) (K k : ℤ) (p : E4 × E4) := weight K k p * mass t p.1 p.2

lemma integrand_continuous (t : ℝ) (K k : ℤ) : Continuous (integrand t K k) := by
  refine (weight_continuous K k).mul ?_
  have h := power_continuous (m := 4)
  unfold mass product
  fun_prop

lemma integrand_nonneg {t : ℝ} (ht : 0 ≤ t) (K k : ℤ) (p : E4 × E4) :
    0 ≤ integrand t K k p := by
  refine mul_nonneg (weight_nonneg _ _ _) ?_
  unfold mass
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (power_nonneg _)) (power_nonneg _))
    (power_nonneg _)

/-- One physical mixed integral for this choice of wave and multiplier. -/
def value (t : ℝ) (K k : ℤ) :=
  M19Band FlatCubic.band_cs temporal (lowSymbol (fun _ => 1)) (Principal.frozen minkowskiMetric)
    (wave t) (1,1) K k

def weighted (t : ℝ) (K k : ℤ) (i j : J4) (p : E4 × E4) :=
  sepBand bumpC FlatCubic.band K k p.1 p.2 * pairDensity t p.1 p.2 i j

lemma integrable_weighted (t : ℝ) (K k : ℤ) (i j : J4) :
    Integrable (weighted t K k i j) := by
  have hd := FlatCubic.band_cs (m := 4)
  have hχ := isCS_bumpC (m := 4)
  obtain ⟨A, hA⟩ := hχ.cpt.exists_bound_of_continuous hχ.smooth.continuous
  obtain ⟨B, hB⟩ := hd.cpt.exists_bound_of_continuous hd.smooth.continuous
  have hb : TriSymbol (sepBand bumpC (FlatCubic.band (m := 4)) K k) (A * B * B) :=
    triFactors_sym (hχ.dil (k-K)).smooth.continuous.measurable
      (hd.dil k).smooth.continuous.measurable (hd.dil k).smooth.continuous.measurable
      (fun _ => hA _) (fun _ => hB _) (fun _ => hB _)
  have hs := symDensity_integrable temporal_smooth temporal_hom
    (lowSymbol_smooth (f := fun _ => 1) contDiffOn_const) (lowSymbol_hom _)
    i.1 j.1 (wave t (1,1)) (wave t i.2) (wave t j.2)
  exact (hs.const_mul (Principal.frozen minkowskiMetric i j)).bdd_mul hb.meas.aestronglyMeasurable
    (Eventually.of_forall fun p => hb.bound p.1 p.2)

lemma integrand_cast (t : ℝ) (K k : ℤ) (p : E4 × E4) :
    (integrand t K k p : ℂ) = ∑ i, ∑ j, weighted t K k i j p := by
  simp only [integrand, Complex.ofReal_mul, weight_cast, ← sum_density, Finset.mul_sum, weighted]

lemma integrand_integrable (t : ℝ) (K k : ℤ) : Integrable (integrand t K k) := by
  have h : Integrable (fun p => (integrand t K k p : ℂ)) := by
    simp_rw [integrand_cast]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_weighted t K k i j
  exact h.re

theorem value_eq (t : ℝ) (K k : ℤ) :
    2 * value t K k = ((∫ p, integrand t K k p : ℝ) : ℂ) := by
  rw [value, M19Band_fourier (by norm_num) FlatCubic.band_cs FlatCubic.band_core temporal_smooth
    (lowSymbol_smooth contDiffOn_const) (lowSymbol_hom _)
    (Principal.frozen_symm minkowskiMetric), ← integral_complex_ofReal]
  simp_rw [integrand_cast]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_weighted t K k i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_weighted t K k i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

lemma value_re (t : ℝ) (K k : ℤ) :
    (value t K k).re = (∫ p, integrand t K k p) / 2 := by
  have h := congrArg Complex.re (value_eq t K k)
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.ofReal_re] at h
  linarith

lemma value_nonneg {t : ℝ} (ht : 0 ≤ t) (K k : ℤ) : 0 ≤ (value t K k).re := by
  rw [value_re]
  exact div_nonneg (integral_nonneg (integrand_nonneg ht K k)) two_pos.le

def axial (a : ℝ) : E4 := a • coordDir 0

lemma axial_zero : axial 0 = 0 := zero_smul _ _

lemma axial_zero_coord (a : ℝ) : axial a 0 = a := by
  simp [axial, coordDir]

lemma axial_norm (a : ℝ) : ‖axial a‖ = |a| := by
  simp [axial, coordDir, norm_smul]

lemma axial_continuous : Continuous axial := continuous_id.smul continuous_const

lemma weight_axial (K k : ℤ) : weight K k (0, axial ((2 : ℝ)^k)) = 1 := by
  have h : ‖(2 : ℝ)^(-k) • axial (2 ^ k)‖ = 1 := by
    rw [norm_zpow_smul, axial_norm, abs_of_pos (by positivity),
      ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  simp only [weight, smul_zero, lpBump_eq_one (by simp : ‖(0 : E4)‖ ≤ 1),
    zero_add, radial_one h, smul_neg, radial_one (norm_neg _ |>.trans h), one_mul]

lemma integrand_positive_somewhere {t : ℝ} (ht : 0 < t) (K k : ℤ)
    (h₁ : 0 < power (axial ((2 : ℝ)^k))) (h₂ : 0 < power (-axial ((2 : ℝ)^k))) :
    ∃ p : E4 × E4, 0 < integrand t K k p := by
  let η := axial ((2 : ℝ)^k)
  have hz : Tendsto axial (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [axial_zero] using axial_continuous.tendsto 0)
  have hw := (weight_continuous K k).continuousAt.tendsto.comp
    (hz.prodMk_nhds (tendsto_const_nhds (x := η)))
  have hw0 : 0 < weight K k (0, η) := (weight_axial K k).symm ▸ one_pos
  have hu : Tendsto (fun a => -(axial a + η)) (𝓝[>] 0) (𝓝 (-η)) := by
    simpa only [zero_add] using (hz.add (tendsto_const_nhds (x := η))).neg
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hwa, hpa, hqa⟩ := (hpos.and
    ((hw.eventually (lt_mem_nhds hw0)).and
      (((power_continuous.tendsto _).comp hz).eventually (lt_mem_nhds power_zero) |>.and
       (((power_continuous.tendsto _).comp hu).eventually (lt_mem_nhds h₂))))).exists
  change 0 < a at ha
  change 0 < power (axial a) at hpa
  change 0 < power (-(axial a + η)) at hqa
  have hη : 0 < power η := h₁
  refine ⟨(axial a, η), mul_pos hwa ?_⟩
  have hp : 0 < product (axial a) η := by
    simp only [product, η, PiLp.add_apply, axial_zero_coord]
    positivity
  change 0 < mass t (axial a) η
  unfold mass
  positivity

/-- Every sufficiently negative band is active for all positive amplitudes
and all separation parameters, with no dependence of the threshold on either. -/
theorem active_tail :
    ∀ᶠ k : ℤ in atBot, ∀ t : ℝ, 0 < t → ∀ K : ℤ, 0 < (value t K k).re := by
  have hz : Tendsto (fun k : ℤ => (2 : ℝ)^k) atBot (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg, one_mul] using
      ((geometric_limit 1).comp tendsto_neg_atBot_atTop)
  have he : Tendsto (fun k : ℤ => axial ((2 : ℝ)^k)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, axial_zero] using (axial_continuous.tendsto _).comp hz
  have he' := he.neg
  rw [neg_zero] at he'
  filter_upwards [((power_continuous.tendsto _).comp he).eventually (lt_mem_nhds power_zero),
    ((power_continuous.tendsto _).comp he').eventually (lt_mem_nhds power_zero)] with k h₁ h₂ t ht K
  obtain ⟨p, hp⟩ := integrand_positive_somewhere ht K k h₁ h₂
  rw [value_re]
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero (integrand_continuous t K k)
    (integrand_integrable t K k) (integrand_nonneg ht.le K k) hp.ne') two_pos

lemma sum_positive {t : ℝ} (ht : 0 < t) {K : ℤ} (hs : Summable (value t K)) :
    0 < (∑' k : ℤ, value t K k).re := by
  obtain ⟨k, hk⟩ := active_tail.exists
  rw [Complex.re_tsum hs]
  exact (hs.map Complex.reCLM Complex.reCLM.continuous).tsum_pos
    (value_nonneg ht.le K) k (hk t ht K)

end Pulse

end VacuumTransport.Mixed
