module

public import VacuumTransport.HarmonicAnalysis.SeparatedDetection
public import VacuumTransport.Microlocal.PlaneWaveWitness

/-!
# A nonvanishing signed collar response

The transverse-traceless Minkowski polarization on a null ray pairs
with a real order-one symbol whose first jet vanishes on that ray.
The homogeneous collar keeps directions with strictly positive
response at arbitrarily small scales. Real smooth compact packets
detect it before passing to any asymptotic limit.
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

/-- Cubic angular dependence along one transverse coordinate. -/
def coordinateCubic (i : Fin 4) : Angular 4 where
  fn x := if x = 0 then 0 else x i ^ 3 / ‖x‖ ^ 2
  smooth := by
    have h : ContDiff ℝ ∞ (fun x : E => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 4)).contDiff
    refine ((h.pow 3).contDiffOn.div (contDiff_norm_sq ℝ).contDiffOn
      (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).congr ?_
    intro x hx
    exact ite_eq_right (show x ≠ 0 from hx)
  hom t ht x := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_ne_zero_iff.mpr hx
    rw [ite_eq_right (smul_ne_zero ht.ne' hx), ite_eq_right hx, PiLp.smul_apply,
      smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
  odd x := by
    by_cases hx : x = 0
    · simp [hx]
    simp [hx]; ring

lemma coordinateCubic_apply (i : Fin 4) {x : E} (hx : x ≠ 0) : coordinateCubic i x = x i ^ 3 / ‖x‖ ^ 2 :=
  ite_eq_right hx

lemma coordinateCubic_flat (i : Fin 4) {x : E} (hx : x ≠ 0) (h₂ : x i = 0) :
    fderiv ℝ (coordinateCubic i).fn x = 0 := by
  have ht : HasFDerivAt (fun z : E => z i) (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 4)).hasFDerivAt
  have hn : DifferentiableAt ℝ (fun z : E => ‖z‖ ^ 2) x :=
    (contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) x
  have hi := (hn.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).hasFDerivAt
  have h := (ht.pow 3).mul hi
  have hc : (coordinateCubic i).fn =ᶠ[𝓝 x] fun z => z i ^ 3 * (‖z‖ ^ 2)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    rw [coordinateCubic_apply i hz, div_eq_mul_inv]
  rw [hc.fderiv_eq]
  exact h.fderiv.trans (by simp [h₂])

def cubic : Angular 4 := coordinateCubic 2

lemma cubic_apply {x : E} (hx : x ≠ 0) : cubic x = x 2 ^ 3 / ‖x‖ ^ 2 :=
  coordinateCubic_apply 2 hx

lemma cubic_flat {x : E} (hx : x ≠ 0) (h₂ : x 2 = 0) :
    fderiv ℝ cubic.fn x = 0 := coordinateCubic_flat 2 hx h₂

/-- The physical null direction of the transverse-traceless plane wave. -/
def ray : E := dirN xi0

lemma norm_ray : ‖ray‖ = 1 := norm_om0
lemma ray_ne : ray ≠ 0 := norm_pos_iff.mp (norm_ray.symm ▸ one_pos)
lemma ray_two : ray 2 = 0 := by simp [ray, dirN, xi0_apply]
lemma ray_cov : toCov ray = ‖xi0‖⁻¹ • cv xi0 := rfl

lemma ray_polarization :
    qb_g minkowskiMetric (toCov ray) = 0 ∧ ETT ≠ 0 ∧ IsSymmM ETT ∧
    ∀ U : Mat 4, Pform_g minkowskiMetric (toCov ray) U ETT = 0 := by
  refine ⟨?_, ettE_ne_zero, ettE_symm, fun U => ?_⟩
  · rw [qb_g, minkowskiMetric_inv, ray_cov]
    simp only [qbI, bdotI, Fin.sum_univ_four, bmat, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, cv_xi0_apply, xi0_apply, η]
    norm_num
  · rw [ray_cov, Pform_g_smul, Pform_xi0_ETT, mul_zero]

/-- The metric derivative against the identity perturbation equals one
on the normalized null ray. -/
lemma metric_response :
    dMetricP_g minkowskiMetric 1 (toCov ray) ETT ETT = 1 := by
  have h1 : IsSymmM (1 : Mat 4) := by intro i j; simp [Matrix.one_apply, eq_comm]
  have hc : contr_g minkowskiMetric 1 (cv xi0) = Matrix.mulVec bmat (cv xi0) := by
    rw [contr_g, contrI_eq_mulVec _ minkowskiMetric.inv_symM h1, Matrix.one_mulVec,
      minkowskiMetric_inv]
  have hp (U : Mat 4) : Pform_g minkowskiMetric (cv xi0) ETT U = 0 :=
    (PformI_symm _ _ minkowskiMetric.inv_symM _ _).trans (Pform_xi0_ETT U)
  have hd := dP_ETT («ω» := cv xi0) (by simp [cv_xi0_apply, xi0_apply])
    (by simp [cv_xi0_apply, xi0_apply])
  rw [ray_cov, dMetricP_g_smul, cov1_g _ h1, Pform_xi0_ETT, Pform_xi0_ETT, hp,
    hc, hd, inv_pow, norm_xi0_sq, Fin.sum_univ_four]
  norm_num [cv_xi0_apply, xi0_apply]

/-- Minkowski (M15) component for the transverse-traceless inputs. -/
def test : AngularFn 4 := m15Test minkowskiMetric (onCov_smooth cubic)
  (onCov_hom cubic) (onCov_odd cubic) 1 ETT ETT

lemma test_ray (e : E) : test.val e ray = cubic e := by
  change psiAngular minkowskiMetric (onCov cubic) 1 ETT ETT e ray = _
  rw [psiAngular_eq _ (onCov_smooth cubic) _ _ _ ray_ne, onCov_pullback, sigmaTest,
    cubic_flat ray_ne ray_two, metric_response]
  simp

lemma test_neg {n : E} (hn : ‖n‖ = 1) (e : E) : test.val (-e) (-n) = -test.val e n := by
  have hn0 : toCov n ≠ 0 := fun h =>
    (norm_ne_zero_iff.mpr (show n ≠ 0 from norm_pos_iff.mp (hn.symm ▸ one_pos)))
      (by rw [show n = 0 by ext i; exact congrFun h i, norm_zero])
  have hd := ((onCov_smooth cubic).contDiffAt
    (isOpen_compl_singleton.mem_nhds hn0)).differentiableAt (by simp)
  have he : toCov (-e) = - toCov e := rfl
  have hv : toCov (-n) = - toCov n := rfl
  have hmetric : dMetricP_g minkowskiMetric 1 (- toCov n) ETT ETT =
      dMetricP_g minkowskiMetric 1 (toCov n) ETT ETT := by
    rw [← neg_one_smul ℝ (toCov n), dMetricP_g_smul]; norm_num
  change Psi_g minkowskiMetric (onCov cubic) (toCov (-e)) (toCov (-n)) 1 ETT ETT =
    - Psi_g minkowskiMetric (onCov cubic) (toCov e) (toCov n) 1 ETT ETT
  simp only [Psi_g, sepWeight, he, hv, onCov_odd, hmetric,
    (hasFDerivAt_odd_neg (onCov_odd cubic) hd).fderiv, map_neg]
  ring

lemma collar_neg (δ : ℝ) (e n : E) (_he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    (test.collar δ).val (-e) (-n) = -(test.collar δ).val e n := by
  have hc : collarCut δ (-e) (-n) = collarCut δ e n := by
    simp only [collarCut, show -e - -n = -(e - n) by abel, ← neg_add, smul_neg, bumpSq, norm_neg]
  change collarCut δ (-e) (-n) * test.val (-e) (-n) = -(collarCut δ e n * test.val e n)
  rw [hc, test_neg hn, mul_neg]

lemma collar_pos {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1 / 100) :
    ∃ e : E, ‖e‖ = 1 ∧ 0 < (test.collar δ).val e ray := by
  let γ := fun t : ℝ => ray + t • EuclideanSpace.single 2 (1 : ℝ)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : γ 0 = ray := by simp [γ]
  have hc : ContinuousAt dirN (γ 0) := contDiffOn_phaseDirection.continuousOn.continuousAt
    (isOpen_compl_singleton.mem_nhds (show γ 0 ≠ 0 by rw [h0]; exact ray_ne))
  have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖dirN (γ t) - ray‖ < δ := by
    refine (((hc.comp hγ.continuousAt).sub continuousAt_const).norm.eventually_lt
      continuousAt_const ?_).filter_mono nhdsWithin_le_nhds
    simpa only [Pi.sub_apply, Function.comp_apply, h0, dirN, norm_ray, inv_one, one_smul, sub_self, norm_zero]
      using hδ
  obtain ⟨t,ht,hclose⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and hlim).exists
  have ht' : 0 < t := ht
  have h₂ : 0 < γ t 2 := by simpa [γ, ray_two] using ht'
  have hne : γ t ≠ 0 := fun h => h₂.ne' (by rw [h]; rfl)
  have he := norm_dirN hne
  have hpos : 0 < dirN (γ t) 2 := by
    rw [dirN, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) h₂
  have hne' : dirN (γ t) ≠ 0 := norm_pos_iff.mp (he.symm ▸ one_pos)
  refine ⟨dirN (γ t), he, ?_⟩
  change 0 < collarCut δ (dirN (γ t)) ray * test.val (dirN (γ t)) ray
  rw [collarCut_eq_one hδ hd he (Or.inl hclose.le), one_mul, test_ray, cubic_apply hne', he]
  positivity

/-- Every collar width and separation has a nonzero physical response.
The unsigned real part on exactly the same real packets vanishes. -/
theorem detects {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) (K : ℤ) :
    0 < ‖(bands (show 3 ≤ 4 by decide)).action K (test.collar δ)‖ ∧
    ∃ u v w : S, RealPacket u ∧ RealPacket v ∧ RealPacket w ∧
      ((bands (show 3 ≤ 4 by decide)).action K (test.collar δ)
        (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re = 0 ∧
      (Complex.I * (bands (show 3 ≤ 4 by decide)).action K (test.collar δ)
        (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re ≠ 0 := by
  obtain ⟨e,he,hpos⟩ := collar_pos hδ hd
  exact bands_detect (by decide) K (collar_neg δ) he norm_ray hpos

/-- The same nonzero normalized action satisfies the vanishing collar estimate.
In dimension four the choice `q = 8` gives the exponent `1/2`. -/
theorem nonzero_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ →
        0 < ‖(bands (show 3 ≤ 4 by decide)).action K (test.collar δ)‖ ∧
        ‖(bands (show 3 ≤ 4 by decide)).action K (test.collar δ)‖ ≤ C * δ ^ (1/2 : ℝ) := by
  obtain ⟨M,hM,hm⟩ := (psiAngular_bounds minkowskiMetric (onCov_smooth cubic)
    (onCov_hom cubic) (onCov_odd cubic) 1 ETT ETT).2
  obtain ⟨C,hC,hb⟩ := (bands (show 3 ≤ 4 by decide)).collar_bound
    (q := 8) (by norm_num) test hM hm
  refine ⟨C, hC, fun δ hδ hd K hK => ⟨(detects hδ hd K).1, ?_⟩⟩
  convert hb δ hδ hd K hK using 3
  norm_num

end CollarWitness
end VacuumTransport
