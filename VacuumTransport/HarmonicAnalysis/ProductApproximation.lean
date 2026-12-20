module

public import VacuumTransport.HarmonicAnalysis.ConvolutionQuadrature

/-!
# Finite-order approximation by smooth products

A normalized smooth product kernel in the two sets of variables
mollifies any compactly supported smooth function. The quadrature
lemma then discretizes its translates without losing derivative control.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section
namespace VacuumTransport

local notation "mulR" => ContinuousLinearMap.lsmul ℝ ℝ
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

private theorem product_kernel {r : ℝ} (hr : 0 < r) :
    ∃ (f g : E → ℝ) (K : E2 → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      (∀ z, K z = f (pr₁ z) * g (pr₂ z)) ∧ Function.support K ⊆ ball 0 r ∧
      (∀ z, 0 ≤ K z) ∧ (∫ z, K z) = 1 := by
  let k : E → ℝ := fun x => bumpSq ((4/r) • x)
  have hk : ContDiff ℝ ∞ k := contDiff_bumpSq.comp (contDiff_id.const_smul _)
  have h0 : k 0 = 1 := sbump_eq_one (by simp)
  have hsup : ∀ x, k x ≠ 0 → ‖x‖ < r / 2 := by
    intro x hx
    have h : ‖(4/r) • x‖ ^ 2 < 3 := lt_of_sbump_ne_zero hx
    have ht : ‖(4/r) • x‖ < 2 := by nlinarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hr] at ht
    linarith
  let P : E2 → ℝ := fun z => k (pr₁ z) * k (pr₂ z)
  have hp : ContDiff ℝ ∞ P := (hk.comp pr₁_contDiff).mul (hk.comp pr₂_contDiff)
  have hp0 : P 0 ≠ 0 := by
    change k (jointFst (0:E2)) * k (jointSnd (0:E2)) ≠ 0
    simp [h0]
  have hp' : 0 ≤ P := fun _ => mul_nonneg (bumpSq_nonneg _) (bumpSq_nonneg _)
  have hsub : Function.support P ⊆ ball 0 r := by
    intro z hz
    have h := mul_ne_zero_iff.mp (show k (pr₁ z) * k (pr₂ z) ≠ 0 from hz)
    have he := norm_jn_sq (pr₁ z) (pr₂ z)
    rw [jn_pr] at he
    rw [mem_ball_zero_iff]
    have h₁ := hsup _ h.1
    have h₂ := hsup _ h.2
    nlinarith [norm_nonneg (pr₁ z), norm_nonneg (pr₂ z)]
  have hc : HasCompactSupport P :=
    hasCompactSupport_of_support_subset_closedBall (hsub.trans ball_subset_closedBall)
  let M := ∫ z, P z
  have hm : 0 < M := hp.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc hp' hp0
  refine ⟨fun x => k x / M, k, fun z => P z / M, hk.div_const _, hk, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp [P]
    ring
  · intro z hz
    exact hsub (show P z ≠ 0 from fun h => hz (by simp [h]))
  · exact fun z => div_nonneg (hp' z) hm.le
  · rw [integral_div]
    exact div_self hm.ne'

/-- Density of smooth products in a prescribed finite-order seminorm. -/
theorem smooth_products_dense {F : E2 → ℝ} (hf : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset E2) (f g : E2 → E → ℝ) (G : E2 → ℝ), (∀ t, ContDiff ℝ ∞ (f t)) ∧
      (∀ t, ContDiff ℝ ∞ (g t)) ∧ ContDiff ℝ ∞ G ∧
      (∀ x y, G (jn x y) = ∑ t ∈ s, f t x * g t y) ∧
      ∀ i ≤ N, ∀ z, ‖iteratedFDeriv ℝ i (F-G) z‖ ≤ ε := by
  obtain ⟨r, hr, hu⟩ := smooth_convolution_approx volume hf hc N (half_pos hε)
  obtain ⟨f, g, K, hf', hg', hfg, hs, hp, hM⟩ := product_kernel (m := m) hr
  have hk : ContDiff ℝ ∞ K := by
    rw [funext hfg]
    exact (hf'.comp pr₁_contDiff).mul (hg'.comp pr₂_contDiff)
  have hck : HasCompactSupport K :=
    hasCompactSupport_of_support_subset_closedBall (hs.trans ball_subset_closedBall)
  obtain ⟨s, c, hq⟩ := smooth_convolution_quadrature volume hf.continuous hc hk hck N (half_pos hε)
  let G := ∑ t ∈ s, c t • fun x => K (x-t)
  have hG : ContDiff ℝ ∞ G := by
    rw [show G = fun x => ∑ t ∈ s, c t • K (x-t) from by
      funext x
      simp only [G, Finset.sum_apply, Pi.smul_apply]]
    exact ContDiff.sum (f := fun t x => c t • K (x-t)) fun t _ =>
      (hk.comp (contDiff_id.sub contDiff_const)).const_smul (c t)
  refine ⟨s, fun t x => c t * f (x - pr₁ t), fun t y => g (y - pr₂ t), G,
    fun t => contDiff_const.mul (hf'.comp (contDiff_id.sub contDiff_const)),
    fun t => hg'.comp (contDiff_id.sub contDiff_const), hG, ?_, ?_⟩
  · intro x y
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ha : pr₁ (jn x y - t) = x - pr₁ t := by
      change jointFst (jn x y - t) = _
      rw [map_sub, show jointFst (jn x y) = x from pr₁_jn _ _]
      rfl
    have hb : pr₂ (jn x y - t) = y - pr₂ t := by
      change jointSnd (jn x y - t) = _
      rw [map_sub, show jointSnd (jn x y) = y from pr₂_jn _ _]
      rfl
    rw [hfg, ha, hb, mul_assoc]
  · intro i hi z
    rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
      (hG.of_le (by exact_mod_cast le_top)).contDiffAt, ← dist_eq_norm]
    have he : (K ⋆[mulR, volume] F) = F ⋆[mulR, volume] K := by
      funext z
      rw [convolution_eq_swap, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
    have ha := hu K hs hp hM i hi z
    rw [he, dist_comm] at ha
    exact (dist_triangle _ _ _).trans ((add_le_add ha (hq i hi z)).trans_eq (add_halves ε))

end VacuumTransport
