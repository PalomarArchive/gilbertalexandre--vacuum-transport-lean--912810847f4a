module

public import VacuumTransport.HarmonicAnalysis.SharpPlancherel

/-!
# Pointwise inverse Fourier decay at finite regularity

The proof uses the Cartesian directional identity for compact profiles.
Integrability and Fourier inversion require no derivatives of order above
the one in the pointwise estimate.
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

namespace Sharp

variable {N : ℕ} {R B : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

/-- A dimension-dependent constant for the pointwise kernel estimate. -/
def pointwiseConst (d N : ℕ) (R : ℝ) :=
  2 ^ N * (1 + Real.sqrt d ^ N * d) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)

lemma pointwiseConst_nonneg (m N : ℕ) (R : ℝ) : 0 ≤ pointwiseConst m N R := by
  unfold pointwiseConst
  have hV : 0 ≤ volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    measureReal_nonneg
  positivity

private lemma kernel_bound (hR : 0 ≤ R) (hs : Function.support f ⊆ closedBall 0 R)
    (hb : ∀ z, ‖f z‖ ≤ B) (x : E) :
    ‖𝓕⁻ f x‖ ≤ B * volume.real (closedBall (0 : E) R) := by
  rw [Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm f (-x)).trans ?_
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
    integral_pow_mul_norm_iteratedFDeriv_le hR hs 0 0
      (fun z => (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := z)).le.trans (hb z))

/-- Exactly `N` derivatives of a compact profile give `N` powers of
pointwise decay. The number of coordinates enters only the constant. -/
theorem Profile.pointwise_decay (hf : Profile f N R B) (hR : 0 ≤ R) (x : E) :
    (1 + ‖x‖) ^ N * ‖𝓕⁻ f x‖ ≤ pointwiseConst m N R * B := by
  have h := kernel_bound hR hf.supp hf.norm_le x
  have hB := hf.nonneg
  have hV : 0 ≤ volume.real (closedBall (0 : E) R) := measureReal_nonneg
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx,norm_zero, add_zero,one_pow,one_mul]
    rw [hx] at h
    simp only [pointwiseConst,Nat.cast_zero,mul_zero,add_zero,mul_one]
    rw [mul_assoc,mul_comm _ B]
    exact h.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
  refine (hf.weight_bound hm x).trans ?_
  have hsum : (∑ i : Fin m, ‖𝓕⁻ (dirD N i f) x‖) ≤
      (m : ℝ) * (B * volume.real (closedBall (0 : E) R)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
      kernel_bound hR (hf.dirD_supp i) (hf.dirD_bound i) x)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add h
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Real.sqrt m ^ N)))
    (by positivity : 0 ≤ (2:ℝ)^N)).trans_eq ?_
  unfold pointwiseConst
  ring

lemma Profile.kernel_integrable_of_pointwise (hf : Profile f N R B) (hR : 0 ≤ R) (hN : m < N) :
    Integrable (𝓕⁻ f) := by
  have h : Integrable (fun x : E => (1 + ‖x‖) ^ (-(N:ℝ))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin];exact_mod_cast hN)
  refine (h.const_mul (pointwiseConst m N R * B)).mono'
    (inverse_continuous hf.integrable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖),Real.rpow_natCast,← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hf.pointwise_decay hR x

end Sharp

end VacuumTransport
end
