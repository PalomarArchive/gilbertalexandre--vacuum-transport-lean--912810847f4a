module

public import VacuumTransport.HarmonicAnalysis.TransportSymbol

public import VacuumTransport.Microlocal.ReverseDirection

/-!
# Direction reversal

The Hamiltonian vector transforms by the negative tangent map under
direction reversal. Against an even measure the bracket of the difference
of a symbol and its reversal therefore has twice the original integral.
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

def rev : (Rm m × Rm m) →L[ℝ] Rm m × Rm m :=
  (ContinuousLinearMap.fst ℝ (Rm m) (Rm m)).prod (-(ContinuousLinearMap.snd ℝ _ _))

lemma rev_apply (p : Rm m × Rm m) : rev p = (p.1,-p.2) := rfl

/-- The antisymmetrization without a normalizing constant. -/
def antisym (a : Rm m × Rm m → ℝ) (p : Rm m × Rm m) := a p - a (rev p)

lemma antisym_odd (a : Rm m × Rm m → ℝ) (x ξ : Rm m) :
    antisym a (x,-ξ) = -antisym a (x,ξ) := by
  simp [antisym,rev_apply]

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

lemma antisym_symbol (ha : TransportSymbolOn U a) : TransportSymbolOn U (antisym a) where
  smooth := ha.smooth.sub (ha.smooth.comp rev.contDiff.contDiffOn
    (fun _ hp => neg_ne_zero.mpr hp))
  homog x ξ t ht := by
    simp only [antisym,rev_apply,← smul_neg,ha.homog _ _ _ ht,mul_sub]
  compact_x := by
    obtain ⟨K,hK,hU,hzero⟩ := ha.compact_x
    exact ⟨K,hK,hU,fun x hx ξ => by simp [antisym,rev_apply,hzero x hx]⟩

variable [NeZero m]

lemma dq_reverse (b : LorentzMetric m) (X : Mat m) (ξ : Rm m) :
    dqMetric_g b X (cv (-ξ)) = dqMetric_g b X (cv ξ) := by
  change dqMetric_g b X (-(cv ξ)) = _
  simp only [dqMetric_g, bdot_g, contr_g, contrI_neg_right, bdotI_neg_left, bdotI_neg_right, neg_neg]

lemma rev_hamilton (g : Rm m → LorentzMetric m) (z : Xs m) :
    rev (hamiltonDirection g z) = -hamiltonDirection g (reverseDirection z) := by
  rw [hamiltonDirection, hamiltonDirection]
  simp only [reverseDirection_fst,reverseDirection_snd,dq_reverse,map_sub,map_sum,map_smul,
    rev_apply,PiLp.neg_apply,mul_neg,neg_smul,neg_zero]
  have he (k : Fin m) : ((0, -EuclideanSpace.single k (1:ℝ)) : Rm m × Rm m) =
      -((0,EuclideanSpace.single k (1:ℝ)) : Rm m × Rm m) := by simp
  simp only [he,smul_neg,Finset.sum_neg_distrib]
  abel

lemma antisym_bracket (ha : TransportSymbolOn U a)
    (g : Rm m → LorentzMetric m) (z : Xs m) :
    exactBracket g (antisym a) z =
      exactBracket g a z + exactBracket g a (reverseDirection z) := by
  let p := (z.1, (z.2 : Rm m))
  have ha₁ : DifferentiableAt ℝ a p :=
    (ha.smooth.contDiffAt (isOpen_cot.mem_nhds (cotPt_mem z))).differentiableAt (by simp)
  have ha₂ : DifferentiableAt ℝ a (rev p) :=
    (ha.smooth.contDiffAt (isOpen_cot.mem_nhds
      (cotPt_mem (reverseDirection z)))).differentiableAt (by simp)
  have hd : fderiv ℝ (antisym a) p =
      fderiv ℝ a p - (fderiv ℝ a (rev p)).comp rev :=
    (ha₁.hasFDerivAt.sub (ha₂.hasFDerivAt.comp p rev.hasFDerivAt)).fderiv
  rw [exactBracket_apply,exactBracket_apply,exactBracket_apply,hd,
    sub_apply,ContinuousLinearMap.comp_apply,rev_hamilton,map_neg,sub_neg_eq_add]
  rfl

lemma integral_antisym {μ : Measure (Xs m)} {g : Rm m → LorentzMetric m}
    (ha : TransportSymbolOn U a) (heven : μ.map reverseDirection = μ)
    (hi : Integrable (exactBracket g a) μ) :
    ∫ z, exactBracket g (antisym a) z ∂μ = 2 * ∫ z, exactBracket g a z ∂μ := by
  have hm : MeasurePreserving reverseDirection μ μ := ⟨measurable_reverseDirection,heven⟩
  have he : (∫ z, exactBracket g a (reverseDirection z) ∂μ) =
      ∫ z, exactBracket g a z ∂μ :=
    hm.integral_comp directionInvolution.measurableEmbedding _
  simp only [ha.antisym_bracket]
  have hj : Integrable (fun z => exactBracket g a (reverseDirection z)) μ :=
    hm.integrable_comp_of_integrable hi
  rw [integral_add hi hj,he,two_mul]

end TransportSymbolOn

end Microlocal

end VacuumTransport
end
