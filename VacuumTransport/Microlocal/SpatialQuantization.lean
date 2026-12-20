module

public import VacuumTransport.Microlocal.SpatialFourier

/-!
# Quantization on L² by spatial Fourier inversion

The operator is a norm-convergent integral of products of compactly
supported multiplication operators and frequency multipliers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace SpatialSymbol

variable (a : SpatialSymbol m)

def cutoff : ContDiffBump (0 : E) :=
  ⟨a.R,a.R+1,a.radius,lt_add_one _⟩

def window (t x : E) : ℂ := (a.cutoff x : ℂ) * phase (-t) x

lemma window_eq (t x : E) :
    a.window t x = (a.cutoff x : ℂ) * (𝐞 (-⟪t,x⟫) : ℂ) := by
  rw [window,phase,inner_neg_right,real_inner_comm x t]

lemma window_cont : Continuous (Function.uncurry a.window) :=
  (Complex.continuous_ofReal.comp (a.cutoff.continuous.comp continuous_snd)).mul
    (phase_cont.comp (continuous_fst.neg.prodMk continuous_snd))

lemma continuous_window (t : E) : Continuous (a.window t) :=
  a.window_cont.comp (f := fun x : E => (t,x)) (continuous_const.prodMk continuous_id)

lemma window_compact (t : E) : HasCompactSupport (a.window t) :=
  (a.cutoff.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right

lemma window_bdd (t : E) : Bdd (a.window t) :=
  bdd_of_compactSupport (a.continuous_window t) (a.window_compact t)

lemma window_norm (t x : E) : ‖a.window t x‖ ≤ 1 := by
  rw [window,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg a.cutoff.nonneg]
  exact a.cutoff.le_one

lemma window_distance (t s x : E) : ‖a.window t x - a.window s x‖ ≤
    ‖packet (a.R+1) (-t) - packet (a.R+1) (-s)‖ := by
  rw [window,window,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.cutoff.nonneg]
  by_cases hx : x ∈ closedBall 0 (a.R+1)
  · exact (mul_le_of_le_one_left (norm_nonneg _) a.cutoff.le_one).trans
      (packet_distance hx _ _)
  · have hx' : a.cutoff.rOut ≤ dist x 0 := le_of_not_ge (mt mem_closedBall.mpr hx)
    rw [a.cutoff.zero_of_le_dist hx',zero_mul]
    exact norm_nonneg _

lemma window_multiplier_cont : Continuous (fun t => mulOp (a.window t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have ht := (((packet (m := m) (a.R+1)).continuous.comp continuous_neg).continuousAt
    (x := s)).sub_const (packet (a.R+1) (-s))
  simp only [Function.comp_apply,sub_self] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht' := ht.norm
  rw [norm_zero] at ht'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht'
  dsimp only
  rw [← mulOp_sub (a.window_bdd t) (a.window_bdd s)]
  exact norm_mulOp_le ((a.window_bdd t).sub (a.window_bdd s)) (norm_nonneg _)
    (a.window_distance t s)

def summand (t : E) : L2 m →L[ℂ] L2 m := mulOp (a.window t) ∘L fmult (a.coeff t)

lemma summand_cont : Continuous a.summand :=
  a.window_multiplier_cont.clm_comp a.multiplier_cont

lemma summand_bound (t : E) : ‖a.summand t‖ ≤ a.majorant t := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa only [one_mul] using mul_le_mul
    (norm_mulOp_le (a.window_bdd t) zero_le_one (a.window_norm t))
    (norm_fmult_le (a.coeff_bdd t) (a.majorant_nonneg t) (a.coeff_le t))
    (norm_nonneg _) zero_le_one

lemma summand_int : Integrable a.summand :=
  a.majorant_integrable.mono' a.summand_cont.aestronglyMeasurable
    (Eventually.of_forall a.summand_bound)

def op : L2 m →L[ℂ] L2 m := ∫ t, a.summand t

theorem op_bound : ‖a.op‖ ≤ ∫ t, a.majorant t :=
  norm_integral_le_of_norm_le a.majorant_integrable (Eventually.of_forall a.summand_bound)

lemma summand_eval_int (u : L2 m) : Integrable (fun t => a.summand t u) :=
  (ContinuousLinearMap.apply ℂ (L2 m) u).integrable_comp a.summand_int

lemma inner_op (u v : L2 m) :
    inner ℂ u (a.op v) = ∫ t, inner ℂ u (a.summand t v) := by
  rw [op,ContinuousLinearMap.integral_apply a.summand_int,integral_inner (a.summand_eval_int v)]

lemma summand_pair_bound (t : E) (u v : L2 m) :
    ‖inner ℂ u (a.summand t v)‖ ≤ ‖u‖ * (a.majorant t * ‖v‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((a.summand t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.summand_bound t)
      (norm_nonneg _))) (norm_nonneg _))

theorem inversion_window (x ξ : E) :
    a.val x ξ = ∫ t : E, a.window t x * a.coeff t ξ := by
  simp_rw [a.window_eq, mul_assoc]
  rw [integral_const_mul,← a.inversion]
  by_cases hx : x ∈ closedBall 0 a.R
  · rw [a.cutoff.one_of_mem_closedBall hx, Complex.ofReal_one, one_mul]
  · rw [a.outside hx, mul_zero]

end SpatialSymbol

end VacuumTransport.Microlocal
