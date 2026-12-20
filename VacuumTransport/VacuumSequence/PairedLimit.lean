module

public import VacuumTransport.VacuumSequence.PrincipalPair

/-!
# Limits of the paired principal terms

The coefficient and multiplier in each pairing are exactly those in
the matrix defect of the same localized metric sequence.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


def pairLimitC (I J : Slot m) (r : Fin m) (b : Cut m) (z : Xs m) :=
  (b z.1 : ℂ) * (((cv (z.2 : Rm m) I.2 * cv (z.2 : Rm m) J.2 : ℝ) : ℂ) *
    V.angular.omega r z.2) * V.data.MD.D z I.1 J.1

def pairLimit (I J : Slot m) (r : Fin m) (b : Cut m) (z : Xs m) :=
  (V.pairLimitC I J r b z).re

lemma limitC_integrable (I J : Slot m) (r : Fin m) (b : Cut m) :
    Integrable (V.pairLimitC I J r b) V.data.MD.τ := by
  let σ := fun ξ : Rm m =>
    ((cv ξ I.2 * cv ξ J.2 : ℝ) : ℂ) * V.angular.omega r ξ
  have hs : Continuous σ := (continuous_ofReal_comp
    (((EuclideanSpace.proj (𝕜 := ℝ) I.2).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) J.2).continuous)).mul (V.angular.omega_cont r)
  exact V.data.integrable_mul_D
    (continuous_prod_sph (continuous_ofReal_comp b.smooth.continuous) hs)
    (hasCompactSupport_prod (σ := σ) (hasCompactSupport_ofReal_comp b.compact)) _ _

lemma limit_integrable (I J : Slot m) (r : Fin m) (b : Cut m) :
    Integrable (V.pairLimit I J r b) V.data.MD.τ :=
  (V.limitC_integrable I J r b).re

lemma pairLimit_eq (I J : Slot m) (r : Fin m) (b : Cut m) (z : Xs m) :
    V.pairLimit I J r b z =
      b z.1 * (cv (z.2 : Rm m) I.2 * cv (z.2 : Rm m) J.2 *
        D r V.angular (z.2 : Rm m)) * (V.data.MD.D z I.1 J.1).re := by
  have hξ : ‖(z.2 : Rm m)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
  simp only [pairLimit, pairLimitC, Angular.omega, hξ, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]

lemma paired_limit (I J : Slot m) (r : Fin m) (b : Cut m) :
    Tendsto (fun k => ∫ x, V.pair I J r b (V.data.MD.φ k) x) atTop
      (𝓝 (∫ z, V.pairLimit I J r b z ∂V.data.MD.τ)) := by
  have h := V.data.tendsto_sf_dS I.1 J.1 J.2 I.2 (continuous_ofReal_comp b.smooth.continuous)
    (hasCompactSupport_ofReal_comp b.compact) (V.angular.omega_cont r)
  have ht := (Complex.continuous_re.tendsto _).comp h
  have he : (∫ z, V.pairLimit I J r b z ∂V.data.MD.τ) =
      (∫ z, V.pairLimitC I J r b z ∂V.data.MD.τ).re := by
    rw [← RCLike.re_to_complex, ← integral_re (V.limitC_integrable I J r b)]
    rfl
  rw [he]
  refine ht.congr fun k => ?_
  let n := V.data.MD.φ k
  refine Eq.trans ?_ (V.angular.pair_zeroth r (V.slot I n) (V.slot J n) b).symm
  unfold slot
  rw [Cut.diff_sch, Cut.diff_sch]
  rfl

def limitTerm (I J : Slot m) (z : Xs m) :=
  2 * (∑ r, V.pairLimit I (J.1,r) r (V.spatial I J) z) -
  ∑ r, V.pairLimit I J r (V.metric I J r) z

def limitDensity (z : Xs m) := ∑ I, ∑ J, V.limitTerm I J z

lemma limitTerm_integrable (I J : Slot m) :
    Integrable (V.limitTerm I J) V.data.MD.τ :=
  ((integrable_finsetSum _ fun r _ => V.limit_integrable I (J.1,r) r (V.spatial I J)).const_mul
    2).sub (integrable_finsetSum _ fun r _ => V.limit_integrable I J r (V.metric I J r))

lemma limitDensity_integrable :
    Integrable V.limitDensity V.data.MD.τ :=
  integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => V.limitTerm_integrable I J


lemma paired_leading (I J : Slot m) :
    Tendsto (fun k => ∫ x, V.leading I J (V.data.MD.φ k) x) atTop
      (𝓝 (∫ z, V.limitTerm I J z ∂V.data.MD.τ)) := by
  have h₁ := tendsto_finsetSum (s := univ) fun r _ =>
    V.paired_limit I (J.1,r) r (V.spatial I J)
  have h₂ := tendsto_finsetSum (s := univ) fun r _ =>
    V.paired_limit I J r (V.metric I J r)
  have ha := fun r => V.limit_integrable I (J.1,r) r (V.spatial I J)
  have hb := fun r => V.limit_integrable I J r (V.metric I J r)
  unfold limitTerm
  rw [integral_sub ((integrable_finsetSum _ (fun r _ => ha r)).const_mul 2)
    (integrable_finsetSum _ (fun r _ => hb r)), integral_const_mul,
    integral_finsetSum _ (fun r _ => ha r), integral_finsetSum _ (fun r _ => hb r)]
  refine ((h₁.const_mul 2).sub h₂).congr fun k => ?_
  have ha' := fun r => V.pair_integrable I (J.1,r) r (V.spatial I J) (V.data.MD.φ k)
  have hb' := fun r => V.pair_integrable I J r (V.metric I J r) (V.data.MD.φ k)
  unfold leading
  rw [integral_sub ((integrable_finsetSum _ (fun r _ => ha' r)).const_mul 2)
    (integrable_finsetSum _ (fun r _ => hb' r)), integral_const_mul,
    integral_finsetSum _ (fun r _ => ha' r), integral_finsetSum _ (fun r _ => hb' r)]

lemma paired_sum :
    Tendsto (fun k => ∫ x, V.leadingSum (V.data.MD.φ k) x) atTop
      (𝓝 (∫ z, V.limitDensity z ∂V.data.MD.τ)) := by
  have h := tendsto_finsetSum (s := univ) fun I _ => tendsto_finsetSum (s := univ)
    fun J _ => V.paired_leading I J
  unfold limitDensity
  rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _
    (fun J _ => V.limitTerm_integrable I J))]
  simp only [integral_finsetSum _ (fun J _ => V.limitTerm_integrable _ J)]
  refine h.congr fun k => ?_
  unfold leadingSum
  rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _
    (fun J _ => V.leading_integrable I J _))]
  exact sum_congr rfl fun I _ => (integral_finsetSum _ fun J _ =>
    V.leading_integrable I J (V.data.MD.φ k)).symm

lemma principal_limit :
    Tendsto (fun k => ∫ x, V.principal (V.data.MD.φ k) x) atTop
      (𝓝 ((∫ z, V.limitDensity z ∂V.data.MD.τ) / 2)) := by
  have h := (V.leading_limit.comp V.data.MD.mono.tendsto_atTop).add V.paired_sum
  rw [zero_add] at h
  refine (h.div_const (2 : ℝ)).congr fun k => ?_
  simp only [Function.comp_apply, sub_add_cancel]
  ring

end VacuumTransport.Microlocal.GaugeFreeTransportExact
