module

public import VacuumTransport.VacuumSequence.PairedLimit
public import VacuumTransport.VacuumSequence.BracketCoordinates

/-!
# Vacuum transport up to the cubic estimate

For every separated odd symbol the skew pairing has the signed Poisson
bracket limit. Both sides are derived from the same metric sequence and
the same defect subsequence. In particular the cubic estimate alone
implies the transport identity for these tests.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


lemma derivative_metric (x : Rm m) (r : Fin m) :
    V.seq.X x r = metricDeriv V.seq.g x r := by
  apply Matrix.ext
  intro i j
  exact D_coord_symm (V.seq.smooth_g i j) r x

lemma derivatives (z : Xs m) (r : Fin m) :
    symAx V.a z r = D r V.space z.1 * V.angular (z.2 : Rm m) ∧
    symAξ V.a z r = V.space z.1 * D r V.angular (z.2 : Rm m) := by
  have hx : HasFDerivAt (fun p : Rm m × Rm m => V.space p.1)
      ((fderiv ℝ V.space.fn z.1).comp (ContinuousLinearMap.fst ℝ (Rm m) (Rm m)))
      (z.1, (z.2 : Rm m)) :=
    (V.space.smooth.differentiable (by simp) z.1).hasFDerivAt.comp
    (z.1, (z.2 : Rm m)) hasFDerivAt_fst
  have hξ : HasFDerivAt (fun p : Rm m × Rm m => V.angular p.2)
      ((fderiv ℝ V.angular.fn (z.2 : Rm m)).comp (ContinuousLinearMap.snd ℝ (Rm m) (Rm m)))
      (z.1, (z.2 : Rm m)) :=
    (V.angular.diff (show (z.2 : Rm m) ≠ 0 from cotPt_mem z)).hasFDerivAt.comp
    (z.1, (z.2 : Rm m)) hasFDerivAt_snd
  have ha : HasFDerivAt V.a _ (z.1, (z.2 : Rm m)) := hx.mul hξ
  rw [symAx, symAξ, ha.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul,
    mul_zero, zero_add, add_zero, D, ev]
  exact ⟨mul_comm _ _, trivial⟩

lemma space_outer {x : Rm m} (hx : x ∈ tsupport V.space.fn) :
    x ∈ tsupport V.outer.fn := by
  by_contra h
  exact V.not_space h hx

lemma spatial_apply (I J : Slot m) (x : Rm m) :
    V.spatial I J x = D J.2 V.space x * entry (V.mat x) I J := by
  change D J.2 V.space x * V.coef I J x = _
  by_cases hx : x ∈ tsupport V.space.fn
  · rw [V.coef_apply, V.window_one (V.space_outer hx), one_mul]
  · rw [Cut.D_zero hx, zero_mul, zero_mul]

lemma metric_apply (I J : Slot m) (r : Fin m) (x : Rm m) :
    V.metric I J r x = V.space x * dEntry (V.mat x) (metricDeriv V.seq.g x r) I J := by
  change V.space x * D r (fun y => V.window y * entry (V.seq.g y).mat I J) x = _
  by_cases hx : x ∈ tsupport V.space.fn
  · rw [D_mul V.window.smooth (V.seq.smooth_entry I J), V.window_D (V.space_outer hx),
      V.window_one (V.space_outer hx), zero_mul, zero_add, one_mul, D_entry V.seq.reg]
    rw [← V.derivative_metric x r]
  · rw [Cut.zero hx, zero_mul, zero_mul]

lemma term_eq (I J : Slot m) (z : Xs m) :
    V.limitTerm I J z = rawComponent (V.mat z.1) (cv (z.2 : Rm m))
      (symAx V.a z) (symAξ V.a z) (metricDeriv V.seq.g z.1) I J *
        (V.data.MD.D z I.1 J.1).re := by
  have h : V.angular (z.2 : Rm m) =
      ∑ r, cv (z.2 : Rm m) r * D r V.angular (z.2 : Rm m) :=
    (V.angular.euler _).symm.trans (V.angular.d_coord _ _)
  simp only [limitTerm, V.pairLimit_eq, V.spatial_apply, V.metric_apply, rawComponent,
    (V.derivatives z _).1, (V.derivatives z _).2, h, sub_mul, mul_sum, sum_mul]
  congr 1
  · exact sum_congr rfl fun r _ => by ring
  · exact sum_congr rfl fun r _ => by ring

def traceDensity (z : Xs m) := (symCoefMat (bracketForm (V.seq.g z.1) (cv (z.2 : Rm m))
    (symAx V.a z) (symAξ V.a z) (metricDeriv V.seq.g z.1)) * V.data.MD.D z).trace.re

lemma ae_trace : V.limitDensity =ᵐ[V.data.MD.τ] V.traceDensity := by
  filter_upwards [V.data.ae_good] with z hz
  rw [traceDensity, trace_coordinates _ _ _ _ (metricDeriv_isSymm _ _) hz.1.1 hz.2.1]
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => V.term_eq I J z

lemma trace_integrable : Integrable V.traceDensity V.data.MD.τ :=
  V.limitDensity_integrable.congr V.ae_trace

lemma bracket_integrable : Integrable (exactBracket V.seq.g V.a) V.data.muPhys :=
  integrable_exactBracket V.data V.mat_C1 V.ha

/-- The limiting principal Hessian pairing is minus the physical
transport bracket. -/
theorem principal_bracket :
    Tendsto (fun k => ∫ x, V.principal (V.data.MD.φ k) x) atTop
      (𝓝 (-∫ z, exactBracket V.seq.g V.a z ∂V.data.muPhys)) := by
  have h := V.principal_limit
  rw [integral_congr_ae V.ae_trace] at h
  have he : (∫ z, V.traceDensity z ∂V.data.MD.τ) / 2 =
      -∫ z, exactBracket V.seq.g V.a z ∂V.data.muPhys :=
    (integral_trace_bracket_sym V.data (symAx V.a) (symAξ V.a) _ (metricDeriv_isSymm V.seq.g)
      V.bracket_integrable).2
  rwa [he] at h

/-- The transport identity, assuming just decay of the concrete tested
cubic for this sequence. -/
theorem transport (h : Tendsto V.cubic atTop (𝓝 0)) :
    (∫ z, exactBracket V.seq.g V.a z ∂V.data.muPhys) = 0 :=
  neg_eq_zero.mp (tendsto_nhds_unique V.principal_bracket
    ((V.principal_zero h).comp V.data.MD.mono.tendsto_atTop))

end VacuumTransport.Microlocal.GaugeFreeTransportExact
