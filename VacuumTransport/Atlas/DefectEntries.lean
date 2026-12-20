module

public import VacuumTransport.Atlas.TensorPullback

/-!
# The change of variables for differentiated defect measures

After summing the gradient components, the angular denominator has
become the squared length factor in the transformation law. The
remaining Jacobian is the one from the spatial test half-densities.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable [NeZero m] {T : Transition m} {X Y : Source m}

/-- Congruence of the source defect entries under the tensorial
change of frame before the radial and volume adjustments. -/
def mix (T : Transition m) (X : Source m) (P Q : FI m) (z : Xs m) : ℝ :=
  ∑ B, ∑ C, entry (T.J (T.e.symm z.1)) P B *
    entry (T.J (T.e.symm z.1)) Q C * X.D B C z

omit [NeZero m] in
lemma entry_continuous (T : Transition m) (P B : FI m) :
    ContinuousOn (fun z : Xs m => entry (T.J (T.e.symm z.1)) P B)
      (Prod.fst ⁻¹' T.e.target) :=
  ((T.entry_smooth P B).continuousOn.comp T.e.continuousOn_symm T.e.symm.mapsTo).comp
    continuous_fst.continuousOn (mapsTo_preimage _ _)

lemma Supported.int_mix {F : Xs m → ℝ} (h : T.Supported F) (X : Source m) (P Q : FI m) :
    Integrable (fun z => F z * T.mix X P Q z) X.τ := by
  simp only [mix, Finset.mul_sum]
  refine integrable_finsetSum _ fun B _ => integrable_finsetSum _ fun C _ => ?_
  have hi := (h.mul ((T.entry_continuous P B).mul (T.entry_continuous Q C))).int X B C
  simpa only [Pi.mul_apply, mul_assoc] using hi

namespace Test
variable (a b : Test T) (X : Source m)

def adjusted (P Q : FI m) (z : Xs m) : ℝ :=
  a.weight z.1 * b.weight z.1 * T.r z * T.mix X P Q z

omit [NeZero m] in
lemma weight_supported : T.Supported (fun z => a.weight z.1) := by
  simpa only [mul_one] using Supported.atom a (continuous_const (y := (1 : ℝ)))

lemma adjusted_integrable (P Q : FI m) :
    Integrable (a.adjusted b X P Q) X.τ :=
  ((a.weight_supported.mul b.weight_supported.cont.continuousOn).mul T.r_continuous).int_mix X P Q

def term (P Q B C : FI m) (i : Fin m) (s : Rm m → ℝ) (z : Xs m) : ℝ :=
  s (T.n z) * (a.coef P B z * T.A z i) * (b.coef Q C z * T.A z i) * X.D B C z

lemma term_integrable (P Q B C : FI m) (i : Fin m) {s : Rm m → ℝ}
    (hs : Continuous s) : Integrable (a.term b X P Q B C i s) X.τ :=
  (((a.lead_generated X P B i).supported.angular hs).mul
    (b.lead_generated X Q C i).supported.cont.continuousOn).int X B C

lemma sum_term (P Q : FI m) (s : Rm m → ℝ) (z : Xs m) :
    ∑ i, ∑ B, ∑ C, a.term b X P Q B C i s z = s (T.n z) * a.adjusted b X P Q z := by
  rw [Finset.sum_comm]
  simp only [adjusted, mix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [T.r_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [term, coef]
  ring

lemma integral_adjusted (P Q : FI m) {s : Rm m → ℝ} (hs : Continuous s) :
    (∫ z, s (T.n z) * a.adjusted b X P Q z ∂X.τ) =
      ∑ i, ∑ B, ∑ C, ∫ z, a.term b X P Q B C i s z ∂X.τ := by
  simp_rw [← a.sum_term b X P Q s]
  have hi (i : Fin m) (B C : FI m) := a.term_integrable b X P Q B C i hs
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun B _ =>
    integrable_finsetSum _ (fun C _ => hi i B C)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun B _ => integrable_finsetSum _ (fun C _ => hi i B C))]
  exact Finset.sum_congr rfl fun B _ => integral_finsetSum _ (fun C _ => hi i B C)

lemma lead_limit (P Q : FI m) (i : Fin m) {s : Rm m → ℝ} (hs : Continuous s)
    (hp : ∀ x, s (-x) = s x) :
    Tendsto (fun k => ip (ang s (∑ B, a.lead X P B i k)) (∑ C, b.lead X Q C i k))
      atTop (𝓝 (∑ B, ∑ C, ∫ z, a.term b X P Q B C i s z ∂X.τ)) := by
  simp only [map_sum, ip, sum_inner]
  simp only [inner_sum, Complex.re_sum]
  exact tendsto_finsetSum _ fun B _ => tendsto_finsetSum _ fun C _ =>
    angular_transfer (a.lead_generated X P B i) (b.lead_generated X Q C i) hs hp

end Test

theorem Related.entry_limit (h : T.Related X Y) (a b : Test T) (P Q : FI m)
    {s : Rm m → ℝ} (hs : Continuous s) (hp : ∀ x, s (-x) = s x) :
    (∫ z, a z.1 * b z.1 * s z.2 * Y.D P Q z ∂Y.τ) =
      ∫ z, s (T.n z) * a.adjusted b X P Q z ∂X.τ := by
  rw [a.integral_adjusted b X P Q hs]
  refine tendsto_nhds_unique (a.sample_limit b Y P Q hs) (tendsto_finsetSum _ fun i _ => ?_)
  have hu := h.derivatives a P i
  have hv := h.derivatives b Q i
  obtain ⟨M,hM⟩ := (a.pos_weak Y P i).1
  obtain ⟨N,hN⟩ := (b.pos_weak Y Q i).1
  exact ip_congr_limit (a.lead_limit b X P Q i hs hp)
    (Bounded.map (hu.symm.bounded hM) (ang s)) (hv.symm.bounded hN)
    (hu.map (ang s)) hv

end Transition

end VacuumTransport.Atlas
