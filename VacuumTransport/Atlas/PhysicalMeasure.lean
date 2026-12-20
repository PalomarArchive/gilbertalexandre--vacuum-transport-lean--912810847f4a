module

public import VacuumTransport.Atlas.PhysicalTrace

/-!
# The normalized cotangent transfer of the physical measure

The determinant from the trace cancels the spatial change of
variables. The two powers of covector length remain. They are exactly
the ones needed for homogeneous observables of degree two.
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

/-- Pull a test on the new cosphere back to the old one with its
degree-two homogeneity factor. Extend by zero off the overlap. -/
def pull2 (T : Transition m) (F : Xs m → ℝ) : Xs m → ℝ :=
  (Prod.fst ⁻¹' T.e.target).indicator fun z => T.r z * F (T.move z)

variable {T : Transition m} {F : Xs m → ℝ}

lemma pull2_of_mem {z : Xs m} (hx : z.1 ∈ T.e.target) :
    T.pull2 F z = T.r z * F (T.move z) :=
  indicator_of_mem (show z ∈ Prod.fst ⁻¹' T.e.target from hx) _

lemma pull2_zero {z : Xs m} (hx : z.1 ∉ T.e.target) :
    T.pull2 F z = 0 :=
  indicator_of_notMem (show z ∉ Prod.fst ⁻¹' T.e.target from hx) _

lemma pull2_support {K : Set (Rm m)} (h : ∀ z : Xs m, z.1 ∉ K → F z = 0)
    (z : Xs m) (hz : z.1 ∉ T.e '' K) : T.pull2 F z = 0 := by
  by_cases hx : z.1 ∈ T.e.target
  · rw [pull2_of_mem hx, h _ (by
      rw [T.move_eq hx]
      exact fun hy => hz ⟨_,hy,T.e.right_inv hx⟩), mul_zero]
  exact pull2_zero hx

lemma pull2_continuous (T : Transition m) {K : Set (Rm m)}
    (hK : IsCompact K) (hk : K ⊆ T.e.source)
    (hF : Continuous F) (h : ∀ z : Xs m, z.1 ∉ K → F z = 0) :
    Continuous (T.pull2 F) := by
  have hc := hK.image_of_continuousOn (T.e.continuousOn.mono hk)
  refine supported_continuous (hc.isClosed.preimage continuous_fst)
    (T.e.open_target.preimage continuous_fst) ?_ ?_ ?_
  · exact preimage_mono (image_subset_iff.mpr fun _ hy => T.e.map_source (hk hy))
  · exact (T.r_continuous.mul (hF.comp_continuousOn T.move_continuous)).congr
      fun _ hx => pull2_of_mem hx
  · exact fun z hz => by_contra fun h' => hz (pull2_support h z h')

variable [NeZero m] {X Y : Source m}

def traced (Y : Source m) (F : Xs m → ℝ) (P Q : FI m) (z : Xs m) : ℝ :=
  F z * Y.H.physCoef P Q z.1 z.2

lemma traced_continuous (Y : Source m) (hF : Continuous F) (P Q : FI m) :
    Continuous (traced Y F P Q) :=
  hF.mul (Y.H.continuous_physMat P Q)

lemma traced_even (Y : Source m) (hp : ∀ z, F (reverseDirection z) = F z)
    (P Q : FI m) (z : Xs m) : traced Y F P Q (reverseDirection z) = traced Y F P Q z := by
  simp only [traced, hp, reverseDirection_fst, reverseDirection_snd, Y.H.physCoef_neg]

lemma Source.integral_trace (X : Source m) (f : Xs m → ℝ) (G : FI m → FI m → Xs m → ℝ)
    (hi : ∀ P Q, Integrable (G P Q) X.τ)
    (he : ∀ᵐ z ∂X.τ, X.H.physDensity z * f z = -(1/4) * ∑ P, ∑ Q, G P Q z) :
    (∫ z, f z ∂X.H.muPhys) = -(1/4) * ∑ P, ∑ Q, ∫ z, G P Q z ∂X.τ := by
  rw [SymGaugeFreeData.muPhys,
    integral_withDensity_eq_integral_toReal_smul X.H.measurable_physDensity.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z, -(1/4) * ∑ P, ∑ Q, G P Q z ∂X.τ := by
      apply integral_congr_ae
      filter_upwards [X.H.ae_physDensity_nonneg, he] with z hz hz'
      rw [ENNReal.toReal_ofReal hz, smul_eq_mul, hz']
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _
        (fun P _ => integrable_finsetSum _ (fun Q _ => hi P Q))]
      exact congrArg _ (Finset.sum_congr rfl fun P _ =>
        integral_finsetSum _ (fun Q _ => hi P Q))

variable (a b : Test T)

lemma traced_localized (Y : Source m) (F : Xs m → ℝ) :
    ∀ᵐ z ∂Y.τ, Y.H.physDensity z * (a z.1 * b z.1 * F z) =
      -(1/4) * ∑ P, ∑ Q, traced Y F P Q z * a.localized b Y Q P z := by
  filter_upwards [Y.H.ae_physDensity_eq] with z hz
  rw [hz, mul_assoc (-(1/4) : ℝ)]
  simp only [Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_)
  simp only [traced, Test.localized, Source.D]
  ring

lemma Related.traced_adjusted (h : T.Related X Y) (F : Xs m → ℝ) :
    ∀ᵐ z ∂X.τ, X.H.physDensity z * T.pull2 (fun w => a w.1 * b w.1 * F w) z =
      -(1/4) * ∑ P, ∑ Q, traced Y F P Q (T.move z) * a.adjusted b X Q P z := by
  filter_upwards [X.H.ae_physDensity_eq, h.trace_mix] with z hz ht
  by_cases hx : z.1 ∈ T.e.target
  · let L := ∑ P, ∑ Q, X.H.physCoef P Q z.1 z.2 * X.D Q P z
    have hd : X.H.physDensity z = -(1/4) * L := hz
    have hr : (∑ P, ∑ Q, traced Y F P Q (T.move z) * a.adjusted b X Q P z) =
        (F (T.move z) * (a.weight z.1 * b.weight z.1 * T.r z)) *
          (∑ P, ∑ Q, Y.H.physCoef P Q (T.move z).1 (T.move z).2 * T.mix X Q P z) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      simp only [traced, Test.adjusted]
      ring
    rw [hr, ht hx, a.weight_mul b hx, hd, pull2_of_mem hx, T.move_eq hx]
    change -(1/4) * L * (T.r z * (a (T.e.symm z.1) * b (T.e.symm z.1) *
      F (T.e.symm z.1, ⟨T.n z, T.n_mem hx⟩))) = -(1/4) *
      (F (T.e.symm z.1, ⟨T.n z, T.n_mem hx⟩) * (|(T.symm.J z.1).det| *
        (a (T.e.symm z.1) * b (T.e.symm z.1)) * T.r z) *
      (|(T.J (T.e.symm z.1)).det| * L))
    conv_lhs => rw [show -(1/4) * L = |(T.symm.J z.1).det| * |(T.J (T.e.symm z.1)).det| *
      (-(1/4) * L) by rw [T.jacobian_mul hx, one_mul]]
    ring
  · simp [pull2_zero hx, Test.adjusted, a.weight_of_notMem hx]

theorem Related.even_pair (h : T.Related X Y) (hF : Continuous F)
    (hp : ∀ z, F (reverseDirection z) = F z) :
    (∫ z, a z.1 * b z.1 * F z ∂Y.H.muPhys) =
      ∫ z, T.pull2 (fun w => a w.1 * b w.1 * F w) z ∂X.H.muPhys := by
  rw [Y.integral_trace _ (fun P Q z => traced Y F P Q z * a.localized b Y Q P z)
      (fun P Q => a.int_localized b Y _ _ _ (traced_continuous Y hF P Q))
      (traced_localized a b Y F),
    X.integral_trace _ (fun P Q z => traced Y F P Q (T.move z) * a.adjusted b X Q P z)
      (fun P Q => a.int_adjusted b X _ _ _ (traced_continuous Y hF P Q))
      (h.traced_adjusted a b F)]
  exact congrArg _ (Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
    h.joint_limit a b Q P (traced_continuous Y hF P Q) (traced_even Y hp P Q))

end Transition

end VacuumTransport.Atlas
