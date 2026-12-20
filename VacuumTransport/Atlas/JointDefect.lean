module

public import VacuumTransport.Atlas.DefectEntries
public import VacuumTransport.Atlas.JointApproximation

/-!
# Joint change of variables for the real defect entries

A compact pair of spatial tests localizes both sides of the formula.
Once localized, every continuous even joint test is allowed.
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

namespace Test
variable (a b : Test T)

def localized (Y : Source m) (P Q : FI m) (z : Xs m) : ℝ :=
  a z.1 * b z.1 * Y.D P Q z

lemma localized_integrable (Y : Source m) (P Q : FI m) :
    Integrable (a.localized b Y P Q) Y.τ := by
  simpa only [localized, mul_one] using!
    a.int_test b Y P Q (continuous_const (y := (1 : ℝ)))

lemma localized_support (Y : Source m) (P Q : FI m) (z : Xs m)
    (h : a.localized b Y P Q z ≠ 0) : z.1 ∈ tsupport a.fn := by
  exact subset_tsupport a.fn (fun hz => h (by simp [localized,hz]))

lemma adjusted_support (X : Source m) (P Q : FI m) (z : Xs m)
    (h : a.adjusted b X P Q z ≠ 0) : (T.move z).1 ∈ tsupport a.fn := by
  have hw : a.weight z.1 ≠ 0 := fun hz => h (by simp [adjusted,hz])
  have hx := a.K_sub (a.weight_supp hw)
  rw [T.move_eq hx]
  exact subset_tsupport a.fn (fun hz => hw (by rw [a.weight_of_mem hx, hz, zero_mul]))

omit [NeZero m] in
lemma product_continuous (F : Xs m → ℝ) (hF : Continuous F) :
    Continuous (fun z => a z.1 * b z.1 * F z) :=
  ((a.smooth.continuous.mul b.smooth.continuous).comp continuous_fst).mul hF

omit [NeZero m] in
lemma product_compact (F : Xs m → ℝ) :
    HasCompactSupport (fun z => a z.1 * b z.1 * F z) := by
  refine .of_support_subset_isCompact
    (a.compact.isCompact.prod (isCompact_univ (X := Sph m))) (fun z hz => ⟨?_, mem_univ _⟩)
  exact subset_tsupport a.fn (fun hx => hz (by simp [hx]))

lemma int_localized (Y : Source m) (P Q : FI m) (F : Xs m → ℝ) (hF : Continuous F) :
    Integrable (fun z => F z * a.localized b Y P Q z) Y.τ := by
  have hi := Y.int_mul P Q (a.product_continuous b F hF) (a.product_compact b F)
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simp only [localized]
  ring

omit [NeZero m] in
lemma adjusted_supported (F : Xs m → ℝ) (hF : Continuous F) :
    T.Supported (fun z => a.weight z.1 * b.weight z.1 * T.r z * F (T.move z)) :=
  ((a.weight_supported.mul b.weight_supported.cont.continuousOn).mul T.r_continuous).mul
    (hF.comp_continuousOn T.move_continuous)

lemma int_adjusted (X : Source m) (P Q : FI m) (F : Xs m → ℝ) (hF : Continuous F) :
    Integrable (fun z => F (T.move z) * a.adjusted b X P Q z) X.τ := by
  have hi := (a.adjusted_supported b F hF).int_mix X P Q
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simp only [adjusted]
  ring

end Test

variable (a b : Test T)

lemma Related.sep_limit (h : T.Related X Y) (P Q : FI m)
    {F : Xs m → ℝ} (hF : EvenSep F) :
    (∫ z, F z * a.localized b Y P Q z ∂Y.τ) =
      ∫ z, F (T.move z) * a.adjusted b X P Q z ∂X.τ := by
  induction hF with
  | @atom f s hf hs hp =>
    let c := a.mul (hf.contDiffOn (s := T.e.source))
    refine Eq.trans ?_ ((h.entry_limit c b P Q hs hp).trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Test.localized, c, Test.mul_apply]
      ring
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z.1 ∈ T.e.target
      · simp only [T.move_eq hz, c, Test.adjusted, Test.weight_scale]
        ring
      · simp [c, Test.adjusted, Test.weight_scale, a.weight_of_notMem hz]
  | @add F G hF hG ihF ihG =>
    simp only [add_mul]
    rw [integral_add (a.int_localized b Y P Q _ hF.continuous)
      (a.int_localized b Y P Q _ hG.continuous),
      integral_add (a.int_adjusted b X P Q _ hF.continuous)
      (a.int_adjusted b X P Q _ hG.continuous), ihF, ihG]

theorem Related.joint_limit (h : T.Related X Y) (P Q : FI m)
    {F : Xs m → ℝ} (hF : Continuous F) (hp : ∀ z, F (reverseDirection z) = F z) :
    (∫ z, F z * a.localized b Y P Q z ∂Y.τ) =
      ∫ z, F (T.move z) * a.adjusted b X P Q z ∂X.τ :=
  equal_of_even_sep a.compact.isCompact (a.localized_integrable b Y P Q)
    (a.adjusted_integrable b X P Q) (a.localized_support b Y P Q) (a.adjusted_support b X P Q)
    (a.int_localized b Y P Q) (a.int_adjusted b X P Q)
    (fun _ hG => h.sep_limit a b P Q hG) hF hp

end Transition

end VacuumTransport.Atlas
