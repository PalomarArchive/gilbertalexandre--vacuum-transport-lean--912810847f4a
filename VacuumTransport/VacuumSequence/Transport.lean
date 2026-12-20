module

public import VacuumTransport.VacuumSequence.M8Scalar
public import VacuumTransport.VacuumSequence.TensorVariation
public import VacuumTransport.VacuumSequence.M11

/-!
# Metric-bound transport tests

A transport problem consists of an actual vacuum family, a product
symbol and two nested cutoffs. The field, probe, coefficients, matrix
defect, and cubic are functions of these inputs.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal

open VacuumSequence

/-- Exact odd transport tests on a vacuum family. The two support
inclusions separate metric localization from the skew probe. -/
structure GaugeFreeTransportExact (m : ℕ) [NeZero m] where
  seq : Family m
  window : Cut m
  outer : Cut m
  space : Cut m
  angular : Angular m
  inside : tsupport space.fn ⊆ interior {x | outer x = 1}
  nested : tsupport outer.fn ⊆ interior {x | window x = 1}

end VacuumTransport.Microlocal

namespace VacuumTransport.Microlocal.GaugeFreeTransportExact

open VacuumSequence Finset

variable {m : ℕ} [NeZero m] (V : GaugeFreeTransportExact m)


abbrev data := V.seq.toSym V.window

abbrev w (k : ℕ) := V.seq.comp V.window k

abbrev test (k : ℕ) := probe V.angular V.outer V.space (V.w k)

abbrev mat (x : Rm m) := (V.seq.g x).mat

abbrev Y (k : ℕ) (x : Rm m) := gradAt (V.w k) x

abbrev W (k : ℕ) (x : Rm m) := wAt (V.w k) x

abbrev Z (k : ℕ) (x : Rm m) := gradAt (V.test k) x

abbrev T (k : ℕ) (x : Rm m) := wAt (V.test k) x

abbrev cubic (k : ℕ) := ∫ x, testedDensity V.mat (V.w k) (V.test k) x

def a (z : Rm m × Rm m) := V.space z.1 * V.angular z.2

lemma mat_C1 (i j : Fin m) : ContDiff ℝ 1 fun x => V.mat x i j :=
  (V.seq.smooth_g i j).of_le (by simp)

theorem ha : IsExactTransportSymbol V.a where
  smooth := by
    exact (V.space.smooth.comp contDiff_fst).contDiffOn.mul
      (V.angular.smooth.comp contDiff_snd.contDiffOn (fun _ h => h))
  homog x ξ t ht := by
    rw [a, a, V.angular.hom t ht]
    ring
  odd x ξ := by rw [a, a, V.angular.odd, mul_neg]
  compact_x := by
    obtain ⟨R,hR⟩ := V.space.compact.isBounded.subset_closedBall 0
    refine ⟨R, fun x ξ hx => ?_⟩
    have h : x ∉ tsupport V.space.fn := fun h' =>
      hx.not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR h')
    rw [a, Cut.zero h, zero_mul]

lemma controlled (P : FI m) : Controlled (fun k => V.w k P) := V.seq.controlled V.window P

lemma sym (k : ℕ) : SymTest (V.w k) := V.seq.comp_sym V.window k

lemma test_sym (k : ℕ) : SymTest (V.test k) := fun i j => by
  unfold test probe
  rw [V.sym k i j]

lemma integrable_cubic (k : ℕ) :
    Integrable (fun x => testedDensity V.mat (V.w k) (V.test k) x) :=
  tested_integrable V.seq.smooth_g (fun x => (V.seq.g x).det_mat_neg.ne) _ _

lemma vacuum (k : ℕ) : (∫ x, firstDensity (V.seq.G k) (V.test k) x) = 0 :=
  V.seq.vacuum_test k (V.test_sym k)

lemma outer_one {x : Rm m} (hx : x ∈ tsupport V.space.fn) : V.outer x = 1 :=
  interior_subset (V.inside hx)

lemma outer_mul (x : Rm m) : V.outer x * V.space x = V.space x := by
  by_cases hx : x ∈ tsupport V.space.fn
  · rw [V.outer_one hx, one_mul]
  · rw [Cut.zero hx, mul_zero]

lemma window_one {x : Rm m} (hx : x ∈ tsupport V.outer.fn) : V.window x = 1 :=
  interior_subset (V.nested hx)

lemma window_D {x : Rm m} (hx : x ∈ tsupport V.outer.fn) (r : Fin m) :
    D r V.window x = 0 := by
  have he : V.window.fn =ᶠ[𝓝 x] fun _ => 1 := mem_interior_iff_mem_nhds.mp (V.nested hx)
  rw [D, he.fderiv_eq, fderiv_const_apply]
  rfl

lemma W_eq (k : ℕ) {x : Rm m} (hx : x ∈ tsupport V.outer.fn) :
    V.W k x = V.seq.Hx k x := by
  funext i j
  change V.window x * _ = _
  rw [V.window_one hx, one_mul]

lemma Y_eq (k : ℕ) {x : Rm m} (hx : x ∈ tsupport V.outer.fn) :
    V.Y k x = V.seq.Y k x := by
  funext r i j
  change D r (V.seq.comp V.window k (i,j)) x = _
  rw [Family.comp_diff, V.window_one hx, V.window_D hx, zero_mul, one_mul, zero_add]

lemma not_space {x : Rm m} (hx : x ∉ tsupport V.outer.fn) : x ∉ tsupport V.space.fn :=
  fun h => zero_ne_one ((Cut.zero hx).symm.trans (V.outer_one h))

lemma test_zero (k : ℕ) (P : FI m) {x : Rm m} (hx : x ∉ tsupport V.outer.fn) :
    V.test k P x = 0 :=
  skew_zero _ _ (Cut.zero hx) (Cut.zero (V.not_space hx))

lemma T_zero (k : ℕ) {x : Rm m} (hx : x ∉ tsupport V.outer.fn) : V.T k x = 0 :=
  funext fun i => funext fun j => V.test_zero k (i,j) hx

lemma Z_zero (k : ℕ) {x : Rm m} (hx : x ∉ tsupport V.outer.fn) : V.Z k x = 0 :=
  funext fun r => funext fun _ => funext fun _ => skew_D_zero _ _ hx (V.not_space hx) r

lemma test_bound (P : FI m) : LBound p3 (fun k => (V.test k P).fn) :=
  (V.controlled P).skew_bound V.angular V.outer V.space

lemma grad_bound (I : Slot m) : LBound p3 (fun k x => pick (V.Y k x) I) :=
  (V.controlled I.1).deriv I.2

lemma test_grad (I : Slot m) : LBound p3 (fun k x => pick (V.Z k x) I -
    skew V.angular V.outer V.space ((V.w k I.1).diff I.2) x) :=
  (V.controlled I.1).derivative_commutator V.angular V.outer V.space I.2

lemma test_kept (k : ℕ) (x : Rm m) (P : FI m) :
    V.window x * V.test k P x = V.test k P x := by
  by_cases hx : x ∈ tsupport V.outer.fn
  · rw [V.window_one hx, one_mul]
  · rw [V.test_zero _ _ hx, mul_zero]

lemma grad_kept (k : ℕ) (x : Rm m) (I : Slot m) :
    V.window x * pick (V.Z k x) I = pick (V.Z k x) I := by
  by_cases hx : x ∈ tsupport V.outer.fn
  · rw [V.window_one hx, one_mul]
  · rw [V.Z_zero k hx]
    simp [pick]

lemma first_vanish : Remainder (fun k => firstDensity V.seq.g (V.test k)) := by
  let c := fun P => V.window.mul (smooth_einstein V.seq.reg P)
  have h := (Remainder.sum fun P => (V.controlled P).skew_weak V.angular V.outer V.space (c P))
    |>.scale (-1)
  refine h.of_integral (fun k => first_integrable V.seq.reg (V.test_sym k)) fun k => ?_
  rw [first_exact V.seq.reg (V.test_sym k), integral_const_mul, neg_one_mul,
    integral_finsetSum _ (fun P _ => ((V.controlled P).skew_weak
      V.angular V.outer V.space (c P)).integrable k)]
  congr 1
  refine sum_congr rfl fun P _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  change V.window x * einstein V.seq.g P x * V.test k P x = _
  rw [mul_right_comm, V.test_kept]
end VacuumTransport.Microlocal.GaugeFreeTransportExact
