module

public import VacuumTransport.HarmonicAnalysis.AngularDensity
public import VacuumTransport.HarmonicAnalysis.MixedVariation

/-!
# The mixed angular generator

After contraction with the frozen energy Hessian, the subprincipal
variation in (M21) is exactly the mixed generator minus a high principal
term. The latter vanishes by the second principal identity. High-slot
exchange supplies the missing parity, and smooth product approximation
removes the remaining separation of variables.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

open Microlocal Mixed

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "J" => (Fin m × FI m)

namespace Principal

lemma frozen_symm (b : LorentzMetric m) (i j : J) : frozen b i j = frozen b j i := by
  unfold frozen symCoefB
  exact congrArg Complex.ofReal (BformI_symm _ _ _ b.inv_symM _ _)

lemma coefficient_symm (b : LorentzMetric m) (P Q : FI m) (n : E) :
    coefficient b P Q n = coefficient b Q P n :=
  PformI_symm _ _ b.inv_symM _ _

/-- The mixed generator expressed in the indices of the frozen Hessian. -/
lemma mixed_coefficients (b : LorentzMetric m) (P Q : FI m) (e n : E) :
    dP_g b (toCov n) (toCov e) (unit P) (unit Q) =
      ∑ α, ∑ β, (e α * n β + e β * n α) * symCoefB b α β P Q := by
  have h := Pform_g_add b (toCov n) (toCov e) (unit P) (unit Q)
  rw [show dP_g b (toCov n) (toCov e) (unit P) (unit Q) =
      Pform_g b (toCov n + toCov e) (unit P) (unit Q) -
        Pform_g b (toCov n) (unit P) (unit Q) - Pform_g b (toCov e) (unit P) (unit Q)
    by rw [h]; ring]
  simp only [unit, Pform_g_symPart_eq, ← Finset.sum_sub_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [toCov]
  ring

def mixedDir (b : LorentzMetric m) (P Q : FI m) : AngularFn m :=
  ⟨fun e n => dP_g b (toCov n) (toCov e) (unit P) (unit Q), by
    apply ContDiff.contDiffOn
    simp only [mixed_coefficients]
    fun_prop⟩

lemma mixedDir_reflect (b : LorentzMetric m) (P Q : FI m) (e n : E) :
    (mixedDir b P Q).val e (-n) = -(mixedDir b Q P).val e n := by
  change dP_g b (-(toCov n)) (toCov e) (unit P) (unit Q) = _
  rw [show dP_g b (-(toCov n)) (toCov e) (unit P) (unit Q) =
      -dP_g b (toCov n) (toCov e) (unit P) (unit Q) from
    (isBilin_dP_g b _ _).neg_left _ _]
  simp only [mixedDir, dP_g, dPformI]
  rw [dPcoreI_symm _ _ b.inv_symM]

/-- The coefficient of the high principal term in (M21). -/
def highWeight {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) : AngularFn m :=
  ⟨fun e n => f e * fderiv ℝ r n e, by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ r) p.2 :=
      (hr.contDiffAt (isOpen_compl_singleton.mem_nhds hp.2)).fderiv_right (by simp)
    exact ((hf.contDiffAt (isOpen_compl_singleton.mem_nhds hp.1)).comp p contDiffAt_fst).mul
      ((hd.comp p contDiffAt_snd).clm_apply contDiffAt_fst)⟩

lemma variation_contraction (b : LorentzMetric m) (P Q : FI m)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ∑ α, ∑ β, symCoefB b α β P Q • variationTest α β hr hf =
      (AngularFn.tensor hf hr).mul (mixedDir b P Q) -
      (highWeight hr hf).mul (highDir b Q P) := by
  apply Subtype.ext
  funext e n
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, variationTest, variation, Submodule.coe_sub, Pi.sub_apply,
    AngularFn.mul_apply, AngularFn.tensor, highWeight, highDir, mixedDir,
    mixed_coefficients, coefficient_symm b Q P]
  simp only [coefficient, unit, Pform_g_symPart_eq, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [toCov]
  ring

end Principal

namespace AngularExtraction

open Principal

variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ}
  {w : ℕ → FI m → 𝓢(EuclideanSpace ℝ (Fin m),ℂ)} {p : ℝ}
  (X : AngularExtraction D (normalized w) I G)

theorem outer_variation [I.NeBot] [G.NeBot] (hI : I ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p) {B : ℕ → J → J → 𝓢(E,ℂ)}
    (H : M9Sequence p (frozen b) B w) (hs : ∀ i a c, w i (a,c) = w i (c,a))
    (A : FI m) {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ∑ i : J, ∑ j : J, frozen b i j * X.outer A i.2 j.2 (variationTest i.1 j.1 hr hf) =
      X.weighted A (mixedDir b) (AngularFn.tensor hf hr) := by
  have he (P Q : FI m) : ∑ α, ∑ β, frozen b (α,P) (β,Q) *
      X.outer A P Q (variationTest α β hr hf) =
      X.outer A P Q ((AngularFn.tensor hf hr).mul (mixedDir b P Q)) -
        X.outer A P Q ((highWeight hr hf).mul (highDir b Q P)) := by
    rw [← map_sub, ← variation_contraction]
    simp only [map_sum, map_smul, frozen, Complex.real_smul]
  have hπ (F : J → ℂ) : ∑ i, F i = ∑ P, ∑ α, F (α,P) := Fintype.sum_prod_type_right F
  simp only [hπ]
  have he' (P : FI m) : ∑ α, ∑ Q, ∑ β, frozen b (α,P) (β,Q) *
      X.outer A P Q (variationTest α β hr hf) =
      ∑ Q, (X.outer A P Q ((AngularFn.tensor hf hr).mul (mixedDir b P Q)) -
        X.outer A P Q ((highWeight hr hf).mul (highDir b Q P))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Q _ => he P Q
  simp only [he', Finset.sum_sub_distrib, weighted_apply]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [X.principal_second hI b hp H hs, Finset.sum_const_zero, sub_zero]

lemma mixed_reflect [I.NeBot] [G.NeBot] (hG : G ≤ atTop)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖normalized w i A‖ ≤ M)
    (b : LorentzMetric m) (A : FI m) (Ψ : AngularFn m) :
    X.weighted A (mixedDir b) Ψ = -X.weighted A (mixedDir b) Ψ.flipHigh := by
  rw [weighted_apply, weighted_apply, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [X.exchange hG hM hu, ← map_neg]
  apply congrArg (X.outer A P Q)
  apply Subtype.ext
  funext x y
  change Ψ.val x (-y) * (mixedDir b Q P).val x (-y) =
    -(Ψ.val x (-y) * (mixedDir b P Q).val x y)
  rw [mixedDir_reflect, mul_neg]

/-- A degree-one odd extension of the antisymmetric part of a high test. -/
def oddLift (g : E → ℝ) (x : E) := ‖x‖ * (g (dirN x) - g (-dirN x))

omit [NeZero m] in
lemma oddLift_smooth {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (oddLift g) {0}ᶜ := by
  have hd : ContDiffOn ℝ ∞ (dirN (m := m)) {0}ᶜ := contDiffOn_phaseDirection
  have hn : ContDiffOn ℝ ∞ (fun x : E => ‖x‖) {0}ᶜ :=
    contDiffOn_id.norm ℝ (fun _ h => h)
  exact hn.mul ((hg.comp_contDiffOn hd).sub (hg.comp_contDiffOn hd.neg))

omit [NeZero m] in
lemma oddLift_hom (g : E → ℝ) (t : ℝ) (x : E) (ht : 0 < t) :
    oddLift g (t • x) = t * oddLift g x := by
  simp only [oddLift, dirN_smul ht, norm_smul, Real.norm_of_nonneg ht.le, mul_assoc]

omit [NeZero m] in
lemma oddLift_odd (g : E → ℝ) (x : E) : oddLift g (-x) = -oddLift g x := by
  simp only [oddLift, dirN_negate, neg_neg, norm_neg]
  ring

omit [NeZero m] in
lemma oddLift_unit (g : E → ℝ) (x : E) (hx : ‖x‖ = 1) :
    oddLift g x = g x - g (-x) := by
  simp only [oddLift, dirN, hx, inv_one, one_smul, one_mul]

/-- Passing from degree-one odd tests to general smooth coefficients uses
the oddness of the generator, exchange of the high labels and finite-order
density in the pair of directions. -/
theorem mixed_of_odd_products [I.NeBot] [G.NeBot] (hG : G ≤ atTop) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i A, ‖normalized w i A‖ ≤ M) (b : LorentzMetric m) (A : FI m)
    (h : ∀ {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ),
      (∀ (t : ℝ) (x : E), 0 < t → r (t • x) = t * r x) →
      (∀ x, r (-x) = -r x) → ∀ hf : ContDiffOn ℝ ∞ f {0}ᶜ,
      X.weighted A (mixedDir b) (AngularFn.tensor hf hr) = 0)
    (Ψ : AngularFn m) : X.weighted A (mixedDir b) Ψ = 0 := by
  refine X.weighted_zero_of_products hM hu A (mixedDir b) ?_ Ψ
  intro f g hf hg
  let Z := AngularFn.tensor hf.contDiffOn hg.contDiffOn
  have hz : X.weighted A (mixedDir b) (Z - Z.flipHigh) = 0 := by
    rw [← h (oddLift_smooth hg) (oddLift_hom g) (oddLift_odd g) hf.contDiffOn]
    apply X.weighted_congr
    intro x y _ hy
    change f x * g y - f x * g (-y) = f x * oddLift g y
    rw [oddLift_unit g y hy, mul_sub]
  rw [map_sub] at hz
  have hs := X.mixed_reflect hG hM hu b A Z
  change X.weighted A (mixedDir b) Z = 0
  linear_combination (hz + hs) / 2

end AngularExtraction

end VacuumTransport
