module

public import VacuumTransport.HarmonicAnalysis.M10Density
public import VacuumTransport.HarmonicAnalysis.M10Plane
public import VacuumTransport.HarmonicAnalysis.PrincipalWard
public import VacuumTransport.HarmonicAnalysis.MixedVariation

/-!
# The homogeneous cubic vertex and its angular test

The covector test is the pullback of the physical symbol by the Euclidean
coordinate equivalence. This identifies the derivative in the angular
test with the one taken on the Fourier side.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

open Principal

/-- Transport an angular symbol to the covector coordinates used by the
tensor identities. -/
def onCov (a : Angular m) (x : Cov m) : ℝ := a ((coord m).symm x)

lemma onCov_smooth (a : Angular m) : ContDiffOn ℝ ∞ (onCov a) {x | x ≠ 0} :=
  a.smooth.comp (coord m).symm.contDiff.contDiffOn
    (fun _ hx => ((coord m).symm.map_ne_zero_iff).mpr hx)

lemma onCov_hom (a : Angular m) (t : ℝ) (x : Cov m) (ht : 0 < t) :
    onCov a (t • x) = t * onCov a x := by
  rw [onCov, map_smul, a.hom t ht]; rfl

lemma onCov_odd (a : Angular m) (x : Cov m) : onCov a (-x) = -onCov a x := by
  rw [onCov, map_neg, a.odd]; rfl

lemma onCov_pullback (a : Angular m) : onCov a ∘ toCov = a.fn := rfl

lemma third_rot (p : E × E) : third (p.2, third p) = p.1 := by
  simp only [third]
  abel

lemma third_rot' (p : E × E) : third (third p, p.1) = p.2 := by
  simp only [third]
  abel

variable [NeZero m]
variable (b : LorentzMetric m) (a : Angular m) (A B C : FI m)

def leadingTest : AngularFn m :=
  m15Test b (onCov_smooth a) (onCov_hom a) (onCov_odd a) (unit A) (unit B) (unit C)

lemma leadingTest_eq (e : E) {n : E} (hn : n ≠ 0) :
    (leadingTest b a A B C).val e n =
      (a e - fderiv ℝ a.fn n e) * dMetricP_g b (unit A) (toCov n) (unit B) (unit C) := by
  change psiAngular b (onCov a) _ _ _ e n = _
  rw [psiAngular_eq b (onCov_smooth a) _ _ _ hn, onCov_pullback]
  rfl

lemma vertex_smooth :
    ContDiff ℝ ∞ (fun p : E × E × E => vertex b A B C p.1 p.2.1 p.2.2) :=
  smooth_Vhat _ _ _ _

lemma vertex_smul (r : ℝ) (ξ η ζ : E) :
    vertex b A B C (r • ξ) (r • η) (r • ζ) = r ^ 2 * vertex b A B C ξ η ζ :=
  Vhat_smul b _ _ _ _ (toCov ξ) (toCov η) (toCov ζ)

lemma vertex_cycle (ξ η ζ : E) :
    vertex b A B C ξ η ζ = vertex b B C A η ζ ξ := by
  unfold vertex Vhat_g VhatI
  exact congrArg Neg.neg (add_rotate _ _ _)

lemma vertex_limit (n : E) :
    vertex b A B C 0 n (-n) = dMetricP_g b (unit A) (toCov n) (unit B) (unit C) :=
  (Vhat_g_zero_left b (toCov n) _ _ _).2.2

lemma m14_cycle (p : E × E) :
    m14 b a A B C p.1 p.2 = m14 b a B C A p.2 (third p) := by
  rw [m14,m14,Prod.mk.eta,third_rot,vertex_cycle]
  congr 1
  ring

lemma vertex_plane :
    ContDiff ℝ ∞ (fun p : E × E => vertex b A B C p.1 p.2 (third p)) := by
  have ht : ContDiff ℝ ∞ (fun p : E × E => (p.1,p.2,third p)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk third_smooth)
  have h := (vertex_smooth b A B C).comp ht
  exact h

def mass (p : E × E) : ℝ := ‖p.1‖ * ‖p.2‖ * ‖third p‖

omit [NeZero m] in
lemma mass_smooth : ContDiffOn ℝ ∞ (mass (m := m)) regularPlane :=
  ((contDiffOn_fst.norm ℝ (fun x (hp : x ∈ regularPlane (m := m)) => hp.1)).mul
    (contDiffOn_snd.norm ℝ (fun x (hp : x ∈ regularPlane (m := m)) => hp.2.1))).mul
    (third_smooth.contDiffOn.norm ℝ (fun x (hp : x ∈ regularPlane (m := m)) => hp.2.2))

omit [NeZero m] in
lemma mass_ne_zero {p : E × E} (hp : p ∈ regularPlane) : mass p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hp.1) (norm_ne_zero_iff.mpr hp.2.1))
    (norm_ne_zero_iff.mpr hp.2.2)

omit [NeZero m] in
lemma mass_dil {r : ℝ} (hr : 0 < r) (p : E × E) : mass (r • p) = r ^ 3 * mass p := by
  simp only [mass, Prod.smul_fst, Prod.smul_snd, third_dil, norm_smul, Real.norm_of_nonneg hr.le]
  ring

def testSum (p : E × E) : ℝ := a p.1 + a p.2 + a (third p)

omit [NeZero m] in
lemma testSum_smooth : ContDiffOn ℝ ∞ (testSum a) regularPlane :=
  ((a.smooth.comp contDiffOn_fst (fun x (hp : x ∈ regularPlane (m := m)) => hp.1)).add
    (a.smooth.comp contDiffOn_snd (fun x (hp : x ∈ regularPlane (m := m)) => hp.2.1))).add
    (a.smooth.comp third_smooth.contDiffOn (fun x (hp : x ∈ regularPlane (m := m)) => hp.2.2))

omit [NeZero m] in
lemma testSum_dil {r : ℝ} (hr : 0 < r) (p : E × E) : testSum a (r • p) = r * testSum a p := by
  simp only [testSum, Prod.smul_fst, Prod.smul_snd, third_dil, a.hom _ hr, mul_add]

lemma m14_eq (p : E × E) :
    m14 b a A B C p.1 p.2 =
      ((testSum a p * vertex b A B C p.1 p.2 (third p) / mass p : ℝ) : ℂ) := rfl

lemma m14_zero {p : E × E} (hp : p ∉ regularPlane) : m14 b a A B C p.1 p.2 = 0 := by
  have hm : mass p = 0 := by
    by_contra h
    exact hp ⟨norm_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
      norm_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
      norm_ne_zero_iff.mp (right_ne_zero_of_mul h)⟩
  rw [m14_eq, hm, div_zero, Complex.ofReal_zero]

lemma m14_plane : PlaneSymbol (Function.uncurry (m14 b a A B C)) where
  smooth := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (((testSum_smooth a).mul (vertex_plane b A B C).contDiffOn).div mass_smooth
      (fun _ hp => mass_ne_zero hp))
  scale r hr p _ := by
    change m14 b a A B C (r • p).1 (r • p).2 = m14 b a A B C p.1 p.2
    rw [m14_eq, m14_eq, testSum_dil a hr, mass_dil hr, Prod.smul_fst, Prod.smul_snd, third_dil,
      vertex_smul, ← mul_assoc _ _ (vertex _ _ _ _ _ _ _)]
    congr 1
    rw [show r * testSum a p * r ^ 2 = r ^ 3 * testSum a p by ring,
      mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]

end FlatCubic

end VacuumTransport
end
