module

public import VacuumTransport.HarmonicAnalysis.AngularFourierLimits
public import VacuumTransport.HarmonicAnalysis.AngularProductJets

/-!
# The principal and mixed ideals on finite-order tests

The three principal equations and the mixed identity are stable under convergence
of the sampled jets. The global transversal defines the trace as a continuous
functional on the same completed test space.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Principal Mixed AngularTrace
namespace AngularNExtraction
variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ}
  {u : ℕ → FI m → L3Field m}
local notation "V" => AngularCompletion m
local notation "J" => Fin m × FI m

variable (X : AngularNExtraction D u I G)

/-- Multiplication by a matrix of angular functions and contraction of the high slots. -/
def weighted (A : FI m) (P : FI m → FI m → AngularFn m) : V →L[ℝ] ℂ :=
  ∑ B, ∑ C, (X.outer A B C).comp (P B C).multiplier

theorem weighted_apply (A : FI m) (P : FI m → FI m → AngularFn m) (x : V) :
    X.weighted A P x = ∑ B, ∑ C, X.outer A B C ((P B C).multiplier x) := by
  simp only [weighted,sum_apply,ContinuousLinearMap.comp_apply]

theorem weighted_smooth (A : FI m) (P : FI m → FI m → AngularFn m) (Ψ : AngularFn m) :
    X.weighted A P (AngularN.embed (smoothInclusion Ψ)) = X.smooth.weighted A P Ψ := by
  simp only [weighted_apply, AngularFn.multiplier_smooth]
  rfl

variable [NeZero m]

/-- The completed trace, defined with the global transversal of (M17). -/
def tau (b : LorentzMetric m) (A : FI m) : V →L[ℝ] ℂ :=
  -(X.weighted A (derivative b (smooth_transversal b)))

theorem physical_order (b : LorentzMetric m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (A B C : FI m) (Ψ : AngularN m) (r : ℝ),
      0 ≤ r → Transfer.AngularBound Ψ.val r →
      ‖X.outer A B C Ψ.embed‖ + ‖X.tau b A Ψ.embed‖ ≤ R * r := by
  obtain ⟨R,hR,h⟩ := X.order_bound
  let t := fun A => ‖X.tau b A‖
  have ht (A) : 0 ≤ t A := norm_nonneg _
  refine ⟨R + ∑ A, t A,add_nonneg hR (Finset.sum_nonneg fun A _ => ht A),
    fun A B C Ψ r hr hb => ?_⟩
  rw [add_mul]
  refine add_le_add (h Ψ r hr hb A B C).2 (((X.tau b A).le_opNorm _).trans ?_)
  exact mul_le_mul (Finset.single_le_sum (f := t) (fun i _ => ht i) (Finset.mem_univ A))
    ((Ψ.norm_jet_le hr).mpr hb) (norm_nonneg _) (Finset.sum_nonneg fun i _ => ht i)

variable {w : ℕ → FI m → 𝓢(EuclideanSpace ℝ (Fin m),ℂ)} (Y : AngularNExtraction D (normalized w) I G)

lemma tau_smooth (b : LorentzMetric m) (A : FI m) (Ψ : AngularFn m) :
    Y.tau b A (AngularN.embed (smoothInclusion Ψ)) = Y.smooth.tau b A Ψ := by
  simp only [tau,neg_apply,weighted_smooth]
  rfl

variable [I.NeBot] [G.NeBot] {p : ℝ}

theorem principal_first (hI : I ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P R S : FI m) (x : V) :
    ∑ Q, Y.outer Q R S ((lowDir b P Q).multiplier x) = 0 := by
  refine smooth_jet_dense.induction_on (p := fun z =>
    ∑ Q, Y.outer Q R S ((lowDir b P Q).multiplier z) = 0)
    x (isClosed_eq (by fun_prop) continuous_const) fun Ψ => ?_
  simp only [AngularFn.multiplier_smooth]
  exact Y.smooth.principal_first hI b hp H hs P R S Ψ

theorem principal_second (hI : I ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P R S : FI m) (x : V) :
    ∑ Q, Y.outer R Q S ((highDir b P Q).multiplier x) = 0 := by
  refine smooth_jet_dense.induction_on (p := fun z =>
    ∑ Q, Y.outer R Q S ((highDir b P Q).multiplier z) = 0)
    x (isClosed_eq (by fun_prop) continuous_const) fun Ψ => ?_
  simp only [AngularFn.multiplier_smooth]
  exact Y.smooth.principal_second hI b hp H hs P R S Ψ

theorem principal_third (hI : I ≤ atTop) (hG : G ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P R S : FI m) (x : V) :
    ∑ Q, Y.outer R S Q ((highDir b P Q).multiplier x) = 0 := by
  refine smooth_jet_dense.induction_on (p := fun z =>
    ∑ Q, Y.outer R S Q ((highDir b P Q).multiplier z) = 0)
    x (isClosed_eq (by fun_prop) continuous_const) fun Ψ => ?_
  simp only [AngularFn.multiplier_smooth]
  exact Y.smooth.principal_third hI hG b hp H hs P R S Ψ

theorem mixed (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m) (x : V) :
    Y.weighted A (mixedDir b) x = 0 := by
  refine smooth_jet_dense.induction_on (p := fun z => Y.weighted A (mixedDir b) z = 0)
    x (isClosed_eq (Y.weighted _ _).continuous continuous_const) fun Ψ => ?_
  rw [Y.weighted_smooth]
  exact Y.smooth.mixed hI hG hlow b hp H hs A Ψ

theorem tau_identity (hI : I ≤ atTop) (hG : G ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m)
    {a : E × E → E} (ha : ContDiff ℝ ∞ a) (x : V) :
    Y.tau b A ((contraction b ha).multiplier x) = -Y.weighted A (derivative b ha) x := by
  refine smooth_jet_dense.induction_on (p := fun z =>
    Y.tau b A ((contraction b ha).multiplier z) = -Y.weighted A (derivative b ha) z)
    x (isClosed_eq (by fun_prop) (by fun_prop)) fun Ψ => ?_
  rw [AngularFn.multiplier_smooth,Y.tau_smooth,Y.weighted_smooth]
  exact Y.smooth.tau_identity hI hG b hp H hs A ha Ψ

theorem M17 (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m) (x : V) :
    Y.tau b A ((contraction b contDiff_fst).multiplier x) = 0 := by
  rw [Y.tau_identity hI hG b hp H hs,neg_eq_zero]
  exact Y.mixed hI hG hlow b hp H hs A x

end AngularNExtraction

end VacuumTransport
