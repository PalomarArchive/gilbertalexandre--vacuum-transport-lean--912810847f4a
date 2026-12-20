module

public import VacuumTransport.HarmonicAnalysis.AngularM15

/-!
# The physical trace of the separated angular distribution (M17)

The Lorentz covariance identity is tested against all three components
of the limiting distribution. The two errors disappear by applying the
high-slot principal identities separately. The choice c(n) = b n gives
a global smooth transversal with b⁻¹(c(n),n) = |n|². On a local patch this
trace agrees with every allowed constant-transversal expression.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


open Microlocal Mixed Principal
open scoped Matrix
variable [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "J" => (Fin m × FI m)

namespace AngularTrace

variable (b : LorentzMetric m) {a c : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

def contraction (ha : ContDiff ℝ ∞ a) : AngularFn m :=
  ⟨fun e n => bdot_g b (toCov (a (e,n))) (toCov n), by
    apply ContDiff.contDiffOn
    simp only [bdot_g,bdotI,toCov]
    fun_prop⟩

def derivative (ha : ContDiff ℝ ∞ a) (P Q : FI m) : AngularFn m :=
  ⟨fun e n => dP_g b (toCov n) (toCov (a (e,n))) (unit P) (unit Q), by
    apply ContDiff.contDiffOn
    simp only [mixed_coefficients]
    fun_prop⟩

def variation (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (P R : FI m) : AngularFn m :=
  ⟨fun e n => lvar_g b (toCov (a (e,n))) (toCov (c (e,n))) (unit P) R.1 R.2, by
    apply ContDiff.contDiffOn
    simp only [lvar_g,lvarI,symI,contrI,Matrix.of_apply,
      Matrix.sub_apply,toCov]
    fun_prop⟩

lemma frob_pop (n : E) (U : Mat m) (Q : FI m) :
    frob U (Pop_g b (toCov n) (unit Q)) = ∑ R, U R.1 R.2 * coefficient b R Q n := by
  simp only [frob,Fintype.sum_prod_type,coefficient_pop]

lemma variation_identity (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (Ψ : AngularFn m) (P Q : FI m) :
    (Ψ.mul (contraction b hc)).mul (derivative b ha P Q) -
      (Ψ.mul (contraction b ha)).mul (derivative b hc P Q) =
    -(∑ R, (Ψ.mul (variation b ha hc P R)).mul (highDir b R Q)) -
      (∑ R, (Ψ.mul (variation b ha hc Q R)).mul (highDir b R P)) := by
  apply Subtype.ext
  funext e n
  have h := lorentz_identity_g b (toCov (a (e,n))) (toCov (c (e,n))) (toCov n)
    (unit_symm P) (unit_symm Q)
  rw [frob_pop,frob_pop] at h
  simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,AngularFn.mul_apply, highDir,
    contraction,derivative,variation,mul_assoc,← Finset.mul_sum]
  linear_combination Ψ.val e n * h


/-- A transversal depending smoothly on the high direction. -/
def transversal (p : E × E) : E := WithLp.toLp 2 (b.mat *ᵥ toCov p.2)

lemma smooth_transversal : ContDiff ℝ ∞ (transversal b) := by
  change ContDiff ℝ ∞ (fun p : E × E =>
    (EuclideanSpace.equiv (Fin m) ℝ).symm (b.mat *ᵥ toCov p.2))
  apply (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp
  unfold Matrix.mulVec dotProduct toCov
  fun_prop

lemma transversal_identity (e n : E) :
    (contraction b (smooth_transversal b)).val e n = ‖n‖ ^ 2 := by
  change bdotI b.inv (b.mat *ᵥ toCov n) (toCov n) = _
  rw [bdotI_comm _ _ b.inv_symM, bdotI_eq,Matrix.mulVec_mulVec,b.inv_mul,
    Matrix.one_mulVec,AngularIdeal.dot_toCov]

/-- The density-weighted physical pairing on both principal kernels. -/
lemma physical (hm : (m:ℝ) ≠ 2) {n : E} (hn : ‖n‖ = 1)
    {T : Cov m} (hT : toCov n ⬝ᵥ T ≠ 0)
    {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W)
    (hPU : Pop_g b (toCov n) U = 0) (hPW : Pop_g b (toCov n) W = 0) (e : E) :
    -dP_g b (toCov n) (toCov (transversal b (e,n))) U W =
      b.jb * ipb_g b (Ucirc_g T (toCov n) U) (Ucirc_g T (toCov n) W) := by
  have hc : bdot_g b (toCov n) (toCov (transversal b (e,n))) = 1 := by
    rw [bdot_g,bdotI_comm _ _ b.inv_symM]
    exact (transversal_identity b e n).trans (by rw [hn,one_pow])
  rw [dP_g_null_kernel b hm hT hU hW hPU hPW,hc]
  ring


/-- Division is made only on the support, where the local transversal
has nonzero contraction. Off that support the quotient is smoothly zero. -/
def quotient (Ψ Φ : AngularFn m)
    (hs : ∀ p ∈ tsupport (Function.uncurry Ψ.val), Φ.val p.1 p.2 ≠ 0) : AngularFn m :=
  ⟨fun e n => Ψ.val e n / Φ.val e n, by
    change ContDiffOn ℝ ∞ (fun p : E × E => Ψ.val p.1 p.2 / Φ.val p.1 p.2) _
    intro p hp
    by_cases h : p ∈ tsupport (Function.uncurry Ψ.val)
    · exact (Ψ.smooth p hp).div (Φ.smooth p hp) (hs p h)
    refine (contDiffWithinAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).filter_mono nhdsWithin_le_nhds]
        with q hq
      exact (congrArg (· / Φ.val q.1 q.2) hq).trans (zero_div _)
    · exact (congrArg (· / Φ.val p.1 p.2)
        (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds).trans (zero_div _)⟩

omit [NeZero m] in
lemma quotient_mul (Ψ Φ : AngularFn m)
    (hs : ∀ p ∈ tsupport (Function.uncurry Ψ.val), Φ.val p.1 p.2 ≠ 0) :
    (quotient Ψ Φ hs).mul Φ = Ψ := by
  apply Subtype.ext
  funext e n
  change Ψ.val e n / Φ.val e n * Φ.val e n = Ψ.val e n
  rcases eq_or_ne (Ψ.val e n) 0 with hz | hz
  · rw [hz,zero_div,zero_mul]
  · exact div_mul_cancel₀ _ (hs (e,n) (subset_tsupport _ hz))

end AngularTrace

namespace AngularExtraction

open AngularTrace

variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ}
  {w : ℕ → FI m → 𝓢(EuclideanSpace ℝ (Fin m),ℂ)} {p : ℝ}
  (X : AngularExtraction D (normalized w) I G)

theorem covariance [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m)
    {a c : E × E → E} (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (Ψ : AngularFn m) :
    X.weighted A (derivative b ha) (Ψ.mul (contraction b hc)) =
      X.weighted A (derivative b hc) (Ψ.mul (contraction b ha)) := by
  apply sub_eq_zero.mp
  simp only [weighted_apply,← Finset.sum_sub_distrib,← map_sub,variation_identity]
  simp only [map_sub,map_neg,map_sum,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  suffices ∑ P, ∑ Q, ∑ R, X.outer A P Q
      ((Ψ.mul (variation b ha hc P R)).mul (highDir b R Q)) = 0 by
    rw [this,neg_zero,zero_sub,neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun Q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun R _ => X.principal_second hI b hp H hs R A Q _
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun R _ => X.principal_third hI hG b hp H hs R A P _


/-- The distribution τ of (M17), contracted using the global smooth transversal. -/
def tau (b : LorentzMetric m) (A : FI m) : AngularFn m →ₗ[ℝ] ℂ :=
  -(X.weighted A (derivative b (smooth_transversal b)))

/-- Covariance of τ under arbitrary smooth choices of transversal,
before division by any high-frequency contraction. -/
theorem tau_identity [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m)
    {a : E × E → E} (ha : ContDiff ℝ ∞ a) (Ψ : AngularFn m) :
    X.tau b A (Ψ.mul (contraction b ha)) = -X.weighted A (derivative b ha) Ψ := by
  change -X.weighted A (derivative b (smooth_transversal b)) _ = _
  rw [X.covariance hI hG b hp H hs A (smooth_transversal b) ha]
  congr 1
  refine X.weighted_congr _ _ fun e n _ hn => ?_
  rw [AngularFn.mul_apply,transversal_identity,hn,one_pow,mul_one]

/-- M17 on all angular tests, without a null-cone denominator. -/
theorem M17 [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m) (Ψ : AngularFn m) :
    X.tau b A (Ψ.mul (contraction b contDiff_fst)) = 0 := by
  rw [X.tau_identity hI hG b hp H hs,neg_eq_zero]
  exact X.mixed hI hG hlow b hp H hs A Ψ


/-- The local formula -∂ₐP / b⁻¹(a,n) equals the global distribution.
Thus two admissible transversals yield identical functionals on overlaps. -/
theorem tau_local [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m)
    {a : E × E → E} (ha : ContDiff ℝ ∞ a) (Ψ : AngularFn m)
    (hχ : ∀ z ∈ tsupport (Function.uncurry Ψ.val),
      bdot_g b (toCov (a z)) (toCov z.2) ≠ 0) :
    X.tau b A Ψ =
      -X.weighted A (derivative b ha) (quotient Ψ (contraction b ha) hχ) := by
  rw [← X.tau_identity hI hG b hp H hs A ha]
  exact congrArg (X.tau b A) (quotient_mul Ψ (contraction b ha) hχ).symm

end AngularExtraction

end VacuumTransport
