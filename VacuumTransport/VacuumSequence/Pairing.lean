module

public import VacuumTransport.VacuumSequence.Stress

/-!
# L² pairing of the metric defects

At angular symbol one, the Fourier multiplier is the identity on L².
The derivative landing on the localization is small, so all principal
quadratic tests can be paired with the same localized perturbations.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable [NeZero m]

lemma fmult_hom_one :
    fmult (homExt (1 : Rm m → ℂ)) = ContinuousLinearMap.id ℂ (L2 m) := by
  rw [← fmult_one]
  refine fmult_congr_ae (bdd_homExt continuous_const).memLp ?_
  have h0 : ∀ᵐ ξ ∂(volume : Measure (Rm m)), ξ ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  filter_upwards [h0] with ξ hξ
  rw [homExt_of_ne hξ]
  rfl

lemma sf_derivative_one (f g : Cut m) (a b : Fin m) {c : Rm m → ℝ}
    (hc : Continuous c) (hs : HasCompactSupport c) :
    sf ((dS g.sch b).toLp 2) ((dS f.sch a).toLp 2) (fun x => (c x : ℂ)) 1 =
      ((∫ x, D a f x * D b g x * c x : ℝ) : ℂ) := by
  have h := bdd_of_compactSupport (continuous_ofReal_comp hc)
    (hasCompactSupport_ofReal_comp hs)
  rw [sf, fmult_hom_one, ContinuousLinearMap.id_apply, inner_mulOp_right h.memLp,
    ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(dS g.sch b).coeFn_toLp 2 (volume : Measure (Rm m)),
    (dS f.sch a).coeFn_toLp 2 (volume : Measure (Rm m))] with x hg hf
  simp only [hg, hf, Cut.dS_apply, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

namespace Family

variable (S : Family m)

def rawPair (χ : Cut m) (P Q : FI m) (a b : Fin m) (c : Rm m → ℝ) (k : ℕ)
    (x : Rm m) :=
  χ x ^ 2 * (S.Y k x a P.1 P.2 * S.Y k x b Q.1 Q.2 * c x)

lemma int_rawPair (χ : Cut m) (P Q : FI m) (a b : Fin m) {c : Rm m → ℝ}
    (hc : Continuous c) (k : ℕ) : Integrable (S.rawPair χ P Q a b c k) := by
  have h := ((χ.smooth.continuous.pow 2).mul
    (((S.smooth_Y k a P.1 P.2).continuous.mul (S.smooth_Y k b Q.1 Q.2).continuous).mul hc))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.intro χ.compact fun x hx => by
    simp only [Pi.mul_apply, Pi.pow_apply, Cut.zero hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul])

lemma sf_local_error (χ : Cut m) (P Q : FI m) (a b : Fin m) {c : Rm m → ℝ}
    (hc : Continuous c) (hs : HasCompactSupport c) :
    Tendsto (fun k => sf ((dS (S.h χ k Q) b).toLp 2) ((dS (S.h χ k P) a).toLp 2)
      (fun x => (c x : ℂ)) 1 - ((∫ x, S.rawPair χ P Q a b c k x : ℝ) : ℂ))
      atTop (𝓝 0) := by
  let R := fun k x => D a (S.comp χ k P) x * D b (S.comp χ k Q) x * c x
  let A := fun k x => R k x - S.rawPair χ P Q a b c k x
  have hR : ∀ k, Continuous (R k) := fun k =>
    (((S.comp χ k P).diff a).smooth.continuous.mul
      ((S.comp χ k Q).diff b).smooth.continuous).mul hc
  have hA : S.Small (tsupport χ.fn) 2 A := by
    have h1 := (S.small_comp (χ.diff a) χ.compact P).mul (S.bound_diff χ χ.compact Q b)
    have h2 := ((S.bound_fixed χ.compact χ.smooth.continuous).mul (S.bound_Y _ a P.1 P.2))
      |>.mul_small (S.small_comp (χ.diff b) χ.compact Q)
    have he : A = fun k x =>
        ((S.comp (χ.diff a) k P) x * D b (S.comp χ k Q) x +
          χ x * S.Y k x a P.1 P.2 * (S.comp (χ.diff b) k Q) x) * c x := by
      funext k x
      simp only [A, R, rawPair, S.comp_diff]
      simp only [comp, Cut.mul, Cut.diff]
      ring
    rw [he]
    exact ((h1.add h2).mul (S.bound_fixed χ.compact hc)).up (by decide)
  have h0 := hA.integral_zero (by decide) χ.compact
    (fun k => (hR k).sub ((χ.smooth.continuous.pow 2).mul
      (((S.smooth_Y k a P.1 P.2).continuous.mul (S.smooth_Y k b Q.1 Q.2).continuous).mul hc)))
    (fun k x hx => by simp [A, R, rawPair, S.diff_zero χ _ _ _ hx, Cut.zero hx])
  have ht := (Complex.continuous_ofReal.tendsto _).comp h0
  rw [Complex.ofReal_zero] at ht
  refine ht.congr fun k => ?_
  have hir : Integrable (R k) := (hR k).integrable_of_hasCompactSupport (HasCompactSupport.intro χ.compact
    fun x hx => by simp [R, S.diff_zero χ _ _ _ hx])
  simp only [h, sf_derivative_one _ _ _ _ hc hs, Function.comp_apply, A,
    integral_sub hir (S.int_rawPair χ P Q a b hc k), Complex.ofReal_sub]
  rfl


/-- Any real quadratic degree-two test of the metric derivatives is
represented by the same L² pairings used in matrix defect extraction. -/
lemma sf_tensor_error (χ : Cut m) {T : Fin m → Fin m → FI m → FI m → Rm m → ℝ}
    (ht : ∀ a b P Q, Continuous (T a b P Q))
    (hs : ∀ a b P Q, HasCompactSupport (T a b P Q)) :
    Tendsto (fun k => (∑ P, ∑ Q, ∑ a, ∑ b,
      sf ((dS (S.h χ k Q) b).toLp 2) ((dS (S.h χ k P) a).toLp 2)
        (fun x => (T a b P Q x : ℂ)) 1) -
      ((∫ x, χ x ^ 2 * ∑ P, ∑ Q, ∑ a, ∑ b,
        S.Y k x a P.1 P.2 * S.Y k x b Q.1 Q.2 * T a b P Q x : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have he := tendsto_finsetSum (s := univ) fun P _ => tendsto_finsetSum (s := univ)
    fun Q _ => tendsto_finsetSum (s := univ) fun a _ => tendsto_finsetSum (s := univ)
    fun b _ => S.sf_local_error χ P Q a b (ht a b P Q) (hs a b P Q)
  simp only [sum_const_zero] at he
  refine he.congr fun k => ?_
  let B := fun P Q a b => S.rawPair χ P Q a b (T a b P Q) k
  have h0 : ∀ P Q a b, Integrable (B P Q a b) :=
    fun P Q a b => S.int_rawPair χ P Q a b (ht a b P Q) k
  have h1 : ∀ P Q a, Integrable (fun x => ∑ b, B P Q a b x) :=
    fun P Q a => integrable_finsetSum _ fun b _ => h0 P Q a b
  have h2 : ∀ P Q, Integrable (fun x => ∑ a, ∑ b, B P Q a b x) :=
    fun P Q => integrable_finsetSum _ fun a _ => h1 P Q a
  have h3 : ∀ P, Integrable (fun x => ∑ Q, ∑ a, ∑ b, B P Q a b x) :=
    fun P => integrable_finsetSum _ fun Q _ => h2 P Q
  have hi : (∫ x, ∑ P, ∑ Q, ∑ a, ∑ b, B P Q a b x) =
      ∑ P, ∑ Q, ∑ a, ∑ b, ∫ x, B P Q a b x := by
    rw [integral_finsetSum _ fun P _ => h3 P]
    refine sum_congr rfl fun P _ => ?_
    rw [integral_finsetSum _ fun Q _ => h2 P Q]
    refine sum_congr rfl fun Q _ => ?_
    rw [integral_finsetSum _ fun a _ => h1 P Q a]
    exact sum_congr rfl fun a _ => integral_finsetSum _ (fun b _ => h0 P Q a b)
  simp only [B, rawPair] at hi
  simp only [sum_sub_distrib, Finset.mul_sum, hi, Complex.ofReal_sum, rawPair]

lemma dB_compact {v : Rm m → Mat m} (hc : HasCompactSupport v) (a b : Fin m) (P Q : FI m) :
    HasCompactSupport fun x => dB (S.g x) (v x) a b P Q :=
  HasCompactSupport.intro hc fun x hx => by
    simp only [dB, image_eq_zero_of_notMem_tsupport hx, GaugeFreeData.dBformI_zero_H]

/-- The first-variation field of symmetric matrix defect extraction with
its limit computed from the actual coordinate curvature. -/
theorem first_var (χ : Cut m) {v : Rm m → Mat m} (hv : Continuous v)
    (hc : HasCompactSupport v) (hs : ∀ x, IsSymmM (v x)) :
    Tendsto (fun k => (1 / 2 : ℂ) * ∑ P, ∑ Q, ∑ a, ∑ b,
      sf ((dS (S.h χ k Q) b).toLp 2) ((dS (S.h χ k P) a).toLp 2)
        (fun x => (dB (S.g x) (v x) a b P Q : ℂ)) 1) atTop
      (𝓝 (coordEinsteinFunc (chart S.g) (localTest χ v) : ℂ)) := by
  have h1 := S.sf_tensor_error χ (S.continuous_dB hv) (S.dB_compact hc)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (S.stress χ hv hc hs)
  have ht := (h1.const_mul (1/2 : ℂ)).add h2
  rw [mul_zero, zero_add] at ht
  refine ht.congr fun k => ?_
  have hi : (∫ x, χ x ^ 2 * (dCform (S.g x).mat (v x) (S.Y k x) (S.Y k x) / 2)) =
      (∫ x, χ x ^ 2 * ∑ P : FI m, ∑ Q : FI m, ∑ a, ∑ b,
        S.Y k x a P.1 P.2 * S.Y k x b Q.1 Q.2 * dB (S.g x) (v x) a b P Q) / 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [dC_form_components _ (hs x) (S.Y_symm k x) (S.Y_symm k x), mul_div_assoc]
  simp only [Function.comp_apply, hi, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

end Family
end VacuumTransport.Microlocal.VacuumSequence
