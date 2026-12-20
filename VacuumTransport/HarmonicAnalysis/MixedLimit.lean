module

public import VacuumTransport.HarmonicAnalysis.MixedAngular

/-!
# Removing the auxiliary cutoffs from the mixed test

The band integrals below use the original inverse Fourier multiplier and the
actual line derivative of its product with the low wave. We prove integrability
and convergence of each pairing before invoking the uniform estimates.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma angular_integrable (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (j : ℤ) (z u v : 𝓢(E, ℂ)) :
    Integrable fun x => u x * (angularLow f j z x * v x) := by
  simp_rw [mul_left_comm (u _)]
  exact (int_pair u v).bdd_mul (continuous_angularLow hm hf hz j z).aestronglyMeasurable
    (Eventually.of_forall (inv_bound (lowDensity f j z)))

lemma angular_pair_limit (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (j : ℤ) (z u v : 𝓢(E, ℂ)) :
    Tendsto (fun n => pair u (smul2 (Sj j (angularApprox hf n z)) v)) atTop
      (𝓝 (∫ x, u x * (angularLow f j z x * v x))) := by
  let R := ∫ ξ, ‖lowDensity f j z ξ‖
  refine tendsto_integral_of_dominated_convergence (fun x => R * ‖u x * v x‖)
    (fun n => (int_pair u (smul2 (Sj j (angularApprox hf n z)) v)).aestronglyMeasurable)
    ((int_pair u v).norm.const_mul R) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [smul2_apply, mul_left_comm (u x), norm_mul]
    exact mul_le_mul_of_nonneg_right (Sj_angularApprox_bound hf hz j z n x) (norm_nonneg _)
  · exact (((angularLow_uniform hm hf hz j z).tendsto_at x).mul_const (v x)).const_mul (u x)

/-- `Vₖ` from (M19), with low field `z` and high field `w`. -/
def angularTest {d : E → ℂ} (hd : IsCS d) (a : E → ℝ) (f : E → ℂ)
    (K k : ℤ) (z w : 𝓢(E, ℂ)) (x : E) :=
  angularLow f (k - K) z x * opA a (band hd k w) x

/-- Product rule at the full angular symbol. -/
theorem angularTest_deriv (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (K k : ℤ) (z w : 𝓢(E, ℂ)) (α : Fin m) (x : E) :
    HasLineDerivAt ℝ (angularTest hd a f K k z w)
      (angularLow f (k - K) (dj α z) x * high hd ha k w x +
        angularLow f (k - K) z x * dj α (high hd ha k w) x) x (coordDir α) := by
  have hu := angularLow_deriv hm hf hz (k - K) z x α
  have hv := schwartz_on_line (high hd ha k w) x α 0
  simp only [zero_smul, add_zero] at hv
  unfold HasLineDerivAt at *
  simp only [angularTest, opA_eq_AS ha (FAnn_band_enlarged hd hA k w)]
  have H := hu.mul hv
  simp only [zero_smul, add_zero, high] at H
  exact H

lemma angularTest_integrable (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (K k : ℤ) (z w u : 𝓢(E, ℂ)) (α : Fin m) :
    Integrable fun x => u x * lineDeriv ℝ (angularTest hd a f K k z w) x (coordDir α) := by
  simp_rw [fun x => (angularTest_deriv hm hd hA ha hf hz K k z w α x).lineDeriv, mul_add]
  exact (angular_integrable hm hf hz _ _ _ _).add (angular_integrable hm hf hz _ _ _ _)

lemma angularTest_pair_limit (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (K k : ℤ) (z w u : 𝓢(E, ℂ)) (α : Fin m) :
    Tendsto (fun n => pair u (dj α (testFn hd ha K k (angularApprox hf n z) w))) atTop
      (𝓝 (∫ x, u x * lineDeriv ℝ (angularTest hd a f K k z w) x (coordDir α))) := by
  simp_rw [fun x => (angularTest_deriv hm hd hA ha hf hz K k z w α x).lineDeriv, mul_add]
  rw [integral_add (angular_integrable hm hf hz _ _ _ _) (angular_integrable hm hf hz _ _ _ _)]
  simp only [testFn, low, dj_smul2, dj_Sj, dj_angularApprox, pair_right_add]
  exact (angular_pair_limit hm hf hz _ _ _ _).add (angular_pair_limit hm hf hz _ _ _ _)

variable {ι : Type*} [Fintype ι]

local notation "J" => (Fin m × ι)

/-- The contracted integrand in (M19). -/
def mixedIntegrand {d : E → ℂ} (hd : IsCS d) (a : E → ℝ) (f : E → ℂ)
    (C : J → J → ℂ) (w : ι → 𝓢(E, ℂ)) (A : ι) (K k : ℤ) (x : E) :=
  ∑ i : J, ∑ j : J, C i j * (dj j.1 (band hd k (w j.2)) x *
    lineDeriv ℝ (angularTest hd a f K k (w A) (w i.2)) x (coordDir i.1))

def M19Band {d : E → ℂ} (hd : IsCS d) (a : E → ℝ) (f : E → ℂ)
    (C : J → J → ℂ) (w : ι → 𝓢(E, ℂ)) (A : ι) (K k : ℤ) :=
  ∫ x, mixedIntegrand hd a f C w A K k x

theorem integrable_mixedIntegrand (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (C : J → J → ℂ) (w : ι → 𝓢(E, ℂ)) (A : ι) (K k : ℤ) :
    Integrable (mixedIntegrand hd a f C w A K k) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (angularTest_integrable hm hd hA ha hf hz K k (w A) (w i.2) (dj j.1 (band hd k (w j.2)))
      i.1).const_mul (C i j)

theorem M19Band_limit (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (C : J → J → ℂ) (w : ι → 𝓢(E, ℂ)) (A : ι) (K k : ℤ) :
    Tendsto (fun n => mixedBand hd ha C w (angularApprox hf n (w A)) K k) atTop
      (𝓝 (M19Band hd a f C w A K k)) := by
  have hj (i j : J) := (angularTest_integrable hm hd hA ha hf hz K k (w A) (w i.2)
    (dj j.1 (band hd k (w j.2))) i.1).const_mul (C i j)
  unfold M19Band mixedIntegrand mixedBand
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hj i j)]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hj i j)]
  refine tendsto_finsetSum _ fun j _ => ?_
  rw [integral_const_mul]
  exact (angularTest_pair_limit hm hd hA ha hf hz _ _ _ _ _ _).const_mul (C i j)

/-- **(M19), all bands.** For the original angular low wave and an arbitrary
coupled system satisfying the stated bounds on (M9), the *absolute* sum
is controlled uniformly in `K`. -/
theorem M19_bound (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ) (ho : ∀ ξ, a (-ξ) = -a ξ)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    {p : ℝ} (hp : 3 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ))
      (U : ℝ≥0∞), U ≠ ⊤ → M9 p C B w M U → ∀ (A : ι) (K : ℤ), 3 ≤ K →
      (∑' k : ℤ, ‖M19Band hd a f C w A K k‖ₑ) ≤
        L * (sn (s p) (w A) + U * grad (t p) (w A)) := by
  obtain ⟨L, hL, hl⟩ := mixed_finset (ι := ι) hm hd hA ha hh ho hp hM
  obtain ⟨D, hD, hs⟩ := angularApprox_bound hm hf hz (s_gt hp)
  obtain ⟨F, hF, ht⟩ := angularApprox_bound hm hf hz (t_gt hp)
  refine ⟨L * (D + F), ENNReal.mul_ne_top hL (ENNReal.add_ne_top.2 ⟨hD, hF⟩),
    fun C B w U hU H A K hK => tsum_le_of_sum_le' zero_le fun S => ?_⟩
  refine le_of_tendsto' (tendsto_finsetSum S fun k _ =>
    (M19Band_limit hm hd hA ha hf hz C w A K k).eNorm) fun n => ?_
  refine (hl C B w U hU H (angularApprox hf n (w A)) K hK S).trans ?_
  rw [mul_assoc, mul_add (D + F), mul_left_comm (D + F) U]
  exact mul_le_mul_right (add_le_add
    ((hs n (w A)).1.trans (mul_le_mul_left (le_add_right le_rfl) _))
    (mul_le_mul_right ((ht n (w A)).2.trans
      (mul_le_mul_left (le_add_left le_rfl) _)) _)) _

end VacuumTransport.Mixed
