module

public import VacuumTransport.HarmonicAnalysis.MixedM19
public import VacuumTransport.HarmonicAnalysis.SeparatedLeading

/-!
# Fourier pairing in the mixed test

A Fourier-integrable low factor is sufficient. The two high factors are
absorbed separately into the product Fourier formula, allowing either
ordering of the high slots before symmetrization.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma fourierInv_bilinear {F g : E → ℂ} (hF : Integrable F) (hg : Integrable g) :
    (∫ x, 𝓕⁻ F x * g x) = ∫ ξ, F ξ * 𝓕 g (-ξ) := by
  have he : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    change -⟪y, x⟫ = -⟪x, y⟫
    rw [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
    Real.continuous_fourierChar (show Continuous (fun p : E × E => -⟪p.1, p.2⟫) by fun_prop) hF hg
  rw [he] at h
  simp_rw [← Real.fourierInv_eq_fourier_neg]
  exact h

lemma integrable_triple {F G H : E → ℂ} {B : ℝ}
    (hF : Integrable F) (hG : Integrable G) (hH : Measurable H) (hB : ∀ z, ‖H z‖ ≤ B) :
    Integrable (fun p : E × E => F p.1 * G p.2 * H (-(p.1 + p.2))) := by
  rw [Measure.volume_eq_prod]
  exact (hF.mul_prod hG).mul_bdd (hH.comp
    (measurable_fst.add measurable_snd).neg).aestronglyMeasurable
    (Eventually.of_forall fun _ => hB _)

lemma integrable_triple_schwartz {F : E → ℂ} (hF : Integrable F) (u v : 𝓢(E, ℂ)) :
    Integrable fun p : E × E => F p.1 * 𝓕 (⇑u) p.2 * 𝓕 (⇑v) (-(p.1 + p.2)) :=
  integrable_triple hF (integrable_fourier_schwartz u) (continuous_fourier_schwartz v).measurable
    (fun z => Real.norm_fourier_le_integral_norm (⇑v) z)

/-- Fourier product formula allowing the low factor to be only Fourier integrable. -/
lemma triple_product {F : E → ℂ} (hF : Integrable F) (u v : 𝓢(E, ℂ)) :
    (∫ x, 𝓕⁻ F x * (u x * v x)) =
      ∫ p : E × E, F p.1 * 𝓕 (⇑u) p.2 * 𝓕 (⇑v) (-(p.1 + p.2)) := by
  have hi := integrable_triple_schwartz hF u v
  rw [Measure.volume_eq_prod] at hi
  have e : (fun x => u x * v x) = ⇑(smul2 v u) := funext fun x => (mul_comm _ _)
  rw [fourierInv_bilinear hF (int_pair u v), e, Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_smul2_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [neg_add, sub_eq_add_neg]
  ring

lemma angular_ibp (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (K k : ℤ) (z w u : 𝓢(E, ℂ)) (α : Fin m) :
    (∫ x, u x * lineDeriv ℝ (angularTest hd r f K k z w) x (coordDir α)) =
      -∫ x, dj α u x * (angularLow f (k-K) z x * high hd hr k w x) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (angularTest_pair_limit hm hd hA hr hf hz K k z w u α)
    (angular_pair_limit hm hf hz (k-K) z (dj α u) (high hd hr k w)).neg
    (Eventually.of_forall fun n => ?_)
  exact neg_eq_iff_eq_neg.mp (pair_ibp α u (testFn hd hr K k (angularApprox hf n z) w)).symm

lemma fourier_high {d : E → ℂ} (hd : IsCS d) (hA : Annular d) {r : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (k : ℤ) (w : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(high hd hr k w)) ξ = I * (r ξ : ℂ) * d ((2 : ℝ) ^ (-k) • ξ) * 𝓕 (⇑w) ξ := by
  rw [high, fourier_AS]
  by_cases hξ : 𝓕 (⇑(band hd k w)) ξ = 0
  · rw [hξ, mul_zero, mul_assoc, ← fourier_band hd, hξ, mul_zero]
  obtain ⟨h₁, h₂⟩ := FAnn_band_enlarged hd hA k w ξ hξ
  rw [dtilC_dil_eq_one h₁ h₂, mul_one, fourier_band]
  ring

/-- One matrix entry of the physical-space mixed integral. -/
def entry {d : E → ℂ} (hd : IsCS d) (r : E → ℝ) (f : E → ℂ)
    (K k : ℤ) (α β : Fin m) (z u v : 𝓢(E, ℂ)) :=
  ∫ x, dj β (band hd k v) x * lineDeriv ℝ (angularTest hd r f K k z u) x (coordDir α)

def firstFreq (r : E → ℝ) (u : 𝓢(E, ℂ)) (ξ : E) := I * (r ξ : ℂ) * 𝓕 (⇑u) ξ

def lowFreq (f : E → ℂ) (z : 𝓢(E, ℂ)) (ξ : E) := f ξ * 𝓕 (⇑z) ξ

/-- Fourier density after symmetrizing the high inputs, before dyadic localization. -/
def symDensity (r : E → ℝ) (f : E → ℂ) (α β : Fin m) (z u v : 𝓢(E, ℂ)) (p : E × E) :=
  -(lowFreq f z p.1 * firstFreq r u p.2 * 𝓕 (⇑(dj α (dj β v))) (-(p.1+p.2))) -
    lowFreq f z p.1 * 𝓕 (⇑(dj β (dj α u))) p.2 * firstFreq r v (-(p.1+p.2))

lemma lowFreq_integrable {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) (z : 𝓢(E, ℂ)) :
    Integrable (lowFreq f z) := by
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero hf hz 0
  have h := measurable_of_continuousOn_compl_singleton 0 hf.continuousOn
  refine (integrable_fourier_schwartz z).bdd_mul (c := max ‖f 0‖ A) h.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · rw [hξ]; exact le_max_left _ _
  have he := hA.bound 0 le_rfl ξ hξ
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at he
  exact le_max_of_le_right he

lemma firstFreq_bound {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (u : 𝓢(E, ℂ)) :
    ∃ A : ℝ, ∀ ξ, ‖firstFreq r u ξ‖ ≤ A := by
  obtain ⟨A, hA, h⟩ := exists_bound_a₁ hr hh
  refine ⟨A * SchwartzMap.seminorm ℝ 1 0 (𝓕 u), fun ξ => ?_⟩
  rw [firstFreq, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    ← SchwartzMap.fourier_coe]
  refine (mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  have h' := (𝓕 u).le_seminorm ℝ 1 0 ξ
  rw [pow_one, norm_iteratedFDeriv_zero] at h'
  exact mul_le_mul_of_nonneg_left h' hA

lemma symDensity_integrable {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (α β : Fin m) (z u v : 𝓢(E, ℂ)) : Integrable (symDensity r f α β z u v) := by
  have h := lowFreq_integrable hf hz z
  obtain ⟨A, ha⟩ := firstFreq_bound hr hh v
  have hm : Measurable (firstFreq r v) :=
    (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_a₁ hr))).mul
      (continuous_fourier_schwartz v).measurable
  have hi := integrable_triple h (integrable_opA_symbol hr hh u)
    (continuous_fourier_schwartz (dj α (dj β v))).measurable
    (fun ξ => Real.norm_fourier_le_integral_norm _ ξ)
  exact hi.neg.sub (integrable_triple h (integrable_fourier_schwartz (dj β (dj α u))) hm ha)

lemma fourier_second_band {d : E → ℂ} (hd : IsCS d)
    (k : ℤ) (α β : Fin m) (v : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(dj α (dj β (band hd k v)))) ξ =
      d ((2 : ℝ) ^ (-k) • ξ) * 𝓕 (⇑(dj α (dj β v))) ξ := by
  rw [dj_band, dj_band, fourier_band]

/-- The high slots can be interchanged *before* taking Fourier transforms.
This gives the symmetrized density without a change of variables inside
a conditionally convergent iterated integral. -/
theorem entry_exchange (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ) {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (K k : ℤ) (α β : Fin m) (z u v : 𝓢(E, ℂ)) :
    entry hd r f K k α β z u v + entry hd r f K k β α z v u =
      ∫ p : E × E, sepBand bumpC d K k p.1 p.2 * symDensity r f α β z u v p := by
  have hF := lowDensity_integrable hf hz (k-K) z
  let U := high hd hr k u
  let V := high hd hr k v
  let X := dj α (dj β (band hd k v))
  let Y := dj β (dj α (band hd k u))
  rw [entry, entry, angular_ibp hm hd hA hr hf hz, angular_ibp hm hd hA hr hf hz]
  have hx (x : E) : X x * (angularLow f (k-K) z x * U x) =
      𝓕⁻ (lowDensity f (k-K) z) x * (U x * X x) := by unfold angularLow; ring
  have hy (x : E) : Y x * (angularLow f (k-K) z x * V x) =
      𝓕⁻ (lowDensity f (k-K) z) x * (Y x * V x) := by unfold angularLow; ring
  rw [← sub_eq_add_neg]
  change -(∫ x, X x * (angularLow f (k-K) z x * U x)) -
    (∫ x, Y x * (angularLow f (k-K) z x * V x)) = _
  simp_rw [hx, hy]
  rw [triple_product hF U X, triple_product hF Y V, sub_eq_add_neg, ← neg_add,
    ← integral_add (integrable_triple_schwartz hF U X) (integrable_triple_schwartz hF Y V),
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [X, Y, U, V, fourier_high hd hA hr, fourier_second_band, sepBand, triFactors,
    symDensity, lowDensity, lowFreq, firstFreq]
  ring

variable {ι : Type*} [Fintype ι]
local notation "J" => (Fin m × ι)

lemma M19Band_entry (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ) {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (C : J → J → ℂ) (w : ι → 𝓢(E, ℂ)) (A : ι) (K k : ℤ) :
    M19Band hd r f C w A K k =
      ∑ i : J, ∑ j : J, C i j * entry hd r f K k i.1 j.1 (w A) (w i.2) (w j.2) := by
  have hint (i j : J) := (angularTest_integrable hm hd hA hr hf hz K k (w A) (w i.2)
    (dj j.1 (band hd k (w j.2))) i.1).const_mul (C i j)
  unfold M19Band mixedIntegrand entry
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    simp only [integral_const_mul]

theorem M19Band_fourier (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ) {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    {C : J → J → ℂ} (hC : ∀ i j, C i j = C j i) (w : ι → 𝓢(E, ℂ)) (A : ι) (K k : ℤ) :
    2 * M19Band hd r f C w A K k =
      ∑ i : J, ∑ j : J, C i j * ∫ p : E × E, sepBand bumpC d K k p.1 p.2 *
        symDensity r f i.1 j.1 (w A) (w i.2) (w j.2) p := by
  simp_rw [← entry_exchange hm hd hA hr hf hz, mul_add, Finset.sum_add_distrib]
  rw [two_mul, M19Band_entry hm hd hA hr hf hz]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hC i j]

end VacuumTransport.Mixed
