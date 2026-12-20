module

public import VacuumTransport.HarmonicAnalysis.MixedLimit

/-!
# Uniform vanishing of the mixed test

The sequence hypothesis records only the wave and coefficient bounds of the
flat cubic lemma. It has no tested equation, decomposition, or error estimates.
Both the absolute summability at each index and convergence uniformly in the
dyadic separation follow from these bounds.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma supported_sn {S : Set E} {w : 𝓢(E, ℂ)} (hw : tsupport (⇑w) ⊆ S)
    {V : ℝ≥0∞} (hV : ∀ x, ‖w x‖ₑ ≤ V) {q : ℝ} (hq : 0 < q) :
    sn q w ≤ V * volume S ^ q⁻¹ := by
  have hm := w.continuous.aestronglyMeasurable (μ := volume)
  rw [sn, ← eLpNorm_restrict_eq_of_support_subset hm ((subset_tsupport _).trans hw)]
  have h := eLpNorm_le_of_ae_eNorm_bound (p := ENNReal.ofReal q)
    (μ := volume.restrict S) hm.restrict (Eventually.of_forall hV)
  rwa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le, smul_eq_mul] at h

lemma supported_grad {S : Set E} {w : 𝓢(E, ℂ)} (hw : tsupport (⇑w) ⊆ S)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    grad q w ≤ grad p w * volume S ^ (1 / q - 1 / p) := by
  have hp := hq.trans_le hqp
  rw [grad, grad, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  have hα : Function.support (⇑(dj α w)) ⊆ S := by
    refine fun x hx => hw (support_fderiv_subset ℝ ?_)
    intro h
    apply hx
    rw [dj, SchwartzMap.lineDerivOp_apply, w.differentiableAt.lineDeriv_eq_fderiv, h]
    rfl
  have hm := (dj α w).continuous.aestronglyMeasurable (μ := volume)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hqp) (μ := volume.restrict S) hm.restrict
  rwa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le,
    eLpNorm_restrict_eq_of_support_subset hm hα,
    eLpNorm_restrict_eq_of_support_subset hm hα] at h

variable {ι : Type*} [Fintype ι]

local notation "J" => (Fin m × ι)

/-- Sequence version of the assumptions entering the mixed test. In fact
the derivative of `B` need only be bounded and the common support of the waves
need only have finite measure. The spatial supremum bounds `U` and `V` tend to zero. -/
structure M9Sequence (p : ℝ) (C : J → J → ℂ) (B : ℕ → J → J → 𝓢(E, ℂ))
    (w : ℕ → ι → 𝓢(E, ℂ)) where
  S : Set E
  finite : volume S ≠ ⊤
  supported : ∀ i A, tsupport (⇑(w i A)) ⊆ S
  M : ℝ≥0∞
  bound : M ≠ ⊤
  U : ℕ → ℝ≥0∞
  coeff_finite : ∀ i, U i ≠ ⊤
  coeff_small : Tendsto U atTop (𝓝 0)
  V : ℕ → ℝ≥0∞
  wave_sup : ∀ i A x, ‖w i A x‖ₑ ≤ V i
  wave_small : Tendsto V atTop (𝓝 0)
  system : ∀ i, M9 p C (B i) (w i) M (U i)

theorem M9Sequence.sn_small {p : ℝ} {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)}
    {w : ℕ → ι → 𝓢(E, ℂ)} (H : M9Sequence p C B w) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun i => ⨆ A, sn q (w i A)) atTop (𝓝 0) := by
  have hv := ENNReal.Tendsto.mul_const H.wave_small
    (Or.inr <| ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq.le) H.finite)
  rw [zero_mul] at hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => zero_le)
    fun i => iSup_le fun A => supported_sn (H.supported i A) (H.wave_sup i A) hq

theorem M9Sequence.grad_bound {p : ℝ} {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)}
    {w : ℕ → ι → 𝓢(E, ℂ)} (H : M9Sequence p C B w) {q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ i A, grad q (w i A) ≤ L :=
  ⟨H.M * volume H.S ^ (1 / q - 1 / p), ENNReal.mul_ne_top H.bound
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq hqp)) H.finite),
    fun i A => (supported_grad (H.supported i A) hq hqp).trans
      (mul_le_mul_left ((H.system i).wave A) _)⟩

/-- Both conclusions of (M18), uniform also in the component of the low wave. -/
theorem M18 (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    {p : ℝ} {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)}
    {w : ℕ → ι → 𝓢(E, ℂ)} (H : M9Sequence p C B w) {q : ℝ} (hq : 1 < q) :
    Tendsto (fun i => ⨆ A, Lp' q (lowSup f (w i A))) atTop (𝓝 0) ∧
    (q ≤ p → ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ i A, Lp' q (gradSup f (w i A)) ≤ R) := by
  obtain ⟨L, hL, h⟩ := M18_bound hm hf hz hq
  have hq' : 0 < q := by linarith
  constructor
  · have hv := ENNReal.Tendsto.const_mul (H.sn_small hq') (Or.inr hL)
    rw [mul_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => zero_le) fun i => iSup_le fun A => ?_
    exact (h _).1.trans (mul_le_mul_right (le_iSup (fun A => sn q (w i A)) A) L)
  · intro hqp
    obtain ⟨M, hM, hg⟩ := H.grad_bound hq' hqp
    exact ⟨L * M, ENNReal.mul_ne_top hL hM, fun i A =>
      (h _).2.trans (mul_le_mul_right (hg i A) L)⟩

/-- **(M19) with the absolute sum.** No loss in the size of the dyadic family
and no restriction on its lower endpoint. -/
theorem M19_absolute (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ) (ho : ∀ ξ, a (-ξ) = -a ξ)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    {p : ℝ} (hp : 3 < p) {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)}
    {w : ℕ → ι → 𝓢(E, ℂ)} (H : M9Sequence p C B w) :
    (∀ i A K, 3 ≤ K → Summable (fun k => ‖M19Band hd a f C (w i) A K k‖)) ∧
    Tendsto (fun i => ⨆ (A : ι) (K : ℤ) (_ : 3 ≤ K),
      ∑' k : ℤ, ‖M19Band hd a f C (w i) A K k‖ₑ) atTop (𝓝 0) := by
  obtain ⟨L, hL, hl⟩ := M19_bound (ι := ι) hm hd hA ha hh ho hf hz hp H.bound
  have h (i A K) (hK : 3 ≤ K) := hl C (B i) (w i) (H.U i) (H.coeff_finite i) (H.system i) A K hK
  constructor
  · intro i A K hK
    refine tsum_eNorm_ne_top_iff_summable_norm.mp (ne_top_of_le_ne_top ?_ (h i A K hK))
    exact ENNReal.mul_ne_top hL (ENNReal.add_ne_top.2
      ⟨sn_ne_top _ _, ENNReal.mul_ne_top (H.coeff_finite i) (grad_ne_top _ _)⟩)
  have htp : t p ≤ p := by
    rw [t, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨G, hG, hg⟩ := H.grad_bound (by linarith [t_gt hp] : 0 < t p) htp
  have hu := ENNReal.Tendsto.mul_const H.coeff_small (Or.inr hG)
  have hv := H.sn_small (by linarith [s_gt hp] : 0 < s p)
  have hlim := ENNReal.Tendsto.const_mul (hv.add hu) (Or.inr hL)
  rw [zero_mul, add_zero, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun i => iSup_le fun A => iSup_le fun K => iSup_le fun hK => ?_
  exact (h i A K hK).trans (mul_le_mul_right
    (add_le_add (le_iSup (fun A => sn (s p) (w i A)) A) (mul_le_mul_right (hg i A) _)) L)

/-- **Proposition (M19).** All integrals exist, each series is absolutely
summable, and the dyadic sum vanishes uniformly over all `K ≥ 8`. -/
theorem M19 (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ) (ho : ∀ ξ, a (-ξ) = -a ξ)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    {p : ℝ} (hp : 3 < p) {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)}
    {w : ℕ → ι → 𝓢(E, ℂ)} (H : M9Sequence p C B w) (A : ι) :
    (∀ i K k, Integrable (mixedIntegrand hd a f C (w i) A K k)) ∧
    (∀ i K, 8 ≤ K → Summable (fun k => ‖M19Band hd a f C (w i) A K k‖)) ∧
    TendstoUniformlyOn (fun i K => ∑' k : ℤ, M19Band hd a f C (w i) A K k)
      (fun _ => 0) atTop (Ici 8) := by
  obtain ⟨hs, hl⟩ := M19_absolute hm hd hA ha hh ho hf hz hp H
  refine ⟨fun i K k => integrable_mixedIntegrand hm hd hA ha hf hz C (w i) A K k,
    fun i K hK => hs i A K (by omega), EMetric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with i hi K hK
  rw [eDist_eq_eNorm_sub, zero_sub, eNorm_neg]
  refine lt_of_le_of_lt (eNorm_tsum_le_tsum_eNorm.trans ?_) hi
  exact le_iSup_of_le A (le_iSup_of_le K (le_iSup_of_le
    (show 3 ≤ K by have : 8 ≤ K := hK; omega) le_rfl))

end VacuumTransport.Mixed
