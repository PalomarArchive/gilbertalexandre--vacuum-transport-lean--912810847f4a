module

public import VacuumTransport.HarmonicAnalysis.MixedSystem

/-!
# Angular low wave in (M18)

A degree-zero multiplier need not preserve the Schwartz class. We remove both
frequency cutoffs by uniform Fourier inversion, including after one coordinate
derivative. The quantitative bounds on the approximants are uniform in both
frequency cutoffs and the gap between low and high bands.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


/-- Smooth, compactly supported truncation of a symbol smooth away from zero. -/
lemma angular_cs {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (n : ℕ) :
    IsCS (fun ξ => f ξ * tau n ξ) := by
  have h : IsCS (tau (m := m) n) :=
    (isCS_bumpC.dil n).sub (isCS_bumpC.dil (-(n : ℤ)))
  exact h.mul_of_vanish hf (by positivity : 0 < ((2 : ℝ) ^ n)⁻¹)
    (fun _ => tau_eq_zero_of_lt)

/-- Schwartz approximation to `f(D)w` with a low and a high frequency cutoff. -/
def angularApprox {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (n : ℕ) (w : 𝓢(E, ℂ)) :=
  smult (angular_cs hf n).toS w

lemma fourier_angularApprox {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (n : ℕ)
    (w : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(angularApprox hf n w)) ξ = f ξ * tau n ξ * 𝓕 (⇑w) ξ :=
  fourier_smult _ _ _

lemma angularApprox_eq {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (n : ℕ) (w : 𝓢(E, ℂ)) :
    ⇑(angularApprox hf n w) = symbolOp f (vN n w) := by
  rw [angularApprox, smult_eq_symbolOp]
  simp only [symbolOp, IsCS.toS_apply, fourier_vN, mul_assoc]

lemma dj_angularApprox {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (n : ℕ)
    (w : 𝓢(E, ℂ)) (α : Fin m) :
    dj α (angularApprox hf n w) = angularApprox hf n (dj α w) :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_lineDeriv_apply, fourier_angularApprox, fourier_angularApprox, fourier_lineDeriv_apply]
    ring

/-- Uniform multiplier bound before removal of the auxiliary cutoffs. -/
theorem angularApprox_bound (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) {q : ℝ} (hq : 1 < q) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (n : ℕ) (w : 𝓢(E, ℂ)),
      sn q (angularApprox hf n w) ≤ A * sn q w ∧
      grad q (angularApprox hf n w) ≤ A * grad q w := by
  obtain ⟨C, -, hc⟩ := homogeneous_zero_Lp hm hf hz hq
  obtain ⟨D, hD, hd⟩ := eLpNorm_Sj_le hm hq
  let A := ENNReal.ofReal C * (D + D)
  have hs (n : ℕ) (w : 𝓢(E, ℂ)) : sn q (angularApprox hf n w) ≤ A * sn q w := by
    rw [sn, angularApprox_eq]
    refine (hc _).trans ?_
    simp only [A, mul_assoc, add_mul, sn, vN]
    exact mul_le_mul_right ((eLpNorm_sub_le (ENNReal.one_le_ofReal.mpr hq.le)).trans
      (add_le_add (hd _ w) (hd _ w))) _
  refine ⟨A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hD, hD⟩),
    fun n w => ⟨hs n w, ?_⟩⟩
  rw [grad, grad, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => by rw [dj_angularApprox]; exact hs n _

lemma inv_integral {F : E → ℂ} (hF : Integrable F) (x : E) :
    Integrable (fun ξ => Real.fourierChar ⟪ξ, x⟫ • F ξ) := by
  have hc : Continuous fun ξ : E => Real.fourierChar ⟪ξ, x⟫ := by fun_prop
  exact hF.norm.mono' (hc.aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => by rw [Circle.norm_smul])

lemma inv_bound (F : E → ℂ) (x : E) : ‖𝓕⁻ F x‖ ≤ ∫ ξ, ‖F ξ‖ := by
  rw [Real.fourierInv_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Circle.norm_smul])

lemma integrable_tau {F : E → ℂ} (hF : Integrable F) (n : ℕ) :
    Integrable (fun ξ => F ξ * tau n ξ) :=
  hF.mul_bdd (continuous_tau n).aestronglyMeasurable (Eventually.of_forall (norm_tau_le n))

/-- Uniform convergence of the regularized inverse transform for *every* integrable symbol. -/
lemma inv_uniform (hm : 1 ≤ m) {F : E → ℂ} (hF : Integrable F) :
    TendstoUniformly (fun n : ℕ => 𝓕⁻ (fun ξ => F ξ * tau n ξ)) (𝓕⁻ F) atTop := by
  have : Nontrivial E := nontrivial_euclidean hm
  let G := fun n : ℕ => fun ξ => ‖F ξ - F ξ * tau n ξ‖
  have hG : Tendsto (fun n => ∫ ξ, G n ξ) atTop (𝓝 0) := by
    rw [← integral_zero (α := E) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖F ξ‖ + ‖F ξ‖)
      (fun n => (hF.sub (integrable_tau hF n)).norm.aestronglyMeasurable)
      (hF.norm.add hF.norm) (fun n => Eventually.of_forall fun ξ => ?_) ?_
    · simp only [G, norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (norm_tau_le n ξ))))
    · filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
      simpa [G] using (tendsto_const_nhds (x := F ξ) |>.sub
        ((tendsto_tau hξ).const_mul (F ξ))).norm
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [hG.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_eq_norm, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_sub (inv_integral hF x)
    (inv_integral (integrable_tau hF n) x)]
  simp only [← smul_sub]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  simp only [Circle.norm_smul]
  exact hn

/-- The Fourier density of the low part. -/
def lowDensity (f : E → ℂ) (j : ℤ) (w : 𝓢(E, ℂ)) (ξ : E) :=
  (bumpC ((2 : ℝ) ^ (-j) • ξ) * f ξ) * 𝓕 (⇑w) ξ

/-- The untruncated angular low wave `S_j f(D) w`. -/
def angularLow (f : E → ℂ) (j : ℤ) (w : 𝓢(E, ℂ)) : E → ℂ :=
  𝓕⁻ (lowDensity f j w)

lemma angularLow_eq (f : E → ℂ) (j : ℤ) (w : 𝓢(E, ℂ)) :
    angularLow f j w = symbolOp (fun ξ => bumpC ((2 : ℝ) ^ (-j) • ξ) * f ξ) w := rfl

lemma lowDensity_integrable {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) (j : ℤ) (w : 𝓢(E, ℂ)) :
    Integrable (lowDensity f j w) := by
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero hf hz 0
  have hb (ξ : E) : ‖f ξ‖ ≤ max ‖f 0‖ A := by
    by_cases hξ : ξ = 0
    · rw [hξ]; exact le_max_left _ _
    have h := hA.bound 0 le_rfl ξ hξ
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact le_max_of_le_right h
  have hi : Integrable (𝓕 (⇑w)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 w).integrable
  have hm := measurable_of_continuousOn_compl_singleton 0 hf.continuousOn
  refine hi.bdd_mul (c := max ‖f 0‖ A) ((continuous_bumpC_dil j).measurable.mul hm).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_bumpC_le _)).trans (hb ξ)

lemma Sj_angularApprox {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (j : ℤ) (n : ℕ) (w : 𝓢(E, ℂ)) :
    ⇑(Sj j (angularApprox hf n w)) = 𝓕⁻ (fun ξ => lowDensity f j w ξ * tau n ξ) := by
  rw [← fourierInv_fourier_schwartz (Sj _ _)]
  congr 1
  ext ξ
  rw [fourier_Sj, fourier_angularApprox, lowDensity]
  ring

lemma Sj_angularApprox_bound {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ)
    (j : ℤ) (w : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    ‖Sj j (angularApprox hf n w) x‖ ≤ ∫ ξ, ‖lowDensity f j w ξ‖ := by
  rw [Sj_angularApprox]
  refine (inv_bound _ x).trans ?_
  have h := lowDensity_integrable hf hz j w
  exact integral_mono (integrable_tau h n).norm h.norm fun ξ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_tau_le n ξ)

theorem angularLow_uniform (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) (j : ℤ) (w : 𝓢(E, ℂ)) :
    TendstoUniformly (fun n => ⇑(Sj j (angularApprox hf n w))) (angularLow f j w) atTop := by
  simp only [Sj_angularApprox, angularLow]
  exact inv_uniform hm (lowDensity_integrable hf hz j w)

lemma schwartz_on_line (w : 𝓢(E, ℂ)) (x : E) (α : Fin m) (r : ℝ) :
    HasDerivAt (fun u : ℝ => w (x + u • coordDir α)) (dj α w (x + r • coordDir α)) r := by
  have h : HasDerivAt (fun u : ℝ => x + u • coordDir α) (coordDir α) r := by
    simpa using ((hasDerivAt_id' r).smul_const (coordDir α)).const_add x
  rw [dj, SchwartzMap.lineDerivOp_apply, DifferentiableAt.lineDeriv_eq_fderiv (w.differentiableAt)]
  exact w.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h

/-- Actual coordinate differentiability, including the nonsmooth symbol at zero. -/
theorem angularLow_deriv (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) (j : ℤ) (w : 𝓢(E, ℂ))
    (x : E) (α : Fin m) :
    HasLineDerivAt ℝ (angularLow f j w) (angularLow f j (dj α w) x) x (coordDir α) := by
  let L := fun u : ℝ => x + u • coordDir α
  have h := (angularLow_uniform hm hf hz j w).comp L
  have h' := (angularLow_uniform hm hf hz j (dj α w)).comp L
  have hd := hasDerivAt_of_tendstoUniformly h' (f := fun n => ⇑(Sj j (angularApprox hf n w)) ∘ L)
    (Eventually.of_forall fun n r => by
      simpa only [Function.comp_def, L, dj_Sj, dj_angularApprox] using
        schwartz_on_line (Sj j (angularApprox hf n w)) x α r)
    h.tendsto_at 0
  simpa only [HasLineDerivAt, Function.comp_def, L, zero_smul, add_zero] using hd

lemma continuous_angularLow (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) (j : ℤ) (w : 𝓢(E, ℂ)) :
    Continuous (angularLow f j w) :=
  (angularLow_uniform hm hf hz j w).continuous
    (Eventually.of_forall (fun _ => (Sj _ _).continuous)).frequently

/-- Fatou's lemma for pointwise suprema of a family of multipliers. -/
lemma sup_fatou {p : ℝ} (hp : 0 < p) {u : ℤ → E → ℂ} {v : ℕ → ℤ → E → ℂ}
    {G : ℕ → E → ℝ≥0∞} {L : ℝ≥0∞}
    (hlim : ∀ j x, Tendsto (fun n => v n j x) atTop (𝓝 (u j x)))
    (hG : ∀ n, Measurable (G n)) (hpt : ∀ n j x, ‖v n j x‖ₑ ≤ G n x)
    (hLp : ∀ n, Lp' p (G n) ≤ L) :
    Lp' p (fun x => ⨆ j, ‖u j x‖ₑ) ≤ L := by
  let g := fun n x => G n x ^ p
  have h (x) : (⨆ j, ‖u j x‖ₑ) ^ p ≤ liminf (fun n => g n x) atTop := by
    rw [ENNReal.iSup_rpow_of_pos hp]
    refine iSup_le fun j => ?_
    have ht := ((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
      (hlim j x).eNorm).liminf_eq
    rw [← ht]
    exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.rpow_le_rpow (hpt n j x) hp.le)
  have h' (n) : ∫⁻ x, g n x ≤ L ^ p := by
    have H := ENNReal.rpow_le_rpow (hLp n) hp.le
    rwa [Lp', ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at H
  refine (ENNReal.rpow_le_rpow_iff hp).1 ?_
  rw [Lp', ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine (lintegral_mono h).trans ((lintegral_liminf_le
    (f := g) (fun n => (hG n).pow_const p)).trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall h')).trans_eq (liminf_const _)

/-- The supremum in (M18), taken over all integers so it covers every gap at once. -/
def lowSup (f : E → ℂ) (w : 𝓢(E, ℂ)) (x : E) := ⨆ j : ℤ, ‖angularLow f j w x‖ₑ

/-- Pointwise supremum of the sum of the absolute coordinate derivatives. -/
def gradSup (f : E → ℂ) (w : 𝓢(E, ℂ)) (x : E) :=
  ⨆ j : ℤ, ∑ α : Fin m, ‖lineDeriv ℝ (angularLow f j w) x (coordDir α)‖ₑ

/-- The quantitative form of (M18) for every smooth angular multiplier. -/
theorem M18_bound (hm : 1 ≤ m) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) {q : ℝ} (hq : 1 < q) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ w : 𝓢(E, ℂ), Lp' q (lowSup f w) ≤ L * sn q w ∧
      Lp' q (gradSup f w) ≤ L * grad q w := by
  obtain ⟨A, hA, ha⟩ := angularApprox_bound hm hf hz hq
  obtain ⟨P, hP, h⟩ := lowpass_control hm hq
  have hq' : 0 < q := by linarith
  have hb (w : 𝓢(E, ℂ)) : Lp' q (lowSup f w) ≤ P * A * sn q w := by
    choose G hG _ hpt hLp using fun n => h (angularApprox hf n w)
    refine sup_fatou hq' (v := fun n j => ⇑(Sj j (angularApprox hf n w)))
      (fun j => (angularLow_uniform hm hf hz j w).tendsto_at) hG hpt fun n => ?_
    rw [mul_assoc]
    exact (hLp n).trans (mul_le_mul_right (ha n w).1 _)
  refine ⟨P * A, ENNReal.mul_ne_top hP hA, fun w => ⟨hb w, ?_⟩⟩
  have hm' (α : Fin m) : Measurable (lowSup f (dj α w)) :=
    Measurable.iSup fun j => (continuous_angularLow hm hf hz j _).measurable.eNorm
  have hpt (x) : gradSup f w x ≤ ∑ α, lowSup f (dj α w) x := by
    refine iSup_le fun j => Finset.sum_le_sum fun α _ => ?_
    rw [(angularLow_deriv hm hf hz j w x α).lineDeriv]
    exact le_iSup (fun k => ‖angularLow f k (dj α w) x‖ₑ) j
  refine (Lp'_mono hq' hpt).trans ((Lp'_sum hq.le Finset.univ
    (fun α => (hm' α).aemeasurable)).trans ?_)
  rw [grad, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => hb _

end VacuumTransport.Mixed
