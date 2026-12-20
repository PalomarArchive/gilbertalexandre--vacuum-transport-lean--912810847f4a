module

public import VacuumTransport.HarmonicAnalysis.AngularAction
public import VacuumTransport.HarmonicAnalysis.HighSlotTransfer

/-!
# Smooth subprincipal variation in (M21)

The apparent division by the low frequency is removed by the fundamental
theorem of calculus along the displaced high ray. The correction is a smooth
family in the ratio, including at zero. This regularity is needed for the
band sum, for which a pointwise Taylor bound alone would not suffice.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


/-- The two-index coefficient of the leading test in (M21), before contraction
against the constant Hessian. `r` is the degree-one extension of the high symbol. -/
def variation (α β : Fin m) (r f : E → ℝ) (e n : E) :=
  f e * ((e α * n β + e β * n α) * r n - n α * n β * fderiv ℝ r n e)

lemma variation_smooth (α β : Fin m) {r f : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ContDiffOn ℝ ∞ (Function.uncurry (variation α β r f)) (angularDomain m) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hr' := hr.contDiffAt (isOpen_compl_singleton.mem_nhds hp.2)
  have hf' := hf.contDiffAt (isOpen_compl_singleton.mem_nhds hp.1)
  have he : ContDiffAt ℝ ∞ (@Prod.fst E E) p := contDiffAt_fst
  have hn : ContDiffAt ℝ ∞ (@Prod.snd E E) p := contDiffAt_snd
  have heα (i : Fin m) : ContDiffAt ℝ ∞ (fun q : E × E => q.1 i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p he
  have hnα (i : Fin m) : ContDiffAt ℝ ∞ (fun q : E × E => q.2 i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hn
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ r) p.2 := hr'.fderiv_right (by simp)
  exact (hf'.comp p he).mul ((((heα α).mul (hnα β)).add ((heα β).mul (hnα α))).mul
    (hr'.comp p hn) |>.sub (((hnα α).mul (hnα β)).mul ((hd.comp p hn).clm_apply he)))

/-- The smooth test on the two angular variables for the extracted distribution. -/
def variationTest (α β : Fin m) {r f : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) : AngularFn m :=
  ⟨variation α β r f, variation_smooth α β hr hf⟩

/-- The smooth divided difference, defined at zero without a quotient. -/
def radialSlope (r : E → ℝ) (ρ : ℝ) (e n : E) :=
  ∫ u in Ioc (0 : ℝ) 1, fderiv ℝ r (n + u • (ρ • e)) e

lemma radialSlope_zero (r : E → ℝ) (e n : E) :
    radialSlope r 0 e n = fderiv ℝ r n e := by
  simp [radialSlope, Measure.real, Real.volume_Ioc]

lemma displaced_ne_zero {ρ : ℝ} (hρ : |ρ| < 1/4) {e n : E}
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    n + u • (ρ • e) ≠ 0 := by
  intro hz
  have h := congrArg norm (eq_neg_of_add_eq_zero_left hz)
  rw [hn, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hu.1, Real.norm_eq_abs,
    he, mul_one] at h
  nlinarith [hu.1, hu.2, abs_nonneg ρ]

lemma radialSlope_eq {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    {ρ : ℝ} (hρ : |ρ| < 1/4) {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    ρ * radialSlope r ρ e n = r (n + ρ • e) - r n := by
  let L := fun u : ℝ => n + u • (ρ • e)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ r (L u) :=
    hr.contDiffAt (isOpen_compl_singleton.mem_nhds (displaced_ne_zero hρ he hn hu))
  have h (u : ℝ) : HasDerivAt L (ρ • e) u := by
    simpa [L] using ((hasDerivAt_id' u).smul_const (ρ • e)).const_add n
  have h' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (r ∘ L) (ρ * fderiv ℝ r (L u) e) u := by
    simpa using ((hd u hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (h u)
  have hc : ContinuousOn (fun u => ρ * fderiv ℝ r (L u) e) (Icc (0 : ℝ) 1) := by
    intro u hu
    have hdu : ContDiffAt ℝ ∞ (fderiv ℝ r) (L u) := (hd u hu).fderiv_right (by simp)
    exact (continuousAt_const.mul
      ((hdu.continuousAt.comp (h u).continuousAt).clm_apply continuousAt_const)).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
    (f := r ∘ L) (f' := fun u => ρ * fderiv ℝ r (L u) e)
    (fun u hu => (h' u hu).continuousAt.continuousWithinAt)
    (fun u hu => h' u (Ioo_subset_Icc_self hu))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one] at hi
  simpa only [radialSlope, Function.comp_apply, L, one_smul, zero_smul, add_zero] using hi

local notation "P" => (ℝ × E × E)
def variationDomain (m : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ

local notation "Ω" => variationDomain m

lemma radialSlope_smooth {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun p : P => radialSlope r p.1 (dirN p.2.1) (dirN p.2.2)) Ω := by
  let g := fun (p : P) (u : ℝ) =>
    fderiv ℝ r (dirN p.2.2 + u • (p.1 • dirN p.2.1)) (dirN p.2.1)
  have ho : IsOpen Ω := isOpen_Ioo.prod (isOpen_compl_singleton.prod isOpen_compl_singleton)
  refine ContDiffOn.parametric_integral (𝕜 := ℝ) (f := g) (s₀ := Ioc 0 1) (k := Icc 0 1) ho isCompact_Icc
    Ioc_subset_Icc_self ?_ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have he : p.1.2.1 ≠ 0 := hp.1.2.1
  have hn : p.1.2.2 ≠ 0 := hp.1.2.2
  have hρ : |p.1.1| < 1/4 := abs_lt.mpr hp.1.1
  have hE : ContDiffAt ℝ ∞ (fun q : P × ℝ => dirN q.1.2.1) p :=
    (dirN_contDiffAt he).comp (f := fun q : P × ℝ => q.1.2.1) p (by fun_prop)
  have hN : ContDiffAt ℝ ∞ (fun q : P × ℝ => dirN q.1.2.2) p :=
    (dirN_contDiffAt hn).comp (f := fun q : P × ℝ => q.1.2.2) p (by fun_prop)
  have hR : ContDiffAt ℝ ∞ (fun q : P × ℝ => q.1.1) p := by fun_prop
  have hL := hN.add (contDiffAt_snd.smul (hR.smul hE))
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ r)
      (dirN p.1.2.2 + p.2 • (p.1.1 • dirN p.1.2.1)) :=
    (hr.contDiffAt (isOpen_compl_singleton.mem_nhds
      (displaced_ne_zero hρ (norm_dirN he) (norm_dirN hn) hp.2))).fderiv_right (by simp)
  exact (hD.comp p hL).clm_apply hE

/-- The full normalized symbol after symmetrizing and removing the common
radial factors. Its value at zero is the angular variation. -/
def radialValue (α β : Fin m) (r f : E → ℝ) (ρ : ℝ) (e n : E) :=
  f e * (((e α * n β + e β * n α + ρ * (e α * e β)) * r n -
    n α * n β * radialSlope r ρ e n) / ‖n + ρ • e‖)

lemma radialValue_zero (α β : Fin m) (r f : E → ℝ) (e n : E) (hn : ‖n‖ = 1) :
    radialValue α β r f 0 e n = variation α β r f e n := by
  simp [radialValue, variation, radialSlope_zero, hn]

/-- The normalized Taylor correction, vanishing at ratio zero. -/
def radialCorrection (α β : Fin m) (r f : E → ℝ) (ρ : ℝ) (e n : E) :=
  radialValue α β r f ρ (dirN e) (dirN n) - radialValue α β r f 0 (dirN e) (dirN n)

lemma radialCorrection_zero (α β : Fin m) (r f : E → ℝ) (e n : E) :
    radialCorrection α β r f 0 e n = 0 := sub_self _

lemma radialValue_smooth (α β : Fin m) {r f : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun p : P => radialValue α β r f p.1 (dirN p.2.1) (dirN p.2.2)) Ω := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have he : p.2.1 ≠ 0 := hp.2.1
  have hn : p.2.2 ≠ 0 := hp.2.2
  have hρ : |p.1| < 1/4 := abs_lt.mpr hp.1
  have hE : ContDiffAt ℝ ∞ (fun q : P => dirN q.2.1) p :=
    (dirN_contDiffAt he).comp (f := fun q : P => q.2.1) p (by fun_prop)
  have hN : ContDiffAt ℝ ∞ (fun q : P => dirN q.2.2) p :=
    (dirN_contDiffAt hn).comp (f := fun q : P => q.2.2) p (by fun_prop)
  have hR : ContDiffAt ℝ ∞ (@Prod.fst ℝ (E × E)) p := contDiffAt_fst
  have hnz : dirN p.2.2 + p.1 • dirN p.2.1 ≠ 0 := by
    simpa only [one_smul] using displaced_ne_zero hρ (norm_dirN he) (norm_dirN hn)
      (right_mem_Icc.mpr zero_le_one)
  have hL := (hN.add (hR.smul hE)).norm ℝ hnz
  have hE' (i : Fin m) : ContDiffAt ℝ ∞ (fun q : P => dirN q.2.1 i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hE
  have hN' (i : Fin m) : ContDiffAt ℝ ∞ (fun q : P => dirN q.2.2 i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hN
  have hf' := (hf.contDiffAt (isOpen_compl_singleton.mem_nhds (dirN_ne_zero he))).comp p hE
  have hr' := (hr.contDiffAt (isOpen_compl_singleton.mem_nhds (dirN_ne_zero hn))).comp p hN
  have ho : IsOpen Ω := isOpen_Ioo.prod (isOpen_compl_singleton.prod isOpen_compl_singleton)
  have hd := (radialSlope_smooth hr).contDiffAt (ho.mem_nhds hp)
  have hq := ((hE' α).mul (hN' β)).add ((hE' β).mul (hN' α)) |>.add
    (hR.mul ((hE' α).mul (hE' β)))
  exact hf'.mul (((hq.mul hr').sub (((hN' α).mul (hN' β)).mul hd)).div hL
    (norm_ne_zero_iff.mpr hnz))

lemma radialCorrection_smooth (α β : Fin m) {r f : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun p : P => radialCorrection α β r f p.1 p.2.1 p.2.2) Ω := by
  have h := radialValue_smooth α β hr hf
  refine h.sub (h.comp (f := fun p : P => ((0 : ℝ), p.2))
    (contDiffOn_const.prodMk contDiffOn_snd) ?_)
  exact fun p hp => ⟨by norm_num, hp.2⟩

/-- Exact antisymmetrized numerator at unit high scale. -/
lemma radialValue_eq (α β : Fin m) {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (f : E → ℝ) {ρ : ℝ} (hρ : |ρ| < 1/4) {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    radialValue α β r f ρ e n * (ρ * ‖n + ρ • e‖) =
      f e * ((n + ρ • e) α * (n + ρ • e) β * r n - n α * n β * r (n + ρ • e)) := by
  have hdis : n + ρ • e ≠ 0 := by
    simpa only [one_smul] using displaced_ne_zero hρ he hn (right_mem_Icc.mpr zero_le_one)
  have h0 := norm_ne_zero_iff.mpr hdis
  have h := radialSlope_eq hr hρ he hn
  rw [radialValue, sub_eq_iff_eq_add.mp h.symm]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The exact leading-plus-remainder decomposition after division by the
three radial weights. The displayed identity avoids division on the axes. -/
theorem variation_eq (α β : Fin m) {r : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (f : E → ℝ)
    {ξ η : E} (hξ : ξ ≠ 0) (hη : η ≠ 0) (hρ : |‖ξ‖ / ‖η‖| < 1/4) :
    (variation α β r f (dirN ξ) (dirN η) +
      radialCorrection α β r f (‖ξ‖ / ‖η‖) (dirN ξ) (dirN η)) * (‖ξ‖ * ‖η‖ * ‖ξ+η‖) =
      f (dirN ξ) * ((ξ+η) α * (ξ+η) β * r η - η α * η β * r (ξ+η)) := by
  let ρ := ‖ξ‖ / ‖η‖
  let u := dirN η + ρ • dirN ξ
  have hη' := norm_pos_iff.mpr hη
  have h₁ : ‖η‖ • u = ξ + η := by
    rw [show u = dirN η + (‖ξ‖ / ‖η‖) • dirN ξ from rfl, smul_add, smul_smul,
      mul_div_cancel₀ _ hη'.ne', norm_dirN_recover, norm_dirN_recover, add_comm]
  have h₂ : ‖ξ‖ * ‖η‖ * ‖ξ+η‖ = ρ * ‖u‖ * ‖η‖ ^ 3 := by
    rw [← h₁, norm_smul, Real.norm_of_nonneg hη'.le]
    unfold ρ
    field_simp
  rw [radialCorrection, dirN_idem, dirN_idem, radialValue_zero _ _ _ _ _ _ (norm_dirN hη),
    add_sub_cancel, h₂, ← mul_assoc,
    radialValue_eq α β hr f hρ (norm_dirN hξ) (norm_dirN hη)]
  symm
  calc
    _ = f (dirN ξ) * ((‖η‖ • u) α * (‖η‖ • u) β * r (‖η‖ • dirN η) -
        (‖η‖ • dirN η) α * (‖η‖ • dirN η) β * r (‖η‖ • u)) := by
      rw [h₁, norm_dirN_recover]
    _ = _ := by
      rw [hh _ hη', hh _ hη']
      simp only [PiLp.smul_apply, smul_eq_mul]
      change _ = f (dirN ξ) * (u α * u β * r (dirN η) - dirN η α * dirN η β * r u) * ‖η‖ ^ 3
      ring

end VacuumTransport.Mixed
