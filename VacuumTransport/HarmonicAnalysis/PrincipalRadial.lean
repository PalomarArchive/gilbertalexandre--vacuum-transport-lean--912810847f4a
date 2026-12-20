module

public import VacuumTransport.HarmonicAnalysis.PhysicalMultiplier

/-!
# Radial multipliers for the normalized principal equation

The radial profiles `χ(ξ) 2π|ξ|` and `(1−χ(ξ))/(2π|ξ|)` satisfy the Mikhlin
bounds, including near the low-frequency singularity. Only exponents strictly
between one and infinity are needed for (M12).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Principal

open Microlocal SchwartzPDE

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


/-- Membership in the Mikhlin class with a finite, positive bound. -/
def Admissible (σ : E → ℂ) : Prop := ∃ A, 0 < A ∧ MikhlinSymbol σ (m + 2) A

lemma Admissible.mul {σ τ : E → ℂ} (hσ : Admissible σ) (hτ : Admissible τ) :
    Admissible (fun ξ => σ ξ * τ ξ) := by
  obtain ⟨A, hA, hσ⟩ := hσ
  obtain ⟨B, hB, hτ⟩ := hτ
  exact ⟨_, by positivity, hσ.mul hτ⟩

lemma Admissible.comp_smul {σ : E → ℂ} (hσ : Admissible σ) {r : ℝ} (hr : 0 < r) :
    Admissible (fun ξ => σ (r • ξ)) := by
  obtain ⟨A, hA, hσ⟩ := hσ
  exact ⟨A, hA, hσ.comp_smul hr⟩

lemma Admissible.dilation_bound (hm : 1 ≤ m) {σ : E → ℂ} (hσ : Admissible σ)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → ∀ f : 𝓢(E, ℂ),
      eLpNorm (symbolOp (fun ξ => σ (r • ξ)) f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hσ⟩ := hσ
  exact ⟨_, ENNReal.ofReal_ne_top, fun r hr f =>
    mikhlin_multiplier_Lp hm hA (hσ.comp_smul hr) hp f⟩

lemma Admissible.integrable [NeZero m] {σ : E → ℂ} (hσ : Admissible σ) {F : E → ℂ}
    (hF : Integrable F) : Integrable (fun ξ => σ ξ * F ξ) := by
  obtain ⟨A, _, hσ⟩ := hσ
  have hm := measurable_of_continuousOn_compl_singleton 0 hσ.smooth.continuousOn
  refine Integrable.mono' (hF.norm.const_mul A) (hm.aestronglyMeasurable.mul hF.1) ?_
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa [norm_iteratedFDeriv_zero] using hσ.bound 0 (Nat.zero_le _) ξ hξ

/-- Compactness on the unit sphere controls derivatives of every real homogeneous degree. -/
lemma homogeneous_deriv_bound {σ : E → ℂ} {d : ℝ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, ξ ≠ 0 → σ (c • ξ) = ((c ^ d : ℝ) : ℂ) * σ ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ m + 2, ∀ ξ : E, ξ ≠ 0 →
      ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ ≤ ‖ξ‖ ^ d * C := by
  have hb : ∀ i : ℕ, ∃ B, ∀ η ∈ sphere (0 : E) 1, ‖iteratedFDeriv ℝ i σ η‖ ≤ B := by
    intro i
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    have hi := hσ.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hU.uniqueDiffOn
    have hc : ContinuousOn (iteratedFDeriv ℝ i σ) ({0}ᶜ : Set E) :=
      hi.congr fun η hη => (iteratedFDerivWithin_of_isOpen i hU hη).symm
    refine (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (hc.mono ?_)
    rintro η hη (rfl : η = 0)
    simp at hη
  choose B hB using hb
  let C := 1 + ∑ i ∈ Finset.range (m + 3), |B i|
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C, hC, fun k hk ξ hξ => ?_⟩
  rw [norm_iteratedFDeriv_homogeneous hσ hhom k hξ]
  have hf : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have hB' := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (show k < m + 3 by omega))
  exact mul_le_mul_of_nonneg_left ((hB k _ hf).trans
    ((le_abs_self _).trans (hB'.trans (le_add_of_nonneg_left zero_le_one)))) (by positivity)

/-- Outside the transition annulus the truncated symbol equals zero or its original
homogeneous profile on a neighbourhood. The latter case only needs a bound on the radial
power. -/
lemma admissible_cut {σ τ : E → ℂ} {d : ℝ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, ξ ≠ 0 → σ (c • ξ) = ((c ^ d : ℝ) : ℂ) * σ ξ)
    (hτ : ContDiffOn ℝ ∞ τ {0}ᶜ)
    (hcut : ∀ ξ : E, ξ ≠ 0 → ‖ξ‖ < 1 ∨ 2 < ‖ξ‖ →
      (τ =ᶠ[𝓝 ξ] fun _ => 0) ∨ (τ =ᶠ[𝓝 ξ] σ) ∧ ‖ξ‖ ^ d ≤ 2) : Admissible τ := by
  obtain ⟨C, hC, hc⟩ := homogeneous_deriv_bound hσ hhom
  set S : Set E := closedBall 0 2 ∩ {ξ | 1 ≤ ‖ξ‖}
  have hS : IsCompact S := (isCompact_closedBall (0 : E) 2).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hSU : S ⊆ ({0}ᶜ : Set E) := by
    rintro ξ ⟨_, hξ⟩ (rfl : ξ = 0)
    norm_num at hξ
  have hb : ∀ i : ℕ, ∃ B, ∀ η ∈ S, ‖η‖ ^ i * ‖iteratedFDeriv ℝ i τ η‖ ≤ B := by
    intro i
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    have hi := hτ.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hU.uniqueDiffOn
    have h : ContinuousOn (iteratedFDeriv ℝ i τ) ({0}ᶜ : Set E) :=
      hi.congr fun η hη => (iteratedFDerivWithin_of_isOpen i hU hη).symm
    have hcont : ContinuousOn (fun ξ => ‖ξ‖ ^ i * ‖iteratedFDeriv ℝ i τ ξ‖) S :=
      (continuous_norm.pow i).continuousOn.mul (h.mono hSU).norm
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hcont
    exact ⟨B, fun η hη => (le_abs_self _).trans (hB η hη)⟩
  choose B hB using hb
  let K := ∑ i ∈ Finset.range (m + 3), |B i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * C + K, by positivity, by
    refine ⟨by positivity, hτ, fun k hk ξ hξ => ?_⟩
    by_cases hξS : ξ ∈ S
    · have hB' := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (show k < m + 3 by omega))
      exact (hB k ξ hξS).trans ((le_abs_self _).trans
        (hB'.trans (le_add_of_nonneg_left (by positivity))))
    have hξ' : ‖ξ‖ < 1 ∨ 2 < ‖ξ‖ := by
      contrapose! hξS
      exact ⟨mem_closedBall_zero_iff.2 hξS.2, hξS.1⟩
    rcases hcut ξ hξ hξ' with hz | ⟨he, hpow⟩
    · rw [(hz.iteratedFDeriv ℝ k).eq_of_nhds]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [norm_iteratedFDeriv_zero, norm_zero, mul_zero]; positivity
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]; positivity
    · rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
      exact (hc k hk ξ hξ).trans ((mul_le_mul_of_nonneg_right hpow hC.le).trans
        (le_add_of_nonneg_right hK))⟩

/-- Angular-frequency modulus. -/
def radius (ξ : E) : ℂ := (2 * Real.pi : ℂ) * (‖ξ‖ : ℂ)

/-- The low-frequency symbol of `Λ` at unit scale. -/
def low (ξ : E) : ℂ := radius ξ * lpBumpS m ξ

/-- The high-frequency symbol of `Λ⁻¹` at unit scale. -/
def high (ξ : E) : ℂ := (radius ξ)⁻¹ * (1 - lpBumpS m ξ)

/-- High-frequency Riesz symbol on the perturbation flux. -/
def fluxSym (α : Fin m) (ξ : E) : ℂ := Dmult α ξ * high ξ

lemma radius_ne_zero {ξ : E} (hξ : ξ ≠ 0) : radius ξ ≠ 0 := by
  unfold radius
  exact mul_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity))
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ))

lemma radius_smul {r : ℝ} (hr : 0 < r) (ξ : E) :
    radius (r • ξ) = (r : ℂ) * radius ξ := by
  rw [radius, norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul, radius]
  ring

lemma smooth_radius : ContDiffOn ℝ ∞ (radius (m := m)) {0}ᶜ :=
  contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (fun _ hξ => (contDiffAt_id.norm ℝ hξ).contDiffWithinAt))

lemma lpBumpS_eventually_one {ξ : E} (h : ‖ξ‖ < 1) : (⇑(lpBumpS m)) =ᶠ[𝓝 ξ] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
  rw [lpBumpS_apply, lpBump_eq_one (le_of_lt hy), Complex.ofReal_one]

lemma lpBumpS_eventually_zero {ξ : E} (h : 2 < ‖ξ‖) : (⇑(lpBumpS m)) =ᶠ[𝓝 ξ] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
  rw [lpBumpS_apply, lpBump_eq_zero (le_of_lt hy), Complex.ofReal_zero]

lemma admissible_low : Admissible (low (m := m)) := by
  refine admissible_cut (d := 1) smooth_radius
    (fun c hc ξ _ => by rw [Real.rpow_one, radius_smul hc])
    (smooth_radius.mul ((lpBumpS m).smooth _).contDiffOn) ?_
  intro ξ _ h
  rcases h with h | h
  · refine Or.inr ⟨?_, by rw [Real.rpow_one]; linarith⟩
    filter_upwards [lpBumpS_eventually_one h] with y hy
    rw [low, hy, mul_one]
  · left
    filter_upwards [lpBumpS_eventually_zero h] with y hy
    rw [low, hy, mul_zero]

lemma admissible_high : Admissible (high (m := m)) := by
  have hsm : ContDiffOn ℝ ∞ (fun ξ : E => (radius ξ)⁻¹) {0}ᶜ :=
    smooth_radius.inv fun _ hξ => radius_ne_zero hξ
  refine admissible_cut (d := -1) hsm
    (fun c hc ξ _ => by rw [Real.rpow_neg_one, radius_smul hc, mul_inv, Complex.ofReal_inv])
    (hsm.mul (contDiffOn_const.sub ((lpBumpS m).smooth _).contDiffOn)) ?_
  intro ξ _ h
  rcases h with h | h
  · left
    filter_upwards [lpBumpS_eventually_one h] with y hy
    rw [high, hy, sub_self, mul_zero]
  · refine Or.inr ⟨?_, ?_⟩
    · filter_upwards [lpBumpS_eventually_zero h] with y hy
      rw [high, hy, sub_zero, mul_one]
    · rw [Real.rpow_neg_one]
      exact (inv_le_one_of_one_le₀ (by linarith : 1 ≤ ‖ξ‖)).trans (by norm_num)

lemma Dmult_apply (α : Fin m) (ξ : E) :
    Dmult α ξ = (2 * Real.pi * Complex.I) * (ξ α : ℂ) := by rw [Dmult, covOf_apply]

lemma Dmult_smul (α : Fin m) (r : ℝ) (ξ : E) :
    Dmult α (r • ξ) = (r : ℂ) * Dmult α ξ := by
  rw [Dmult_apply, Dmult_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma admissible_fluxSym (α : Fin m) : Admissible (fluxSym α) := by
  have hd : ContDiff ℝ ∞ (Dmult α) := by
    rw [show Dmult α = fun ξ : E => (2 * Real.pi * Complex.I) * (ξ α : ℂ) from
      funext (Dmult_apply α)]
    exact contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff)
  have hsm : ContDiffOn ℝ ∞ (fun ξ : E => Dmult α ξ * (radius ξ)⁻¹) {0}ᶜ :=
    hd.contDiffOn.mul (smooth_radius.inv fun _ hξ => radius_ne_zero hξ)
  obtain ⟨A, _, hhigh⟩ := admissible_high (m := m)
  refine admissible_cut (d := 0) hsm ?_ (hd.contDiffOn.mul hhigh.smooth) ?_
  · intro c hc ξ _
    rw [Real.rpow_zero, Complex.ofReal_one, one_mul, Dmult_smul, radius_smul hc, mul_inv]
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    ring_nf
    field_simp
  intro ξ _ h
  rcases h with h | h
  · left
    filter_upwards [lpBumpS_eventually_one h] with y hy
    rw [fluxSym, high, hy, sub_self, mul_zero, mul_zero]
  · refine Or.inr ⟨?_, by rw [Real.rpow_zero]; norm_num⟩
    filter_upwards [lpBumpS_eventually_zero h] with y hy
    rw [fluxSym, high, hy, sub_zero, mul_one]

/-- Low-frequency profile of the normalized Einstein operator. -/
def lowEntry [NeZero m] (b : LorentzMetric m) (P Q : FI m) (ξ : E) : ℂ :=
  matEntry (PopLin b) P.1 P.2 Q.1 Q.2 ξ * low ξ

lemma admissible_lowEntry [NeZero m] (b : LorentzMetric m) (P Q : FI m) :
    Admissible (lowEntry b P Q) :=
  Admissible.mul (mikhlinSymbol_PopLin b P.1 P.2 Q.1 Q.2) admissible_low

end VacuumTransport.Principal
