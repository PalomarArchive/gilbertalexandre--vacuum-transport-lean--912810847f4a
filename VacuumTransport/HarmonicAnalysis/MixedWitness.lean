module

public import VacuumTransport.HarmonicAnalysis.MixedM20Complete

/-!
# A commutator with infinitely many active bands

Take both inputs with Fourier transform equal to the low-pass bump. In each
negative band the zero-frequency component of the commutator is a nonzero
multiple of the mass of the Littlewood–Paley profile.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma lpPsi_positive (ξ : E) : 0 ≤ lpPsi ξ := by
  rw [lpPsi]
  by_cases h : ‖ξ‖ ≤ 1
  · rw [lpBump_eq_one h]
    exact sub_nonneg.mpr (lpBump _).le_one
  · rw [lpBump_eq_zero (ξ := (2 : ℝ) • ξ)
      (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith),
      sub_zero]
    exact (lpBump _).nonneg' _

lemma lpPsi_integral_pos (hm : 1 ≤ m) (k : ℤ) :
    0 < ∫ ξ : E, lpPsi ((2 : ℝ) ^ (-k) • ξ) := by
  have hcs := (isCS_lpPsiC (m := m)).cpt.comp_smul (zpow_ne_zero (-k) (two_ne_zero : (2 : ℝ) ≠ 0))
  have hsupport : HasCompactSupport (fun ξ : E => lpPsi ((2 : ℝ) ^ (-k) • ξ)) := by
    simpa only [HasCompactSupport, tsupport, Function.support, lpPsiC, ne_eq, Complex.ofReal_eq_zero] using hcs
  let e := coordDir (⟨0, hm⟩ : Fin m)
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := (2 : ℝ) ^ k • e)
    (contDiff_lpPsi.continuous.comp (continuous_const_smul _)) hsupport
    (fun _ => lpPsi_positive _) ?_
  rw [smul_smul, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_smul, lpPsi,
    lpBump_eq_one (by simp [e, coordDir]),
    lpBump_eq_zero (by simp [e, coordDir, norm_smul])]
  norm_num

/-- One fixed low-pass input gives a nonzero commutator at *every*
negative band. Neither the coefficient nor the input varies with the band. -/
theorem M20_witness (hm : 1 ≤ m) :
    ∃ b : 𝓢(E, ℂ), (∀ p : ℝ≥0∞, MemLp (fderiv ℝ b) p volume ∧ MemLp (⇑b) p volume) ∧
      ∀ k : ℤ, k < 0 → ∀ p : ℝ≥0∞, p ≠ 0 →
      0 < eLpNorm (comm isCS_lpPsiC k b b) p volume := by
  let b : 𝓢(E, ℂ) := 𝓕⁻ isCS_bumpC.toS
  have hb (ξ : E) : 𝓕 (⇑b) ξ = bumpC ξ := by
    rw [← SchwartzMap.fourier_coe, show b = 𝓕⁻ isCS_bumpC.toS from rfl,
      FourierTransform.fourier_fourierInv_eq, IsCS.toS_apply]
  refine ⟨b, fun p => ⟨(SchwartzMap.fderivCLM ℂ E ℂ b).memLp p volume, b.memLp p volume⟩,
    fun k hk p hp => ?_⟩
  let W := scaledComm isCS_lpPsiC k b b
  have h0 : lpPsiC ((2 : ℝ) ^ (-k) • (0 : E)) = 0 := lpPsiC_eq_zero_of_le (by simp)
  have hF : 𝓕 (⇑(smul2 b (band isCS_lpPsiC k b))) 0 =
      ((∫ ξ : E, lpPsi ((2 : ℝ) ^ (-k) • ξ) : ℝ) : ℂ) := by
    rw [fourier_smul2_eq, ← integral_complex_ofReal]
    congr 1
    funext ξ
    rw [fourier_band, hb, hb, zero_sub]
    by_cases h : lpPsiC ((2 : ℝ) ^ (-k) • ξ) = 0
    · change _ = lpPsiC _
      rw [h, zero_mul, mul_zero]
    have hξ : ‖ξ‖ ≤ 1 := by
      have h₂ := (annular_lpPsiC _ h).2
      rw [norm_zpow_smul] at h₂
      have h₁ : 2 ≤ (2 : ℝ) ^ (-k) := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ -k by omega)
      nlinarith [norm_nonneg ξ]
    rw [bumpC_eq_one hξ, bumpC_eq_one (by simpa), mul_one, one_mul]
    rfl
  have hW : 𝓕 (⇑W) 0 ≠ 0 := by
    rw [show W = scaledComm isCS_lpPsiC k b b from rfl, scaledComm, fourier_coe_smul,
      fourier_coe_sub, fourier_band, h0, zero_mul, hF, zero_sub]
    exact mul_ne_zero (by norm_cast; positivity)
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (lpPsi_integral_pos hm k).ne'))
  rw [comm_eq_scaledComm, pos_iff_ne_zero]
  intro h
  rw [eLpNorm_eq_zero_iff hp] at h
  have hfun := (W.continuous.ae_eq_iff_eq volume continuous_zero).1 h
  rw [hfun] at hW
  simp [Real.fourier_eq] at hW

end VacuumTransport.Mixed
