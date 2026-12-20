module

public import VacuumTransport.HarmonicAnalysis.SharpSquare

/-!
# Uniform translated Littlewood–Paley inequalities at the sharp integer order
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {L N : ℕ} {R B q : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

lemma Annulus.profile (ha : Annulus f L) (hf : ContDiff ℝ N f)
    (hb : ∀ b ≤ N, ∀ v, ‖iteratedFDeriv ℝ b f v‖ ≤ B) : Profile f N (2 ^ L) B := by
  refine ⟨hf, fun ξ hξ => ?_, hb⟩
  simpa using (ha ξ hξ).2

lemma Annulus.mod_phase (ha : Annulus f L) (u : E) :
    Annulus (fun x => f x * phase u x) L :=
  fun ξ hξ => ha ξ (left_ne_zero_of_mul hξ)

/-- Modulation of the fixed symbol translates the output at its dyadic length. -/
lemma translate_piece (χ : E → ℂ) (a : E) (j : ℤ) (g : E → ℂ) (x : E) :
    kconv (piece (fun ξ => χ ξ * phase (-a) ξ) j) g x =
      kconv (piece χ j) g (x + (2 : ℝ)^(-j) • a) := by
  rw [kconv_apply, kconv_apply]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [piece, dilation, inverse_phase, sub_neg_eq_add, smul_sub, smul_add,
    zpow_neg, smul_inv_smul₀ (zpow_ne_zero j (two_ne_zero : (2:ℝ) ≠ 0))]
  rw [sub_add_eq_add_sub]

def translatedSquareConst (m N L : ℕ) (q : ℝ) :=
  squareConst q * ENNReal.ofReal
    ((operatorConst m N (2^L) (2*L+1) q * (2 ^ N * phaseConst N)) ^ q)

lemma translatedSquareConst_ne_top (m N L : ℕ) (q : ℝ) : translatedSquareConst m N L q ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The translated square-function estimate on arbitrary Lᵠ inputs. Each operator
is convolution with the integrable inverse Fourier transform of its symbol. -/
theorem translated_square_Lp (hm : 1 ≤ m) (hN : m < 2 * N) (hq : 1 < q)
    {χ : E → ℂ} (hχ : ContDiff ℝ N χ) (ha : Annulus χ L)
    (hb : ∀ b ≤ N, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B)
    (a : E) {g : E → ℂ} (hg : MemLp g (ENNReal.ofReal q) volume) :
    (∫⁻ x, (∑' j, ‖kconv (piece χ j) g (x + (2 : ℝ)^(-j) • a)‖ₑ ^ 2) ^ (q / 2)) ≤
      translatedSquareConst m N L q * ENNReal.ofReal (B * (1 + ‖a‖) ^ N) ^ q *
        ∫⁻ x, ‖g x‖ₑ ^ q := by
  have hp := ha.profile hχ hb
  have h := square_family hm hN (fun _ => hp.mod_phase (-a))
    (fun _ => ha.mod_phase (-a)) hq hg
  have hB := hp.nonneg
  have hC := phaseConst_nonneg N
  have hO := operatorConst_pos m N (2^L) (2*L+1) q
  simp only [translate_piece, norm_neg] at h
  refine h.trans_eq ?_
  set C := operatorConst m N (2^L) (2*L+1) q
  have he : C * (2 ^ N * B * (phaseConst N * (1 + ‖a‖) ^ N)) =
      C * (2 ^ N * phaseConst N) * (B * (1 + ‖a‖) ^ N) := by ring
  rw [he, Real.mul_rpow (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_lt_one.trans hq).le]
  simp only [translatedSquareConst, C, mul_assoc]

lemma Profile.fourier_piece (hp : Profile f N R B) (hm : 1 ≤ m)
    (hN : m < 2 * N) (j : ℤ) :
    𝓕 (piece f j) = fun ξ => f ((2 : ℝ)^(-j) • ξ) := by
  have h := kernel_fourier hm hN (fun _ => hp) {j} 1
  have hk : kernel (fun _ => f) {j} 1 = piece f j := by funext x; simp [kernel, piece]
  rw [hk] at h
  exact h.trans (by funext ξ; simp [multiplier])

lemma Profile.kconv_piece (hp : Profile f N R B) (hm : 1 ≤ m)
    (hN : m < 2 * N) (j : ℤ) (g : 𝓢(E,ℂ)) :
    kconv (piece f j) g = symbolOp (fun ξ => f ((2 : ℝ)^(-j) • ξ)) g := by
  have h := convolution_inverse (hp.piece_integrable hm hN j) (𝓕 g : 𝓢(E,ℂ)).integrable
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
    SchwartzMap.fourier_coe, hp.fourier_piece hm hN j] at h
  exact h

/-- The square-functions lemma at `κ = ⌊m/2⌋ + 1`, with the constant uniform
in the profile, its derivative bound, the translation and the input. -/
theorem translated_square_function_uniform (hm : 1 ≤ m) (hq : 1 < q) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (χ : E → ℂ), ContDiff ℝ (↑(m / 2 + 1 : ℕ)) χ →
      (∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ (L : ℤ)) →
      ∀ (B : ℝ), (∀ b ≤ m / 2 + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) →
      ∀ (a : E) (g : 𝓢(E, ℂ)),
      ∫⁻ x, (∑' k : ℤ, ‖symbolOp (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) g
        (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ (q / 2) ≤
        K * ENNReal.ofReal (B * (1 + ‖a‖) ^ (m / 2 + 1)) ^ q * ∫⁻ x, ‖g x‖ₑ ^ q := by
  have hN : m < 2 * (m / 2 + 1) := by omega
  refine ⟨_, translatedSquareConst_ne_top m (m / 2 + 1) L q, fun χ hχ ha B hb a g => ?_⟩
  have hs : Annulus χ L := fun η hη => by simpa using ha η hη
  have h := translated_square_Lp hm hN hq hχ hs hb a (g.memLp _)
  simpa only [(hs.profile hχ hb).kconv_piece hm hN] using h

end VacuumTransport.Sharp
