module

public import VacuumTransport.HarmonicAnalysis.DyadicPackets
public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13

/-!
# Uniform dyadic gaps and the separated error of Lemma 17

A pair of annular cutoffs gives two square functions at any fixed scale separation.
The entire loss in the separated remainder is then the sum of the prescribed
geometric factors. All series used to define trilinear multipliers commute with
the Fourier integral by absolute convergence.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- The trilinear derivative budget of the manuscript. -/
def triOrder (m : ℕ) : ℕ := m + m + 2 * (m / 2 + 1) + 1

lemma packetOrder_le (m : ℕ) : m + 1 + (m + 1) ≤ triOrder m := by
  unfold triOrder
  omega

/-- Normalized two-annulus symbols before the harmless extra factor of two in
`JointBandProfile`. The derivative bound is uniform through the order needed below. -/
structure DoubleAnnulus (ρ : E2 → ℂ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ (m + 1 + (m + 1) : ℕ) ρ
  support : ∀ u v, ρ (jn u v) ≠ 0 → (1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2) ∧
    (1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2)
  bound : ∀ b ≤ m + 1 + (m + 1), ∀ z, ‖iteratedFDeriv ℝ b ρ z‖ ≤ B

lemma DoubleAnnulus.nonneg {ρ : E2 → ℂ} {B : ℝ} (h : DoubleAnnulus ρ B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) 0)

lemma jn_smul (a : ℝ) (u v : E) : a • jn u v = jn (a • u) (a • v) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [PiLp.smul_apply, jn, WithLp.ofLp_toLp, Fin.append_left]
  · simp only [PiLp.smul_apply, jn, WithLp.ofLp_toLp, Fin.append_right]

lemma norm_jn_sq (u v : E) : ‖jn u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_jn, pr₁_jn, pr₂_jn,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

lemma DoubleAnnulus.half {ρ : E2 → ℂ} {B : ℝ} (h : DoubleAnnulus ρ B) :
    JointBandProfile (fun x => ρ ((2 : ℝ) • x)) (2 ^ (m + 1 + (m + 1)) * B) := by
  have ha : ∀ u v, ρ ((2 : ℝ) • jn u v) ≠ 0 →
      (1 / 4 ≤ ‖u‖ ∧ ‖u‖ ≤ 1) ∧ (1 / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1) := by
    intro u v hne
    rw [jn_smul] at hne
    have hp := h.support _ _ hne
    simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine ⟨⟨h.smooth.comp (contDiff_const_smul _), ?_, ?_, by omega⟩, ?_⟩
  · intro z hz
    change ρ ((2 : ℝ) • z) ≠ 0 at hz
    obtain ⟨⟨-, hu⟩, -, hv⟩ := ha (pr₁ z) (pr₂ z) (by rwa [jn_pr])
    rw [mem_closedBall_zero_iff]
    have he := norm_jn_sq (pr₁ z) (pr₂ z)
    rw [jn_pr] at he
    nlinarith [norm_nonneg (pr₁ z), norm_nonneg (pr₂ z)]
  · intro i hi x
    let T := (2 : ℝ) • ContinuousLinearMap.id ℝ E2
    have hT : ‖T‖ ≤ 2 := by
      rw [show T = (2 : ℝ) • ContinuousLinearMap.id ℝ E2 from rfl, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_of_le_one_right two_pos.le ContinuousLinearMap.norm_id_le
    change ‖iteratedFDeriv ℝ i (ρ ∘ T) x‖ ≤ _
    rw [T.iteratedFDeriv_comp_right h.smooth x (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm _ B]
    exact mul_le_mul (h.bound i hi _) ((pow_le_pow_left₀ (norm_nonneg _) hT i).trans
      (pow_le_pow_right₀ one_le_two hi)) (by positivity) h.nonneg
  · intro u v hne
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ha u v hne
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma two_smul_pow_add (k : ℤ) (ξ : E) :
    (2 : ℝ) • ((2 : ℝ) ^ (-(k+1)) • ξ) = (2 : ℝ) ^ (-k) • ξ := by
  rw [smul_smul, show (2 : ℝ) * 2 ^ (-(k+1)) = 2 ^ (-k) from by
    calc (2 : ℝ) * 2 ^ (-(k+1)) = 2 ^ (1 : ℤ) * 2 ^ (-(k+1)) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ two_ne_zero, show 1 + -(k + 1) = -k by ring]]

/-- The uniform fixed-gap estimate in the paper's normalization. -/
theorem doubleAnnulus_bound (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r s : ℤ) (ρ : ℤ → E2 → ℂ) (B : ℝ),
      (∀ k, DoubleAnnulus (ρ k) B) →
      TriSymbol (jointBandSym r s ρ) (7 * (2 ^ (m + 1 + (m + 1)) * B)) ∧
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm (jointBandSym r s ρ) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal (C * B) * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  obtain ⟨C, hC, h⟩ := jointBand_bound hm
  refine ⟨C * 2 ^ (m + 1 + (m + 1)), by positivity, fun r s ρ B hρ => ?_⟩
  have h' := h (r+1) (s+1) _ _ (fun k => (hρ k).half)
  have he : jointBandSym (r+1) (s+1) (fun k x => ρ k ((2 : ℝ) • x)) = jointBandSym r s ρ := by
    funext ξ η
    simp only [jointBandSym, jn_smul, ← add_assoc, two_smul_pow_add]
  rw [he] at h'
  simpa only [mul_assoc] using h'


/-- Exact geometric gain from summing all gaps larger than or equal to `K`. -/
theorem dyadic_gap_sum (K : ℤ) :
    ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-K - n)) = ENNReal.ofReal (2 ^ (1-K)) := by
  have h : (fun n : ℕ => (2 : ℝ) ^ (-K - n)) =
      fun n : ℕ => 2 ^ (-K) * (1 / 2) ^ n := by
    funext n
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg _ (n : ℤ), zpow_natCast, one_div, inv_pow]
  have hs : Summable fun n : ℕ => (2 : ℝ) ^ (-K - n) := by
    rw [h]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, h, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num),
    show (1 : ℤ) - K = -K + 1 by ring, zpow_add₀ two_ne_zero]
  norm_num

/-- Geometric superposition of bounded trilinear symbols. -/
theorem trilinear_geometric (K : ℤ) {σ : ℕ → E → E → ℂ} {A B : ℝ}
    (hσ : ∀ n, TriSymbol (σ n) A)
    (h : ∀ n, ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm (σ n) f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal B * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
        eLpNorm (⇑f₃) 3 volume) :
    let τ := fun ξ η => ∑' n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-K - n)) * σ n ξ η
    TriSymbol τ (2 ^ (1-K) * A) ∧ ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm τ f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal (2 ^ (1-K) * B) * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
        eLpNorm (⇑f₃) 3 volume := by
  let t := fun n : ℕ => (2 : ℝ) ^ (-K - n)
  have ht : ∀ n, 0 ≤ t n := fun n => (zpow_pos two_pos _).le
  have hw : ∀ n, ‖(t n : ℂ)‖ₑ = ENNReal.ofReal (t n) := fun n => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (ht n)]
  have hA := (hσ 0).nonneg
  let S := fun (n : ℕ) (ξ η : E) => (t n : ℂ) * σ n ξ η
  have hc : ∀ ξ η, ∑' n, ‖S n ξ η‖ₑ ≤ ENNReal.ofReal (2 ^ (1-K) * A) := by
    intro ξ η
    simp only [S, eNorm_mul, hw]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (1-K)),
      ← dyadic_gap_sum, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n => mul_le_mul_right ?_ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hσ n).bound _ _)
  obtain ⟨hs, he⟩ := triForm_series (σ := S)
    (fun n => measurable_const.mul (hσ n).meas) (by positivity) hc
  refine ⟨hs, fun f₁ f₂ f₃ => ?_⟩
  change ‖triForm (fun ξ η => ∑' n, S n ξ η) f₁ f₂ f₃‖ₑ ≤ _
  rw [he]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  simp only [S, triForm_const_mul, eNorm_mul, hw]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (1-K)), ← dyadic_gap_sum,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  simp only [mul_assoc]
  exact mul_le_mul_right (by simpa only [mul_assoc] using h n f₁ f₂ f₃) _

/-- Lemma 17(2). The low dyadic index is `l = k - K - n`, `n ≥ 0`.
The normalizing powers appear in the symbol itself. -/
def separatedError (K : ℤ) (ρ : ℤ → ℤ → E2 → ℂ) (ξ η : E) : ℂ :=
  ∑' k : ℤ, ∑' n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-K - n)) *
    ρ k (k - K - n) (jn ((2 : ℝ) ^ (-(k - K - n)) • ξ) ((2 : ℝ) ^ (-k) • η))

/-- The order of summation in the separated error can be reversed. At a fixed
frequency there are at most three active high bands, independently of `n`. -/
theorem separatedError_comm {K : ℤ} {ρ : ℤ → ℤ → E2 → ℂ} {B : ℝ}
    (hρ : ∀ k l, l ≤ k - K → DoubleAnnulus (ρ k l) B) (ξ η : E) :
    separatedError K ρ ξ η = ∑' n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-K - n)) *
      jointBandSym (-K - n) 0 (fun k => ρ k (k - K - n)) ξ η := by
  let f := fun (n : ℕ) (k : ℤ) => Complex.ofReal ((2 : ℝ) ^ (-K - n)) *
    ρ k (k - K - n) (jn ((2 : ℝ) ^ (-(k - K - n)) • ξ) ((2 : ℝ) ^ (-k) • η))
  have he : ∀ n : ℕ, Complex.ofReal ((2 : ℝ) ^ (-K - n)) *
      jointBandSym (-K - n) 0 (fun k => ρ k (k - K - n)) ξ η = ∑' k, f n k := by
    intro n
    rw [jointBandSym, ← tsum_mul_left]
    exact tsum_congr fun k => by
      simp only [f, add_zero, show k + (-K - n) = k - K - n by omega]
  simp_rw [he]
  apply Summable.tsum_comm (f := f)
  apply Summable.of_norm
  rw [← tsum_eNorm_ne_top_iff_summable_norm]
  change ∑' p : ℕ × ℤ, ‖f p.1 p.2‖ₑ ≠ ⊤
  rw [tsum_prod (f := fun n k => ‖f n k‖ₑ)]
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (2 : ℝ) ^ (1-K)))
      (ENNReal.ofReal_ne_top (r := 3 * B))) ?_
  rw [← dyadic_gap_sum, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  let g := fun k : ℤ =>
    ρ k (k - K - n) (jn ((2 : ℝ) ^ (-(k - K - n)) • ξ) ((2 : ℝ) ^ (-k) • η))
  have hg : ∀ k, ‖g k‖ ≤ B := fun k => by
    have h := (hρ k (k - K - n) (by omega)).bound 0 (Nat.zero_le _)
      (jn ((2 : ℝ) ^ (-(k - K - n)) • ξ) ((2 : ℝ) ^ (-k) • η))
    rwa [norm_iteratedFDeriv_zero] at h
  have ha : ∀ k, g k ≠ 0 → 1 / 2 ≤ ‖(2 : ℝ) ^ (-k) • η‖ ∧ ‖(2 : ℝ) ^ (-k) • η‖ ≤ 2 :=
    fun k hn => ((hρ k (k - K - n) (by omega)).support _ _ hn).2
  have hw : ‖Complex.ofReal ((2 : ℝ) ^ (-K - n))‖ₑ = ENNReal.ofReal (2 ^ (-K - n)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  change ∑' k, ‖Complex.ofReal ((2 : ℝ) ^ (-K - n)) * g k‖ₑ ≤ _
  simp only [eNorm_mul, hw, ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  have hn := annular_tsum_le hg 1 0 η (fun k hne => by
    simpa using ha k hne)
  simpa using hn

/-- Absolute shell summation of the entire separated remainder, with the low
frequency lying `K` or more dyadic steps below the high frequency. -/
theorem separated_error_trilinear (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℤ) (ρ : ℤ → ℤ → E2 → ℂ) (B : ℝ),
      (∀ k l, l ≤ k - K → DoubleAnnulus (ρ k l) B) →
      TriSymbol (separatedError K ρ) (2 ^ (1-K) * (7 * (2 ^ (m + 1 + (m + 1)) * B))) ∧
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm (separatedError K ρ) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal (C * B * 2 ^ (-K)) * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  obtain ⟨C, hC, h⟩ := doubleAnnulus_bound hm
  refine ⟨2 * C, by positivity, fun K ρ B hρ => ?_⟩
  have hc := fun n : ℕ => h (-K - n) 0 (fun k => ρ k (k - K - n)) B
    (fun k => hρ k (k - K - n) (by omega))
  have hg := trilinear_geometric K (fun n => (hc n).1) (fun n => (hc n).2)
  have he := funext (fun ξ => funext (fun η => separatedError_comm hρ ξ η))
  rw [he, show 2 * C * B * 2 ^ (-K) = 2 ^ (1-K) * (C * B) from by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one]
    ring]
  exact hg

end VacuumTransport
end
