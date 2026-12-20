module

public import VacuumTransport.HarmonicAnalysis.JointTranslation
public import VacuumTransport.HarmonicAnalysis.BonyCommutatorComplete

/-!
# Dyadic summation for joint trilinear multipliers

The two translated factors of a packet are separately majorized by radial kernels.
The vector-valued convolution theorem bounds the square functions of these
majorants. Cauchy–Schwarz and Hölder control the sum of *absolute values*
at any fixed gap. An independent finite overlap argument then passes this
estimate to the pairing with the actual infinite symbol.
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

/-- Cauchy–Schwarz in the dyadic index followed by spatial Hölder. The estimate
holds with the sum of the absolute values, with no dependence on the number of bands. -/
theorem dyadic_holder_three (S : Finset ℤ) {a b : ℤ → E → ℝ≥0∞} {g : E → ℝ≥0∞}
    (ha : ∀ k, Measurable (a k)) (hb : ∀ k, Measurable (b k)) (hg : Measurable g) :
    ∑ k ∈ S, (∫⁻ x, a k x * b k x * g x) ≤
      Lp' 3 (sqE S a) * Lp' 3 (sqE S b) * Lp' 3 g := by
  have h22 : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.2 ⟨one_lt_two, by norm_num⟩
  have hA := aemeasurable_sqE (S := S) fun k => (ha k).aemeasurable
  have hB := aemeasurable_sqE (S := S) fun k => (hb k).aemeasurable
  rw [← lintegral_finsetSum _ fun k _ =>
    (show Measurable fun x => a k x * b k x * g x from ((ha k).mul (hb k)).mul hg)]
  calc
    _ ≤ (∫⁻ x, sqE S a x * sqE S b x * g x) := lintegral_mono fun x => by
      simp only [← Finset.sum_mul]
      exact mul_le_mul_left (by
        simpa only [sqE, ENNReal.rpow_two] using
          ENNReal.inner_le_Lp_mul_Lq S (fun k => a k x) (fun k => b k x) h22) _
    _ = Lp' 1 (fun x => sqE S a x * sqE S b x * g x) := by simp [Lp']
    _ ≤ _ := (Lp'_holder (p₁ := 3 / 2) (p₂ := 3) (p₃ := 1) (by norm_num) (by norm_num)
      (by norm_num) (hA.mul hB) hg.aemeasurable).trans <|
      mul_le_mul_left (Lp'_holder (p₁ := 3) (p₂ := 3) (by norm_num) (by norm_num)
        (by norm_num) hA hB) _

lemma sqE_reindex (S : Finset ℤ) (a : ℤ → E → ℝ≥0∞) (n : ℤ) :
    sqE S (fun k => a (k + n)) = sqE (S.image (· + n)) a := by
  funext x
  rw [sqE, sqE, Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]

lemma Lp'_three (f : 𝓢(E, ℂ)) :
    Lp' 3 (fun x => ‖f x‖ₑ) = eLpNorm (⇑f) 3 volume := by
  simpa only [ENNReal.ofReal_ofNat] using
    (eLpNorm_eq_Lp' (p := 3) (by norm_num) f.continuous.aestronglyMeasurable).symm

/-- A smooth plateau on the unit annulus supplies a harmless outer cutoff for packets. -/
def packetCut (k : ℤ) : 𝓢(E, ℂ) := (isCS_dtilC.dil k).toS

def packetMajorant (f : 𝓢(E, ℂ)) (k : ℤ) : E → ℝ≥0∞ :=
  shellAverage k (smult (packetCut k) f)

lemma measurable_packetMajorant (f : 𝓢(E, ℂ)) (k : ℤ) : Measurable (packetMajorant f k) :=
  shellAverage_measurable _ _

/-- The majorants for the translated dyadic products admit a square-function bound
uniform under all integer shifts of the band indices. -/
theorem packetMajorant_L3 (hm : 1 ≤ m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (n : ℤ) (S : Finset ℤ) (f : 𝓢(E, ℂ)),
      Lp' 3 (sqE S fun k => packetMajorant f (k + n)) ≤ C * eLpNorm (⇑f) 3 volume := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  obtain ⟨K, hK, hsq⟩ := sq_Lp' hm isCS_dtilC (fun _ h => dtilC_support h) h3
  let V := vecConst m 3 (ENNReal.ofReal (1 * phiL1 m))
  refine ⟨V ^ (1 / 3 : ℝ) * K, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) (vecConst_ne_top h3 ENNReal.ofReal_ne_top)) hK, fun n S f => ?_⟩
  rw [sqE_reindex, mul_assoc]
  have h := hsq (S.image (· + n)) f
  rw [ENNReal.ofReal_ofNat] at h
  exact (vec_Lp' hm _ (by norm_num : (0 : ℝ) ≤ 1)
    (fun k => (smult (packetCut k) f).continuous.measurable.eNorm) h3).trans
      (mul_le_mul_right h _)

/-- Two annuli in a fixed relative position, with a possibly different joint profile for
every `k`. The sum of norms over **all** dyadic scales is bounded uniformly in both offsets.
This is the fixed-gap estimate of Lemma 17(1) and (2). -/
theorem dyadic_packet_sum (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r s : ℤ) (Φ : ℤ → E2 → ℂ) (B : ℝ),
      (∀ k, JointProfile (Φ k) (m + 1 + (m + 1)) B) → ∀ f₁ f₂ f₃ : 𝓢(E, ℂ),
      ∑' k : ℤ, ‖triForm (triPacket (Φ k) (packetCut (k+r)) (packetCut (k+s))
          (k+r) (k+s)) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal (C * B) * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  obtain ⟨V, hV, hLP⟩ := packetMajorant_L3 hm
  let A := jointDecay m (m + 1 + (m + 1))
  have hA : 0 ≤ A := jointDecay_nonneg _ _
  refine ⟨A * V.toReal * V.toReal, by positivity, fun r s Φ B hΦ f₁ f₂ f₃ => ?_⟩
  refine CompleteLattice.summable.tsum_le_of_sum_le fun S => ?_
  let a := fun k => packetMajorant f₁ (k+r)
  let b := fun k => packetMajorant f₂ (k+s)
  have hsum := dyadic_holder_three S (a := a) (b := b)
    (fun _ => measurable_packetMajorant _ _) (fun _ => measurable_packetMajorant _ _)
    f₃.continuous.measurable.eNorm
  rw [Lp'_three] at hsum
  calc
    _ ≤ ∑ k ∈ S, ENNReal.ofReal (A * B) * ∫⁻ x, a k x * b k x * ‖f₃ x‖ₑ :=
      Finset.sum_le_sum fun k _ => (hΦ k).packet_bound _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal (A * B) *
        ((V * eLpNorm (⇑f₁) 3 volume) * (V * eLpNorm (⇑f₂) 3 volume) *
          eLpNorm (⇑f₃) 3 volume) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (hsum.trans (by
        gcongr
        · exact hLP r S f₁
        · exact hLP s S f₂)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (by positivity : 0 ≤ A * V.toReal * V.toReal),
        ENNReal.ofReal_mul (by positivity : 0 ≤ A * V.toReal), ENNReal.ofReal_mul hA,
        ENNReal.ofReal_toReal hV]
      ring

/-- A symbol with a genuine Fourier pairing on all Schwartz triples. -/
structure TriSymbol (σ : E → E → ℂ) (A : ℝ) : Prop where
  meas : Measurable (fun p : E × E => σ p.1 p.2)
  bound : ∀ ξ η, ‖σ ξ η‖ ≤ A

lemma TriSymbol.nonneg {σ : E → E → ℂ} {A : ℝ} (h : TriSymbol σ A) : 0 ≤ A :=
  (norm_nonneg _).trans (h.bound 0 0)

lemma integrable_triDens (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    Integrable (triDens (⇑f₁) (⇑f₂) (⇑f₃)) := by
  have h := ((integrable_fourier_schwartz f₁).norm.mul_prod
    (integrable_fourier_schwartz f₂).norm).mul_const (∫ x, ‖f₃ x‖)
  exact h.mono' (continuous_triDens _ _ _).aestronglyMeasurable
    (Eventually.of_forall (norm_triDens_le f₁ f₂ f₃))

lemma TriSymbol.integrable {σ : E → E → ℂ} {A : ℝ} (h : TriSymbol σ A)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    Integrable fun p : E × E => σ p.1 p.2 * triDens f₁ f₂ f₃ p :=
  (integrable_triDens f₁ f₂ f₃).bdd_mul h.meas.aestronglyMeasurable
    (Eventually.of_forall fun p => h.bound p.1 p.2)

lemma TriSymbol.integrable_form {σ : E → E → ℂ} {A : ℝ} (h : TriSymbol σ A)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    Integrable fun p : E × E =>
      σ p.1 p.2 * 𝓕 (⇑f₁) p.1 * 𝓕 (⇑f₂) p.2 * 𝓕 (⇑f₃) (-(p.1 + p.2)) := by
  simpa only [triDens, mul_assoc] using h.integrable f₁ f₂ f₃

/-- Absolute majorization of a series of symbols justifies passing the sum through
the Fourier pairing, including for families with two independent countable indices. -/
theorem triForm_series {ι : Type*} [Countable ι] {σ : ι → E → E → ℂ}
    (hm : ∀ i, Measurable fun p : E × E => σ i p.1 p.2) {A : ℝ} (hA : 0 ≤ A)
    (hσ : ∀ ξ η, ∑' i, ‖σ i ξ η‖ₑ ≤ ENNReal.ofReal A) :
    TriSymbol (fun ξ η => ∑' i, σ i ξ η) A ∧
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), triForm (fun ξ η => ∑' i, σ i ξ η) f₁ f₂ f₃ =
        ∑' i, triForm (σ i) f₁ f₂ f₃ := by
  refine ⟨⟨Measurable.tsum hm, fun ξ η => ?_⟩, fun f₁ f₂ f₃ => ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff hA).1
    rw [ofReal_norm]
    exact eNorm_tsum_le_tsum_eNorm.trans (hσ ξ η)
  · let F := fun i (p : E × E) => σ i p.1 p.2 * triDens f₁ f₂ f₃ p
    have hF : ∀ i, Measurable (F i) :=
      fun i => (hm i).mul (continuous_triDens _ _ _).measurable
    have hfin : ∑' i, (∫⁻ p, ‖F i p‖ₑ) ≠ ⊤ := by
      rw [← lintegral_tsum (fun i => (hF i).eNorm.aemeasurable)]
      have hD : ∫⁻ p, ‖triDens (⇑f₁) (⇑f₂) (⇑f₃) p‖ₑ ≠ ⊤ :=
        (integrable_triDens f₁ f₂ f₃).hasFiniteIntegral.ne
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := A)) hD) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun p => ?_
      simp only [F, eNorm_mul, ENNReal.tsum_mul_right]
      exact mul_le_mul_left (hσ _ _) _
    simp_rw [triForm_eq, ← tsum_mul_right]
    exact integral_tsum (fun i => (hF i).aestronglyMeasurable) hfin

lemma triForm_const_mul (c : ℂ) (σ : E → E → ℂ) (f₁ f₂ f₃ : E → ℂ) :
    triForm (fun ξ η => c * σ ξ η) f₁ f₂ f₃ = c * triForm σ f₁ f₂ f₃ := by
  simp only [triForm_eq, mul_assoc, integral_const_mul]

/-- If `2^n ≤ ‖η‖ < 2^(n+1)` and the rescaling at `k + r` is in the
annulus of width `L`, then only the `2L+1` displayed bands can occur. -/
lemma annular_range {η : E} {n k r : ℤ} {L : ℕ} (hlo : (2 : ℝ) ^ n ≤ ‖η‖)
    (hhi : ‖η‖ < (2 : ℝ) ^ (n + 1))
    (ha : (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖(2 : ℝ) ^ (-(k+r)) • η‖ ∧
      ‖(2 : ℝ) ^ (-(k+r)) • η‖ ≤ (2 : ℝ) ^ (L : ℤ)) :
    k ∈ Finset.Icc (n - L - r) (n + L - r) := by
  rw [norm_zpow_smul] at ha
  have hp : 0 < (2 : ℝ) ^ (-(k+r)) := zpow_pos two_pos _
  have h₁ := (mul_le_mul_of_nonneg_left hlo hp.le).trans ha.2
  have h₂ := ha.1.trans_lt (mul_lt_mul_of_pos_left hhi hp)
  rw [← zpow_add₀ two_ne_zero, zpow_le_zpow_iff_right₀ one_lt_two] at h₁
  rw [← zpow_add₀ two_ne_zero, zpow_lt_zpow_iff_right₀ one_lt_two] at h₂
  rw [Finset.mem_Icc]
  omega

lemma annular_tsum_le {g : ℤ → ℂ} {A : ℝ} (hg : ∀ k, ‖g k‖ ≤ A) (L : ℕ) (r : ℤ) (η : E)
    (hs : ∀ k, g k ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖(2 : ℝ) ^ (-(k+r)) • η‖ ∧
      ‖(2 : ℝ) ^ (-(k+r)) • η‖ ≤ (2 : ℝ) ^ (L : ℤ)) :
    ∑' k, ‖g k‖ₑ ≤ ENNReal.ofReal (((2 * L + 1 : ℕ) : ℝ) * A) := by
  rcases eq_or_ne η 0 with rfl | hη
  · have h0 : ∀ k, g k = 0 := fun k => by
      by_contra h
      have h' := (hs k h).1
      rw [smul_zero, norm_zero] at h'
      exact (zpow_pos two_pos _).not_ge h'
    simp [h0]
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 hη) one_lt_two
  let I := Finset.Icc (n - L - r) (n + L - r)
  have hcard : I.card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have h0 : ∀ k ∉ I, ‖g k‖ₑ = 0 := fun k hk => by
    have hz : g k = 0 := by
      by_contra h
      exact hk (annular_range hn₁ hn₂ (hs k h))
    rw [hz, eNorm_zero]
  rw [tsum_eq_sum h0]
  calc
    _ ≤ ∑ _k ∈ I, ENNReal.ofReal A := Finset.sum_le_sum fun k _ => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg k)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]

/-- Absolute convergence on the Fourier plane for a symbol annular in its second
variable. Finite overlap suffices here even when the first variable is low-pass. -/
theorem annular_symbol_series {σ : ℤ → E → E → ℂ} {A : ℝ}
    (hσ : ∀ k, TriSymbol (σ k) A) (L : ℕ) (r : ℤ)
    (hs : ∀ k ξ η, σ k ξ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖(2 : ℝ) ^ (-(k+r)) • η‖ ∧
      ‖(2 : ℝ) ^ (-(k+r)) • η‖ ≤ (2 : ℝ) ^ (L : ℤ)) :
    TriSymbol (fun ξ η => ∑' k : ℤ, σ k ξ η) (((2 * L + 1 : ℕ) : ℝ) * A) ∧
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ), triForm (fun ξ η => ∑' k : ℤ, σ k ξ η) f₁ f₂ f₃ =
        ∑' k, triForm (σ k) f₁ f₂ f₃ := by
  have hA := (hσ 0).nonneg
  refine triForm_series (fun k => (hσ k).meas) (by positivity) (fun ξ η => ?_)
  exact annular_tsum_le (fun k => (hσ k).bound ξ η) L r η (fun k => hs k ξ η)

/-- Profiles of comparable bands and separated errors live on a product of two
annuli. A fixed extra dilation puts their joint support inside the ball of radius two. -/
structure JointBandProfile (Φ : E2 → ℂ) (B : ℝ) : Prop extends
    JointProfile Φ (m + 1 + (m + 1)) B where
  annular : ∀ u v, Φ (jn u v) ≠ 0 → (1 / 8 ≤ ‖u‖ ∧ ‖u‖ ≤ 8) ∧
    (1 / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 8)

/-- Dyadic sum at one fixed gap. -/
def jointBandSym (r s : ℤ) (Φ : ℤ → E2 → ℂ) (ξ η : E) : ℂ :=
  ∑' k : ℤ, Φ k (jn ((2 : ℝ) ^ (-(k+r)) • ξ) ((2 : ℝ) ^ (-(k+s)) • η))

lemma JointBandProfile.padded {Φ : E2 → ℂ} {B : ℝ} (hΦ : JointBandProfile Φ B)
    (k l : ℤ) (ξ η : E) :
    Φ (jn ((2 : ℝ) ^ (-k) • ξ) ((2 : ℝ) ^ (-l) • η)) =
      triPacket Φ (packetCut k) (packetCut l) k l ξ η := by
  unfold triPacket
  by_cases h : Φ (jn ((2 : ℝ) ^ (-k) • ξ) ((2 : ℝ) ^ (-l) • η)) = 0
  · simp only [h, zero_mul]
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hΦ.annular _ _ h
  simp only [packetCut, IsCS.toS_apply, dtilC_eq_one h₁ h₂, dtilC_eq_one h₃ h₄, mul_one]

/-- Lemma 17, fixed-gap synthesis. The same constant works for *every* gap
and for all sequences of normalized joint profiles in the indicated bounded set. -/
theorem jointBand_bound (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r s : ℤ) (Φ : ℤ → E2 → ℂ) (B : ℝ),
      (∀ k, JointBandProfile (Φ k) B) →
      TriSymbol (jointBandSym r s Φ) (7 * B) ∧ ∀ f₁ f₂ f₃ : 𝓢(E, ℂ),
      ‖triForm (jointBandSym r s Φ) f₁ f₂ f₃‖ₑ ≤
        ENNReal.ofReal (C * B) * eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume *
          eLpNorm (⇑f₃) 3 volume := by
  obtain ⟨C, hC, h⟩ := dyadic_packet_sum hm
  refine ⟨C, hC, fun r s Φ B hΦ => ?_⟩
  let σ := fun (k : ℤ) (ξ η : E) =>
    Φ k (jn ((2 : ℝ) ^ (-(k+r)) • ξ) ((2 : ℝ) ^ (-(k+s)) • η))
  have hσ : ∀ k, TriSymbol (σ k) B := fun k => by
    refine ⟨?_, fun _ _ => (hΦ k).norm_le _⟩
    exact ((hΦ k).smooth.continuous.comp (continuous_jn.comp
      (by fun_prop : Continuous fun p : E × E =>
        ((2 : ℝ) ^ (-(k+r)) • p.1, (2 : ℝ) ^ (-(k+s)) • p.2)))).measurable
  obtain ⟨ht, he⟩ := annular_symbol_series hσ 3 s (fun k ξ η hne => by
    have h₁ := ((hΦ k).annular _ _ hne).2
    simpa only [show (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) = 1 / 8 by norm_num,
      show (2 : ℝ) ^ ((3 : ℕ) : ℤ) = 8 by norm_num] using h₁)
  refine ⟨by norm_num at ht; exact ht, fun f₁ f₂ f₃ => ?_⟩
  rw [show jointBandSym r s Φ = fun ξ η => ∑' k, σ k ξ η from rfl, he]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have hp : ∀ k, σ k = triPacket (Φ k) (packetCut (k+r)) (packetCut (k+s)) (k+r) (k+s) :=
    fun k => funext fun ξ => funext fun η => (hΦ k).padded _ _ ξ η
  simp_rw [hp]
  exact h r s Φ B (fun k => (hΦ k).toJointProfile) f₁ f₂ f₃

end VacuumTransport
end
