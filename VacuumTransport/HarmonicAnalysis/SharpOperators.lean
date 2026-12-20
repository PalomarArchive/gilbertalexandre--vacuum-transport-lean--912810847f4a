module

public import VacuumTransport.HarmonicAnalysis.SharpHormander

/-!
# Hörmander bounds for finite families of profiles
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {N : ℕ} {R B : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

/-- The inverse transform of a reflected translate is a phase times the
ordinary transform. -/
lemma inverse_reflection (K : E → ℂ) (x ξ : E) :
    𝓕⁻ (fun z => K (x-z)) ξ = (𝐞 ⟪ξ,x⟫ : ℂ) * 𝓕 K ξ := by
  rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_const_mul,
    ← integral_sub_left_eq_self (fun y => 𝐞 ⟪y,ξ⟫ • K (x-y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [sub_sub_cancel, inner_sub_left, real_inner_comm ξ x, sub_eq_add_neg,
    AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, Circle.coe_mul]
  simp only [smul_eq_mul, mul_assoc]

/-- This identity uses integrable inputs on opposite sides of the Fourier
transform, so the physical input is allowed to have a low-frequency tail. -/
lemma convolution_inverse {K g : E → ℂ} (hK : Integrable K) (hg : Integrable g) :
    kconv K (𝓕⁻ g) = 𝓕⁻ (fun ξ => 𝓕 K ξ * g ξ) := by
  funext x
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext u v
    exact congrArg Neg.neg (real_inner_comm u v)
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
    Real.continuous_fourierChar (show Continuous (fun p : E × E => -⟪p.1,p.2⟫) by fun_prop)
    hg (hK.comp_sub_left x)
  rw [hflip] at he
  change (∫ y, 𝓕⁻ g y * K (x-y)) = _
  refine he.trans ?_
  change (∫ ξ, g ξ * 𝓕⁻ (fun z => K (x-z)) ξ) = _
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inverse_reflection, Circle.smul_def]
  simp only [smul_eq_mul]
  ring

lemma kernel_schwartz_two {K σ : E → ℂ} (hK : Integrable K) (hσ : 𝓕 K = σ)
    (hm : Continuous σ) (hb : ∀ ξ, ‖σ ξ‖ ≤ B) (g : 𝓢(E, ℂ)) :
    eLpNorm (kconv K g) 2 volume ≤ ENNReal.ofReal B * eLpNorm g 2 volume := by
  let G : 𝓢(E, ℂ) := 𝓕 g
  have hi : 𝓕⁻ (⇑G) = ⇑g := by
    rw [← SchwartzMap.fourierInv_coe, show G = 𝓕 g from rfl, FourierTransform.fourierInv_fourier_eq]
  have hc : Continuous fun ξ => σ ξ * G ξ := hm.mul G.continuous
  have hf : Integrable (fun ξ => σ ξ * G ξ) :=
    G.integrable.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hL : eLpNorm (fun ξ => σ ξ * G ξ) 2 volume ≤
      ENNReal.ofReal B * eLpNorm G 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hc.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_) _
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))
  have h2 : MemLp (fun ξ => σ ξ * G ξ) 2 volume :=
    hL.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (G.memLp 2 volume).eLpNorm_lt_top)
  conv_lhs => rw [← hi, convolution_inverse hK G.integrable, hσ, inverse_l2 hf h2]
  exact hL.trans_eq (congrArg (ENNReal.ofReal B * ·) (eLpNorm_fourier_two g))

/-- Density upgrade for integrable kernels with no Schwartz assumption on
the kernel itself. The error is controlled by Young's inequality. -/
theorem kernel_lp_of_schwartz {K : E → ℂ} (hK : Integrable K)
    {p : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hs : ∀ g : 𝓢(E, ℂ), eLpNorm (kconv K g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume)
    {g : E → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm (kconv K g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  let A := (eLpNorm K 1 volume).toReal
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have ha' : eLpNorm K 1 volume = ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top).symm
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  let δ : ℝ := ε / (B + A + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v,hv,hc,he⟩ := hg.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp' hδ
  let s := hv.toSchwartzMap hc
  have hsv : (⇑s : E → ℂ) = v := rfl
  rw [← hsv] at he
  have hsplit : kconv K g =ᵐ[volume] kconv K s + kconv K (g - ⇑s) := by
    have hms := s.memLp (ENNReal.ofReal p) volume
    filter_upwards [convGood_of_memLp hK hp hms, convGood_of_memLp hK hp (hg.sub hms)]
      with x hx hy
    have hz := hx.add_distrib hy
    rw [add_sub_cancel] at hz
    exact hz
  have hgs : eLpNorm s (ENNReal.ofReal p) volume ≤
      eLpNorm g (ENNReal.ofReal p) volume + ENNReal.ofReal δ := by
    conv_lhs => rw [show (⇑s : E → ℂ) = g - (g - ⇑s) by abel]
    exact (eLpNorm_sub_le hp').trans (add_le_add le_rfl he)
  rw [eLpNorm_congr_ae hsplit]
  refine (eLpNorm_add_le hp').trans ?_
  have hs' := (hs s).trans (mul_le_mul_right hgs _)
  have hu := (eLpNorm_kconv_le hK (hg.sub (s.memLp _ volume)).aestronglyMeasurable hp').trans
    (mul_le_mul_right he _)
  refine (add_le_add hs' hu).trans ?_
  rw [ha', mul_add, add_assoc, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
  change (B + A) * ((ε : ℝ) / (B + A + 1)) ≤ ε
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

def multiplier (p : ℤ → E → ℂ) (F : Finset ℤ) (c : ℤ → ℂ) (ξ : E) :=
  ∑ j ∈ F, c j * p j ((2 : ℝ) ^ (-j) • ξ)

lemma inverse_dilated (f : E → ℂ) (j : ℤ) :
    𝓕⁻ (fun ξ => f ((2 : ℝ) ^ (-j) • ξ)) = dilation ((2 : ℝ)^j) (𝓕⁻ f) := by
  funext x
  have hp : 0 < (2 : ℝ) ^ (-j) := by positivity
  rw [fourierInv_comp_smul f hp.ne', dilation, abs_of_pos hp, zpow_neg, inv_pow,
    inv_inv, inv_inv]

variable {p : ℤ → EuclideanSpace ℝ (Fin m) → ℂ}

lemma multiplier_continuous (hp : ∀ j, Profile (p j) N R B) (F : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (multiplier p F c) := by
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  exact (hp j).smooth.continuous.comp (by fun_prop)

lemma multiplier_integrable (hp : ∀ j, Profile (p j) N R B) (F : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (multiplier p F c) :=
  integrable_finsetSum _ fun j _ =>
    ((hp j).integrable.comp_smul (zpow_ne_zero (-j) two_ne_zero)).const_mul _

lemma kernel_integrable (hm : 1 ≤ m) (hN : m < 2 * N) (hp : ∀ j, Profile (p j) N R B)
    (F : Finset ℤ) (c : ℤ → ℂ) :
    Integrable (kernel p F c) :=
  integrable_finsetSum _ fun j _ =>
    ((((hp j).kernel_integrable hm hN).comp_smul
      (zpow_ne_zero j two_ne_zero)).smul (((2 : ℝ) ^ j) ^ m)).const_mul _

lemma kernel_eq [NeZero m] (hp : ∀ j, Profile (p j) N R B) (F : Finset ℤ) (c : ℤ → ℂ) :
    kernel p F c = 𝓕⁻ (multiplier p F c) := by
  funext x
  unfold multiplier kernel
  rw [fourierInv_finsetSum F (fun j ξ => c j * p j ((2 : ℝ)^(-j) • ξ)) (fun j _ => ((hp j).integrable.comp_smul
    (zpow_ne_zero (-j) two_ne_zero)).const_mul (c j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierInv_const_smul (c j) (fun ξ => p j ((2 : ℝ) ^ (-j) • ξ)), inverse_dilated]

lemma kernel_fourier (hm : 1 ≤ m) (hN : m < 2 * N) (hp : ∀ j, Profile (p j) N R B)
    (F : Finset ℤ) (c : ℤ → ℂ) :
    𝓕 (kernel p F c) = multiplier p F c := by
  let : NeZero m := ⟨by omega⟩
  rw [kernel_eq hp]
  apply (multiplier_continuous hp F c).fourier_fourierInv_eq (multiplier_integrable hp F c)
  have hi := (kernel_integrable hm hN hp F c).comp_neg
  simpa only [kernel_eq hp, Real.fourierInv_eq_fourier_neg, neg_neg] using hi

def operatorConst (m N : ℕ) (R M q : ℝ) :=
  max 1 (czLpConst m M (hormanderConst m N R) q)

lemma operatorConst_pos (m N : ℕ) (R M q : ℝ) : 0 < operatorConst m N R M q :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The Calderón–Zygmund operator norm of an arbitrary weighted finite family
of annular profiles, with a separate overlap estimate on its multiplier. -/
theorem kernel_Lp (hm : 1 ≤ m) (hN : m < 2 * N) (hp : ∀ j, Profile (p j) N R B)
    (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) {M : ℝ} (hM : 0 < M)
    (hs : ∀ ξ, ‖multiplier p F c ξ‖ ≤ B * M)
    {q : ℝ} (hq : 1 < q) {g : E → ℂ} (hg : MemLp g (ENNReal.ofReal q) volume) :
    eLpNorm (kconv (kernel p F c) g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (operatorConst m N R M q * B) * eLpNorm g (ENNReal.ofReal q) volume := by
  have hki := kernel_integrable hm hN hp F c
  rcases (hp 0).nonneg.eq_or_lt with hB | hB
  · have he : p = 0 := by
      funext j ξ
      exact norm_le_zero_iff.mp (hB ▸ (hp j).norm_le ξ)
    have h0 : kconv (kernel p F c) g = 0 := by
      funext x
      simp [he, kernel, dilation, kconv_apply, Real.fourierInv_eq]
    rw [h0, eLpNorm_zero]
    exact zero_le
  have h2 : ∀ h, MemLp h 2 volume → eLpNorm (kconv (kernel p F c) h) 2 volume ≤
      ENNReal.ofReal (B * M) * eLpNorm h 2 volume := by
    intro h hh
    have ht : ∀ v : 𝓢(E,ℂ), eLpNorm (kconv (kernel p F c) v) (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal (B * M) * eLpNorm v (ENNReal.ofReal 2) volume := by
      intro v
      rw [ENNReal.ofReal_ofNat]
      exact kernel_schwartz_two hki (kernel_fourier hm hN hp F c)
        (multiplier_continuous hp F c) hs v
    simpa only [ENNReal.ofReal_ofNat] using
      kernel_lp_of_schwartz hki one_le_two (mul_pos hB hM).le ht
        (g := h) (by rwa [ENNReal.ofReal_ofNat])
  have hH := hormander hm hN hp F c hc
  rw [mul_comm _ B] at hH
  have hHC := hormanderConst_nonneg m N R
  have h := calderon_zygmund_Lp_bound hm hki (mul_pos hB hM)
    (mul_nonneg hB.le hHC) h2 hH hq hg
  rw [czLpConst_mul hB hM hHC hq, mul_comm B] at h
  exact h.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le)) _)

theorem multiplier_inverse_Lp (hm : 1 ≤ m) (hN : m < 2 * N)
    (hp : ∀ j, Profile (p j) N R B)
    (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) {M : ℝ} (hM : 0 < M)
    (hs : ∀ ξ, ‖multiplier p F c ξ‖ ≤ B * M)
    {q : ℝ} (hq : 1 < q) {g : E → ℂ} (hg : Integrable g)
    (hL : MemLp (𝓕⁻ g) (ENNReal.ofReal q) volume) :
    eLpNorm (𝓕⁻ (fun ξ => multiplier p F c ξ * g ξ)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (operatorConst m N R M q * B) * eLpNorm (𝓕⁻ g) (ENNReal.ofReal q)
        volume := by
  have h := kernel_Lp hm hN hp F c hc hM hs hq hL
  rwa [convolution_inverse (kernel_integrable hm hN hp F c) hg,
    kernel_fourier hm hN hp F c] at h

end VacuumTransport.Sharp
