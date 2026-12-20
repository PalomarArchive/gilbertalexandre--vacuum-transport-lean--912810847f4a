module

public import VacuumTransport.HarmonicAnalysis.FiniteFourier
public import VacuumTransport.HarmonicAnalysis.CaplocTrilinear
public import VacuumTransport.HarmonicAnalysis.SquareVecComplete

/-!
# Joint Fourier profiles and two independently scaled shifts

For the comparable and separated-error estimates of Lemma 17, a continuous
Fourier expansion on the rescaled box is convenient. With `2m + 2` derivatives
the joint coefficient has a product majorant. Each translation can then be
integrated against its own scale of the same radial kernel, before summing in
the common band index.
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

/-- Projecting either block of a joint frequency recovers the corresponding frequency. -/
theorem pr₁_jn (x y : E) : pr₁ (jn x y) = x := by
  ext i
  simp only [pr₁, jn, WithLp.ofLp_toLp, Fin.append_left]

theorem pr₂_jn (x y : E) : pr₂ (jn x y) = y := by
  ext i
  simp only [pr₂, jn, WithLp.ofLp_toLp, Fin.append_right]

theorem jn_pr (x : E2) : jn (pr₁ x) (pr₂ x) = x := by
  ext i
  simp only [pr₁, pr₂, jn, WithLp.ofLp_toLp, Fin.append_castAdd_natAdd]

/-- Orthonormal splitting of `ℝ^(m+m)`. -/
def splitJoint : E2 ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
  let e : E2 ≃ₗ[ℝ] WithLp 2 (E × E) :=
    { toFun := fun x => WithLp.toLp 2 (pr₁ x, pr₂ x)
      invFun := fun x => jn x.ofLp.1 x.ofLp.2
      left_inv := fun x => jn_pr x
      right_inv := fun x => by simp only [pr₁_jn, pr₂_jn, Prod.mk.eta, WithLp.toLp_ofLp]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.isometryOfInner (fun x y => by
      rw [WithLp.prod_inner_apply]
      exact (inner_jn x (pr₁ y) (pr₂ y)).symm.trans (congrArg _ (jn_pr y)))

theorem continuous_jn : Continuous fun p : E × E => jn p.1 p.2 :=
  (splitJoint (m := m)).symm.continuous.comp (WithLp.prod_continuous_toLp 2 E E)

theorem jn_measurePreserving : MeasurePreserving (fun p : E × E => jn p.1 p.2) :=
  (splitJoint (m := m)).symm.measurePreserving.comp (WithLp.volume_preserving_toLp E E)

theorem jn_measurableEmbedding : MeasurableEmbedding (fun p : E × E => jn p.1 p.2) :=
  ((splitJoint (m := m)).symm.toMeasurableEquiv.measurableEmbedding).comp
    (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding

lemma pr₁_norm_le (x : E2) : ‖pr₁ x‖ ≤ ‖x‖ :=
  (norm_le_norm_jn_left (pr₁ x) (pr₂ x)).trans_eq (congrArg norm (jn_pr x))

lemma pr₂_norm_le (x : E2) : ‖pr₂ x‖ ≤ ‖x‖ :=
  (norm_le_norm_jn_right (pr₁ x) (pr₂ x)).trans_eq (congrArg norm (jn_pr x))

/-- Joint Fourier coefficient bound against a prescribed derivative budget. -/
def jointDecay (m n : ℕ) : ℝ := Sharp.pointwiseConst (m + m) n 2

lemma jointDecay_nonneg (m n : ℕ) : 0 ≤ jointDecay m n := Sharp.pointwiseConst_nonneg _ _ _

/-- A finitely differentiable compact profile in the two rescaled variables.
Its order exceeds the joint dimension so that its transform is integrable. -/
structure JointProfile (Φ : E2 → ℂ) (N : ℕ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ N Φ
  support : Function.support Φ ⊆ closedBall 0 2
  bound : ∀ b ≤ N, ∀ v, ‖iteratedFDeriv ℝ b Φ v‖ ≤ B
  order : m + m < N

namespace JointProfile

variable {Φ : EuclideanSpace ℝ (Fin (m + m)) → ℂ} {N : ℕ} {B : ℝ} (hΦ : JointProfile Φ N B)
include hΦ

lemma profile : Sharp.Profile Φ N 2 B := ⟨hΦ.smooth,hΦ.support,hΦ.bound⟩

lemma norm_le (z : E2) : ‖Φ z‖ ≤ B := hΦ.profile.norm_le z

lemma nonneg : 0 ≤ B := hΦ.profile.nonneg

lemma decay (x : E2) : (1 + ‖x‖) ^ N * ‖𝓕⁻ Φ x‖ ≤ jointDecay m N * B :=
  hΦ.profile.pointwise_decay (by norm_num) x

lemma int : Integrable (𝓕⁻ Φ) := hΦ.profile.kernel_integrable_of_pointwise (by norm_num) hΦ.order

lemma cts : Continuous (𝓕⁻ Φ) := Sharp.inverse_continuous hΦ.profile.integrable

lemma inversion (z : E2) : Φ z = ∫ x, (𝐞 (-⟪x, z⟫) : ℂ) * 𝓕⁻ Φ x := by
  have ht : Integrable (𝓕 Φ) := by
    have he : 𝓕 Φ = fun x => 𝓕⁻ Φ (-x) := by
      funext x
      rw [Real.fourierInv_eq_fourier_neg,neg_neg]
    rw [he]
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hΦ.int
  have h := hΦ.profile.integrable.fourier_fourierInv_eq ht (v := z) hΦ.smooth.continuous.continuousAt
  rw [← h,Real.fourier_eq]
  exact integral_congr_ae (Eventually.of_forall fun x => Circle.smul_def _ _)

end JointProfile

/-- The product majorant gives one integrable radial kernel in each spatial variable. -/
def shellKernel (x : E) : ℝ≥0∞ := ENNReal.ofReal (((1 + ‖x‖) ^ (m + 1))⁻¹)

lemma shellKernel_measurable : Measurable (shellKernel (m := m)) := by
  unfold shellKernel
  fun_prop

/-- `2m + 2` integrations by parts suffice for two independent radial majorants. -/
lemma JointProfile.product_decay {Φ : E2 → ℂ} {B : ℝ}
    (hΦ : JointProfile Φ (m + 1 + (m + 1)) B) (u v : E) :
    ‖𝓕⁻ Φ (jn u v)‖ₑ ≤ ENNReal.ofReal (jointDecay m (m + 1 + (m + 1)) * B) *
      shellKernel u * shellKernel v := by
  have hC := mul_nonneg (jointDecay_nonneg m (m + 1 + (m + 1))) hΦ.nonneg
  have h := hΦ.decay (jn u v)
  rw [pow_add] at h
  have h1 : 0 < (1 + ‖u‖) ^ (m + 1) := by positivity
  have h2 : 0 < (1 + ‖v‖) ^ (m + 1) := by positivity
  rw [← ofReal_norm, shellKernel, shellKernel, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (mul_nonneg hC (inv_nonneg.mpr h1.le))]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ h2, le_div_iff₀ h1]
  refine le_trans ?_ h
  rw [mul_assoc ‖𝓕⁻ Φ (jn u v)‖, mul_comm ((1 + ‖v‖) ^ (m + 1)), mul_comm ‖𝓕⁻ Φ (jn u v)‖]
  gcongr
  · exact norm_le_norm_jn_left u v
  · exact norm_le_norm_jn_right u v

/-- A dyadically scaled Fourier shift averaged against the unscaled radial kernel
is convolution with the dyadic majorant. -/
lemma shellKernel_shift (k : ℤ) (g : E → ℝ≥0∞) (x : E) :
    (∫⁻ u, shellKernel u * g (x - (2 : ℝ) ^ (-k) • u)) =
      convMaj volume (fun z => ENNReal.ofReal (phiRad m 1 k ‖z‖)) g x := by
  have h2 : 0 < (2 : ℝ) ^ k := zpow_pos two_pos _
  let G := fun y : E => shellKernel ((2 : ℝ) ^ k • y) * g (x - y)
  have hG : ∀ u : E, shellKernel u * g (x - (2 : ℝ) ^ (-k) • u) =
      G ((2 : ℝ) ^ (-k) • u) := fun u => by
    simp only [G, smul_smul, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_smul]
  simp_rw [hG]
  rw [lintegral_comp_smul_euclidean (by positivity : (2 : ℝ) ^ (-k) ≠ 0) G,
    abs_of_pos (by positivity), zpow_neg, inv_pow, inv_inv, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, ← lintegral_sub_left_eq_self _ x]
  refine lintegral_congr fun y => ?_
  simp only [G, shellKernel, sub_sub_cancel, norm_zpow_smul, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg h2.le _), phiRad, one_mul, div_eq_mul_inv]


/-- Packet in two bands. Outer cutoffs are retained so their square functions can
be used after integrating in the Fourier parameter of the joint profile. -/
def triPacket (Φ : E2 → ℂ) (a b : E → ℂ) (k l : ℤ) (ξ η : E) : ℂ :=
  Φ (jn ((2 : ℝ) ^ (-k) • ξ) ((2 : ℝ) ^ (-l) • η)) * a ξ * b η

lemma JointProfile.packet_rep {Φ : E2 → ℂ} {N : ℕ} {B : ℝ} (hΦ : JointProfile Φ N B)
    (a b : E → ℂ) (k l : ℤ) (ξ η : E) :
    triPacket Φ a b k l ξ η = ∫ y : E × E, 𝓕⁻ Φ (jn y.1 y.2) *
      modSym a b ((2 : ℝ) ^ (-k) • y.1) ((2 : ℝ) ^ (-l) • y.2) ξ η := by
  rw [triPacket, hΦ.inversion, ← jn_measurePreserving.integral_comp jn_measurableEmbedding,
    ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [inner_jn, pr₁_jn, pr₂_jn, real_inner_smul_right, modSym, real_inner_smul_left,
    neg_add, ← fourierChar_mul]
  ring

lemma triForm_modSym (a b f₁ f₂ f₃ : 𝓢(E, ℂ)) (u v : E) :
    triForm (modSym a b u v) f₁ f₂ f₃ =
      ∫ x, smult a f₁ (x - u) * smult b f₂ (x - v) * f₃ x := by
  have he : Continuous fun t : ℝ => (𝐞 t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  have hb : ∀ (χ : 𝓢(E, ℂ)) (y ξ : E),
      ‖(𝐞 (-⟪y, ξ⟫) : ℂ) * χ ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 χ := fun χ y ξ => by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact SchwartzMap.norm_le_seminorm ℝ χ ξ
  have hc : ∀ (χ : 𝓢(E, ℂ)) (y : E), Continuous fun ξ : E => (𝐞 (-⟪y, ξ⟫) : ℂ) * χ ξ :=
    fun χ y => by fun_prop
  unfold modSym
  rw [triForm_prod (hc a u) (hc b v) (hb a u) (hb b v)]
  simp_rw [symbolOp_modulate, smult_eq_symbolOp]

lemma JointProfile.packet_form {Φ : E2 → ℂ} {N : ℕ} {B : ℝ} (hΦ : JointProfile Φ N B)
    (a b f₁ f₂ f₃ : 𝓢(E, ℂ)) (k l : ℤ) :
    triForm (triPacket Φ a b k l) f₁ f₂ f₃ =
      ∫ y : E × E, 𝓕⁻ Φ (jn y.1 y.2) * ∫ x,
        smult a f₁ (x - (2 : ℝ) ^ (-k) • y.1) *
        smult b f₂ (x - (2 : ℝ) ^ (-l) • y.2) * f₃ x := by
  let Y := fun j : ℤ => fun u : E => (2 : ℝ) ^ (-j) • u
  let H := fun y : E × E => 𝓕⁻ Φ (jn y.1 y.2)
  let S := fun y : E × E => modSym a b (Y k y.1) (Y l y.2)
  have hH : Integrable H := (jn_measurePreserving.integrable_comp hΦ.int.1).2 hΦ.int
  have hG := integrable_superposition hH
    (by fun_prop : Measurable fun y : E × E => (2 : ℝ) ^ (-k) • y.1)
    (by fun_prop : Measurable fun y : E × E => (2 : ℝ) ^ (-l) • y.2)
    a b f₁ f₂ f₃
  have he : triForm (triPacket Φ a b k l) f₁ f₂ f₃ =
      ∫ ξ : E × E, ∫ y, H y * (S y ξ.1 ξ.2 * triDens f₁ f₂ f₃ ξ) := by
    rw [triForm_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [hΦ.packet_rep, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      mul_assoc (H y) (S y ξ.1 ξ.2) (triDens f₁ f₂ f₃ ξ))
  rw [he, integral_integral_swap (f := fun ξ y => H y * (S y ξ.1 ξ.2 * triDens f₁ f₂ f₃ ξ)) hG]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul, ← triForm_eq, show S y = modSym a b (Y k y.1) (Y l y.2) from rfl,
    triForm_modSym]

/-- The radial majorant at one dyadic scale. -/
def shellAverage (k : ℤ) (g : E → ℂ) (x : E) : ℝ≥0∞ :=
  convMaj volume (fun z => ENNReal.ofReal (phiRad m 1 k ‖z‖)) (fun y => ‖g y‖ₑ) x

lemma shellAverage_measurable (k : ℤ) (g : 𝓢(E, ℂ)) : Measurable (shellAverage k g) :=
  measurable_convMaj volume (ENNReal.measurable_ofReal.comp
    ((measurable_phiRad 1 k).comp measurable_norm)) g.continuous.measurable.eNorm

private def shellTranslate (k : ℤ) (g : 𝓢(E, ℂ)) (x y : E) : ℝ≥0∞ :=
  shellKernel y * ‖g (x - (2 : ℝ) ^ (-k) • y)‖ₑ

private lemma measurable_shellTranslate (k : ℤ) (g : 𝓢(E, ℂ)) :
    Measurable (fun p : E × E => shellTranslate k g p.1 p.2) :=
  (shellKernel_measurable.comp measurable_snd).mul
    (g.continuous.comp (by fun_prop : Continuous fun p : E × E =>
      p.1 - (2 : ℝ) ^ (-k) • p.2)).measurable.eNorm

private lemma shellTranslate_prod (k l : ℤ) (g h w : 𝓢(E, ℂ)) (x : E) :
    (∫⁻ y : E × E, shellTranslate k g x y.1 * shellTranslate l h x y.2 * ‖w x‖ₑ) =
      shellAverage k g x * shellAverage l h x * ‖w x‖ₑ := by
  rw [lintegral_mul_const' _ _ eNorm_ne_top]
  have hm : ∀ (j : ℤ) (f : 𝓢(E, ℂ)), Measurable (shellTranslate j f x) :=
    fun j f => shellKernel_measurable.mul (f.continuous.comp
      (by fun_prop : Continuous fun y : E => x - (2 : ℝ) ^ (-j) • y)).measurable.eNorm
  rw [Measure.volume_eq_prod, lintegral_prod_mul (hm k g).aemeasurable (hm l h).aemeasurable]
  exact congrArg (fun a => a * ‖w x‖ₑ) (congrArg₂ (· * ·)
    (shellKernel_shift k (fun y => ‖g y‖ₑ) x) (shellKernel_shift l (fun y => ‖h y‖ₑ) x))

/-- A single joint profile against two arbitrary band projectors admits a bound with
two independent radial convolutions. Integrating over the Fourier parameter *before*
summing the bands avoids a polynomial translation loss on each input. -/
theorem JointProfile.packet_bound {Φ : E2 → ℂ} {B : ℝ}
    (hΦ : JointProfile Φ (m + 1 + (m + 1)) B) (a b f₁ f₂ f₃ : 𝓢(E, ℂ)) (k l : ℤ) :
    ‖triForm (triPacket Φ a b k l) f₁ f₂ f₃‖ₑ ≤
      ENNReal.ofReal (jointDecay m (m + 1 + (m + 1)) * B) *
        ∫⁻ x, shellAverage k (smult a f₁) x * shellAverage l (smult b f₂) x * ‖f₃ x‖ₑ := by
  let g := smult a f₁
  let h := smult b f₂
  let C := ENNReal.ofReal (jointDecay m (m + 1 + (m + 1)) * B)
  let H := fun (y : E × E) (x : E) =>
    shellTranslate k g x y.1 * shellTranslate l h x y.2 * ‖f₃ x‖ₑ
  have hH : Measurable (Function.uncurry H) :=
    (((measurable_shellTranslate k g).comp (measurable_snd.prodMk (measurable_fst.comp
      measurable_fst))).mul ((measurable_shellTranslate l h).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul
      (f₃.continuous.measurable.eNorm.comp measurable_snd)
  rw [hΦ.packet_form]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ (∫⁻ y : E × E, C * ∫⁻ x, H y x) := by
      refine lintegral_mono fun y => ?_
      simp only [eNorm_mul]
      refine (mul_le_mul (hΦ.product_decay y.1 y.2)
        (eNorm_integral_le_lintegral_eNorm _) bot_le bot_le).trans ?_
      rw [← lintegral_const_mul' _ _ (by
        unfold shellKernel
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      simp only [H, shellTranslate, g, h, eNorm_mul]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hH.aemeasurable]
      congr 1
      exact lintegral_congr (shellTranslate_prod k l g h f₃)

end VacuumTransport
end
