module

public import VacuumTransport.Microlocal.GaugeFreeStress
public import VacuumTransport.HarmonicAnalysis.FiniteFourier

/-!
# Spatial Fourier representation of order-zero symbols

Only spatial derivatives through order m+1 are used. The frequency
variable can be an arbitrary continuous parameter. The classical
principal symbol will enter through uniform convergence along rays.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


/-- Symbols continuous in both variables with compact spatial support
and a uniform finite bound on the spatial derivatives. -/
structure SpatialSymbol (n : ℕ) where
  val : Rm n → Rm n → ℂ
  cont : Continuous (Function.uncurry val)
  R : ℝ
  B : ℝ
  radius : 0 < R
  space : ∀ ξ, Sharp.Profile (fun x => val x ξ) (n+1) R B

namespace SpatialSymbol

variable (a : SpatialSymbol m)

/-- Inverse Fourier transform in the spatial variable. -/
def coeff (t ξ : E) : ℂ := 𝓕⁻ (fun x => a.val x ξ) t

def majorant (t : E) : ℝ :=
  Sharp.pointwiseConst m (m+1) a.R * a.B * (1+‖t‖) ^ (-((m+1:ℕ) : ℝ))

lemma nonneg : 0 ≤ a.B := (a.space 0).nonneg

lemma outside {x : E} (hx : x ∉ closedBall 0 a.R) (ξ : E) : a.val x ξ = 0 :=
  by_contra fun h => hx ((a.space ξ).supp h)

lemma coeff_le (t ξ : E) : ‖a.coeff t ξ‖ ≤ a.majorant t := by
  rw [majorant,Real.rpow_neg (by positivity),Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  exact (a.space ξ).pointwise_decay a.radius.le t

lemma majorant_nonneg (t : E) : 0 ≤ a.majorant t :=
  (norm_nonneg _).trans (a.coeff_le t 0)

lemma majorant_integrable : Integrable a.majorant := by
  have h : Integrable (fun t : E => (1+‖t‖) ^ (-((m+1:ℕ) : ℝ))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast Nat.lt_succ_self m)
  exact h.const_mul _

lemma coeff_integrable (ξ : E) : Integrable fun t => a.coeff t ξ :=
  (a.space ξ).kernel_integrable_of_pointwise a.radius.le (Nat.lt_succ_self _)

lemma inversion (x ξ : E) :
    a.val x ξ = ∫ t : E, (𝐞 (-⟪t,x⟫) : ℂ) * a.coeff t ξ := by
  have ht : Integrable (𝓕 (fun y => a.val y ξ)) := by
    have he : 𝓕 (fun y => a.val y ξ) = fun t => a.coeff (-t) ξ := by
      funext t
      rw [coeff,Real.fourierInv_eq_fourier_neg,neg_neg]
    rw [he]
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
      (a.coeff_integrable ξ)
  have h := (a.space ξ).integrable.fourier_fourierInv_eq ht (v := x)
    (a.space ξ).smooth.continuous.continuousAt
  rw [← h,Real.fourier_eq]
  exact integral_congr_ae (Eventually.of_forall fun t => Circle.smul_def _ _)
def phase (t x : E) : ℂ := (𝐞 ⟪x,t⟫ : ℂ)

lemma phase_norm (t x : E) : ‖phase t x‖ = 1 := Circle.norm_coe _

lemma phase_cont : Continuous (Function.uncurry (phase (m := m))) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst))

lemma coeff_eq (t ξ : E) :
    a.coeff t ξ = ∫ x : E, phase t x * a.val x ξ := by
  rw [coeff,Real.fourierInv_eq]
  exact integral_congr_ae (Eventually.of_forall fun x => Circle.smul_def _ _)

lemma coeff_int (t ξ : E) : Integrable (fun x : E => phase t x * a.val x ξ) := by
  have h : Continuous (phase t) := phase_cont.comp (continuous_const.prodMk continuous_id)
  exact (a.space ξ).integrable.mono (h.mul (a.space ξ).smooth.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [norm_mul,phase_norm,one_mul])

lemma coeff_cont : Continuous (Function.uncurry a.coeff) := by
  let f := fun p : E × E => fun x : E => phase p.1 x * a.val x p.2
  have hf : Continuous (Function.uncurry f) := (phase_cont.comp
    ((continuous_fst.fst).prodMk continuous_snd)).mul (a.cont.comp
      (continuous_snd.prodMk continuous_fst.snd))
  have hc := continuousOn_integral_of_compact_support (μ := volume) (f := f) (s := univ)
    (isCompact_closedBall (0:E) a.R) hf.continuousOn
    (fun p x _ hx => by simp only [f,a.outside hx,mul_zero])
  rw [show Function.uncurry a.coeff = fun p => ∫ x, f p x by
    funext p
    exact a.coeff_eq _ _]
  exact continuousOn_univ.mp hc

lemma coeff_continuous (t : E) : Continuous (a.coeff t) :=
  a.coeff_cont.comp (f := fun x : E => (t,x)) (continuous_const.prodMk continuous_id)

lemma coeff_bdd (t : E) : Bdd (a.coeff t) :=
  ⟨(a.coeff_continuous t).aestronglyMeasurable, a.majorant t,a.coeff_le t⟩

/-- The norm distance of phases on one closed ball. -/
def packet (r : ℝ) : C(E, C(↥(closedBall (0:E) r),ℂ)) :=
  (⟨fun p => phase p.1 p.2.1, phase_cont.comp
    (continuous_fst.prodMk continuous_snd.subtype_val)⟩ :
    C(E × ↥(closedBall (0:E) r), ℂ)).curry

lemma packet_distance {x : E} {r : ℝ} (hx : x ∈ closedBall 0 r) (t s : E) :
    ‖phase t x - phase s x‖ ≤ ‖packet r t - packet r s‖ :=
  (packet r t - packet r s).norm_coe_le_norm ⟨x,hx⟩

lemma coeff_distance (t s ξ : E) :
    ‖a.coeff t ξ - a.coeff s ξ‖ ≤
      ‖packet a.R t - packet a.R s‖ * a.B * volume.real (closedBall (0:E) a.R) := by
  rw [a.coeff_eq,a.coeff_eq,← integral_sub (a.coeff_int t ξ) (a.coeff_int s ξ)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall (0:E) a.R) (fun x hx => by simp [a.outside hx])]
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (fun x hx => ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul (packet_distance hx _ _) ((a.space ξ).norm_le _) (norm_nonneg _) (norm_nonneg _)

lemma multiplier_cont : Continuous (fun t => fmult (a.coeff t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have h₀ := ((packet a.R).continuous.continuousAt (x := s)).sub_const (packet a.R s)
  have ht := (h₀.norm.mul_const a.B).mul_const (volume.real (closedBall (0:E) a.R))
  rw [sub_self,norm_zero,zero_mul,zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht
  dsimp only
  rw [← fmult_sub (a.coeff_bdd t) (a.coeff_bdd s)]
  exact norm_fmult_le ((a.coeff_bdd t).sub (a.coeff_bdd s))
    ((norm_nonneg _).trans (a.coeff_distance t s 0)) (a.coeff_distance t s)


/-- Uniform convergence along rays, with no prescribed order of decay
for the remainder. -/
def PrincipalPart (s : SpatialSymbol m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ ξ : E, L ≤ ‖ξ‖ →
    ∀ x, ‖a.val x ξ - s.val x (‖ξ‖⁻¹ • ξ)‖ ≤ ε

theorem PrincipalPart.coeff_tail {q s : SpatialSymbol m} (h : q.PrincipalPart s) (t : E) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ ξ : E, L ≤ ‖ξ‖ →
      ‖q.coeff t ξ - homExt (s.coeff t) ξ‖ ≤ ε := by
  intro ε hε
  let r := max q.R s.R
  let V := volume.real (closedBall (0:E) r)
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨L,hL⟩ := h (ε/(V+1)) (by positivity)
  refine ⟨max L 1,fun ξ hξ => ?_⟩
  have hξ' : ξ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((le_max_right _ _).trans hξ))
  rw [homExt_of_ne hξ',q.coeff_eq,s.coeff_eq,
    ← integral_sub (q.coeff_int t ξ) (s.coeff_int t _)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0:E) r)
    (fun x hx => by
      have hq : x ∉ closedBall 0 q.R := fun h' => hx (closedBall_subset_closedBall (le_max_left _ _) h')
      have hs : x ∉ closedBall 0 s.R := fun h' => hx (closedBall_subset_closedBall (le_max_right _ _) h')
      simp [q.outside hq,s.outside hs])]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε/(V+1))
    (isCompact_closedBall _ _).measure_lt_top (fun x _ => ?_)).trans ?_
  · rw [← mul_sub,norm_mul,phase_norm,one_mul]
    exact hL ξ ((le_max_left _ _).trans hξ) x
  · change ε/(V+1) * V ≤ ε
    field_simp
    linarith


theorem PrincipalPart.supp {q s : SpatialSymbol m} (h : q.PrincipalPart s)
    {x n : E} (hx : x ∉ closedBall 0 q.R) (hn : ‖n‖ = 1) : s.val x n = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra! hpos
  obtain ⟨L,hL⟩ := h (‖s.val x n‖/2) (half_pos hpos)
  let t := max L 1
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  have he : ‖t • n‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht.le,hn,mul_one]
  have hb := hL (t • n) ((le_max_left _ _).trans he.ge) x
  rw [q.outside hx,he,inv_smul_smul₀ ht.ne',zero_sub,norm_neg] at hb
  linarith

end SpatialSymbol

end VacuumTransport.Microlocal
