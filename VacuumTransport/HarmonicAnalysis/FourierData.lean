module

public import VacuumTransport.HarmonicAnalysis.TrilinearCompletion
public import VacuumTransport.Microlocal.FourierNormalization

/-!
# Integrable frequency data in the completed trilinear form

For Fourier densities in `L¹ ∩ L² ∩ L∞` which are smooth off zero, simultaneous
annular truncation gives convergence in physical `L³` by Plancherel and the
uniform bound by the Fourier integral. This identifies the completed form with
the integral of the three actual densities, even when the physical inputs are
not Schwartz.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

open Microlocal

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m

lemma eLpNorm_three_of_two_bound {u : E → ℂ} (hu : AEStronglyMeasurable u volume)
    {B : ℝ} (hb : ∀ x, ‖u x‖ ≤ B) :
    eLpNorm u 3 volume ≤ (ENNReal.ofReal B * eLpNorm u 2 volume ^ 2) ^ (1/3:ℝ) := by
  have hu2 := eLpNorm_rpow_eq_lintegral hu (show (0:ℝ) < 2 by norm_num)
  have hu3 := eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (show (3 : ℝ≥0∞) ≠ 0 by norm_num) ENNReal.ofNat_ne_top hu
  simp only [ENNReal.ofReal_ofNat, ENNReal.rpow_ofNat] at hu2
  rw [hu3, ENNReal.toReal_ofNat, hu2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
  rw [ENNReal.rpow_ofNat, pow_succ', ← ofReal_norm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x)) _

theorem memLp_three_fourierInv {F : E → ℂ} (hF : Integrable F) (h₂ : MemLp F 2 volume) :
    MemLp (𝓕⁻ F) 3 volume := by
  have h₂' : MemLp (𝓕⁻ F) 2 volume :=
    (Lp.memLp _).ae_eq (FTiL_eq_fourierInv_of_ae h₂.coeFn_toLp hF)
  have hb (x : E) : ‖𝓕⁻ F x‖ ≤ ∫ ξ, ‖F ξ‖ := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  exact lt_of_le_of_lt (eLpNorm_three_of_two_bound h₂'.aestronglyMeasurable hb)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top h₂'.eLpNorm_lt_top).ne))

/-- Smooth frequency densities which need not be smooth at zero. -/
structure FourierData (F : E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ F {0}ᶜ
  zero : F 0 = 0
  measurable : Measurable F
  bdd : ∃ B : ℝ, ∀ ξ, ‖F ξ‖ ≤ B
  integrable : Integrable F
  square : MemLp F 2 volume

namespace FourierData

variable {F : EuclideanSpace ℝ (Fin m) → ℂ}

/-- The physical `L³` field obtained by an absolutely convergent integral. -/
def field (hF : FourierData F) : L := (memLp_three_fourierInv hF.integrable hF.square).toLp _

lemma coe_field (hF : FourierData F) : ⇑hF.field =ᵐ[volume] 𝓕⁻ F :=
  (memLp_three_fourierInv hF.integrable hF.square).coeFn_toLp

lemma trunc_smooth (hF : FourierData F) (n : ℕ) :
    ContDiff ℝ ∞ (fun ξ => truncSym n ξ * F ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const (c := (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0:E)‖ < ((2:ℝ)^n)⁻¹ by rw [norm_zero]; positivity)] with y hy
    rw [truncSym_eq_zero_of_lt n hy, zero_mul]
  · exact (contDiff_truncSym n).contDiffAt.mul
      (hF.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))

/-- The Fourier-side truncation has compact support away from the singularity. -/
def packet (hF : FourierData F) (n : ℕ) : 𝓢(E, ℂ) :=
  ((hasCompactSupport_truncSym n).mul_right (f' := F)).toSchwartzMap (hF.trunc_smooth n)

lemma packet_apply (hF : FourierData F) (n : ℕ) (ξ : E) :
    hF.packet n ξ = truncSym n ξ * F ξ := rfl

lemma packet_le (hF : FourierData F) (n : ℕ) (ξ : E) : ‖hF.packet n ξ‖ ≤ ‖F ξ‖ := by
  rw [hF.packet_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_truncSym_le n ξ)

lemma packet_limit (hF : FourierData F) (ξ : E) :
    Tendsto (fun n => hF.packet n ξ) atTop (𝓝 (F ξ)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [packet_apply, hF.zero]
  simpa only [packet_apply, one_mul] using (tendsto_truncSym hξ).mul_const (F ξ)

lemma packet_limit_two (hF : FourierData F) :
    Tendsto (fun n => (hF.packet n).toLp 2 volume) atTop (𝓝 (hF.square.toLp F)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => ⇑(hF.packet n))
    (fun n => (hF.packet n).memLp 2 volume) F hF.square).mpr
  have hm := (hF.square.norm.const_mul (2:ℝ))
  have hi : ∫⁻ x, ‖(2:ℝ) * ‖F x‖‖ₑ ^ (2:ℝ) ≠ ⊤ := by
    rw [← eLpNorm_rpow_eq_lintegral hm.aestronglyMeasurable (by norm_num),
      ENNReal.ofReal_ofNat]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.eLpNorm_ne_top).ne
  suffices Tendsto (fun n => eLpNorm (⇑(hF.packet n) - F) (ENNReal.ofReal 2) volume)
      atTop (𝓝 0) by simpa only [ENNReal.ofReal_ofNat] using this
  refine tendsto_eLpNorm_zero_of_dominated
    (fun n => (hF.packet n).continuous.measurable.sub hF.measurable) (by norm_num) hi
    (fun n x => ?_) (fun x => ?_)
  · rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity), two_mul]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add_left (hF.packet_le n x) _))
  · simpa only [Pi.sub_apply, sub_self] using (hF.packet_limit x).sub_const (F x)

lemma packet_limit_three (hF : FourierData F) :
    Tendsto (fun n => (𝓕⁻ (hF.packet n) : 𝓢(E, ℂ)).toLp 3 volume) atTop (𝓝 hF.field) := by
  let f (n : ℕ) := (𝓕⁻ (hF.packet n) : 𝓢(E, ℂ))
  have ht₂ := ((FTiL m).continuous.tendsto _).comp hF.packet_limit_two
  simp only [Function.comp_def, FTiL_toLp] at ht₂
  have h₂ : Tendsto (fun n => eLpNorm (⇑(f n) - 𝓕⁻ F) 2 volume) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht₂).congr fun n => ?_
    exact eLpNorm_congr_ae (((f n).coeFn_toLp _ _).sub
      (FTiL_eq_fourierInv_of_ae hF.square.coeFn_toLp hF.integrable))
  let B := ∫ ξ, ‖F ξ‖
  have hB (n : ℕ) (x : E) : ‖(⇑(f n) - 𝓕⁻ F) x‖ ≤ B + B := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · unfold f
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
      exact (Real.norm_fourier_le_integral_norm _ _).trans
        (integral_mono (hF.packet n).integrable.norm hF.integrable.norm (hF.packet_le n))
    · rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => ⇑(f n)) (fun n => (f n).memLp 3 volume)
    (𝓕⁻ F) (memLp_three_fourierInv hF.integrable hF.square)).mpr
  have ht := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp h₂
  simp only [Function.comp_def, ENNReal.rpow_ofNat, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at ht
  have hlim := (ENNReal.continuous_rpow_const (y := (1/3:ℝ)) |>.comp
    (ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := B+B)))).tendsto 0 |>.comp ht
  simp only [Function.comp_apply, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/3)] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => eLpNorm_three_of_two_bound ?_ (hB n)
  exact (f n).continuous.aestronglyMeasurable.sub
    (memLp_three_fourierInv hF.integrable hF.square).aestronglyMeasurable

lemma packet_fourier (hF : FourierData F) (n : ℕ) :
    𝓕 (⇑(𝓕⁻ (hF.packet n) : 𝓢(E, ℂ))) = hF.packet n := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

end FourierData

/-- The completed form on inverse transforms of controlled Fourier densities
has the same formula as on Schwartz triples. The singularities of all three
densities at zero have been removed by a common limiting procedure. -/
theorem RealizesTri.apply_FourierData {σ : E → E → ℂ} {T : L3Tri m} (hT : RealizesTri σ T)
    {A : ℝ} (hσ : TriSymbol σ A) {F G H : E → ℂ}
    (hF : FourierData F) (hG : FourierData G) (hH : FourierData H) :
    Integrable (fun p : E × E => σ p.1 p.2 * F p.1 * G p.2 * H (-(p.1+p.2))) ∧
      T hF.field hG.field hH.field =
        ∫ p : E × E, σ p.1 p.2 * F p.1 * G p.2 * H (-(p.1+p.2)) := by
  obtain ⟨B, hb⟩ := hH.bdd
  let D (p : E × E) := A * ‖F p.1‖ * ‖G p.2‖ * B
  have hd : Integrable D :=
    ((hF.integrable.norm.const_mul A).mul_prod hG.integrable.norm).mul_const B
  have hA := hσ.nonneg
  have hB := (norm_nonneg _).trans (hb 0)
  constructor
  · refine hd.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((hσ.meas.mul (hF.measurable.comp measurable_fst)).mul
        (hG.measurable.comp measurable_snd)).mul
        (hH.measurable.comp (measurable_fst.add measurable_snd).neg)).aestronglyMeasurable
    · simp only [D, norm_mul]
      gcongr
      · exact hσ.bound _ _
      · exact hb _
  · let t (h : E → ℂ) (hg : FourierData h) (n : ℕ) :=
      (𝓕⁻ (hg.packet n) : 𝓢(E, ℂ)).toLp 3 volume
    have ht : Tendsto (fun n => T (t F hF n) (t G hG n) (t H hH n)) atTop
        (𝓝 (T hF.field hG.field hH.field)) :=
      (show Continuous (fun p : L × L × L => T p.1 p.2.1 p.2.2) by fun_prop).tendsto
        (hF.field, hG.field, hH.field) |>.comp
          (hF.packet_limit_three.prodMk_nhds (hG.packet_limit_three.prodMk_nhds hH.packet_limit_three))
    simp only [t, fun f g h => (hT f g h).2, triForm, FourierData.packet_fourier] at ht
    refine tendsto_nhds_unique ht (tendsto_integral_of_dominated_convergence D (fun n => ?_)
      hd (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_))
    · exact (((hσ.meas.mul ((hF.packet n).continuous.measurable.comp measurable_fst)).mul
        ((hG.packet n).continuous.measurable.comp measurable_snd)).mul
        ((hH.packet n).continuous.measurable.comp
          (measurable_fst.add measurable_snd).neg)).aestronglyMeasurable
    · simp only [D, norm_mul]
      gcongr
      · exact hσ.bound _ _
      · exact hF.packet_le _ _
      · exact hG.packet_le _ _
      · exact (hH.packet_le _ _).trans (hb _)
    · exact (((hF.packet_limit _).const_mul _).mul (hG.packet_limit _)).mul (hH.packet_limit _)

end VacuumTransport
