module

public import VacuumTransport.HarmonicAnalysis.AngularM15
public import VacuumTransport.HarmonicAnalysis.M10Vertex
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Detecting nonzero normalized trilinear forms on real compact packets

The normalization `Λ` is continuous from Schwartz space to cubic
Lebesgue space. Thus a nonzero value can be detected on compactly
supported inputs. Complex linearity in each slot reduces detection
to real inputs. For an odd real symbol the nonzero physical quantity
is the real part after multiplication by the imaginary unit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace
  ComplexConjugate

noncomputable section
namespace VacuumTransport

open Microlocal

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(E, ℂ)
local notation "L" => L3Field m

/-- The order-one normalization as a complex linear map on Schwartz data. -/
def LambdaL3Lin : S →ₗ[ℂ] L where
  toFun := LambdaL3
  map_add' f g := by
    have hd : lamDensity (f+g) = fun ξ => lamDensity f ξ + lamDensity g ξ := by
      funext ξ
      simp only [lamDensity, ← SchwartzMap.fourier_coe, FourierTransform.fourier_add, add_apply, mul_add]
    apply Lp.ext
    refine (LambdaL3_coe _).trans ?_
    rw [hd, Principal.inverse_add (integrable_lamDensity f) (integrable_lamDensity g)]
    exact ((LambdaL3_coe f).symm.add (LambdaL3_coe g).symm).trans (Lp.coeFn_add _ _).symm
  map_smul' c f := by
    have hd : lamDensity (c • f) = fun ξ => c * lamDensity f ξ := by
      funext ξ
      simp only [lamDensity, ← SchwartzMap.fourier_coe, FourierTransform.fourier_smul, smul_apply,
        smul_eq_mul]
      ring
    apply Lp.ext
    refine (LambdaL3_coe _).trans ?_
    rw [hd, Principal.inverse_smul]
    exact ((LambdaL3_coe f).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm

lemma LambdaL3_continuous : Continuous (LambdaL3 (m := m)) := by
  obtain ⟨C, hC, h⟩ := LambdaL3_bound (m := m) NeZero.one_le
  let P : Fin m → S →L[ℝ] L := fun i =>
    (SchwartzMap.toLpCLM ℝ ℂ 3 volume).comp (LineDeriv.lineDerivOpCLM ℝ S (coordDir i))
  have h' (f : S) : ‖LambdaL3 f‖ ≤ C.toReal * ∑ i, ‖P i f‖ := by
    have he := h f
    rw [ENNReal.ofReal_ofNat] at he
    have hn (i : Fin m) (_ : i ∈ Finset.univ) :=
      ((dj i f).memLp 3 volume).eLpNorm_ne_top
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.mpr hn)) he
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_sum hn] at hb
    simp_rw [← SchwartzMap.norm_toLp] at hb
    exact hb
  change Continuous (LambdaL3Lin (m := m))
  apply continuous_iff_continuousAt.mpr
  intro f
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun g : S => C.toReal * ∑ i, ‖P i (g-f)‖) := by fun_prop
  have ht := hcont.tendsto f
  simp only [sub_self, map_zero, norm_zero, Finset.sum_const_zero, mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun g => by rw [← map_sub]; exact h' _) ht

/-- A real smooth compactly supported field. -/
def RealPacket (f : S) : Prop := HasCompactSupport (⇑f) ∧ ∀ x, conj (f x) = f x

omit [NeZero m] in
private lemma real_packet_test (Φ : S → ℂ)
    (hΦ : ∀ u v, Φ (u + Complex.I • v) = Φ u + Complex.I * Φ v)
    {f : S} (hc : HasCompactSupport (⇑f)) (h : Φ f ≠ 0) :
    ∃ g : S, RealPacket g ∧ Φ g ≠ 0 := by
  let U := Complex.ofRealCLM.comp Complex.reCLM
  let V := Complex.ofRealCLM.comp Complex.imCLM
  let u := SchwartzMap.postcompCLM (𝕜 := ℝ) U f
  let v := SchwartzMap.postcompCLM (𝕜 := ℝ) V f
  have hu : RealPacket u :=
    ⟨hc.comp_left (g := U) (map_zero _), fun x => Complex.conj_ofReal (f x).re⟩
  have hv : RealPacket v :=
    ⟨hc.comp_left (g := V) (map_zero _), fun x => Complex.conj_ofReal (f x).im⟩
  have he : f = u + Complex.I • v := by
    ext1 x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  by_cases hz : Φ u = 0
  · refine ⟨v,hv, fun hv' => h ?_⟩
    rw [he, hΦ, hz, hv', mul_zero, add_zero]
  exact ⟨u,hu,hz⟩

/-- Nontriviality survives restriction to the real compactly supported
fields in each independent slot. -/
theorem detect_real_compact {T : L3Tri m} {f g h : S}
    (hne : T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h) ≠ 0) :
    ∃ u v w : S, RealPacket u ∧ RealPacket v ∧ RealPacket w ∧
      T (LambdaL3 u) (LambdaL3 v) (LambdaL3 w) ≠ 0 := by
  have hd := SchwartzMap.dense_hasCompactSupport («E» := E) (F := ℂ)
  let Φ := fun x : S × S × S =>
    T (LambdaL3 x.1) (LambdaL3 x.2.1) (LambdaL3 x.2.2)
  have hΦ : Continuous Φ := ((T.continuous.comp (LambdaL3_continuous.comp
    continuous_fst)).clm_apply (LambdaL3_continuous.comp continuous_snd.fst)).clm_apply
      (LambdaL3_continuous.comp continuous_snd.snd)
  obtain ⟨⟨u,v,w⟩, ⟨hu, hv, hw⟩, hne'⟩ := (hd.prod (hd.prod hd)).exists_mem_open
    (isOpen_ne_fun hΦ (continuous_const (y := 0))) ⟨(f,g,h), hne⟩
  obtain ⟨u', hu', h₁⟩ := real_packet_test
    (fun u => T (LambdaL3Lin u) (LambdaL3 v) (LambdaL3 w))
    (by intro u v; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]) hu hne'
  obtain ⟨v', hv', h₂⟩ := real_packet_test
    (fun v => T (LambdaL3 u') (LambdaL3Lin v) (LambdaL3 w))
    (by intro u v; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]) hv h₁
  obtain ⟨w', hw', h₃⟩ := real_packet_test
    (fun w => T (LambdaL3 u') (LambdaL3 v') (LambdaL3Lin w))
    (by intro u v; simp only [map_add, map_smul, smul_eq_mul]) hw h₂
  exact ⟨u', v', w', hu', hv', hw', h₃⟩

/-- On a real input, the physical factor of `i` converts the entire
odd-symbol response into a real number. -/
theorem RealizesTri.re_LambdaL3_zero {σ : E → E → ℂ} {T : L3Tri m} {A : ℝ}
    (hT : RealizesTri σ T) (hσ : TriSymbol σ A)
    (hodd : ∀ ξ η, conj (σ (-ξ) (-η)) = -σ ξ η)
    {f g h : S} (hf : RealPacket f) (hg : RealPacket g) (hh : RealPacket h) :
    (T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h)).re = 0 := by
  let d := fun ξ : E => (2:ℂ) * Real.pi * ‖ξ‖
  let τ := fun ξ η : E => σ ξ η * d ξ * d η * d (-(ξ+η))
  have he : T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h) = triForm τ f g h := by
    rw [(hT.apply_LambdaL3 hσ f g h).2, triForm]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [τ, d, lamDensity]
    ring
  have ho : ∀ ξ η, conj (τ (-ξ) (-η)) = -τ ξ η := by
    intro ξ η
    simp only [τ, d, map_mul, hodd, Complex.conj_ofReal, map_ofNat,
      ← neg_add, norm_neg, neg_mul]
  rw [he]
  refine triForm_re_eq_zero τ ho (f₁ := f) (f₂ := g) (f₃ := h) hf.2 hg.2 hh.2 ?_
  refine (hT.apply_LambdaL3 hσ f g h).1.congr (Eventually.of_forall fun p => ?_)
  simp only [τ, d, lamDensity]
  ring

theorem RealizesTri.detect_physical {σ : E → E → ℂ} {T : L3Tri m} {A : ℝ}
    (hT : RealizesTri σ T) (hσ : TriSymbol σ A)
    (hodd : ∀ ξ η, conj (σ (-ξ) (-η)) = -σ ξ η)
    {f g h : S} (hne : T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h) ≠ 0) :
    ∃ u v w : S, RealPacket u ∧ RealPacket v ∧ RealPacket w ∧
      (Complex.I * T (LambdaL3 u) (LambdaL3 v) (LambdaL3 w)).re ≠ 0 := by
  obtain ⟨u,v,w,hu,hv,hw,h⟩ := detect_real_compact hne
  refine ⟨u,v,w,hu,hv,hw,fun hz => h ?_⟩
  apply Complex.ext
  · exact hT.re_LambdaL3_zero hσ hodd hu hv hw
  · simpa only [Complex.I_mul_re, neg_eq_zero, Complex.zero_im] using hz

end VacuumTransport
