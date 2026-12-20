module

public import VacuumTransport.HarmonicAnalysis.SquareVecComplete

/-!
# Fourier bands for Lᵖ fields, in the sense of distributions

Band support is tested only against compactly supported test functions
away from the closed annulus. A Schwartz-space cutoff limit extends
this hypothesis to noncompact tests. Enlarging the reproducing annulus
keeps a genuine neighborhood of both edges.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


namespace BandSynthesis

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(E,ℂ)

/-- Distributional support of the Fourier transform inside the closed k-th band. -/
def Supported (k : ℤ) (f : E → ℂ) : Prop :=
  ∀ ψ : S, HasCompactSupport (⇑ψ) →
    (∀ ξ, (2:ℝ) ^ (k-3) ≤ ‖ξ‖ → ‖ξ‖ ≤ (2:ℝ) ^ (k+3) → ξ ∉ tsupport (⇑ψ)) →
    ∫ x, f x * 𝓕 (⇑ψ) x = 0

lemma supported_of_schwartz {k : ℤ} {f : S}
    (h : FAnn ((2:ℝ)^(k-3)) ((2:ℝ)^(k+3)) f) : Supported k (⇑f) := by
  intro ψ _ hψ
  rw [← SchwartzMap.fourier_coe,← SchwartzMap.integral_fourier_mul_eq]
  apply integral_eq_zero_of_ae
  filter_upwards with ξ
  rcases eq_or_ne (𝓕 (⇑f) ξ) 0 with hξ | hξ
  · simp [SchwartzMap.fourier_coe,hξ]
  obtain ⟨h1,h2⟩ := h ξ hξ
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (hψ ξ h1 h2))


lemma Supported.schwartz {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℤ} {f : E → ℂ}
    (h : Supported k f) (hf : MemLp f p volume)
    {ψ : S} (hψ : ∀ ξ, (2:ℝ) ^ (k-3) ≤ ‖ξ‖ → ‖ξ‖ ≤ (2:ℝ) ^ (k+3) →
      ξ ∉ tsupport (⇑ψ)) : ∫ x, f x * 𝓕 (⇑ψ) x = 0 := by
  let T := 𝓕 (Lp.toTemperedDistribution (hf.toLp f))
  have ht (φ : S) : T φ = ∫ x, f x * 𝓕 (⇑φ) x := by
    unfold T
    rw [TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply,SchwartzMap.fourier_coe]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, mul_comm]
  let d : ContDiffBump (0:E) := ⟨1,2,one_pos,one_lt_two⟩
  have he := (SchwartzMap.tendsto_smulLeftCLM_comp_smul d.contDiff d.hasCompactSupport
    d.eventuallyEq_one ψ).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [← ht]
  refine tendsto_nhds_unique ((T.continuous.tendsto ψ).comp he) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hc : HasCompactSupport (fun x => d (ε • x)) := d.hasCompactSupport.comp_smul hε
  symm
  refine (ht (SchwartzMap.smulLeftCLM ℂ (fun x => d (ε • x)) ψ)).trans (h _ ?_ ?_)
  · rw [SchwartzMap.smulLeftCLM_apply
      (hc.hasTemperateGrowth (d.contDiff.comp (contDiff_const_smul _)))]
    exact hc.smul_right
  · intro ξ h1 h2
    rw [SchwartzMap.smulLeftCLM_apply
      (hc.hasTemperateGrowth (d.contDiff.comp (contDiff_const_smul _)))]
    exact fun hm => hψ ξ h1 h2 (tsupport_smul_subset_right _ _ hm)

/-- The cutoff is one on 1/16 ≤ |ξ| ≤ 16 and zero outside 1/32 ≤ |ξ| ≤ 32. -/
def window (ξ : E) : ℂ :=
  bumpC ((2:ℝ) ^ (-(4 : ℤ)) • ξ) - bumpC ((2:ℝ) ^ (-(-5 : ℤ)) • ξ)

lemma window_smooth : IsCS (window (m := m)) :=
  (isCS_bumpC.dil 4).sub (isCS_bumpC.dil (-5))

lemma window_annulus {ξ : E} (h : window ξ ≠ 0) :
    (2:ℝ) ^ (-((5:ℕ) : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2:ℝ) ^ ((5:ℕ) : ℤ) := by
  constructor
  · by_contra! hlo
    apply h
    rw [window, bumpC_eq_one, bumpC_eq_one, sub_self] <;>
      rw [norm_zpow_smul] <;> norm_num at hlo ⊢ <;> linarith
  · by_contra! hhi
    apply h
    rw [window, bumpC_eq_zero, bumpC_eq_zero, sub_self] <;>
      rw [norm_zpow_smul] <;> norm_num at hhi ⊢ <;> linarith

lemma window_eq_one {ξ : E} (h1 : (1:ℝ)/16 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 16) :
    window ξ = 1 := by
  rw [window,bumpC_eq_one,bumpC_eq_zero,sub_zero] <;>
    rw [norm_zpow_smul] <;> norm_num <;> linarith


lemma interior {k : ℤ} {ξ : E} (h1 : (2:ℝ) ^ (k-3) ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ (2:ℝ) ^ (k+3)) :
    ∀ᶠ η in 𝓝 ξ, window ((2:ℝ)^(-k) • (-η)) = 1 := by
  have h : Continuous (fun η : E => ‖(2:ℝ)^(-k) • (-η)‖) := by fun_prop
  have hk := zpow_pos (by norm_num : 0 < (2:ℝ)) (-k)
  have ht : ‖(2:ℝ)^(-k) • (-ξ)‖ ∈ Set.Ioo ((1:ℝ)/16) 16 := by
    rw [norm_zpow_smul,norm_neg]
    constructor
    · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1 hk.le)
      rw [← zpow_add₀ two_ne_zero,show -k+(k-3) = -3 by ring]
      norm_num
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hk.le) ?_
      rw [← zpow_add₀ two_ne_zero,show -k+(k+3) = 3 by ring]
      norm_num
  filter_upwards [h.continuousAt (isOpen_Ioo.mem_nhds ht)] with η hη
  exact window_eq_one hη.1.le hη.2.le

def project (k : ℤ) (u : S) := smult (window_smooth.dil k).toS u

lemma projected {k : ℤ} (u : S) {ξ : E} (h1 : (2:ℝ) ^ (k-3) ≤ ‖ξ‖)
    (h2 : ‖ξ‖ ≤ (2:ℝ) ^ (k+3)) :
    ξ ∉ tsupport (⇑(𝓕⁻ (u - project k u) : S)) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [interior h1 h2] with η hη
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe, FourierTransform.fourier_sub,sub_apply,
    SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,project,fourier_smult,
    IsCS.toS_apply,hη,one_mul,sub_self,Pi.zero_apply]

lemma Supported.reproduce {p : ℝ} (hp : 1 < p) {k : ℤ} {f : E → ℂ}
    (h : Supported k f) (hf : MemLp f (ENNReal.ofReal p) volume) (u : S) :
    ∫ x, f x * u x = ∫ x, f x * project k u x := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p.conjExponent) :=
    holderConjugate_ennreal_ofReal (Real.HolderConjugate.conjExponent hp)
  have hz := h.schwartz hf (ψ := 𝓕⁻ (u - project k u)) (fun _ => projected u)
  rw [← SchwartzMap.fourier_coe,FourierTransform.fourier_fourierInv_eq] at hz
  apply sub_eq_zero.mp
  have hi (g : S) : Integrable (fun x => f x * g x) volume :=
    hf.integrable_mul (g.memLp (ENNReal.ofReal p.conjExponent) volume)
  rw [← integral_sub (hi u) (hi _)]
  simpa only [sub_apply,mul_sub] using hz

end BandSynthesis

end VacuumTransport
