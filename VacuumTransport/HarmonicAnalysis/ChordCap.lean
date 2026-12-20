module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13

/-!
# Cap multipliers in ambient coordinates

A fixed smooth window of the normalized chord δ⁻¹(e−ν) gives a
uniform profile in the rescaled gnomonic chart. The normal-direction
cutoff makes the chart extension compact without changing its values
on directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


local notation "E" => EuclideanSpace ℝ (Fin m)

namespace ChordCap

def profile (W : E → ℝ) (δ : ℝ) (ν u : E) : ℝ :=
  W (δ⁻¹ • (dirN (capT δ ν u) - ν)) * bumpSq ⟪ν,u⟫

variable {W : EuclideanSpace ℝ (Fin m) → ℝ} {ν : EuclideanSpace ℝ (Fin m)}
  {δ : ℝ}

lemma smooth (hW : ContDiff ℝ ∞ W) (hν : ‖ν‖ = 1) :
    ContDiff ℝ ∞ (profile W δ ν) :=
  (hW.comp (((contDiff_dirN_capT hν δ).sub contDiff_const).const_smul _)).mul
    (contDiff_bumpSq.comp (innerSL ℝ ν).contDiff)

lemma support_bound (hs : Function.support W ⊆ closedBall 0 1)
    (hν : ‖ν‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    Function.support (profile W δ ν) ⊆ closedBall 0 3 := by
  intro u hu
  have hw : W (δ⁻¹ • (dirN (capT δ ν u) - ν)) ≠ 0 :=
    fun h => hu (by rw [profile,h,zero_mul])
  have hz : bumpSq ⟪ν,u⟫ ≠ 0 := fun h => hu (by rw [profile,h,mul_zero])
  have h₁ := mem_closedBall_zero_iff.mp (hs hw)
  have h₂ := mul_self_le_mul_self (norm_nonneg _) h₁
  rw [← sq,norm_smul_inv_sq hd,div_le_iff₀ (by positivity)] at h₂
  have h₃ := norm_sq_perp_le_of_near hν hd hd' (u := u) (by nlinarith)
  rw [smul_apply,norm_smul,Real.norm_of_nonneg hd.le,mul_pow] at h₃
  have h₄ : ‖perpCLM ν u‖ ^ 2 ≤ 4 :=
    le_of_mul_le_mul_left (by linarith) (pow_pos hd 2)
  have h₅ : ‖⟪ν,u⟫‖ ^ 2 < 3 := lt_of_sbump_ne_zero hz
  rw [Real.norm_eq_abs,sq_abs] at h₅
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_sq_eq_perp hν u,norm_nonneg u]

lemma realization (hs : Function.support W ⊆ closedBall 0 1)
    (hν : ‖ν‖ = 1) (hd : 0 < δ) (hd' : δ ≤ 1/4) (ξ : E) :
    capSym δ ν (fun u => (profile W δ ν u : ℂ)) ξ =
      (W (δ⁻¹ • (dirN ξ - ν)) : ℂ) := by
  rw [capSym]
  split_ifs with h
  · let u := δ⁻¹ • capChart ν ξ
    have hνν : ⟪ν,ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hν,one_pow]
    have hu : ⟪ν,u⟫ = 0 := by
      simp only [u,capChart,real_inner_smul_right,inner_sub_right,hνν,real_inner_comm ξ ν]
      rw [inv_mul_cancel₀ h.ne']
      ring
    have he : capT δ ν u = ⟪ξ,ν⟫⁻¹ • ξ := by
      rw [capT,smul_apply,perpCLM_apply,hu,zero_smul,sub_zero]
      simp only [u,capChart,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    change (profile W δ ν u : ℂ) = _
    rw [profile,he,dirN_smul (inv_pos.mpr h),hu,bumpSq,norm_zero,
      sbump_eq_one (by norm_num),mul_one]
  · have hz : W (δ⁻¹ • (dirN ξ - ν)) = 0 := by
      by_contra hw
      have hm := mem_closedBall_zero_iff.mp (hs hw)
      have hb := mul_self_le_mul_self (norm_nonneg _) hm
      rw [← sq,norm_smul_inv_sq hd,div_le_iff₀ (by positivity),
        norm_sub_sq_real,hν,inner_dirN] at hb
      nlinarith [sq_nonneg ‖dirN ξ‖,mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr (norm_nonneg ξ)) (le_of_not_gt h)]
    rw [hz, Complex.ofReal_zero]


open scoped Nat

theorem uniform (hW : ContDiff ℝ ∞ W) (hs : Function.support W ⊆ closedBall 0 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ν : E}, ‖ν‖ = 1 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
      CapProfile (fun u => (profile W δ ν u : ℂ)) B := by
  let N := m+2
  have hk := hasCompactSupport_of_support_subset_closedBall hs
  obtain ⟨M,hM,h⟩ := hk.exists_bound_iteratedFDeriv hW N
  obtain ⟨K,hK,hK'⟩ := exists_bound_normalizer (m := m) N
  obtain ⟨A,hA,ha⟩ := exists_bound_bumpSq (F := ℝ) N
  let D : ℝ := N ! * M * K^N
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨1 + 2^N * (D*A), by positivity, fun {ν} hν {δ} hd hd' => ?_⟩
  have hP : ContDiff ℝ ∞ (profile W δ ν) := smooth hW hν
  have hS := support_bound hs hν hd hd'
  refine ⟨Complex.ofRealCLM.contDiff.comp hP,fun u hu => ?_,fun i hi u => ?_⟩
  · exact closedBall_subset_closedBall (show (3:ℝ) ≤ capR by norm_num [capR])
      (hS (show profile W δ ν u ≠ 0 from fun h₀ => hu (by dsimp only; rw [h₀,Complex.ofReal_zero])))
  change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ profile W δ ν) u‖ ≤ _
  rw [LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI hP.contDiffAt
    (by exact_mod_cast le_top)]
  by_cases hz : iteratedFDeriv ℝ i (profile W δ ν) u = 0
  · rw [hz,norm_zero]
    positivity
  have hu := mem_closedBall_zero_iff.mp (closure_minimal hS isClosed_closedBall
    (support_iteratedFDeriv_subset (𝕜 := ℝ) i hz))
  have hL : ‖(δ • perpCLM ν) u‖ ≤ 1 := by
    rw [smul_apply,norm_smul,Real.norm_of_nonneg hd.le]
    have hu' := ((perpCLM ν).le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_perpCLM_le hν))
    nlinarith [hu'.trans hu]
  let f := fun v => δ⁻¹ • (dirN (capT δ ν v) - ν)
  have hf : ContDiff ℝ ∞ f := ((contDiff_dirN_capT hν δ).sub contDiff_const).const_smul _
  have hc : ContDiff ℝ ∞ (fun v => bumpSq ⟪ν,v⟫) :=
    contDiff_bumpSq.comp (innerSL ℝ ν).contDiff
  have h₁ : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (W ∘ f) u‖ ≤ D := by
    intro j hj
    have hj' : j ≤ N := hj.trans hi
    refine (norm_iteratedFDeriv_comp_le hW hf (n := j) (by exact_mod_cast le_top)
      u (C := M) (D := K) (fun k hk => h k (hk.trans hj') _)
      (fun k hk hk' => ?_)).trans ?_
    · exact (norm_iteratedFDeriv_capH_le hν hd (by linarith) hK' (u := u) hL ν hk
        (hk'.trans hj')).trans (le_self_pow₀ hK (by omega))
    · unfold D
      gcongr
  have h₂ : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun v => bumpSq ⟪ν,v⟫) u‖ ≤ A := by
    intro j hj
    have ht := norm_iteratedFDeriv_comp_clm_le contDiff_bumpSq (innerSL ℝ ν) u j
    rw [innerSL_apply_norm,hν,one_pow,mul_one] at ht
    exact ht.trans (ha _ (hj.trans hi) _)
  refine (norm_iteratedFDeriv_mul_le_of_bounds (hW.comp hf) hc u h₁ h₂).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  change i ≤ N at hi
  gcongr
  norm_num

end ChordCap

end VacuumTransport
