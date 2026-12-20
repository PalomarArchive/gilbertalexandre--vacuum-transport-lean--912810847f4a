module

public import VacuumTransport.Microlocal.PhysicalMeasureExt

/-!
# Local equality of the physical defect measures

For different reference measures the matrix densities themselves need not
agree. The tent interpolation extends equality of the entry integrals to
continuous joint weights while retaining their base supports. The physical
contractions then agree without any comparison of the chosen densities
away from the overlap.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}


variable [NeZero m]

section JointTests

variable {F : Rm m → Rm m → ℂ} {K U : Set (Rm m)}
  {μ ν : Measure (Xs m)} {D D' : Xs m → ℂ}

lemma joint_integrable (hF : Continuous (Function.uncurry F)) (hK : IsCompact K)
    (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) (hD : Integrable D μ) :
    Integrable (fun z : Xs m => F z.1 z.2 * D z) μ := by
  obtain ⟨C, -, hC⟩ := exists_bound_sph hF hK hFK
  exact integrable_bdd_cont_mul hD (continuous_sph_eval hF)
    fun z => hC _ _ (mem_sphere_zero_iff_norm.mp z.2.property)

lemma tent_integral (hF : Continuous (Function.uncurry F)) (hK : IsCompact K)
    (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) (hD : Integrable D μ) (n : ℕ) :
    ∫ z, tentInterp F n z.1 z.2 * D z ∂μ =
      ∑ j ∈ box (n+3), ∫ z, F z.1 (pS n j) * (tn n j z.2 : ℂ) * D z ∂μ := by
  simp only [tentInterp, Finset.sum_mul]
  refine integral_finsetSum _ fun j _ => ?_
  refine joint_integrable (F := fun x ω => F x (pS n j) * (tn n j ω : ℂ))
    ?_ hK ?_ hD
  · exact (hF.comp (continuous_fst.prodMk continuous_const)).mul
      (Complex.continuous_ofReal.comp ((continuous_tn n j).comp continuous_snd))
  · exact fun x hx _ => by rw [hFK x hx, zero_mul]

lemma tent_tendsto (hF : Continuous (Function.uncurry F)) (hK : IsCompact K)
    (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) (hD : Integrable D μ)
    {n : ℕ → ℕ} (hn : ∀ k : ℕ, ∀ x ω, ‖ω‖ = 1 →
      ‖tentInterp F (n k) x ω - F x ω‖ ≤ 1 / (k + 1 : ℝ)) :
    Tendsto (fun k => ∫ z, tentInterp F (n k) z.1 z.2 * D z ∂μ) atTop
      (𝓝 (∫ z, F z.1 z.2 * D z ∂μ)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_sph hF hK hFK
  have ho (z : Xs m) : ‖(z.2 : Rm m)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
  refine tendsto_integral_of_dominated_convergence (fun z => (1+C) * ‖D z‖)
    (fun k => ((continuous_sph_eval (continuous_tentInterp hF (n k))).aestronglyMeasurable.mul
      hD.aestronglyMeasurable)) (hD.norm.const_mul _) (fun k => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_le_norm_sub_add _ (F z.1 z.2)).trans (add_le_add
      ((hn k z.1 z.2 (ho z)).trans ?_) (hC z.1 z.2 (ho z)))
    exact (div_le_one (by positivity)).mpr (by simp)
  · refine Tendsto.mul_const _ (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => hn k z.1 z.2 (ho z))
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- Passing from separated tests to joint tests preserves the support in
the overlap and does not require a common reference measure. -/
theorem joint_of_product_tests (hD : Integrable D μ) (hD' : Integrable D' ν)
    (h : ∀ ψ σ : Rm m → ℂ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Continuous σ → ∫ z, ψ z.1 * σ z.2 * D z ∂μ = ∫ z, ψ z.1 * σ z.2 * D' z ∂ν)
    (hF : Continuous (Function.uncurry F)) (hK : IsCompact K)
    (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) (hKU : K ⊆ U) :
    ∫ z, F z.1 z.2 * D z ∂μ = ∫ z, F z.1 z.2 * D' z ∂ν := by
  choose n hn using fun k : ℕ => tentInterp_approx hF hK hFK (by positivity : 0 < 1 / (k + 1 : ℝ))
  refine tendsto_nhds_unique ((tent_tendsto hF hK hFK hD hn).congr fun k => ?_)
    (tent_tendsto hF hK hFK hD' hn)
  rw [tent_integral hF hK hFK hD, tent_integral hF hK hFK hD']
  refine Finset.sum_congr rfl fun j _ =>
    h (fun x => F x (pS (n k) j)) (fun ω => (tn (n k) j ω : ℂ))
      (hF.comp (continuous_id.prodMk continuous_const))
      (HasCompactSupport.intro hK fun x hx => hFK x hx _) ?_
      (Complex.continuous_ofReal.comp (continuous_tn _ _))
  refine Subset.trans (closure_minimal ?_ hK.isClosed) hKU
  exact fun x hx => Classical.byContradiction fun hx' => hx (hFK x hx' _)


lemma joint_re {G : Rm m → Rm m → ℝ} (hG : Continuous (Function.uncurry G)) (hK : IsCompact K)
    (hGK : ∀ x ∉ K, ∀ ω, G x ω = 0) (hD : Integrable D μ) :
    Integrable (fun z : Xs m => G z.1 z.2 * (D z).re) μ ∧
    ∫ z, G z.1 z.2 * (D z).re ∂μ = (∫ z, (G z.1 z.2 : ℂ) * D z ∂μ).re := by
  have hi := joint_integrable (F := fun x ω => (G x ω : ℂ)) (Complex.continuous_ofReal.comp hG)
    hK (fun x hx ω => by simp [hGK x hx ω]) hD
  have he : ∀ z : Xs m, RCLike.re ((G z.1 z.2 : ℂ) * D z) = G z.1 z.2 * (D z).re :=
    fun _ => Complex.re_ofReal_mul _ _
  constructor
  · simpa only [he] using hi.re
  · have h := integral_re hi
    simp only [he] at h
    exact h

end JointTests

namespace SymGaugeFreeData

variable (H : SymGaugeFreeData m)

/-- The continuous coefficient furnished by a real product test. -/
def traceWeight (ψ σ : Rm m → ℝ) (P Q : FI m) (x ω : Rm m) :=
  ψ x * σ ω * H.physCoef P Q x ω

lemma continuous_traceWeight {ψ σ : Rm m → ℝ} (hψ : Continuous ψ) (hσ : Continuous σ)
    (P Q : FI m) : Continuous (Function.uncurry (H.traceWeight ψ σ P Q)) :=
  ((hψ.comp continuous_fst).mul (hσ.comp continuous_snd)).mul (H.continuous_physCoef P Q)

lemma traceWeight_zero (ψ σ : Rm m → ℝ) (P Q : FI m) :
    ∀ x ∉ tsupport ψ, ∀ ω, H.traceWeight ψ σ P Q x ω = 0 :=
  fun x hx ω => by rw [traceWeight, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

/-- Product tests of the physical measure can be evaluated from the
matrix-defect entries with continuous joint weights. -/
lemma muPhys_product {ψ σ : Rm m → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hσ : Continuous σ) :
    ∫ z, ψ z.1 * σ z.2 ∂H.muPhys =
      -(1/4) * ∑ P, ∑ Q, ∫ z, H.traceWeight ψ σ P Q z.1 z.2 * (H.MD.D z Q P).re ∂H.MD.τ := by
  have hi (P Q) := (joint_re (H.continuous_traceWeight hψ hσ P Q) hc
    (H.traceWeight_zero ψ σ P Q) (H.MD.integrable Q P)).1
  rw [muPhys, integral_withDensity_eq_integral_toReal_smul H.measurable_physDensity.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [← integral_finsetSum Finset.univ (fun Q _ => hi _ Q)]
  rw [← integral_finsetSum _ (fun P _ => integrable_finsetSum _ fun Q _ => hi P Q),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [H.ae_physDensity_nonneg, H.ae_physDensity_eq] with z hz he
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul, he]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  rw [traceWeight]
  ring

/-- Locality of the physical stress measure. The hypotheses identify
only the base metric and the product tests of the local matrix defects. -/
theorem muPhys_overlap (K : SymGaugeFreeData m) {U : Set (Rm m)} (ho : IsOpen U)
    (hg : EqOn H.g K.g U)
    (hD : ∀ P Q (ψ σ : Rm m → ℂ), Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Continuous σ → ∫ z, ψ z.1 * σ z.2 * H.MD.D z P Q ∂H.MD.τ =
        ∫ z, ψ z.1 * σ z.2 * K.MD.D z P Q ∂K.MD.τ) :
    H.muPhys.restrict (Prod.fst ⁻¹' U) = K.muPhys.restrict (Prod.fst ⁻¹' U) := by
  refine restrict_eq_of_local_tests ho H.muPhys_lt_top K.muPhys_lt_top fun ψ σ h hu => ?_
  obtain ⟨hψ, hc, hσ, -, -⟩ := h
  rw [H.muPhys_product hψ hc hσ, K.muPhys_product hψ hc hσ]
  congr 1
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  have e : H.traceWeight ψ σ P Q = K.traceWeight ψ σ P Q := by
    funext x ω
    by_cases hx : x ∈ tsupport ψ
    · rw [traceWeight, traceWeight, physCoef, physCoef, hg (hu hx)]
    rw [H.traceWeight_zero ψ σ P Q x hx, K.traceWeight_zero ψ σ P Q x hx]
  rw [← e]
  have hG := H.continuous_traceWeight hψ hσ P Q
  have hGK := H.traceWeight_zero ψ σ P Q
  rw [(joint_re hG hc hGK (H.MD.integrable Q P)).2, (joint_re hG hc hGK (K.MD.integrable Q P)).2]
  exact congrArg Complex.re (joint_of_product_tests (F := fun x ω => (H.traceWeight ψ σ P Q x ω : ℂ))
    (H.MD.integrable Q P) (K.MD.integrable Q P) (hD Q P)
    (Complex.continuous_ofReal.comp hG) hc (fun x hx ω => by simp [hGK x hx ω]) hu)

end SymGaugeFreeData


end VacuumTransport.Microlocal
