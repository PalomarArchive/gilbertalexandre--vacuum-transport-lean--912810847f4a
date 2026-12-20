module

public import VacuumTransport.Microlocal.Partition

/-!
# Gérard's microlocal defect measures

For a bounded weakly null sequence `u_k` in `L²(ℝ^m)` we construct, along a subsequence, a finite
positive Radon measure `μ` on `ℝ^m × 𝕊^{m−1}` with
`⟨u_k, ψ(x) σ(D/|D|) u_k⟩ → ∫ ψ(x) σ(ω) dμ(x, ω)` for all continuous compactly supported `ψ` and
continuous `σ`, hence `⟨u_k, Op(a) u_k⟩ → ∫ a dμ` for every order-zero symbol `a`. This file
carries steps 1–4 below; steps 5–6 and the final statements (`exists_defectMeasure`,
`exists_defectMeasure_op`, and the vector-valued `exists_matrixDefectMeasure`, which produces a
positive semidefinite matrix of measures) are in `VacuumTransport.Microlocal.Gerard`.

## The proof

1. **Quadratic forms** `qf v ψ σ = ⟨v, ψ σ(D) v⟩` are linear in `ψ` and in `σ`
   (`qf_add_left`, …), only depend on `σ` on the sphere, and are bounded by
   `‖v‖² sup|ψ| sup_{𝕊}|σ|` (`norm_qf_le`, `norm_qf_sub_le`).
2. **Extraction** (`exists_tentConvergent_subseq`): by compactness of `Πᵢ B̄(0, C²)` in the
   (metrizable) product topology over the countable family of tent pairs, a subsequence makes
   every `qf (u k) (tent n i) (tent n j)` converge.
3. **All symbols** (`TentConvergent.tendsto_Lf`): quasi-interpolation `ψ ≈ interp ψ`,
   `σ ≈ interpS σ` and the uniform bound make `qf (v k) ψ σ` Cauchy; its limit is `Lf v ψ σ`.
4. **Positivity** (`TentConvergent.Lf_nonneg`): for `ψ = θ² ≥ 0`, `σ ≥ 0`,
   `⟨v, θ² σ(D) v⟩ = ⟨θv, σ(D) θv⟩ + ⟨θv, [θ, σ(D)] v⟩`; the first term is `≥ 0` by Plancherel and
   the second tends to `0` by compactness of the commutator. For real `ψ, σ` the limit is real
   (`TentConvergent.im_Lf_eq_zero`).
5. **The functional** on `C_c(ℝ^m × 𝕊^{m−1})`: `Λ f = lim_n Σⱼ Lf (f(·, ωⱼ), tentⱼ)` over a
   tent partition of unity on the sphere. Positivity of `Lf` on nonnegative product symbols
   bounds `|A_n f − A_{n'} f|` by `ε Lf(θ, 1)` through the refinement `tentⱼ = Σₗ tentⱼ tent'ₗ`,
   so the limit exists, and it is linear and positive.
6. **Riesz–Markov–Kakutani** (`RealRMK.rieszMeasure`) turns `Λ` into `μ`; `Λ(ψ ⊗ σ) = Lf v ψ σ`
   identifies the limits, and inner regularity bounds the total mass by `sup ‖u_k‖²`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric ComplexConjugate
open scoped ENNReal

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### Quadratic forms -/

/-- The quadratic form `⟨v, ψ σ(D) v⟩` of the quantized product symbol `ψ(x) σ(ξ/|ξ|)`. -/
def qf (v : L2 m) (ψ σ : Rm m → ℂ) : ℂ := inner ℂ v (mulOp ψ (fmult (homExt σ) v))

lemma qf_congr_sphere (v : L2 m) (ψ : Rm m → ℂ) {σ τ : Rm m → ℂ}
    (h : ∀ ω : Rm m, ‖ω‖ = 1 → σ ω = τ ω) : qf v ψ σ = qf v ψ τ := by
  rw [qf, qf, homExt_congr h]

lemma qf_add_left (v : L2 m) {ψ₁ ψ₂ : Rm m → ℂ} (h₁ : Bdd ψ₁) (h₂ : Bdd ψ₂) (σ : Rm m → ℂ) :
    qf v (fun x => ψ₁ x + ψ₂ x) σ = qf v ψ₁ σ + qf v ψ₂ σ := by
  simp only [qf, mulOp_add h₁ h₂, add_apply, inner_add_right]

lemma qf_smul_left (v : L2 m) {ψ : Rm m → ℂ} (h : Bdd ψ) (c : ℂ) (σ : Rm m → ℂ) :
    qf v (fun x => c * ψ x) σ = c * qf v ψ σ := by
  simp only [qf, mulOp_smul h, smul_apply, inner_smul_right]

lemma qf_sub_left (v : L2 m) {ψ₁ ψ₂ : Rm m → ℂ} (h₁ : Bdd ψ₁) (h₂ : Bdd ψ₂) (σ : Rm m → ℂ) :
    qf v (fun x => ψ₁ x - ψ₂ x) σ = qf v ψ₁ σ - qf v ψ₂ σ := by
  simp only [qf, mulOp_sub h₁ h₂, sub_apply, inner_sub_right]

lemma qf_sum_left (v : L2 m) {ι : Type*} (s : Finset ι) {ψ : ι → Rm m → ℂ}
    (h : ∀ i ∈ s, Bdd (ψ i)) (σ : Rm m → ℂ) :
    qf v (fun x => ∑ i ∈ s, ψ i x) σ = ∑ i ∈ s, qf v (ψ i) σ := by
  simp only [qf, mulOp_sum s h, sum_apply, inner_sum]

lemma qf_add_right (v : L2 m) (ψ : Rm m → ℂ) {σ₁ σ₂ : Rm m → ℂ} (h₁ : Continuous σ₁)
    (h₂ : Continuous σ₂) : qf v ψ (fun ω => σ₁ ω + σ₂ ω) = qf v ψ σ₁ + qf v ψ σ₂ := by
  simp only [qf, homExt_add, fmult_add (bdd_homExt h₁) (bdd_homExt h₂), add_apply, map_add,
    inner_add_right]

lemma qf_sub_right (v : L2 m) (ψ : Rm m → ℂ) {σ₁ σ₂ : Rm m → ℂ} (h₁ : Continuous σ₁)
    (h₂ : Continuous σ₂) : qf v ψ (fun ω => σ₁ ω - σ₂ ω) = qf v ψ σ₁ - qf v ψ σ₂ := by
  simp only [qf, homExt_sub, fmult_sub (bdd_homExt h₁) (bdd_homExt h₂), sub_apply, map_sub,
    inner_sub_right]

lemma qf_smul_right (v : L2 m) (ψ : Rm m → ℂ) {σ : Rm m → ℂ} (h : Continuous σ) (c : ℂ) :
    qf v ψ (fun ω => c * σ ω) = c * qf v ψ σ := by
  simp only [qf, homExt_const_mul, fmult_smul (bdd_homExt h), smul_apply,
    map_smul, inner_smul_right]

lemma qf_sum_right (v : L2 m) (ψ : Rm m → ℂ) {ι : Type*} (s : Finset ι) {σ : ι → Rm m → ℂ}
    (h : ∀ i ∈ s, Continuous (σ i)) :
    qf v ψ (fun ω => ∑ i ∈ s, σ i ω) = ∑ i ∈ s, qf v ψ (σ i) := by
  simp only [qf, homExt_sum, fmult_sum s fun i hi => bdd_homExt (h i hi),
    sum_apply, map_sum, inner_sum]

lemma qf_zero_right (v : L2 m) (ψ : Rm m → ℂ) : qf v ψ (fun _ => 0) = 0 := by
  have := qf_smul_right v ψ (continuous_const (y := (0 : ℂ))) 0
  simpa using this

/-- `|⟨v, ψ σ(D) v⟩| ≤ ‖v‖² B sup_𝕊|σ|` for `|ψ| ≤ B`. -/
lemma norm_qf_le (v : L2 m) {ψ : Rm m → ℂ} (hψ : Bdd ψ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖ψ x‖ ≤ B) {σ : Rm m → ℂ} (hσ : Continuous σ) :
    ‖qf v ψ σ‖ ≤ ‖v‖ ^ 2 * (B * supS σ) := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := (mulOp ψ ∘L fmult (homExt σ)).le_opNorm v
  have h2 : ‖mulOp ψ ∘L fmult (homExt σ)‖ ≤ B * supS σ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_mulOp_le hψ hB0 hB)
      (norm_fmult_homExt_le hσ) (norm_nonneg _) hB0)
  calc ‖v‖ * ‖mulOp ψ (fmult (homExt σ) v)‖ ≤ ‖v‖ * ((B * supS σ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
          (norm_nonneg _)
    _ = ‖v‖ ^ 2 * (B * supS σ) := by ring

/-- The joint continuity estimate
`|qf v ψ σ − qf v ψ' σ'| ≤ ‖v‖² (B₁ sup_𝕊|σ| + B₂ sup_𝕊|σ − σ'|)`. -/
lemma norm_qf_sub_le (v : L2 m) {ψ ψ' : Rm m → ℂ} (hψ : Bdd ψ) (hψ' : Bdd ψ') {B₁ B₂ : ℝ}
    (hB₁0 : 0 ≤ B₁) (hB₁ : ∀ x, ‖ψ x - ψ' x‖ ≤ B₁) (hB₂0 : 0 ≤ B₂) (hB₂ : ∀ x, ‖ψ' x‖ ≤ B₂)
    {σ σ' : Rm m → ℂ} (hσ : Continuous σ) (hσ' : Continuous σ') :
    ‖qf v ψ σ - qf v ψ' σ'‖ ≤ ‖v‖ ^ 2 * (B₁ * supS σ + B₂ * supS (fun ω => σ ω - σ' ω)) := by
  have e : qf v ψ σ - qf v ψ' σ' = qf v (fun x => ψ x - ψ' x) σ +
      qf v ψ' (fun ω => σ ω - σ' ω) := by
    rw [qf_sub_left v hψ hψ', qf_sub_right v ψ' hσ hσ']
    ring
  rw [e, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_qf_le v (hψ.sub hψ') hB₁0 hB₁ hσ)
    (norm_qf_le v hψ' hB₂0 hB₂ (hσ.sub hσ')))

/-! ### Tents as complex symbols -/

/-- The dyadic-free scale `δ_n = 1/(n + 1)`. -/
def δn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma δn_pos (n : ℕ) : 0 < δn n := by unfold δn; positivity

lemma tendsto_δn : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The complex tent `tent δ i` as a symbol. -/
def tc (δ : ℝ) (i : Fin m → ℤ) (x : Rm m) : ℂ := (tent δ i x : ℂ)

lemma continuous_tc (δ : ℝ) (i : Fin m → ℤ) : Continuous (tc δ i) :=
  Complex.continuous_ofReal.comp (continuous_tent δ i)

lemma norm_tc_le (δ : ℝ) (i : Fin m → ℤ) (x : Rm m) : ‖tc δ i x‖ ≤ 1 := by
  rw [tc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _ _)]
  exact tent_le_one _ _ _

lemma bdd_tc (δ : ℝ) (i : Fin m → ℤ) : Bdd (tc δ i) :=
  ⟨(continuous_tc δ i).aestronglyMeasurable, 1, norm_tc_le δ i⟩

/-- **Expansion on interpolants**: `qf v (I ψ) (J σ) = Σᵢ Σⱼ ψ(δi) σ(δj/|δj|) qf v tentᵢ tentⱼ`. -/
lemma qf_interp (v : L2 m) (δ : ℝ) (N : ℕ) (ψ : Rm m → ℂ) (δ' : ℝ) (N' : ℕ) (σ : Rm m → ℂ) :
    qf v (interp δ N ψ) (interpS δ' N' σ) = ∑ i ∈ box N, ∑ j ∈ box N',
      ψ (gridPt δ i) * σ (‖gridPt δ' j‖⁻¹ • gridPt δ' j) * qf v (tc δ i) (tc δ' j) := by
  have h1 : interp δ N ψ = fun x => ∑ i ∈ box N, ψ (gridPt δ i) * tc δ i x := rfl
  have h2 : interpS δ' N' σ = fun ω => ∑ j ∈ box N',
      σ (‖gridPt δ' j‖⁻¹ • gridPt δ' j) * tc δ' j ω := rfl
  rw [h1, qf_sum_left v _ fun i _ => (bdd_tc δ i).smul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qf_smul_left v (bdd_tc δ i), h2, qf_sum_right v _ (box N')
    (σ := fun j ω => σ (‖gridPt δ' j‖⁻¹ • gridPt δ' j) * tc δ' j ω) fun j _ =>
    continuous_const.mul (continuous_tc δ' j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [qf_smul_right v _ (continuous_tc δ' j)]
  ring

/-! ### Convergence on the tent family -/

/-- A weakly null sequence whose quadratic forms converge on every pair of tents of equal scale. -/
structure TentConvergent (v : ℕ → L2 m) : Prop where
  wnull : WeaklyNull v
  conv : ∀ (n : ℕ) (i j : Fin m → ℤ), ∃ l : ℂ,
    Tendsto (fun k => qf (v k) (tc (δn n) i) (tc (δn n) j)) atTop (𝓝 l)

/-- **Diagonal extraction** over the countable family of tent pairs. -/
theorem exists_tentConvergent_subseq {u : ℕ → L2 m} (hu : WeaklyNull u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TentConvergent (u ∘ φ) := by
  obtain ⟨C, hC0, hC⟩ := hu.norm_le
  set ι := ℕ × (Fin m → ℤ) × (Fin m → ℤ)
  set F : ℕ → ι → ℂ := fun k p => qf (u k) (tc (δn p.1) p.2.1) (tc (δn p.1) p.2.2)
  have hF : ∀ k, F k ∈ Set.pi Set.univ fun _ : ι => closedBall (0 : ℂ) (C ^ 2) := by
    intro k p _
    rw [mem_closedBall_zero_iff]
    refine (norm_qf_le (u k) (bdd_tc _ _) zero_le_one (norm_tc_le _ _)
      (continuous_tc _ _)).trans ?_
    have hs : supS (tc (m := m) (δn p.1) p.2.2) ≤ 1 :=
      supS_le zero_le_one fun ω _ => norm_tc_le _ _ ω
    have hs0 := supS_nonneg (tc (m := m) (δn p.1) p.2.2)
    have hk := pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
    calc ‖u k‖ ^ 2 * (1 * supS (tc (δn p.1) p.2.2)) ≤ ‖u k‖ ^ 2 * (1 * 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C ^ 2 := by linarith
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) (C ^ 2)).tendsto_subseq hF
  refine ⟨φ, hφ, hu.comp hφ, fun n i j => ⟨L (n, i, j), ?_⟩⟩
  exact (tendsto_pi_nhds.mp hL) (n, i, j)

/-- The **limit form** `Lf v ψ σ = lim_k qf (v k) ψ σ` (junk value if the limit does not exist). -/
def Lf (v : ℕ → L2 m) (ψ σ : Rm m → ℂ) : ℂ := limUnder atTop fun k => qf (v k) ψ σ

lemma cauchySeq_of_approx {a : ℕ → ℂ}
    (h : ∀ ε > 0, ∃ b : ℕ → ℂ, (∃ l, Tendsto b atTop (𝓝 l)) ∧ ∀ k, ‖a k - b k‖ ≤ ε) :
    CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨b, ⟨l, hl⟩, hab⟩ := h (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 4) (by positivity)
  refine ⟨N, fun p hp q hq => ?_⟩
  have h1 := hab p
  have h2 := hab q
  have h3 := hN p hp q hq
  rw [dist_eq_norm] at h3 ⊢
  calc ‖a p - a q‖ = ‖(a p - b p) + (b p - b q) - (a q - b q)‖ := by ring_nf
    _ ≤ ‖a p - b p‖ + ‖b p - b q‖ + ‖a q - b q‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- Uniform continuity data of a continuous compactly supported `ψ` and a box size covering its
support: at every fine enough scale the spatial quasi-interpolant is `ε`-close. -/
lemma exists_interp_approx {ψ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ N : ℕ,
      ∀ x, ‖ψ x - interp (δn n) N ψ x‖ ≤ ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.mp
    (hψs.uniformContinuous_of_continuous hψ) ε hε
  obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.sqrt m * δn n < η := by
    have h := tendsto_δn.const_mul (Real.sqrt m)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ⟨(n + 1) * (⌈R⌉₊ + 1) + 1, fun x => ?_⟩⟩
  refine norm_sub_interp_le (δn_pos n) hε.le (fun x hx j => ?_) (fun x y hxy => ?_) x
  · have hxR : ‖x‖ ≤ R := by
      have := hR (subset_tsupport ψ hx)
      rwa [mem_closedBall_zero_iff] at this
    refine (abs_coord_le_norm x j).trans (hxR.trans ?_)
    have : δn n * ((((n + 1) * (⌈R⌉₊ + 1) + 1 : ℕ) : ℝ) - 1) = (⌈R⌉₊ : ℝ) + 1 := by
      unfold δn; push_cast; field_simp; ring
    rw [this]
    linarith [Nat.le_ceil R]
  · rw [← dist_eq_norm]
    exact (hηε (hxy.trans_lt (hn₀ n hn))).le

/-- At every fine enough scale the spherical quasi-interpolant is `ε`-close on the sphere. -/
lemma exists_interpS_approx {σ : Rm m → ℂ} (hσ : Continuous σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω : Rm m, ‖ω‖ = 1 → ‖σ ω - interpS (δn n) (n + 3) σ ω‖ ≤ ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : Rm m) 1).uniformContinuousOn_of_continuous hσ.continuousOn) ε hε
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 * (Real.sqrt m * δn n) < min η 1 := by
    have h := (tendsto_δn.const_mul (Real.sqrt m)).const_mul 2
    rw [mul_zero, mul_zero] at h
    exact (h.eventually (gt_mem_nhds (lt_min hη one_pos))).exists_forall_of_atTop
  refine ⟨n₀, fun n hn ω hω => ?_⟩
  have h1 := hn₀ n hn
  have hm := min_le_left η 1
  have hm1 := min_le_right η 1
  refine norm_sub_interpS_le (δn_pos n) (by nlinarith [Real.sqrt_nonneg m, δn_pos n]) ?_
    (fun ω ω' hω hω' hd => ?_) hω
  · unfold δn; push_cast; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  · rw [← dist_eq_norm]
    exact (hηε ω (mem_sphere_zero_iff_norm.mpr hω) ω' (mem_sphere_zero_iff_norm.mpr hω')
      (by linarith)).le

lemma homExt_ofReal_eq (s : Rm m → ℝ) :
    homExt (fun ω => (s ω : ℂ)) = fun ξ => (((fun ξ : Rm m => if ξ = 0 then 0 else
      s (‖ξ‖⁻¹ • ξ)) ξ : ℝ) : ℂ) :=
  homExt_ofReal s

lemma adjoint_fmult_homExt_real {s : Rm m → ℝ} (hs : Continuous s) :
    ContinuousLinearMap.adjoint (fmult (homExt fun ω => (s ω : ℂ))) =
      fmult (homExt fun ω => (s ω : ℂ)) := by
  have hsc : Continuous fun ω => (s ω : ℂ) := Complex.continuous_ofReal.comp hs
  rw [adjoint_fmult (bdd_homExt hsc), ← homExt_conj]
  simp only [Complex.conj_ofReal]

namespace TentConvergent

variable {v : ℕ → L2 m} (hv : TentConvergent v)

include hv

lemma bound : ∃ C, 0 ≤ C ∧ ∀ k, ‖v k‖ ≤ C := hv.wnull.norm_le

/-- **Convergence for every product symbol**: `qf (v k) ψ σ → Lf v ψ σ` for continuous compactly
supported `ψ` and continuous `σ`. -/
theorem tendsto_Lf {ψ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {σ : Rm m → ℂ} (hσ : Continuous σ) :
    Tendsto (fun k => qf (v k) ψ σ) atTop (𝓝 (Lf v ψ σ)) := by
  obtain ⟨C, hC0, hC⟩ := hv.bound
  have hψB := bdd_of_compactSupport hψ hψs
  obtain ⟨Bψ₀, hBψ₀⟩ := hψB.2
  set Bψ := max Bψ₀ 0
  have hBψ : ∀ x, ‖ψ x‖ ≤ Bψ := fun x => (hBψ₀ x).trans (le_max_left _ _)
  obtain ⟨Bσ₀, hBσ₀⟩ := (isCompact_closedBall (0 : Rm m) 1).exists_bound_of_continuousOn
    hσ.continuousOn
  set Bσ := max Bσ₀ 0
  have hBσ : ∀ ω : Rm m, ‖ω‖ ≤ 1 → ‖σ ω‖ ≤ Bσ := fun ω hω =>
    (hBσ₀ ω (mem_closedBall_zero_iff.mpr hω)).trans (le_max_left _ _)
  have hcauchy : CauchySeq fun k => qf (v k) ψ σ := by
    refine cauchySeq_of_approx fun ε hε => ?_
    set ε₁ := ε / ((C ^ 2 + 1) * (Bσ + Bψ + 1)) with hε₁
    have hε₁0 : 0 < ε₁ := by positivity
    obtain ⟨n₁, hn₁⟩ := exists_interp_approx hψ hψs hε₁0
    obtain ⟨n₂, hn₂⟩ := exists_interpS_approx hσ hε₁0
    set n := max n₁ n₂
    obtain ⟨N, hN⟩ := hn₁ n (le_max_left _ _)
    have hS := hn₂ n (le_max_right _ _)
    refine ⟨fun k => qf (v k) (interp (δn n) N ψ) (interpS (δn n) (n + 3) σ), ?_, fun k => ?_⟩
    · simp only [qf_interp]
      choose l hl using hv.conv n
      exact ⟨_, tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hl i j).const_mul _⟩
    · have hIB : Bdd (interp (δn n) N ψ) :=
        Bdd.sum _ fun i _ => (bdd_tc _ i).smul _
      have hIc : Continuous (interpS (m := m) (δn n) (n + 3) σ) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_tc _ j)
      refine (norm_qf_sub_le (v k) hψB hIB hε₁0.le hN (le_max_right _ _)
        (norm_interp_le _ _ hBψ) hσ hIc).trans ?_
      have hs1 : supS σ ≤ Bσ := supS_le (le_max_right _ _) fun ω hω => hBσ ω hω.le
      have hs2 : supS (fun ω => σ ω - interpS (δn n) (n + 3) σ ω) ≤ ε₁ :=
        supS_le hε₁0.le fun ω hω => hS ω hω
      have hk : ‖v k‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
      have hsupS0 := supS_nonneg σ
      have hsupS1 := supS_nonneg (fun ω => σ ω - interpS (δn n) (n + 3) σ ω)
      have hBσ0 : 0 ≤ Bσ := le_max_right _ _
      have hBψ0 : 0 ≤ Bψ := le_max_right _ _
      have key : (C ^ 2 + 1) * (ε₁ * Bσ + Bψ * ε₁) = ε * ((Bσ + Bψ) / (Bσ + Bψ + 1)) := by
        rw [hε₁]; field_simp
      have hfrac : (Bσ + Bψ) / (Bσ + Bψ + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc ‖v k‖ ^ 2 * (ε₁ * supS σ + Bψ * supS (fun ω => σ ω -
            interpS (δn n) (n + 3) σ ω)) ≤ (C ^ 2 + 1) * (ε₁ * Bσ + Bψ * ε₁) := by
            refine mul_le_mul (by linarith) (add_le_add (mul_le_mul_of_nonneg_left hs1 hε₁0.le)
              (mul_le_mul_of_nonneg_left hs2 hBψ0)) (by positivity) (by positivity)
        _ ≤ ε := by rw [key]; nlinarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact tendsto_nhds_limUnder ⟨l, hl⟩

/-! #### Algebraic properties of the limit form -/

lemma Lf_congr_sphere (ψ : Rm m → ℂ) {σ τ : Rm m → ℂ} (h : ∀ ω : Rm m, ‖ω‖ = 1 → σ ω = τ ω) :
    Lf v ψ σ = Lf v ψ τ := by
  simp only [Lf, qf_congr_sphere _ ψ h]

lemma Lf_add_left {ψ₁ ψ₂ : Rm m → ℂ} (h₁ : Continuous ψ₁) (h₁s : HasCompactSupport ψ₁)
    (h₂ : Continuous ψ₂) (h₂s : HasCompactSupport ψ₂) {σ : Rm m → ℂ} (hσ : Continuous σ) :
    Lf v (fun x => ψ₁ x + ψ₂ x) σ = Lf v ψ₁ σ + Lf v ψ₂ σ := by
  refine tendsto_nhds_unique (hv.tendsto_Lf (ψ := fun x => ψ₁ x + ψ₂ x) (h₁.add h₂)
    (h₁s.add h₂s) hσ) ?_
  simpa only [qf_add_left _ (bdd_of_compactSupport h₁ h₁s) (bdd_of_compactSupport h₂ h₂s)] using
    (hv.tendsto_Lf h₁ h₁s hσ).add (hv.tendsto_Lf h₂ h₂s hσ)

lemma Lf_smul_left {ψ : Rm m → ℂ} (h : Continuous ψ) (hs : HasCompactSupport ψ) (c : ℂ)
    {σ : Rm m → ℂ} (hσ : Continuous σ) : Lf v (fun x => c * ψ x) σ = c * Lf v ψ σ := by
  refine tendsto_nhds_unique (hv.tendsto_Lf (ψ := fun x => c * ψ x) (continuous_const.mul h)
    hs.mul_left hσ) ?_
  simpa only [qf_smul_left _ (bdd_of_compactSupport h hs)] using (hv.tendsto_Lf h hs hσ).const_mul c

lemma Lf_sub_left {ψ₁ ψ₂ : Rm m → ℂ} (h₁ : Continuous ψ₁) (h₁s : HasCompactSupport ψ₁)
    (h₂ : Continuous ψ₂) (h₂s : HasCompactSupport ψ₂) {σ : Rm m → ℂ} (hσ : Continuous σ) :
    Lf v (fun x => ψ₁ x - ψ₂ x) σ = Lf v ψ₁ σ - Lf v ψ₂ σ := by
  refine tendsto_nhds_unique (hv.tendsto_Lf (ψ := fun x => ψ₁ x - ψ₂ x) (h₁.sub h₂)
    (h₁s.sub h₂s) hσ) ?_
  simpa only [qf_sub_left _ (bdd_of_compactSupport h₁ h₁s) (bdd_of_compactSupport h₂ h₂s)] using
    (hv.tendsto_Lf h₁ h₁s hσ).sub (hv.tendsto_Lf h₂ h₂s hσ)

lemma Lf_add_right {ψ : Rm m → ℂ} (h : Continuous ψ) (hs : HasCompactSupport ψ)
    {σ₁ σ₂ : Rm m → ℂ} (h₁ : Continuous σ₁) (h₂ : Continuous σ₂) :
    Lf v ψ (fun ω => σ₁ ω + σ₂ ω) = Lf v ψ σ₁ + Lf v ψ σ₂ := by
  refine tendsto_nhds_unique (hv.tendsto_Lf h hs (h₁.add h₂)) ?_
  simpa only [qf_add_right _ ψ h₁ h₂] using (hv.tendsto_Lf h hs h₁).add (hv.tendsto_Lf h hs h₂)

lemma Lf_sub_right {ψ : Rm m → ℂ} (h : Continuous ψ) (hs : HasCompactSupport ψ)
    {σ₁ σ₂ : Rm m → ℂ} (h₁ : Continuous σ₁) (h₂ : Continuous σ₂) :
    Lf v ψ (fun ω => σ₁ ω - σ₂ ω) = Lf v ψ σ₁ - Lf v ψ σ₂ := by
  refine tendsto_nhds_unique (hv.tendsto_Lf h hs (h₁.sub h₂)) ?_
  simpa only [qf_sub_right _ ψ h₁ h₂] using (hv.tendsto_Lf h hs h₁).sub (hv.tendsto_Lf h hs h₂)

lemma Lf_smul_right {ψ : Rm m → ℂ} (h : Continuous ψ) (hs : HasCompactSupport ψ)
    {σ : Rm m → ℂ} (hσ : Continuous σ) (c : ℂ) : Lf v ψ (fun ω => c * σ ω) = c * Lf v ψ σ := by
  refine tendsto_nhds_unique (hv.tendsto_Lf h hs (continuous_const.mul hσ)) ?_
  simpa only [qf_smul_right _ ψ hσ] using (hv.tendsto_Lf h hs hσ).const_mul c

lemma Lf_sum_right {ψ : Rm m → ℂ} (h : Continuous ψ) (hs : HasCompactSupport ψ) {ι : Type*}
    (S : Finset ι) {σ : ι → Rm m → ℂ} (hσ : ∀ i ∈ S, Continuous (σ i)) :
    Lf v ψ (fun ω => ∑ i ∈ S, σ i ω) = ∑ i ∈ S, Lf v ψ (σ i) := by
  refine tendsto_nhds_unique (hv.tendsto_Lf h hs (continuous_finsetSum _ hσ)) ?_
  simpa only [qf_sum_right _ ψ S hσ] using
    tendsto_finsetSum S fun i hi => hv.tendsto_Lf h hs (hσ i hi)

lemma Lf_zero_right (ψ : Rm m → ℂ) : Lf v ψ (fun _ => 0) = 0 := by
  simp only [Lf, qf_zero_right]
  exact tendsto_const_nhds.limUnder_eq

/-- `|Lf v ψ σ| ≤ C² B sup_𝕊 |σ|`. -/
lemma norm_Lf_le {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) {ψ : Rm m → ℂ} (h : Continuous ψ)
    (hs : HasCompactSupport ψ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖ψ x‖ ≤ B) {σ : Rm m → ℂ}
    (hσ : Continuous σ) : ‖Lf v ψ σ‖ ≤ C ^ 2 * (B * supS σ) := by
  refine le_of_tendsto (tendsto_norm.comp (hv.tendsto_Lf h hs hσ))
    (Eventually.of_forall fun k => ?_)
  refine (norm_qf_le (v k) (bdd_of_compactSupport h hs) hB0 hB hσ).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC k) 2)
    (mul_nonneg hB0 (supS_nonneg σ))

/-! #### Positivity and reality -/

/-- **Positivity** (the Gårding step): `Lf v ψ σ ≥ 0` for `ψ ≥ 0` and `σ ≥ 0` on the sphere. -/
theorem Lf_nonneg {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) {s : Rm m → ℝ} (hs : Continuous s)
    (hs0 : ∀ ω : Rm m, ‖ω‖ = 1 → 0 ≤ s ω) :
    0 ≤ (Lf v (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ))).re ∧
      (Lf v (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ))).im = 0 := by
  obtain ⟨C, hC0, hC⟩ := hv.bound
  set θr : Rm m → ℝ := fun x => Real.sqrt (g x) with hθr
  set θ : Rm m → ℂ := fun x => (θr x : ℂ) with hθ
  have hθc : Continuous θ := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hg)
  have hθs : HasCompactSupport θ := by
    refine (hgs.comp_left Complex.ofReal_zero).mono fun x hx => ?_
    simp only [Function.mem_support, Function.comp_apply, Complex.ofReal_ne_zero, ne_eq,
      hθ, hθr] at hx ⊢
    intro h0; exact hx (by rw [h0, Real.sqrt_zero])
  have hθB : Bdd θ := bdd_of_compactSupport hθc hθs
  obtain ⟨Bθ₀, hBθ₀⟩ := hθB.2
  have hgc : Continuous fun x => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have hgcs : HasCompactSupport fun x => (g x : ℂ) := hgs.comp_left Complex.ofReal_zero
  have hsc : Continuous fun ω => (s ω : ℂ) := Complex.continuous_ofReal.comp hs
  set F := fmult (homExt fun ω => (s ω : ℂ)) with hF
  have hsq : mulOp (fun x => (g x : ℂ)) = mulOp θ ∘L mulOp θ := by
    rw [← mulOp_mul hθB hθB]
    congr 1; funext x
    simp only [hθ, hθr, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg0 x)]
  set Cm := mulOp θ ∘L F - F ∘L mulOp θ with hCm
  have hCC : IsCC Cm := isCC_commutator_of_compactSupport hθc hθs (bdd_homExt hsc)
    (slowlyVarying_homExt hsc)
  have hsplit : ∀ k, qf (v k) (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ)) =
      inner ℂ (mulOp θ (v k)) (F (mulOp θ (v k))) + inner ℂ (mulOp θ (v k)) (Cm (v k)) := by
    intro k
    rw [qf, hsq, ContinuousLinearMap.comp_apply, inner_mulOp_real_swap (g := θr) hθB, ← inner_add_right]
    congr 1
    simp only [hCm, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  have hb : Tendsto (fun k => inner ℂ (mulOp θ (v k)) (Cm (v k))) atTop (𝓝 0) := by
    have h1 := (tendsto_norm_zero.comp (hCC v hv.wnull)).const_mul (max Bθ₀ 0 * C)
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun k => ?_) h1
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mulOp_apply_le hθB (fun x => (hBθ₀ x).trans (le_max_left _ _)) _).trans
      (mul_le_mul_of_nonneg_left (hC k) (le_max_right _ _))
  have ha := (hv.tendsto_Lf hgc hgcs hsc).sub hb
  rw [sub_zero] at ha
  have ha' : Tendsto (fun k => inner ℂ (mulOp θ (v k)) (F (mulOp θ (v k)))) atTop
      (𝓝 (Lf v (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ)))) :=
    ha.congr fun k => by rw [hsplit k]; ring
  have hFr : F = fmult (fun ξ => (((fun ξ : Rm m => if ξ = 0 then 0 else
      s (‖ξ‖⁻¹ • ξ)) ξ : ℝ) : ℂ)) := by rw [hF, homExt_ofReal_eq]
  have hrB : Bdd (fun ξ => (((fun ξ : Rm m => if ξ = 0 then 0 else
      s (‖ξ‖⁻¹ • ξ)) ξ : ℝ) : ℂ)) := by rw [← homExt_ofReal_eq]; exact bdd_homExt hsc
  have hr0 : ∀ ξ : Rm m, 0 ≤ (fun ξ : Rm m => if ξ = 0 then 0 else s (‖ξ‖⁻¹ • ξ)) ξ := by
    intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ]
    · simp only [hξ, ↓reduceIte]; exact hs0 _ (norm_normalize hξ)
  constructor
  · refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp ha') fun k => ?_
    simp only [Function.comp_apply, hFr]
    exact re_inner_fmult_nonneg hrB hr0 _
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ha') ?_
    refine tendsto_const_nhds.congr fun k => ?_
    simp only [Function.comp_apply, hFr]
    exact (im_inner_fmult_eq_zero hrB _).symm

/-- **Reality**: `Lf v ψ σ` is real for real `ψ` and `σ`. -/
theorem im_Lf_eq_zero {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    {s : Rm m → ℝ} (hs : Continuous s) :
    (Lf v (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ))).im = 0 := by
  have hgc : Continuous fun x => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have hgcs : HasCompactSupport fun x => (g x : ℂ) := hgs.comp_left Complex.ofReal_zero
  have hsc : Continuous fun ω => (s ω : ℂ) := Complex.continuous_ofReal.comp hs
  have hgB := bdd_of_compactSupport hgc hgcs
  set F := fmult (homExt fun ω => (s ω : ℂ))
  set Cm := mulOp (fun x => (g x : ℂ)) ∘L F - F ∘L mulOp (fun x => (g x : ℂ)) with hCm
  have hCC : IsCC Cm := isCC_commutator_of_compactSupport hgc hgcs (bdd_homExt hsc)
    (slowlyVarying_homExt hsc)
  have hdiff : ∀ k, qf (v k) (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ)) -
      conj (qf (v k) (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ))) = inner ℂ (v k) (Cm (v k)) := by
    intro k
    have h1 : conj (qf (v k) (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ))) =
        inner ℂ (v k) (F (mulOp (fun x => (g x : ℂ)) (v k))) := by
      rw [qf, inner_conj_symm, ← inner_mulOp_real_swap (g := g) hgB,
        ← ContinuousLinearMap.adjoint_inner_left F, adjoint_fmult_homExt_real hs]
    rw [h1, qf, hCm, sub_apply, inner_sub_right]
    rfl
  have h0 := hCC.inner_tendsto hv.wnull
  have him : Tendsto (fun k => (((2 * (qf (v k) (fun x => (g x : ℂ))
      (fun ω => (s ω : ℂ))).im : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) :=
    h0.congr fun k => by rw [← hdiff k, Complex.sub_conj]
  have h3 : Tendsto (fun k => (((2 * (qf (v k) (fun x => (g x : ℂ))
      (fun ω => (s ω : ℂ))).im : ℝ) : ℂ))) atTop (𝓝 0) := by
    have := him.const_mul (-Complex.I)
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    rw [mul_comm _ Complex.I, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h4 := ((Complex.continuous_re.tendsto 0).comp h3).const_mul (1 / 2 : ℝ)
  simp only [Function.comp_def, Complex.ofReal_re, Complex.zero_re, mul_zero] at h4
  have him2 : Tendsto (fun k => (qf (v k) (fun x => (g x : ℂ))
      (fun ω => (s ω : ℂ))).im) atTop (𝓝 0) := h4.congr fun k => by ring
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp
    (hv.tendsto_Lf hgc hgcs hsc)) him2

end TentConvergent

end VacuumTransport.Microlocal
