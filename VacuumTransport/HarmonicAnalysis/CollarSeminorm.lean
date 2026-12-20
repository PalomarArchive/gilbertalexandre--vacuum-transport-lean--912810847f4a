module

public import VacuumTransport.HarmonicAnalysis.CollarPartition
public import VacuumTransport.HarmonicAnalysis.JointTranslation

/-!
# Angular seminorms of the signed diagonal collar

Use the two gnomonic coordinates at scale `8δ`. Every positive-order derivative
of the smooth angular coefficient gains a factor `δ`. Its value on the support
of the collar is small by the signed diagonal cancellation. The cutoff itself has
bounded rescaled derivatives because the positive-order derivatives of each
direction map absorb its inverse power of the aperture.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Nat

noncomputable section
namespace VacuumTransport

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Pairs on which both angular variables are defined. -/
def angularDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {0}ᶜ ×ˢ {0}ᶜ

lemma isOpen_angularDomain (m : ℕ) : IsOpen (angularDomain m) :=
  isClosed_singleton.isOpen_compl.prod isClosed_singleton.isOpen_compl

/-- Uniform derivative bounds along the two unit spheres. -/
theorem angular_bounds {G : E × E → ℝ} (h : ContDiffOn ℝ ∞ G (angularDomain m)) (N : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i ≤ N, ∀ x : E × E, ‖x.1‖ = 1 → ‖x.2‖ = 1 →
      ‖iteratedFDerivWithin ℝ i G (angularDomain m) x‖ ≤ A := by
  let U := sphere (0 : E) 1
  have hc : IsCompact (U ×ˢ U) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hsub : U ×ˢ U ⊆ angularDomain m := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    simp only [U, mem_sphere, dist_zero_right] at hu hv
    exact ⟨fun he => (norm_ne_zero_iff.mp (by rw [hu]; norm_num : ‖u‖ ≠ 0)) he,
      fun he => (norm_ne_zero_iff.mp (by rw [hv]; norm_num : ‖v‖ ≠ 0)) he⟩
  have hbd (i : ℕ) := hc.exists_bound_of_continuousOn
    ((h.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      (isOpen_angularDomain m).uniqueDiffOn).mono hsub)
  choose C hC using hbd
  refine ⟨(∑ i ∈ Finset.range (N + 1), |C i|) + 1, by positivity, fun i hi x hx hy => ?_⟩
  have hx' : x ∈ U ×ˢ U := by simp [U, hx, hy]
  exact (hC i x hx').trans ((le_abs_self _).trans ((Finset.single_le_sum
    (fun j _ => abs_nonneg (C j)) (Finset.mem_range.2 (by omega : i < N + 1))).trans
      (le_add_of_nonneg_right zero_le_one)))

private def projA : E2 →L[ℝ] E where
  toFun := pr₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pr₁

private def projB : E2 →L[ℝ] E where
  toFun := pr₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pr₂

private lemma projA_le : ‖(8:ℝ) • (projA (m := m))‖ ≤ 8 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  exact mul_le_of_le_one_right (by norm_num) (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => by rw [one_mul]; exact pr₁_norm_le z))

private lemma projB_le : ‖(8:ℝ) • (projB (m := m))‖ ≤ 8 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
  exact mul_le_of_le_one_right (by norm_num) (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun z => by rw [one_mul]; exact pr₂_norm_le z))

private def chartDir (δ : ℝ) (ν : E) (P : E2 →L[ℝ] E) (z : E2) : E := dirN (capT δ ν (P z))

private theorem chartDir_bound (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/100 → ∀ {ν : E}, ‖ν‖ = 1 →
      ∀ {P : E2 →L[ℝ] E}, ‖P‖ ≤ 8 → ∀ z : E2, ‖z‖ ≤ 2 →
      ∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i (chartDir δ ν P) z‖ ≤ (K * δ) ^ i := by
  obtain ⟨K, hK, hN⟩ := exists_bound_normalizer (m := m) N
  refine ⟨K * 8, by linarith, ?_⟩
  intro δ hδ hd ν hν P hP z hz i hi hi'
  have hL : ‖(δ • perpCLM ν) (P z)‖ ≤ 1 := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hδ.le]
    have hPz : ‖P z‖ ≤ 8 * 2 := (P.le_of_opNorm_le hP z).trans (by gcongr)
    calc _ ≤ δ * (1 * ‖P z‖) := by
              gcongr
              exact (perpCLM ν).le_of_opNorm_le (norm_perpCLM_le hν) _
         _ ≤ (1/100:ℝ) * (1 * (8 * 2)) := by gcongr
         _ ≤ 1 := by norm_num
  have h := norm_iteratedFDeriv_dirN_capT_le hν hδ.le hN hL hi'
  refine (norm_iteratedFDeriv_comp_clm_le (contDiff_dirN_capT hν δ) P z i).trans ?_
  calc _ ≤ K * δ ^ i * ‖P‖ ^ i := mul_le_mul_of_nonneg_right h (by positivity)
       _ ≤ K ^ i * δ ^ i * 8 ^ i := by
         have hK' := le_self_pow₀ hK (by omega : i ≠ 0)
         have hK0 : 0 ≤ K := by linarith
         gcongr
       _ = _ := by rw [mul_pow, mul_pow]; ring

private lemma bump_comp_bound (N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {U V : E2 → E},
      ContDiff ℝ ∞ U → ContDiff ℝ ∞ V → ∀ z : E2,
      (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i U z‖ ≤ (K * δ) ^ i) →
      (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i V z‖ ≤ (K * δ) ^ i) →
      ∀ r : ℝ, ‖r‖ ≤ 1 → ∀ i ≤ N,
        ‖iteratedFDeriv ℝ i (fun x => bumpSq (δ⁻¹ • (U x + r • V x))) z‖ ≤ B := by
  obtain ⟨M, hM, hB⟩ := exists_bound_bumpSq (F := E) N
  have hM' : 0 < M := by linarith
  have hK' : 0 < K := by linarith
  refine ⟨N ! * M * (2*K)^N, by positivity, ?_⟩
  intro δ hδ hd U V hU hV z u v r hr i hi
  let H := U + r • V
  have hH : ContDiff ℝ ∞ H := hU.add (hV.const_smul r)
  have hdH : ∀ j, 1 ≤ j → j ≤ i →
      ‖iteratedFDeriv ℝ j (fun x => δ⁻¹ • H x) z‖ ≤ (2*K)^j := by
    intro j hj hj'
    have hjN := hj'.trans hi
    rw [iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
    unfold H
    rw [iteratedFDeriv_add_apply (g := r • V) (hU.contDiffAt.of_le (by exact_mod_cast le_top))
      ((hV.const_smul r).contDiffAt.of_le (by exact_mod_cast le_top))]
    have hv : ‖iteratedFDeriv ℝ j (r • V) z‖ ≤ (K * δ)^j := by
      change ‖iteratedFDeriv ℝ j (fun x => r • V x) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hV.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (v j hj hjN)
    have hδpow : δ^j ≤ δ := pow_le_of_le_one hδ.le hd (by omega)
    calc _ ≤ (K*δ)^j + (K*δ)^j := (norm_add_le _ _).trans (add_le_add (u j hj hjN) hv)
         _ = 2 * K^j * δ^j := by rw [mul_pow]; ring
         _ ≤ 2^j * K^j * δ := by
           have : (2:ℝ) ≤ 2^j := le_self_pow₀ (by norm_num) (by omega)
           gcongr
         _ = _ := by rw [mul_pow]; ring
  refine (norm_iteratedFDeriv_comp_le (contDiff_bumpSq (F := E))
    (hH.const_smul δ⁻¹) (n := i) (by exact_mod_cast le_top) z (C := M) (D := 2*K)
    (fun j hj => hB j (hj.trans hi) _) hdH).trans ?_
  have : 1 ≤ 2*K := by linarith
  gcongr

private theorem collarCut_bound (N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {U V : E2 → E},
      ContDiff ℝ ∞ U → ContDiff ℝ ∞ V → ∀ z : E2,
      (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i U z‖ ≤ (K * δ) ^ i) →
      (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i V z‖ ≤ (K * δ) ^ i) →
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun x => collarCut δ (U x) (V x)) z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := bump_comp_bound (m := m) N hK
  refine ⟨B + B, by positivity, ?_⟩
  intro δ hδ hd U V hU hV z u v i hi
  have h1 := hb hδ hd hU hV z u v (-1) (by simp) i hi
  have h2 := hb hδ hd hU hV z u v 1 (by simp) i hi
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h1
  simp only [one_smul] at h2
  let f : E2 → ℝ := fun x => bumpSq (δ⁻¹ • (U x - V x))
  let g : E2 → ℝ := fun x => bumpSq (δ⁻¹ • (U x + V x))
  have hf : ContDiff ℝ ∞ f := contDiff_bumpSq.comp ((hU.sub hV).const_smul _)
  have hg : ContDiff ℝ ∞ g := contDiff_bumpSq.comp ((hU.add hV).const_smul _)
  change ‖iteratedFDeriv ℝ i (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma angularDomain_of_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u, v) ∈ angularDomain m :=
  ⟨norm_ne_zero_iff.mp (by rw [hu]; norm_num : ‖u‖ ≠ 0),
   norm_ne_zero_iff.mp (by rw [hv]; norm_num : ‖v‖ ≠ 0)⟩

private theorem angular_comp_bound {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain m))
    {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ u v| ≤ M * δ)
    (N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/100 → ∀ {U V : E2 → E},
      ContDiff ℝ ∞ U → ContDiff ℝ ∞ V → (∀ z, ‖U z‖ = 1) → (∀ z, ‖V z‖ = 1) →
      ∀ z : E2, (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i U z‖ ≤ (K * δ) ^ i) →
      (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i V z‖ ≤ (K * δ) ^ i) →
      (‖U z - V z‖ ≤ 2 * δ ∨ ‖U z + V z‖ ≤ 2 * δ) →
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun x => Ψ (U x) (V x)) z‖ ≤ C * δ := by
  obtain ⟨A, hA, hb⟩ := angular_bounds hΨ N
  have hK0 : 0 < K := by linarith
  refine ⟨M + N ! * A * K ^ N, by positivity, ?_⟩
  intro δ hδ hd U V hU hV hU1 hV1 z u v hz i hi
  by_cases hi0 : i = 0
  · rw [hi0, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (hnear δ hδ hd _ _ (hU1 z) (hV1 z) hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hδ.le)
  have hpair : Set.range (fun x => (U x, V x)) ⊆ angularDomain m := by
    rintro _ ⟨x, rfl⟩
    exact angularDomain_of_unit (hU1 x) (hV1 x)
  have h := norm_iteratedFDeriv_comp_le' hpair (isOpen_angularDomain m).uniqueDiffOn hΨ
    (hU.prodMk hV) (n := i) (by exact_mod_cast le_top) z (C := A) (D := K * δ)
    (fun j hj => hb j (hj.trans hi) _ (hU1 z) (hV1 z))
    (fun j hj hj' => by
      rw [iteratedFDeriv_prodMk hU.contDiffAt hV.contDiffAt (by exact_mod_cast le_top),
        ContinuousMultilinearMap.opNorm_prod]
      exact max_le (u j hj (hj'.trans hi)) (v j hj (hj'.trans hi)))
  refine h.trans ?_
  calc i ! * A * (K * δ) ^ i = i ! * A * K ^ i * δ ^ i := by rw [mul_pow]; ring
    _ ≤ N ! * A * K ^ N * δ := by
      have hδi : δ ^ i ≤ δ := pow_le_of_le_one hδ.le (by linarith) hi0
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) hδ.le

private lemma contDiff_collarCut (δ : ℝ) {U V : E2 → E} (hU : ContDiff ℝ ∞ U)
    (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ fun x => collarCut δ (U x) (V x) :=
  (contDiff_bumpSq.comp ((hU.sub hV).const_smul δ⁻¹)).add
    (contDiff_bumpSq.comp ((hU.add hV).const_smul δ⁻¹))

private theorem collar_comp_bound {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain m))
    {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ u v| ≤ M * δ)
    (N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/100 → ∀ {U V : E2 → E},
      ContDiff ℝ ∞ U → ContDiff ℝ ∞ V → (∀ z, ‖U z‖ = 1) → (∀ z, ‖V z‖ = 1) →
      ∀ z : E2, (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i U z‖ ≤ (K * δ) ^ i) →
      (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i V z‖ ≤ (K * δ) ^ i) →
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i
        (fun x => collarCut δ (U x) (V x) * Ψ (U x) (V x)) z‖ ≤ C * δ := by
  obtain ⟨A, hA, ha⟩ := angular_comp_bound hΨ hM hnear N hK
  obtain ⟨B, hB, hb⟩ := collarCut_bound (m := m) N hK
  refine ⟨2 ^ N * B * A, by positivity, ?_⟩
  intro δ hδ hd U V hU hV hU1 hV1 z u v i hi
  by_cases hn : ‖U z - V z‖ ≤ 2 * δ ∨ ‖U z + V z‖ ≤ 2 * δ
  · have hg : ContDiff ℝ ∞ fun x => Ψ (U x) (V x) :=
      hΨ.comp_contDiff (hU.prodMk hV) (fun x => angularDomain_of_unit (hU1 x) (hV1 x))
    refine (norm_iteratedFDeriv_mul_le_of_bounds (contDiff_collarCut δ hU hV) hg z (n := i)
      (fun j hj => hb hδ (by linarith) hU hV z u v j (hj.trans hi))
      (fun j hj => ha hδ hd hU hV hU1 hV1 z u v hn j (hj.trans hi))).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    norm_num
  · push Not at hn
    have hev : (fun x => collarCut δ (U x) (V x) * Ψ (U x) (V x)) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (hU.continuous.sub hV.continuous).norm).mem_nhds
        hn.1, (isOpen_lt continuous_const (hU.continuous.add hV.continuous).norm).mem_nhds hn.2]
        with y h1 h2
      have h0 : collarCut δ (U y) (V y) = 0 := by
        by_contra hc
        exact (collarCut_support hδ hc).elim (not_le.mpr h1) (not_le.mpr h2)
      rw [h0, zero_mul]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, norm_iteratedFDeriv_zero_fun]
    positivity

private def chartProfile (δ : ℝ) (s : Finset E) (Ψ : E → E → ℝ) (ν ω₁ : E) (z : E2) : ℝ :=
  let P := (8:ℝ) • (projA (m := m))
  let Q := (8:ℝ) • (projB (m := m))
  let u := chartDir δ ν P z
  let v := chartDir δ ω₁ Q z
  (capProfR δ s ν (P z) * capProfR δ s ω₁ (Q z)) * (collarCut δ u v * Ψ u v)

private lemma chartProfile_support {δ : ℝ} {s : Finset E} {ν ω₁ : E}
    (hν : ∀ x, capProfR δ s ν x ≠ 0 → ‖x‖ ≤ 3)
    (hω : ∀ x, capProfR δ s ω₁ x ≠ 0 → ‖x‖ ≤ 3) (Ψ : E → E → ℝ) :
    Function.support (chartProfile δ s Ψ ν ω₁) ⊆ closedBall 0 2 := by
  intro z hz
  have ha := hν (((8:ℝ) • projA) z) (fun h => hz (by simp only [chartProfile, h, zero_mul]))
  have hb := hω (((8:ℝ) • projB) z) (fun h => hz (by simp only [chartProfile, h, mul_zero, zero_mul]))
  rw [smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)] at ha hb
  change 8 * ‖pr₁ z‖ ≤ 3 at ha
  change 8 * ‖pr₂ z‖ ≤ 3 at hb
  have h := inner_jn z (pr₁ z) (pr₂ z)
  rw [jn_pr, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (pr₁ z), norm_nonneg (pr₂ z)]

private lemma chartDir_inv {δ : ℝ} (hδ : 0 < δ) {ν ξ : E} (hν : ‖ν‖ = 1)
    (hp : 0 < ⟪ξ, ν⟫) :
    dirN (capT δ ν (δ⁻¹ • capChart ν ξ)) = dirN ξ := by
  have hin : ⟪ν, δ⁻¹ • capChart ν ξ⟫ = 0 := by
    rw [real_inner_smul_right, capChart, inner_sub_right, real_inner_smul_right,
      real_inner_comm ξ ν, inv_mul_cancel₀ hp.ne', real_inner_self_eq_norm_sq, hν]
    ring
  have he : capT δ ν (δ⁻¹ • capChart ν ξ) = ⟪ξ, ν⟫⁻¹ • ξ := by
    rw [capT, smul_apply, perpCLM_apply, hin, zero_smul, sub_zero, smul_smul,
      mul_inv_cancel₀ hδ.ne', one_smul, capChart]
    abel
  rw [he, dirN_smul (inv_pos.mpr hp)]

private lemma chartProfile_eq {δ : ℝ} (hδ : 0 < δ) (s : Finset E)
    {ν ω₁ : E} (hν : ‖ν‖ = 1) (hω : ‖ω₁‖ = 1) (Ψ : E → E → ℝ) (ξ η : E) :
    collarPiece δ s Ψ ν ω₁ ξ η = if 0 < ⟪ξ, ν⟫ ∧ 0 < ⟪η, ω₁⟫ then
      (chartProfile δ s Ψ ν ω₁ (jn ((8:ℝ)⁻¹ • (δ⁻¹ • capChart ν ξ))
        ((8:ℝ)⁻¹ • (δ⁻¹ • capChart ω₁ η))) : ℂ) else 0 := by
  have ha (x y : E) : ((8:ℝ) • projA) (jn ((8:ℝ)⁻¹ • x) ((8:ℝ)⁻¹ • y)) = x := by
    rw [smul_apply]
    change (8:ℝ) • pr₁ _ = _
    rw [pr₁_jn, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have hb (x y : E) : ((8:ℝ) • projB) (jn ((8:ℝ)⁻¹ • x) ((8:ℝ)⁻¹ • y)) = y := by
    rw [smul_apply]
    change (8:ℝ) • pr₂ _ = _
    rw [pr₂_jn, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  by_cases h : 0 < ⟪ξ, ν⟫ ∧ 0 < ⟪η, ω₁⟫
  · have hξ : ξ ≠ 0 := by intro he; simp [he] at h
    have hη : η ≠ 0 := by intro he; simp [he] at h
    simp only [collarPiece, capSym, h.1, h.2, capProf, collarTest, hξ, hη,
      ne_eq, not_false_eq_true, and_self, ↓reduceIte, chartProfile, chartDir, ha, hb,
      chartDir_inv hδ hν h.1, chartDir_inv hδ hω h.2, Complex.ofReal_mul]
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with h | h <;> simp [collarPiece, capSym, h]

private lemma profile_comp_le {N : ℕ} {B : ℝ} (hB : 0 < B) {p : E → ℝ}
    (hp : ContDiff ℝ ∞ p) (hb : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k p x‖ ≤ B)
    {P : E2 →L[ℝ] E} (hP : ‖P‖ ≤ 8) (z : E2) (i : ℕ) (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (fun x => p (P x)) z‖ ≤ B * 8 ^ N := by
  refine (norm_iteratedFDeriv_comp_clm_le hp P z i).trans ?_
  refine (mul_le_mul (hb i hi _) (pow_le_pow_left₀ (norm_nonneg _) hP _)
    (by positivity) hB.le).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hB.le

set_option maxHeartbeats 1000000 in
/-- The pointwise signed-diagonal gain suffices for the full rescaled seminorm.
The result holds at any finite order `N`. -/
private theorem chartProfile_bounds {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain m))
    {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ u v| ≤ M * δ)
    (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/100 → ∀ {s : Finset E}, IsCapNet δ s →
      (∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ) → ∀ {ν ω₁ : E}, ‖ν‖ = 1 → ‖ω₁‖ = 1 →
        ContDiff ℝ ∞ (chartProfile δ s Ψ ν ω₁) ∧
        Function.support (chartProfile δ s Ψ ν ω₁) ⊆ closedBall 0 2 ∧
        ∀ i ≤ N, ∀ z, ‖iteratedFDeriv ℝ i (chartProfile δ s Ψ ν ω₁) z‖ ≤ C * δ := by
  obtain ⟨K, hK, hk⟩ := chartDir_bound (m := m) N
  obtain ⟨A, hA, ha⟩ := collar_comp_bound hΨ hM hnear N hK
  obtain ⟨B, hB, hb⟩ := capProfR_bounds (m := m) N
  let B' := B * 8 ^ N
  have hB' : 0 < B' := by unfold B'; positivity
  refine ⟨2 ^ N * (2 ^ N * (B' * B')) * A, by positivity, ?_⟩
  intro δ hδ hd s hs hcov ν ω₁ hν hω
  obtain ⟨hc, hcs, hcb⟩ := hb hδ (by linarith) hs hcov hν
  obtain ⟨hd', hds, hdb⟩ := hb hδ (by linarith) hs hcov hω
  have hsupp := chartProfile_support hcs hds Ψ
  let P := (8:ℝ) • (projA (m := m))
  let Q := (8:ℝ) • (projB (m := m))
  let U := chartDir δ ν P
  let V := chartDir δ ω₁ Q
  have hU : ContDiff ℝ ∞ U := (contDiff_dirN_capT hν δ).comp P.contDiff
  have hV : ContDiff ℝ ∞ V := (contDiff_dirN_capT hω δ).comp Q.contDiff
  have hU1 (z) : ‖U z‖ = 1 := norm_dirN (capT_ne_zero hν _ _)
  have hV1 (z) : ‖V z‖ = 1 := norm_dirN (capT_ne_zero hω _ _)
  let F : E2 → ℝ := fun x => capProfR δ s ν (P x)
  let G : E2 → ℝ := fun x => capProfR δ s ω₁ (Q x)
  let W : E2 → ℝ := fun x => collarCut δ (U x) (V x) * Ψ (U x) (V x)
  have hf : ContDiff ℝ ∞ F := hc.comp P.contDiff
  have hg : ContDiff ℝ ∞ G := hd'.comp Q.contDiff
  have hw : ContDiff ℝ ∞ W := (contDiff_collarCut δ hU hV).mul
    (hΨ.comp_contDiff (hU.prodMk hV) (fun x => angularDomain_of_unit (hU1 x) (hV1 x)))
  refine ⟨(hf.mul hg).mul hw, hsupp, ?_⟩
  intro i hi z
  by_cases hz : ‖z‖ ≤ 2
  · have hfg : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun x => F x * G x) z‖ ≤ 2 ^ N * (B' * B') := by
      intro j hj
      refine (norm_iteratedFDeriv_mul_le_of_bounds hf hg z (n := j)
        (fun k hk => profile_comp_le hB hc hcb projA_le z k (hk.trans (hj.trans hi)))
        (fun k hk => profile_comp_le hB hd' hdb projB_le z k (hk.trans (hj.trans hi)))).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hj.trans hi))
        (by positivity)
    have hw' : ∀ j ≤ i, ‖iteratedFDeriv ℝ j W z‖ ≤ A * δ :=
      fun j hj => ha hδ hd hU hV hU1 hV1 z (hk hδ hd hν projA_le z hz)
        (hk hδ hd hω projB_le z hz) j (hj.trans hi)
    refine (norm_iteratedFDeriv_mul_le_of_bounds (hf.mul hg) hw z hfg hw').trans ?_
    calc _ ≤ 2 ^ N * ((2 ^ N * (B' * B')) * (A * δ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
         _ = _ := by ring
  · have hev : chartProfile δ s Ψ ν ω₁ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hz)]
        with y hy
      by_contra h
      exact (not_le.mpr hy) (by simpa using hsupp h)
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, norm_iteratedFDeriv_zero_fun]
    positivity

/-- Every localized signed collar is an admissible joint angular test, with the
required derivative budget and the small factor `δ` in its rescaled norm. -/
theorem collarPiece_seminorm {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain m))
    {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ u v| ≤ M * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/100 → ∀ {s : Finset E}, IsCapNet δ s →
      (∀ x : E, ‖x‖ = 1 → ∃ ζ ∈ s, ‖x - ζ‖ < δ) →
      (∀ ν ∈ s, ∀ ξ, capSym δ ν (capProf δ s ν) ξ ≠ 0 → ‖dirN ξ - ν‖ < 2 * δ) →
      ∀ ν ∈ s, ∀ ω₁ ∈ s, SepCapTest δ ν ω₁ (collarPiece δ s Ψ ν ω₁) (C * δ) := by
  obtain ⟨C, hC, hb⟩ := chartProfile_bounds hΨ hM hnear (m + m + 2 * (m / 2 + 1) + 1)
  refine ⟨C, hC, ?_⟩
  intro δ hδ hd s hs hcov hloc ν hν ω₁ hω
  obtain ⟨hf, hsupp, hbd⟩ := hb hδ hd hs hcov (hs.1 ν hν) (hs.1 ω₁ hω)
  have hreg (n : ℕ) : ContDiff ℝ n (Complex.ofRealLI ∘ chartProfile δ s Ψ ν ω₁) :=
    (Complex.ofRealCLM.contDiff.comp hf).of_le (by simp)
  refine ⟨?_, Complex.ofRealLI ∘ chartProfile δ s Ψ ν ω₁, hreg _,
    ?_, ?_, chartProfile_eq hδ s (hs.1 ν hν) (hs.1 ω₁ hω) Ψ⟩
  · intro ξ η h
    simp only [collarPiece, ne_eq, mul_eq_zero, not_or] at h
    exact ⟨(hloc ν hν ξ h.1.1).le, (hloc ω₁ hω η h.1.2).le⟩
  · exact fun z hz => hsupp (fun he => hz (by rw [Function.comp_apply, he, map_zero]))
  · intro i hi z
    rw [LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI hf.contDiffAt
      (by exact_mod_cast le_top)]
    exact hbd i hi z

/-- Scalar component of the separated test with smooth angular coefficient `A`. -/
def sigmaTest (a : E → ℝ) (A : E × E → ℝ) (u v : E) : ℝ :=
  (a u - fderiv ℝ a v u) * A (u, v)

/-- The actual signed-diagonal cancellation factor times any smooth tensor
coefficient satisfies the hypotheses of the rescaled seminorm theorem. -/
theorem sigmaTest_bounds {a : E → ℝ} {A : E × E → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : E), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) (hA : ContDiffOn ℝ ∞ A (angularDomain m)) :
    ContDiffOn ℝ ∞ (Function.uncurry (sigmaTest a A)) (angularDomain m) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
        (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |sigmaTest a A u v| ≤ M * δ := by
  constructor
  · have hd : ContDiffOn ℝ ∞ (fderiv ℝ a) {x | x ≠ 0} :=
      ha.fderiv_of_isOpen isOpen_ne (by simp)
    have hu : ContDiffOn ℝ ∞ (fun x : E × E => a x.1) (angularDomain m) :=
      ha.comp contDiff_fst.contDiffOn fun _ hx => hx.1
    have hv : ContDiffOn ℝ ∞ (fun x : E × E => fderiv ℝ a x.2) (angularDomain m) :=
      hd.comp contDiff_snd.contDiffOn fun _ hx => hx.2
    exact (hu.sub (hv.clm_apply contDiff_fst.contDiffOn)).mul hA
  · obtain ⟨B, hB, hb⟩ := angular_bounds hA 0
    obtain ⟨C, hC, hc⟩ := sigma_collar_le (ha.of_le (by norm_num)) hhom hodd
    refine ⟨C * B, by positivity, fun δ hδ hd u v hu hv hn => ?_⟩
    have hb' := hb 0 le_rfl (u,v) hu hv
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hb'
    rw [sigmaTest, abs_mul]
    exact (mul_le_mul (hc δ v u hδ.le (by linarith) hv hn).2 hb' (abs_nonneg _)
      (by positivity)).trans_eq (by ring)

end VacuumTransport
