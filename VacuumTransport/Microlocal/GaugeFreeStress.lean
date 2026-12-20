module

public import VacuumTransport.Microlocal.Theorem1

/-!
# Gauge-free stress identity (Section 2, `prop:stress`)

The gauge-free proof of Section 2 of the paper, without any coordinate or gauge condition:

* **Gérard's theorem with a density** (`exists_matrixDefect`): a weakly null family `w_P` has, along
  a subsequence, a finite measure `τ` and a measurable integrable PSD Hermitian density `D` with
  `⟨w_P, ψ σ(D) w_Q⟩ → ∫ ψ σ D_{PQ} dτ`; box tests determine finite measures and densities
  (`measure_eq_of_boxTest`, `ae_eq_zero_of_boxTest`, `ae_eq_zero_of_smoothTest_loc`).
* **`∂h ⇀ 0` by integration by parts** (`weaklyNull_dS`, `weaklyNull_lam`): if `h_k → 0` in `L²`
  and `∂h_k` is bounded in `L²`, then `∂_α h_k` and `Λ h_k` are weakly null; `∂_α h = (iD_α/|D|) Λh`
  (`dS_eq_rz_lam`).
* **Pointwise algebra** (`trace_coefMat_eq`, `trace_dMetricP`, `trace_dP`, `screen_trace_nonneg`):
  if `𝐏 D = 0` for a Hermitian `D` with symmetric range, then `D` is valued in `ker P_b(ξ)`, and
  `(M5)` (both halves) gives `tr(d_bP[H] D) = −½ d_bq[H] j_b tr(S_T D)` and
  `tr(ζ·∂_ξP D) = −b⁻¹(ξ,ζ) j_b tr(S_T D)` on the cone, `0` off it (gauge arrays pair to zero), with
  `tr(S_T D) ≥ 0` the transverse screen trace.
* **`P_g M = M P_g = 0`** (`GaugeFreeData.ae_P_mul_D`): from `(M6)` tested against `Q h` after the
  replacement `C(g_k) → C(g)` (`tendsto_sf_replace`) and Gérard's limit (`tendsto_sf_dS`).
* **The exact physical measure** `dμ_phys = ¼ j_g tr_phys dM` on `{q_g = 0}` (`muPhys`): nonnegative
  (`ae_physDensity_nonneg`), carried by the cone (`muPhys_compl_cone`), locally finite
  (`muPhys_lt_top`), even under the reality symmetry of `D` (`physDensity_antipode`).
* **The stress identity** (`GaugeFreeData.stress_identity`), first identity of `(M2)`:
  `∫ G^{ab}(g) v_{ab} dV_g = ∫ ξ^aξ^b v_{ab} dμ_phys` with the exact factor `¼ j_g`.

The two inputs from the variational structure of the action, `GaugeFreeData.m6` (`(M6)` paired with
`Q h` and integrated by parts) and `GaugeFreeData.first_var` (the degree-two part of
`S'_{g+h}[v] = 0` converges to `∫ G^{ab} v_{ab} dV_g`), are structure fields; the reality symmetry
`D(x, −ξ) = conj D(x, ξ)` used for evenness is a hypothesis of `physDensity_antipode`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric
open scoped ENNReal ComplexConjugate ComplexOrder Matrix

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### Uniqueness of finite measures on `ℝ^m × 𝕊^{m−1}` from product test functions -/

section Uniqueness

variable [NeZero m]

/-- Continuous compactly supported approximants `0 ≤ openApprox U n ≤ 1` of the indicator of an
open set `U`, increasing in `n`. -/
def openApprox (U : Set (Rm m)) (n : ℕ) (x : Rm m) : ℝ :=
  min 1 ((n : ℝ) * infDist x (U ∩ ball 0 n)ᶜ)

lemma compl_inter_ball_nonempty (U : Set (Rm m)) (n : ℕ) : ((U ∩ ball (0 : Rm m) n)ᶜ).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Rm m)
  refine ⟨((n : ℝ) + 1) • ‖v‖⁻¹ • v, fun h => ?_⟩
  have h2 := h.2
  rw [mem_ball_zero_iff, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h2
  linarith

lemma continuous_openApprox (U : Set (Rm m)) (n : ℕ) : Continuous (openApprox U n) :=
  continuous_const.min (continuous_const.mul (continuous_infDist_pt _))

lemma openApprox_nonneg (U : Set (Rm m)) (n : ℕ) (x : Rm m) : 0 ≤ openApprox U n x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) infDist_nonneg)

lemma openApprox_le_one (U : Set (Rm m)) (n : ℕ) (x : Rm m) : openApprox U n x ≤ 1 :=
  min_le_left _ _

lemma openApprox_eq_zero (U : Set (Rm m)) (n : ℕ) {x : Rm m} (hx : x ∉ U ∩ ball 0 n) :
    openApprox U n x = 0 := by
  rw [openApprox, infDist_zero_of_mem (Set.mem_compl hx), mul_zero, min_eq_right zero_le_one]

lemma hasCompactSupport_openApprox (U : Set (Rm m)) (n : ℕ) :
    HasCompactSupport (openApprox U n) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Rm m) n) fun _ hx =>
    openApprox_eq_zero U n fun h => hx (ball_subset_closedBall h.2)

lemma monotone_openApprox (U : Set (Rm m)) (x : Rm m) : Monotone fun n => openApprox U n x := by
  intro n n' hnn'
  refine min_le_min le_rfl (mul_le_mul (Nat.cast_le.mpr hnn') ?_ infDist_nonneg
    (Nat.cast_nonneg _))
  exact infDist_le_infDist_of_subset
    (Set.compl_subset_compl.mpr (Set.inter_subset_inter_right _
      (ball_subset_ball (Nat.cast_le.mpr hnn')))) (compl_inter_ball_nonempty U n')

lemma tendsto_openApprox {U : Set (Rm m)} (hU : IsOpen U) (x : Rm m) :
    Tendsto (fun n => openApprox U n x) atTop (𝓝 (U.indicator 1 x)) := by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖x‖
    have hmem : x ∈ U ∩ ball 0 n₀ := ⟨hx, mem_ball_zero_iff.mpr hn₀⟩
    have hd : 0 < infDist x (U ∩ ball (0 : Rm m) n₀)ᶜ :=
      ((hU.inter isOpen_ball).isClosed_compl.notMem_iff_infDist_pos
        (compl_inter_ball_nonempty U n₀)).mp (fun h => h hmem)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / infDist x (U ∩ ball (0 : Rm m) n₀)ᶜ)
    refine tendsto_atTop_of_eventually_const (i₀ := max n₀ n₁) fun n hn => ?_
    refine le_antisymm (openApprox_le_one U n x) ?_
    have h1 : openApprox U n₀ x ≤ openApprox U n x :=
      monotone_openApprox U x (le_trans (le_max_left _ _) hn)
    have h2 : (n₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    have h3 : infDist x (U ∩ ball (0 : Rm m) n₀)ᶜ ≤ infDist x (U ∩ ball (0 : Rm m) n)ᶜ :=
      infDist_le_infDist_of_subset (Set.compl_subset_compl.mpr (Set.inter_subset_inter_right _
        (ball_subset_ball (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))))
        (compl_inter_ball_nonempty U n)
    refine le_min le_rfl ?_
    rw [div_lt_iff₀ hd] at hn₁
    nlinarith
  · rw [Set.indicator_of_notMem hx]
    exact tendsto_const_nhds.congr fun n => (openApprox_eq_zero U n fun h => hx h.1).symm

lemma iSup_ofReal_openApprox {U : Set (Rm m)} (hU : IsOpen U) (x : Rm m) :
    ⨆ n, ENNReal.ofReal (openApprox U n x) = U.indicator 1 x := by
  have h := ENNReal.tendsto_ofReal (tendsto_openApprox hU x)
  have hmono : Monotone fun n => ENNReal.ofReal (openApprox U n x) :=
    fun n n' h => ENNReal.ofReal_le_ofReal (monotone_openApprox U x h)
  rw [tendsto_nhds_unique (tendsto_atTop_iSup hmono) h]
  by_cases hx : x ∈ U <;> simp [hx]

lemma isCountablySpanning_isOpen' {X : Type*} [TopologicalSpace X] :
    IsCountablySpanning {s : Set X | IsOpen s} :=
  ⟨fun _ => Set.univ, fun _ => isOpen_univ, Set.iUnion_const _⟩

/-- The measurable space of `ℝ^m × 𝕊^{m−1}` is generated by open boxes. -/
lemma measurableSpace_Xs_eq :
    (inferInstance : MeasurableSpace (Xs m)) = MeasurableSpace.generateFrom
      (Set.image2 (· ×ˢ ·) {U : Set (Rm m) | IsOpen U} {V : Set (Sph m) | IsOpen V}) := by
  rw [← generateFrom_prod_eq isCountablySpanning_isOpen' isCountablySpanning_isOpen']
  congr
  · exact BorelSpace.measurable_eq
  · exact BorelSpace.measurable_eq

/-- `ψ(x) σ(ω)` with `0 ≤ ψ, σ ≤ 1`, `ψ` continuous with compact support and `σ` continuous: the
test functions that determine finite measures on `ℝ^m × 𝕊^{m−1}`. -/
def IsBoxTest (ψ σ : Rm m → ℝ) : Prop :=
  Continuous ψ ∧ HasCompactSupport ψ ∧ Continuous σ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
    ∀ x, 0 ≤ σ x ∧ σ x ≤ 1

lemma isBoxTest_openApprox (U V : Set (Rm m)) (n : ℕ) :
    IsBoxTest (openApprox U n) (openApprox V n) :=
  ⟨continuous_openApprox U n, hasCompactSupport_openApprox U n, continuous_openApprox V n,
    fun x => ⟨openApprox_nonneg U n x, openApprox_le_one U n x⟩,
    fun x => ⟨openApprox_nonneg V n x, openApprox_le_one V n x⟩⟩

lemma measurable_boxTest {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) :
    Measurable fun z : Xs m => ψ z.1 * σ z.2 :=
  ((h.1.comp continuous_fst).mul (h.2.2.1.comp (continuous_subtype_val.comp continuous_snd))).measurable

lemma boxTest_nonneg {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) (z : Xs m) : 0 ≤ ψ z.1 * σ z.2 :=
  mul_nonneg (h.2.2.2.1 _).1 (h.2.2.2.2 _).1

lemma boxTest_le_one {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) (z : Xs m) : ψ z.1 * σ z.2 ≤ 1 :=
  calc ψ z.1 * σ z.2 ≤ 1 * 1 :=
        mul_le_mul (h.2.2.2.1 _).2 (h.2.2.2.2 _).2 (h.2.2.2.2 _).1 zero_le_one
    _ = 1 := one_mul 1

lemma integrable_boxTest {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) (μ : Measure (Xs m))
    [IsFiniteMeasure μ] : Integrable (fun z : Xs m => ψ z.1 * σ z.2) μ := by
  refine Integrable.of_bound (measurable_boxTest h).aestronglyMeasurable 1
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.2.2.2.1 _).1 (h.2.2.2.2 _).1)]
  exact boxTest_le_one h z

lemma lintegral_boxTest {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) (μ : Measure (Xs m))
    [IsFiniteMeasure μ] :
    ∫⁻ z, ENNReal.ofReal (ψ z.1 * σ z.2) ∂μ = ENNReal.ofReal (∫ z, ψ z.1 * σ z.2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_boxTest h μ)
    (Eventually.of_forall fun z => boxTest_nonneg h z)).symm

/-- The measure of an open box as a supremum of box-test integrals. -/
lemma measure_box_eq_iSup (μ : Measure (Xs m)) [IsFiniteMeasure μ] {U V : Set (Rm m)}
    (hU : IsOpen U) (hV : IsOpen V) :
    μ (U ×ˢ (Subtype.val ⁻¹' V : Set (Sph m))) =
      ⨆ n, ENNReal.ofReal (∫ z, openApprox U n z.1 * openApprox V n z.2 ∂μ) := by
  have hmeas : MeasurableSet (U ×ˢ (Subtype.val ⁻¹' V : Set (Sph m))) :=
    hU.measurableSet.prod (measurable_subtype_coe hV.measurableSet)
  rw [← lintegral_indicator_one hmeas]
  simp_rw [← lintegral_boxTest (isBoxTest_openApprox U V _) μ]
  rw [← lintegral_iSup (fun n => (measurable_boxTest (isBoxTest_openApprox U V n)).ennreal_ofReal)
    fun n n' h z => ENNReal.ofReal_le_ofReal (mul_le_mul (monotone_openApprox U _ h)
      (monotone_openApprox V _ h) (openApprox_nonneg _ _ _) (openApprox_nonneg _ _ _))]
  refine lintegral_congr fun z => ?_
  have hmono : Monotone fun n => ENNReal.ofReal (openApprox U n z.1 * openApprox V n z.2) :=
    fun n n' h => ENNReal.ofReal_le_ofReal (mul_le_mul (monotone_openApprox U _ h)
      (monotone_openApprox V _ h) (openApprox_nonneg _ _ _) (openApprox_nonneg _ _ _))
  have hlim := ENNReal.tendsto_ofReal ((tendsto_openApprox hU z.1).mul
    (tendsto_openApprox hV (z.2 : Rm m)))
  rw [tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim]
  by_cases h1 : z.1 ∈ U <;> by_cases h2 : (z.2 : Rm m) ∈ V <;>
    simp [Set.indicator, h1, h2, Set.mem_prod]

/-- **Uniqueness**: two finite measures on `ℝ^m × 𝕊^{m−1}` with the same integrals of all box
tests `ψ(x) σ(ω)` are equal. -/
theorem measure_eq_of_boxTest {μ₁ μ₂ : Measure (Xs m)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ →
      ∫ z, ψ z.1 * σ z.2 ∂μ₁ = ∫ z, ψ z.1 * σ z.2 ∂μ₂) : μ₁ = μ₂ := by
  have hbox : ∀ U V : Set (Rm m), IsOpen U → IsOpen V →
      μ₁ (U ×ˢ (Subtype.val ⁻¹' V : Set (Sph m))) = μ₂ (U ×ˢ (Subtype.val ⁻¹' V : Set (Sph m))) :=
    fun U V hU hV => by
      rw [measure_box_eq_iSup μ₁ hU hV, measure_box_eq_iSup μ₂ hU hV]
      simp_rw [h _ _ (isBoxTest_openApprox U V _)]
  refine ext_of_generate_finite _ measurableSpace_Xs_eq
    (isPiSystem_isOpen.prod isPiSystem_isOpen) ?_ ?_
  · rintro _ ⟨U, hU, V', hV', rfl⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hV'
    exact hbox U V hU hV
  · have := hbox Set.univ Set.univ isOpen_univ isOpen_univ
    simpa using this

/-- **Density uniqueness**: a measurable integrable function whose box-test integrals all vanish
is zero almost everywhere. -/
theorem ae_eq_zero_of_boxTest_real {τ : Measure (Xs m)} [IsFiniteMeasure τ] {G : Xs m → ℝ}
    (hGm : Measurable G) (hG : Integrable G τ)
    (h : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ → ∫ z, ψ z.1 * σ z.2 * G z ∂τ = 0) :
    G =ᵐ[τ] 0 := by
  set μp := τ.withDensity fun z => ENNReal.ofReal (G z)
  set μn := τ.withDensity fun z => ENNReal.ofReal (-G z)
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hG.2
  have : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hG.neg.2
  have hmp : Measurable fun z => ENNReal.ofReal (G z) := hGm.ennreal_ofReal
  have hmn : Measurable fun z => ENNReal.ofReal (-G z) := hGm.neg.ennreal_ofReal
  have key : μp = μn := measure_eq_of_boxTest fun ψ σ hψσ => by
    rw [integral_withDensity_eq_integral_toReal_smul hmp
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hmn
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hb := integrable_boxTest hψσ τ
    have h0 := h ψ σ hψσ
    have hint : ∀ f : Xs m → ℝ, Measurable f → (∀ z, |f z| ≤ |G z|) →
        Integrable (fun z => (ENNReal.ofReal (f z)).toReal • (ψ z.1 * σ z.2)) τ := by
      intro f hf hfG
      refine Integrable.mono' hG.abs ((hf.ennreal_ofReal.ennreal_toReal.smul
        (measurable_boxTest hψσ)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal', abs_of_nonneg
          (mul_nonneg (hψσ.2.2.2.1 _).1 (hψσ.2.2.2.2 _).1)]
      have : ψ z.1 * σ z.2 ≤ 1 := boxTest_le_one hψσ z
      have hmax : max (f z) 0 ≤ |G z| := max_le ((le_abs_self _).trans (hfG z)) (abs_nonneg _)
      nlinarith [le_max_right (f z) 0, mul_nonneg (le_max_right (f z) 0)
        (mul_nonneg (hψσ.2.2.2.1 z.1).1 (hψσ.2.2.2.2 z.2).1)]
    rw [← sub_eq_zero, ← integral_sub (hint G hGm fun _ => le_rfl)
      (hint (fun z => -G z) hGm.neg fun z => by rw [abs_neg])]
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal']
    rcases le_total 0 (G z) with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]; ring
    · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]; ring
  have hae := (withDensity_eq_iff hmp.aemeasurable hmn.aemeasurable
    (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
        exact measure_ne_top μp _)).mp key
  filter_upwards [hae] with z hz
  rcases lt_trichotomy (G z) 0 with hz' | hz' | hz'
  · have := hz.symm
    rw [ENNReal.ofReal_of_nonpos hz'.le, ENNReal.ofReal_eq_zero] at this
    linarith
  · exact hz'
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -G z ≤ 0), ENNReal.ofReal_eq_zero] at hz
    linarith

/-- The complex version of `ae_eq_zero_of_boxTest_real`. -/
theorem ae_eq_zero_of_boxTest {τ : Measure (Xs m)} [IsFiniteMeasure τ] {G : Xs m → ℂ}
    (hGm : Measurable G) (hG : Integrable G τ)
    (h : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ → ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ = 0) :
    G =ᵐ[τ] 0 := by
  have hI : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ →
      Integrable (fun z => ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z) τ := fun ψ σ hψσ =>
    hG.bdd_mul (c := 1) (measurable_boxTest hψσ).complex_ofReal.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (boxTest_nonneg hψσ z)]
        exact boxTest_le_one hψσ z)
  have hre := ae_eq_zero_of_boxTest_real (G := fun z => (G z).re) (Complex.measurable_re.comp hGm)
    hG.re fun ψ σ hψσ => by
      have e : ∫ z, ψ z.1 * σ z.2 * (G z).re ∂τ
          = RCLike.re (∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ) := by
        rw [← integral_re (hI ψ σ hψσ)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp
      rw [e, h ψ σ hψσ, map_zero]
  have him := ae_eq_zero_of_boxTest_real (G := fun z => (G z).im) (Complex.measurable_im.comp hGm)
    hG.im fun ψ σ hψσ => by
      have e : ∫ z, ψ z.1 * σ z.2 * (G z).im ∂τ
          = RCLike.im (∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ) := by
        rw [← integral_im (hI ψ σ hψσ)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp
      rw [e, h ψ σ hψσ, map_zero]
  filter_upwards [hre, him] with z h1 h2
  exact Complex.ext h1 h2

end Uniqueness

/-! ### Matrix defect densities -/

section Density

variable [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **matrix defect density** of a finite family of sequences `u_α` in `L²(ℝ^m)`: along the
subsequence `φ`, `⟨u_α, ψ(x) σ(D/|D|) u_β⟩ → ∫ ψ σ D_{αβ} dτ` for a finite measure `τ` on
`ℝ^m × 𝕊^{m−1}` and a measurable integrable density `D` that is positive semidefinite
`τ`-almost everywhere. The matrix measure of the paper is `M = D τ`. -/
structure MatrixDefect (u : ι → ℕ → L2 m) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  τ : Measure (Xs m)
  finite : IsFiniteMeasure τ
  D : Xs m → Matrix ι ι ℂ
  meas : ∀ α β, Measurable fun z => D z α β
  integrable : ∀ α β, Integrable (fun z => D z α β) τ
  psd : ∀ᵐ z ∂τ, (D z).PosSemidef
  lim : ∀ (α β : ι) (ψ σ : Rm m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
    Tendsto (fun k => sf (u α (φ k)) (u β (φ k)) ψ σ) atTop
      (𝓝 (∫ z, ψ z.1 * σ z.2 * D z α β ∂τ))

lemma qf_add_add_sub (v w : L2 m) (ψ σ : Rm m → ℂ) :
    qf (v + w) ψ σ + qf (v - w) ψ σ = 2 * qf v ψ σ + 2 * qf w ψ σ := by
  simp only [qf, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right]
  ring

lemma qf_smul' (t : ℂ) (v : L2 m) (ψ σ : Rm m → ℂ) :
    qf (t • v) ψ σ = ((‖t‖ ^ 2 : ℝ) : ℂ) * qf v ψ σ := by
  simp only [qf, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj']
  push_cast
  ring

lemma qf_sum_smul_fintype (c : ι → ℂ) (u : ι → L2 m) (ψ σ : Rm m → ℂ) :
    qf (∑ α, c α • u α) ψ σ = ∑ α, ∑ β, conj (c α) * (c β * sf (u α) (u β) ψ σ) := by
  simp only [qf, sf, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

lemma integral_ofReal_boxTest {ψ σ : Rm m → ℝ} (μ : Measure (Xs m)) :
    ∫ z, ((ψ z.1 : ℂ) * (σ z.2 : ℂ)) ∂μ = ((∫ z, ψ z.1 * σ z.2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  push_cast
  rfl

lemma continuous_ofReal_of {f : Rm m → ℝ} (hf : Continuous f) : Continuous fun x => (f x : ℂ) :=
  Complex.continuous_ofReal.comp hf

lemma hasCompactSupport_ofReal_of {f : Rm m → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport fun x => (f x : ℂ) :=
  hf.comp_left Complex.ofReal_zero

lemma sum_single_smul_eq_fintype (u : ι → L2 m) (α : ι) :
    ∑ γ, (Pi.single α 1 : ι → ℂ) γ • u γ = u α := by
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma sum_comb_add (c d : ι → ℂ) (u : ι → L2 m) :
    ∑ γ, (c + d) γ • u γ = ∑ γ, c γ • u γ + ∑ γ, d γ • u γ := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma sum_comb_sub (c d : ι → ℂ) (u : ι → L2 m) :
    ∑ γ, (c - d) γ • u γ = ∑ γ, c γ • u γ - ∑ γ, d γ • u γ := by
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma sum_comb_smul (t : ℂ) (c : ι → ℂ) (u : ι → L2 m) :
    ∑ γ, (t • c) γ • u γ = t • ∑ γ, c γ • u γ := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- A Hermitian criterion: if every quadratic value `c* A c` is real, `A` is Hermitian. -/
lemma isHermitian_of_im_eq_zero {A : Matrix ι ι ℂ}
    (h : ∀ c : ι → ℂ, (star c ⬝ᵥ (A *ᵥ c)).im = 0) : A.IsHermitian := by
  have hq : ∀ (α β : ι) (t : ℂ), star (Pi.single α 1 + t • Pi.single β 1 : ι → ℂ) ⬝ᵥ
      (A *ᵥ (Pi.single α 1 + t • Pi.single β 1)) =
      A α α + t * A α β + conj t * A β α + conj t * t * A β β := by
    intro α β t
    simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, Pi.star_single, star_one,
      single_dotProduct, Matrix.mulVec_single_one, smul_eq_mul, Matrix.col_apply,
      Complex.star_def]
    ring
  refine Matrix.IsHermitian.ext fun α β => ?_
  have h0 : ∀ γ, (A γ γ).im = 0 := fun γ => by
    have := h (Pi.single γ 1)
    simpa using this
  have h1 := h (Pi.single β 1 + (1 : ℂ) • Pi.single α 1)
  have h2 := h (Pi.single β 1 + Complex.I • Pi.single α 1)
  rw [hq] at h1 h2
  simp only [map_one, one_mul, Complex.add_im, h0, add_zero, zero_add, Complex.mul_im,
    Complex.conj_I, Complex.I_re, Complex.I_im, Complex.neg_im, zero_mul,
    one_mul, neg_mul, mul_one, Complex.mul_re] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

lemma exists_bound_prod {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) : ∃ C, ∀ z : Xs m, ‖ψ z.1 * σ z.2‖ ≤ C :=
  (continuous_prod_sph hψ hσ).bounded_above_of_compact_support (hasCompactSupport_prod hψs)

/-- Rational complex vectors. -/
def ratVec (q : ι → ℚ × ℚ) : ι → ℂ := fun α => ((q α).1 : ℂ) + ((q α).2 : ℂ) * Complex.I

lemma denseRange_ratVec : DenseRange (ratVec (ι := ι)) := by
  have h1 : DenseRange fun p : ℚ × ℚ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have hR : DenseRange fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have := Complex.equivRealProdCLM.symm.surjective.denseRange.comp hR
      Complex.equivRealProdCLM.symm.continuous
    convert this using 2 with p
    simp [Complex.ext_iff]
  exact DenseRange.piMap fun _ => h1

/-- The output of Gérard's theorem for a finite family: a subsequence and finite measures
`ν c` with `⟨Σ c_α u_α, ψ σ(D) Σ c_α u_α⟩ → ∫ ψ σ dν c`. -/
structure QuadFamily (u : ι → ℕ → L2 m) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  ν : (ι → ℂ) → Measure (Xs m)
  fin : ∀ c, IsFiniteMeasure (ν c)
  lim : ∀ (c : ι → ℂ) (ψ σ : Rm m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
    Tendsto (fun k => qf (∑ α, c α • u α (φ k)) ψ σ) atTop (𝓝 (∫ z, ψ z.1 * σ z.2 ∂ν c))

lemma exists_quadFamily {u : ι → ℕ → L2 m} (hu : ∀ α, WeaklyNull (u α)) :
    Nonempty (QuadFamily u) := by
  set e := Fintype.equivFin ι
  obtain ⟨φ, hφ, ν', hfin', hq', -⟩ :=
    exists_matrixDefectMeasure (u := fun j => u (e.symm j)) fun j => hu _
  refine ⟨⟨φ, hφ, fun c => ν' (c ∘ e.symm), fun c => hfin' _, fun c ψ σ hψ hψs hσ => ?_⟩⟩
  refine (hq' (c ∘ e.symm) ψ σ hψ hψs hσ).congr fun k => ?_
  rw [show ∑ j, (c ∘ e.symm) j • u (e.symm j) (φ k) = ∑ α, c α • u α (φ k) from
    e.symm.sum_comp (fun α => c α • u α (φ k))]

namespace QuadFamily

variable {u : ι → ℕ → L2 m} (Q : QuadFamily u)

instance (c : ι → ℂ) : IsFiniteMeasure (Q.ν c) := Q.fin c

lemma limR (c : ι → ℂ) {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) :
    Tendsto (fun k => qf (∑ α, c α • u α (Q.φ k)) (fun x => (ψ x : ℂ)) (fun x => (σ x : ℂ)))
      atTop (𝓝 ((∫ z, ψ z.1 * σ z.2 ∂Q.ν c : ℝ) : ℂ)) := by
  have := Q.lim c _ _ (continuous_ofReal_of h.1) (hasCompactSupport_ofReal_of h.2.1)
    (continuous_ofReal_of h.2.2.1)
  rwa [integral_ofReal_boxTest] at this

/-- The parallelogram law for the measures `ν c`. -/
lemma parallelogram (c d : ι → ℂ) :
    Q.ν (c + d) + Q.ν (c - d) = (2 : NNReal) • Q.ν c + (2 : NNReal) • Q.ν d := by
  refine measure_eq_of_boxTest fun ψ σ h => ?_
  rw [integral_add_measure (integrable_boxTest h _) (integrable_boxTest h _),
    integral_add_measure ((integrable_boxTest h _).smul_measure_nnreal)
      ((integrable_boxTest h _).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  have h1 := (Q.limR (c + d) h).add (Q.limR (c - d) h)
  have h2 := ((Q.limR c h).const_mul 2).add ((Q.limR d h).const_mul 2)
  have h3 := tendsto_nhds_unique h1 (h2.congr fun k => by
    rw [sum_comb_add, sum_comb_sub, qf_add_add_sub])
  simp only [NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul]
  exact_mod_cast h3

/-- Homogeneity `ν (t c) = |t|² ν c`. -/
lemma smul (t : ℂ) (c : ι → ℂ) : Q.ν (t • c) = (‖t‖₊ ^ 2 : NNReal) • Q.ν c := by
  refine measure_eq_of_boxTest fun ψ σ h => ?_
  rw [integral_smul_nnreal_measure]
  have h1 := Q.limR (t • c) h
  have h2 := (Q.limR c h).const_mul ((‖t‖ ^ 2 : ℝ) : ℂ)
  have h3 := tendsto_nhds_unique h1 (h2.congr fun k => by rw [sum_comb_smul, qf_smul'])
  simp only [NNReal.smul_def, NNReal.coe_pow, coe_nnNorm, smul_eq_mul]
  exact_mod_cast h3

/-- The trace measure `τ = Σ_α ν(e_α)`. -/
def τ : Measure (Xs m) := ∑ α, Q.ν (Pi.single α 1)

lemma τ_apply (S : Set (Xs m)) : Q.τ S = ∑ α, Q.ν (Pi.single α 1) S := by
  rw [τ, FunLike.coe_sum, Finset.sum_apply]

instance : IsFiniteMeasure Q.τ := ⟨by
  rw [τ_apply]
  exact ENNReal.sum_lt_top.mpr fun α _ => measure_lt_top _ _⟩

lemma add_apply_le (a b : ι → ℂ) (S : Set (Xs m)) :
    Q.ν (a + b) S ≤ 2 * Q.ν a S + 2 * Q.ν b S := by
  have := congrArg (fun μ : Measure (Xs m) => μ S) (Q.parallelogram a b)
  simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply] at this
  calc Q.ν (a + b) S ≤ Q.ν (a + b) S + Q.ν (a - b) S := le_self_add
    _ = _ := by rw [this]; norm_num

lemma absolutelyContinuous (c : ι → ℂ) : Q.ν c ≪ Q.τ := Measure.AbsolutelyContinuous.mk
  fun S _ hτS => by
    have h0 : ∀ α, Q.ν (Pi.single α 1) S = 0 := fun α => by
      have : Q.ν (Pi.single α 1) S ≤ Q.τ S := by
        rw [τ_apply]
        exact Finset.single_le_sum (f := fun β => Q.ν (Pi.single β 1) S)
          (fun _ _ => zero_le) (Finset.mem_univ α)
      exact le_antisymm (this.trans hτS.le) zero_le
    have hc : c = ∑ α, c α • (Pi.single α 1 : ι → ℂ) := by
      ext β; simp [Pi.single_apply]
    have hind : ∀ s : Finset ι, Q.ν (∑ α ∈ s, c α • (Pi.single α 1 : ι → ℂ)) S = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, show (0 : ι → ℂ) = (0 : ℂ) • 0 by simp, Q.smul]
        simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_antisymm ((Q.add_apply_le _ _ _).trans ?_) zero_le
        rw [ih, Q.smul, Measure.coe_nnreal_smul_apply, h0]
        simp
    rw [hc]
    exact hind Finset.univ

/-- The real densities `r c = dν c / dτ`. -/
def r (c : ι → ℂ) (z : Xs m) : ℝ := ((Q.ν c).rnDeriv Q.τ z).toReal

lemma measurable_r (c : ι → ℂ) : Measurable (Q.r c) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma integrable_r (c : ι → ℂ) : Integrable (Q.r c) Q.τ := Measure.integrable_toReal_rnDeriv

lemma r_nonneg (c : ι → ℂ) (z : Xs m) : 0 ≤ Q.r c z := ENNReal.toReal_nonneg

lemma measurable_rC (c : ι → ℂ) : Measurable fun z => (Q.r c z : ℂ) :=
  Complex.measurable_ofReal.comp (Q.measurable_r c)

lemma integral_eq (c : ι → ℂ) (F : Xs m → ℂ) :
    ∫ z, F z ∂Q.ν c = ∫ z, (Q.r c z : ℂ) * F z ∂Q.τ := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (Q.ν c) Q.τ (Q.absolutelyContinuous c)]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)]
  simp only [Complex.real_smul, r]

lemma integrable_r_mul (c : ι → ℂ) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    Integrable (fun z => (Q.r c z : ℂ) * (ψ z.1 * σ z.2)) Q.τ := by
  obtain ⟨C, hC⟩ := exists_bound_prod hψ hψs hσ
  exact (Q.integrable_r c).ofReal.mul_bdd (c := C)
    (continuous_prod_sph hψ hσ).aestronglyMeasurable (Eventually.of_forall hC)

/-- The polarized density matrix. -/
def D (z : Xs m) : Matrix ι ι ℂ := fun α β => (1 / 4 : ℂ) *
  ((Q.r (Pi.single α 1 + Pi.single β 1) z : ℂ) - (Q.r (Pi.single α 1 - Pi.single β 1) z : ℂ)
    - Complex.I * (Q.r (Pi.single α 1 + Complex.I • Pi.single β 1) z : ℂ)
    + Complex.I * (Q.r (Pi.single α 1 - Complex.I • Pi.single β 1) z : ℂ))

lemma measurable_D (α β : ι) : Measurable fun z => Q.D z α β :=
  measurable_const.mul ((((Q.measurable_rC _).sub (Q.measurable_rC _)).sub
    (measurable_const.mul (Q.measurable_rC _))).add (measurable_const.mul (Q.measurable_rC _)))

lemma integrable_D (α β : ι) : Integrable (fun z => Q.D z α β) Q.τ :=
  (((((Q.integrable_r _).ofReal.sub (Q.integrable_r _).ofReal).sub
    ((Q.integrable_r _).ofReal.const_mul _)).add ((Q.integrable_r _).ofReal.const_mul _)).const_mul _)

lemma tendsto_qf_pm (α β : ι) (t : ℂ) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => qf (u α (Q.φ k) + t • u β (Q.φ k)) ψ σ) atTop
      (𝓝 (∫ z, (Q.r (Pi.single α 1 + t • Pi.single β 1) z : ℂ) * (ψ z.1 * σ z.2) ∂Q.τ)) := by
  rw [← Q.integral_eq]
  refine (Q.lim _ ψ σ hψ hψs hσ).congr fun k => ?_
  rw [sum_comb_add, sum_comb_smul, sum_single_smul_eq_fintype, sum_single_smul_eq_fintype]

lemma tendsto_qf_mp (α β : ι) (t : ℂ) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => qf (u α (Q.φ k) - t • u β (Q.φ k)) ψ σ) atTop
      (𝓝 (∫ z, (Q.r (Pi.single α 1 - t • Pi.single β 1) z : ℂ) * (ψ z.1 * σ z.2) ∂Q.τ)) := by
  rw [← Q.integral_eq]
  refine (Q.lim _ ψ σ hψ hψs hσ).congr fun k => ?_
  rw [sum_comb_sub, sum_comb_smul, sum_single_smul_eq_fintype, sum_single_smul_eq_fintype]

lemma integral_D_eq (α β : ι) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    ∫ z, ψ z.1 * σ z.2 * Q.D z α β ∂Q.τ = (1 / 4 : ℂ) *
      (∫ z, (Q.r (Pi.single α 1 + (1 : ℂ) • Pi.single β 1) z : ℂ) * (ψ z.1 * σ z.2) ∂Q.τ
        - ∫ z, (Q.r (Pi.single α 1 - (1 : ℂ) • Pi.single β 1) z : ℂ) * (ψ z.1 * σ z.2) ∂Q.τ
        - Complex.I * ∫ z, (Q.r (Pi.single α 1 + Complex.I • Pi.single β 1) z : ℂ)
            * (ψ z.1 * σ z.2) ∂Q.τ
        + Complex.I * ∫ z, (Q.r (Pi.single α 1 - Complex.I • Pi.single β 1) z : ℂ)
            * (ψ z.1 * σ z.2) ∂Q.τ) := by
  set F : (ι → ℂ) → Xs m → ℂ := fun c z => (Q.r c z : ℂ) * (ψ z.1 * σ z.2) with hF
  have hI : ∀ c, Integrable (F c) Q.τ := fun c => Q.integrable_r_mul c hψ hψs hσ
  set c₁ : ι → ℂ := Pi.single α 1 + (1 : ℂ) • Pi.single β 1
  set c₂ : ι → ℂ := Pi.single α 1 - (1 : ℂ) • Pi.single β 1
  set c₃ : ι → ℂ := Pi.single α 1 + Complex.I • Pi.single β 1
  set c₄ : ι → ℂ := Pi.single α 1 - Complex.I • Pi.single β 1
  have e : (fun z => ψ z.1 * σ z.2 * Q.D z α β) = fun z => (1 / 4 : ℂ) *
      (F c₁ z - F c₂ z - Complex.I * F c₃ z + Complex.I * F c₄ z) := by
    funext z
    simp only [hF, D, c₁, c₂, one_smul]
    ring
  rw [e, integral_const_mul]
  congr 1
  rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul]
  exacts [hI c₁, hI c₂, (hI c₁).sub (hI c₂), (hI c₃).const_mul _,
    ((hI c₁).sub (hI c₂)).sub ((hI c₃).const_mul _), (hI c₄).const_mul _]

lemma tendsto_sf (α β : ι) (ψ σ : Rm m → ℂ) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) : Tendsto (fun k => sf (u α (Q.φ k)) (u β (Q.φ k)) ψ σ) atTop
      (𝓝 (∫ z, ψ z.1 * σ z.2 * Q.D z α β ∂Q.τ)) := by
  rw [Q.integral_D_eq α β hψ hψs hσ]
  have h1 := Q.tendsto_qf_pm α β 1 hψ hψs hσ
  have h2 := Q.tendsto_qf_mp α β 1 hψ hψs hσ
  have h3 := Q.tendsto_qf_pm α β Complex.I hψ hψs hσ
  have h4 := Q.tendsto_qf_mp α β Complex.I hψ hψs hσ
  refine ((((h1.sub h2).sub (h3.const_mul Complex.I)).add (h4.const_mul Complex.I)).const_mul
    (1 / 4 : ℂ)).congr fun k => ?_
  simp only [sf_polarization, one_smul]

lemma quad_eq_sum (A : Matrix ι ι ℂ) (c : ι → ℂ) :
    star c ⬝ᵥ (A *ᵥ c) = ∑ α, ∑ β, conj (c α) * (c β * A α β) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

lemma measurable_quad (c : ι → ℂ) : Measurable fun z => star c ⬝ᵥ (Q.D z *ᵥ c) := by
  simp only [quad_eq_sum]
  exact Finset.measurable_sum _ fun α _ => Finset.measurable_sum _ fun β _ =>
    measurable_const.mul (measurable_const.mul (Q.measurable_D α β))

lemma integrable_quad (c : ι → ℂ) : Integrable (fun z => star c ⬝ᵥ (Q.D z *ᵥ c)) Q.τ := by
  simp only [quad_eq_sum]
  exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
    ((Q.integrable_D α β).const_mul _).const_mul _

lemma ae_quad_eq (c : ι → ℂ) : ∀ᵐ z ∂Q.τ, star c ⬝ᵥ (Q.D z *ᵥ c) = (Q.r c z : ℂ) := by
  have h := ae_eq_zero_of_boxTest (τ := Q.τ)
    (G := fun z => star c ⬝ᵥ (Q.D z *ᵥ c) - (Q.r c z : ℂ))
    ((Q.measurable_quad c).sub (Q.measurable_rC c))
    ((Q.integrable_quad c).sub (Q.integrable_r c).ofReal) fun ψ σ hψσ => by
      set ψC : Rm m → ℂ := fun x => (ψ x : ℂ)
      set σC : Rm m → ℂ := fun x => (σ x : ℂ)
      have hψ : Continuous ψC := continuous_ofReal_of hψσ.1
      have hψs : HasCompactSupport ψC := hasCompactSupport_ofReal_of hψσ.2.1
      have hσ : Continuous σC := continuous_ofReal_of hψσ.2.2.1
      have hcast : ∀ z : Xs m, ((ψ z.1 * σ z.2 : ℝ) : ℂ) = ψC z.1 * σC z.2 := fun z => by
        simp [ψC, σC]
      have hlim1 := (tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ
        fun β _ => ((Q.tendsto_sf α β ψC σC hψ hψs hσ).const_mul (c β)).const_mul
          (conj (c α))).congr fun k => (qf_sum_smul_fintype c (fun γ => u γ (Q.φ k)) ψC σC).symm
      have hlim2 := Q.lim c ψC σC hψ hψs hσ
      rw [Q.integral_eq] at hlim2
      have heq := tendsto_nhds_unique hlim1 hlim2
      have hI : ∀ α β, Integrable (fun z => ψC z.1 * σC z.2 * Q.D z α β) Q.τ := fun α β => by
        obtain ⟨C, hC⟩ := exists_bound_prod hψ hψs hσ
        exact (Q.integrable_D α β).bdd_mul (c := C)
          (continuous_prod_sph hψ hσ).aestronglyMeasurable (Eventually.of_forall hC)
      have hIq : Integrable (fun z => ψC z.1 * σC z.2 * (star c ⬝ᵥ (Q.D z *ᵥ c))) Q.τ := by
        obtain ⟨C, hC⟩ := exists_bound_prod hψ hψs hσ
        exact (Q.integrable_quad c).bdd_mul (c := C)
          (continuous_prod_sph hψ hσ).aestronglyMeasurable (Eventually.of_forall hC)
      have hIr := Q.integrable_r_mul c hψ hψs hσ
      simp_rw [hcast, mul_sub]
      rw [integral_sub hIq (hIr.congr (Eventually.of_forall fun z => by ring))]
      rw [sub_eq_zero, ← integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _) |>.trans
        heq.symm |>.symm]
      · simp only [quad_eq_sum, Finset.mul_sum]
        rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
          ((hI α β).const_mul (c β)).const_mul (conj (c α)) |>.congr
            (Eventually.of_forall fun z => by ring)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_finsetSum _ fun β _ => ((hI α β).const_mul (c β)).const_mul (conj (c α))
          |>.congr (Eventually.of_forall fun z => by ring)]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  filter_upwards [h] with z hz
  exact sub_eq_zero.mp hz

/-- The density is positive semidefinite almost everywhere. -/
theorem psd : ∀ᵐ z ∂Q.τ, (Q.D z).PosSemidef := by
  have hall : ∀ᵐ z ∂Q.τ, ∀ q : ι → ℚ × ℚ,
      star (ratVec q) ⬝ᵥ (Q.D z *ᵥ ratVec q) = (Q.r (ratVec q) z : ℂ) :=
    ae_all_iff.mpr fun q => Q.ae_quad_eq _
  filter_upwards [hall] with z hz
  have hcont : Continuous fun c : ι → ℂ => star c ⬝ᵥ (Q.D z *ᵥ c) := by
    simp only [quad_eq_sum]
    fun_prop
  have hnn : ∀ c : ι → ℂ, 0 ≤ (star c ⬝ᵥ (Q.D z *ᵥ c)).re ∧
      (star c ⬝ᵥ (Q.D z *ᵥ c)).im = 0 := by
    intro c
    refine denseRange_ratVec.induction_on c ?_ fun q => ?_
    · exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
        (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    · rw [hz q]
      simp [Q.r_nonneg]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_im_eq_zero fun c => (hnn c).2, fun c => ?_⟩
  rw [Complex.nonneg_iff]
  exact ⟨(hnn c).1, (hnn c).2.symm⟩

/-- The matrix defect density of a `QuadFamily`. -/
def toMatrixDefect : MatrixDefect u where
  φ := Q.φ
  mono := Q.mono
  τ := Q.τ
  finite := inferInstance
  D := Q.D
  meas := Q.measurable_D
  integrable := Q.integrable_D
  psd := Q.psd
  lim := Q.tendsto_sf

end QuadFamily

/-- **Gérard's theorem with a positive semidefinite matrix density.** For every finite family of
weakly null sequences in `L²(ℝ^m)` there is a subsequence along which
`⟨u_α, ψ σ(D) u_β⟩ → ∫ ψ σ D_{αβ} dτ` with `D ⪰ 0` `τ`-almost everywhere. -/
theorem exists_matrixDefect {u : ι → ℕ → L2 m} (hu : ∀ α, WeaklyNull (u α)) :
    Nonempty (MatrixDefect u) :=
  (exists_quadFamily hu).map QuadFamily.toMatrixDefect

end Density


/-! ### Traces against semidefinite densities carried by a subspace -/

section TraceKernel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Spectral form of `tr(F D)`**: for Hermitian `D` with eigenbasis `v_k` and eigenvalues `λ_k`,
`tr(F D) = Σ_k λ_k v_k^* F v_k`, and every `v_k` with `λ_k ≠ 0` lies in any subspace containing
the range of `D`. -/
theorem trace_mul_eq_sum_eigen {D F : Matrix n n ℂ} (hD : D.IsHermitian)
    (K : Submodule ℂ (n → ℂ)) (hrange : ∀ x, D *ᵥ x ∈ K) :
    ∃ v : n → n → ℂ, (∀ k, hD.eigenvalues k ≠ 0 → v k ∈ K) ∧
      (F * D).trace = ∑ k, (hD.eigenvalues k : ℂ) * (star (v k) ⬝ᵥ (F *ᵥ v k)) := by
  set U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hD.eigenvectorUnitary.2
  have hcol : ∀ k, (fun a => U a k) = ⇑(hD.eigenvectorBasis k) := fun k => by
    funext a; exact hD.eigenvectorUnitary_apply a k
  have hDU : D * U = U * Matrix.diagonal (fun k => (hD.eigenvalues k : ℂ)) := by
    ext a k
    rw [Matrix.mul_diagonal]
    have h := congrFun (hD.mulVec_eigenvectorBasis k) a
    rw [← hcol k] at h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at h
    rw [Matrix.mul_apply, h]
    ring
  refine ⟨fun k a => U a k, fun k hk => ?_, ?_⟩
  · have hk' : (hD.eigenvalues k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have : (fun a => U a k) = (hD.eigenvalues k : ℂ)⁻¹ • (D *ᵥ fun a => U a k) := by
      rw [hcol k, hD.mulVec_eigenvectorBasis k]
      ext a
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      field_simp
    show (fun a => U a k) ∈ K
    rw [this]
    exact K.smul_mem _ (hrange _)
  calc (F * D).trace = (F * D * (U * star U)).trace := by rw [hUU, Matrix.mul_one]
    _ = ((F * D * U) * star U).trace := by rw [Matrix.mul_assoc (F * D) U (star U)]
    _ = (star U * (F * D * U)).trace := Matrix.trace_mul_comm _ _
    _ = (star U * (F * (D * U))).trace := by rw [Matrix.mul_assoc F D U]
    _ = (star U * F * U * Matrix.diagonal (fun k => (hD.eigenvalues k : ℂ))).trace := by
      rw [hDU]; simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring

/-- **Trace against a form vanishing on the range**: if `D` is Hermitian with range in `K` and
`x^* F x = 0` on `K`, then `tr(F D) = 0`. -/
theorem trace_mul_eq_zero_of_range {D F : Matrix n n ℂ} (hD : D.IsHermitian)
    (K : Submodule ℂ (n → ℂ)) (hrange : ∀ x, D *ᵥ x ∈ K)
    (hF : ∀ x ∈ K, star x ⬝ᵥ (F *ᵥ x) = 0) : (F * D).trace = 0 := by
  obtain ⟨v, hv, htr⟩ := trace_mul_eq_sum_eigen (F := F) hD K hrange
  rw [htr]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : hD.eigenvalues k = 0
  · rw [hk, Complex.ofReal_zero, zero_mul]
  · rw [hF _ (hv k hk), mul_zero]

/-- **Positivity of the trace against a form nonnegative on the range**: if `D ⪰ 0` has range in
`K` and `x^* F x` is a nonnegative real on `K`, then `tr(F D)` is a nonnegative real. -/
theorem trace_mul_nonneg_of_range {D F : Matrix n n ℂ} (hD : D.PosSemidef)
    (K : Submodule ℂ (n → ℂ)) (hrange : ∀ x, D *ᵥ x ∈ K)
    (hF : ∀ x ∈ K, ∃ r : ℝ, 0 ≤ r ∧ star x ⬝ᵥ (F *ᵥ x) = r) :
    ∃ r : ℝ, 0 ≤ r ∧ (F * D).trace = r := by
  obtain ⟨v, hv, htr⟩ := trace_mul_eq_sum_eigen (F := F) hD.1 K hrange
  have hk : ∀ k, ∃ r : ℝ, 0 ≤ r ∧ (hD.1.eigenvalues k : ℂ) * (star (v k) ⬝ᵥ (F *ᵥ v k)) = r := by
    intro k
    by_cases h0 : hD.1.eigenvalues k = 0
    · exact ⟨0, le_rfl, by rw [h0]; simp⟩
    · obtain ⟨r, hr, hr'⟩ := hF _ (hv k h0)
      exact ⟨hD.1.eigenvalues k * r, mul_nonneg (hD.eigenvalues_nonneg k) hr, by
        rw [hr']; push_cast; ring⟩
  choose r hr hr' using hk
  refine ⟨∑ k, r k, Finset.sum_nonneg fun k _ => hr k, ?_⟩
  rw [htr]
  push_cast
  exact Finset.sum_congr rfl fun k _ => hr' k

end TraceKernel


/-! ### Transfer of defect pairings through Fourier multipliers -/

section Transfer

lemma isCC_fmult_mulOp_comm {τ ψ : Rm m → ℂ} (hτ : Continuous τ) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) :
    IsCC (fmult (homExt τ) ∘L mulOp ψ - mulOp ψ ∘L fmult (homExt τ)) := by
  have h := (isCC_commutator_of_compactSupport hψ hψs (bdd_homExt hτ)
    (slowlyVarying_homExt hτ)).neg
  rwa [neg_sub] at h

/-- **Transfer**: for weakly null `x, y`,
`⟨τ₁(D) x_k, ψ σ(D) τ₂(D) y_k⟩ − ⟨x_k, ψ (τ̄₁ σ τ₂)(D) y_k⟩ → 0`. -/
theorem tendsto_sf_fmult_sub {τ₁ τ₂ σ ψ : Rm m → ℂ} (h₁ : Continuous τ₁) (h₂ : Continuous τ₂)
    (hσ : Continuous σ) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) {x y : ℕ → L2 m}
    (hx : WeaklyNull x) (hy : WeaklyNull y) :
    Tendsto (fun k => sf (fmult (homExt τ₁) (x k)) (fmult (homExt τ₂) (y k)) ψ σ -
      sf (x k) (y k) ψ (fun ω => conj (τ₁ ω) * σ ω * τ₂ ω)) atTop (𝓝 0) := by
  have h₁c : Continuous fun ω => conj (τ₁ ω) := Complex.continuous_conj.comp h₁
  set C₁ := fmult (homExt fun ω => conj (τ₁ ω)) with hC₁
  set K := (C₁ ∘L mulOp ψ - mulOp ψ ∘L C₁) ∘L fmult (homExt σ) ∘L fmult (homExt τ₂) with hK
  have hKcc : IsCC K := (isCC_fmult_mulOp_comm h₁c hψ hψs).comp_right _
  have hadj : ContinuousLinearMap.adjoint (fmult (homExt τ₁)) = C₁ := by
    rw [adjoint_fmult (bdd_homExt h₁), hC₁, homExt_conj]
  have hprod : C₁ ∘L fmult (homExt σ) ∘L fmult (homExt τ₂) =
      fmult (homExt fun ω => conj (τ₁ ω) * σ ω * τ₂ ω) := by
    rw [homExt_mul, homExt_mul, fmult_mul ((bdd_homExt h₁c).mul (bdd_homExt hσ)) (bdd_homExt h₂),
      fmult_mul (bdd_homExt h₁c) (bdd_homExt hσ), ContinuousLinearMap.comp_assoc]
  have e : ∀ k, sf (fmult (homExt τ₁) (x k)) (fmult (homExt τ₂) (y k)) ψ σ -
      sf (x k) (y k) ψ (fun ω => conj (τ₁ ω) * σ ω * τ₂ ω) = inner ℂ (x k) (K (y k)) := by
    intro k
    have h1 : sf (fmult (homExt τ₁) (x k)) (fmult (homExt τ₂) (y k)) ψ σ =
        inner ℂ (x k) (C₁ (mulOp ψ (fmult (homExt σ) (fmult (homExt τ₂) (y k))))) := by
      rw [sf, ← hadj, ContinuousLinearMap.adjoint_inner_right]
    have h2 : sf (x k) (y k) ψ (fun ω => conj (τ₁ ω) * σ ω * τ₂ ω) =
        inner ℂ (x k) (mulOp ψ (C₁ (fmult (homExt σ) (fmult (homExt τ₂) (y k))))) := by
      rw [sf, ← hprod]; rfl
    rw [h1, h2, ← inner_sub_right]
    rfl
  simp_rw [e]
  obtain ⟨C, hC0, hC⟩ := hx.norm_le
  have hKy := hKcc y hy
  refine squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) ?_
  simpa using (tendsto_norm_zero.comp hKy).const_mul C

/-- **Defect pairings of multiplier images**: if `u_i = τ_i(D) w_{a i}` with `w` weakly null and
`MD` a matrix defect density of `w`, then
`⟨u_i, ψ σ(D) u_j⟩ → ∫ ψ σ τ̄_i τ_j D_{a i, a j} dτ` along `MD.φ`. -/
theorem MatrixDefect.tendsto_sf_fmult {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℕ → L2 m}
    (hw : ∀ α, WeaklyNull (w α)) (MD : MatrixDefect w) (τ : κ → Rm m → ℂ)
    (hτ : ∀ i, Continuous (τ i)) (a : κ → ι) (i j : κ) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => sf (fmult (homExt (τ i)) (w (a i) (MD.φ k)))
        (fmult (homExt (τ j)) (w (a j) (MD.φ k))) ψ σ) atTop
      (𝓝 (∫ z, ψ z.1 * (conj (τ i z.2) * σ z.2 * τ j z.2) * MD.D z (a i) (a j) ∂MD.τ)) := by
  have h1 := tendsto_sf_fmult_sub (hτ i) (hτ j) hσ hψ hψs ((hw (a i)).comp MD.mono)
    ((hw (a j)).comp MD.mono)
  have h2 := MD.lim (a i) (a j) ψ (fun ω => conj (τ i ω) * σ ω * τ j ω) hψ hψs
    (((Complex.continuous_conj.comp (hτ i)).mul hσ).mul (hτ j))
  simpa using h1.add h2

end Transfer


/-! ### Derivatives of Schwartz functions and `Λ = |D|` -/

section Lambda

open SchwartzMap FourierTransform

variable [NeZero m]

/-- The coordinate vector `e_α ∈ ℝ^m`. -/
abbrev ev (α : Fin m) : Rm m := EuclideanSpace.single α 1

/-- `∂_α f` for a Schwartz function. -/
def dS (f : 𝓢(Rm m, ℂ)) (α : Fin m) : 𝓢(Rm m, ℂ) := LineDeriv.lineDerivOp (ev α) f

lemma dS_apply (f : 𝓢(Rm m, ℂ)) (α : Fin m) (x : Rm m) :
    dS f α x = fderiv ℝ f x (ev α) := rfl

/-- `𝓕(∂_α f)(ξ) = 2πi ξ_α 𝓕f(ξ)`. -/
lemma fourier_dS (f : 𝓢(Rm m, ℂ)) (α : Fin m) (ξ : Rm m) :
    𝓕 (dS f α) ξ = (2 * Real.pi * Complex.I) * (ξ α : ℂ) * 𝓕 f ξ := by
  have hg : (fun x : Rm m => inner ℝ x (ev α)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (ev α)).hasTemperateGrowth
  rw [dS, SchwartzMap.fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply hg]
  simp only [EuclideanSpace.inner_single_right, one_mul, smul_eq_mul]
  simp [mul_assoc]

lemma bdd_homExt_coord (α : Fin m) : Bdd (homExt fun ω : Rm m => (ω α : ℂ)) :=
  bdd_homExt (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) α).continuous)

lemma continuous_coord (α : Fin m) : Continuous fun ω : Rm m => (ω α : ℂ) :=
  Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) α).continuous

/-- **Gradients are curl free**: `(D_β/|D|) ∂_α f = (D_α/|D|) ∂_β f`. -/
lemma fmult_dS_symm (f : 𝓢(Rm m, ℂ)) (α β : Fin m) :
    fmult (homExt fun ω : Rm m => (ω β : ℂ)) ((dS f α).toLp 2) =
      fmult (homExt fun ω : Rm m => (ω α : ℂ)) ((dS f β).toLp 2) := by
  apply FTL_injective
  rw [FTL_fmult, FTL_fmult, FTL_toLp, FTL_toLp]
  apply Lp.ext
  filter_upwards [coeFn_mulOp (bdd_homExt_coord β).memLp ((𝓕 (dS f α)).toLp 2),
    coeFn_mulOp (bdd_homExt_coord α).memLp ((𝓕 (dS f β)).toLp 2),
    (𝓕 (dS f α)).coeFn_toLp 2 (volume : Measure (Rm m)),
    (𝓕 (dS f β)).coeFn_toLp 2 (volume : Measure (Rm m))] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, fourier_dS, fourier_dS]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [homExt]
  · rw [homExt_of_ne hξ, homExt_of_ne hξ]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- The Riesz symbol `i ω_α`. -/
def rzS (α : Fin m) (ω : Rm m) : ℂ := Complex.I * (ω α : ℂ)

lemma continuous_rzS (α : Fin m) : Continuous (rzS (m := m) α) :=
  continuous_const.mul (continuous_coord α)

/-- `Λ f = Σ_α (−i D_α/|D|) ∂_α f ∈ L²(ℝ^m)` (in Mathlib's convention `Λ = 2π|ξ|`). -/
def lam (f : 𝓢(Rm m, ℂ)) : L2 m :=
  ∑ α, fmult (homExt fun ω => conj (rzS α ω)) ((dS f α).toLp 2)

lemma homExt_sum_sq_ae :
    homExt (fun ω : Rm m => ∑ β, (ω β : ℂ) * (ω β : ℂ)) =ᵐ[volume] fun _ => (1 : ℂ) := by
  have h0 : ∀ᵐ ξ ∂(volume : Measure (Rm m)), ξ ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  filter_upwards [h0] with ξ hξ
  rw [homExt_of_ne hξ]
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  have hsum : ∑ β, (ξ β) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have e : ∑ β, (((‖ξ‖⁻¹ • ξ) β : ℝ) : ℂ) * (((‖ξ‖⁻¹ • ξ) β : ℝ) : ℂ) =
      ((∑ β, (‖ξ‖⁻¹ * ξ β) ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp [PiLp.smul_apply, sq]
  rw [e]
  have : ∑ β, (‖ξ‖⁻¹ * ξ β) ^ 2 = 1 := by
    simp only [mul_pow, ← Finset.mul_sum, hsum]
    field_simp
  rw [this, Complex.ofReal_one]

/-- `Σ_β (D_β/|D|)² = 1` as Fourier multipliers. -/
lemma sum_fmult_coord_sq (v : L2 m) :
    ∑ β, fmult (homExt fun ω : Rm m => (ω β : ℂ)) (fmult (homExt fun ω : Rm m => (ω β : ℂ)) v)
      = v := by
  have h : ∀ β : Fin m, fmult (homExt fun ω : Rm m => (ω β : ℂ)) ∘L
      fmult (homExt fun ω : Rm m => (ω β : ℂ)) =
        fmult (homExt fun ω : Rm m => (ω β : ℂ) * (ω β : ℂ)) := fun β => by
    rw [homExt_mul, fmult_mul (bdd_homExt_coord β) (bdd_homExt_coord β)]
  have hsum := fmult_sum (m := m) Finset.univ (a := fun β => homExt fun ω : Rm m =>
    (ω β : ℂ) * (ω β : ℂ)) fun β _ => bdd_homExt ((continuous_coord β).mul (continuous_coord β))
  have hS : (fun ξ => ∑ β, homExt (fun ω : Rm m => (ω β : ℂ) * (ω β : ℂ)) ξ) =
      homExt (fun ω : Rm m => ∑ β, (ω β : ℂ) * (ω β : ℂ)) :=
    (homExt_sum Finset.univ fun β (ω : Rm m) => (ω β : ℂ) * (ω β : ℂ)).symm
  rw [hS] at hsum
  have hc : Continuous fun ω : Rm m => ∑ β, (ω β : ℂ) * (ω β : ℂ) :=
    continuous_finsetSum _ fun β _ => (continuous_coord β).fun_mul (continuous_coord β)
  rw [fmult_congr_ae (bdd_homExt hc).memLp homExt_sum_sq_ae, fmult_one] at hsum
  have := congrArg (fun T : L2 m →L[ℂ] L2 m => T v) hsum
  simp only [ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply] at this
  conv_rhs => rw [this]
  exact Finset.sum_congr rfl fun β _ => by rw [← h β]; rfl

/-- **`∂_α f = (i D_α/|D|) Λ f`**. -/
theorem dS_eq_rz_lam (f : 𝓢(Rm m, ℂ)) (α : Fin m) :
    (dS f α).toLp 2 = fmult (homExt (rzS α)) (lam f) := by
  have hprod : ∀ β, fmult (homExt (rzS α)) ∘L fmult (homExt fun ω => conj (rzS β ω)) =
      fmult (homExt fun ω : Rm m => (ω β : ℂ)) ∘L fmult (homExt fun ω : Rm m => (ω α : ℂ)) :=
    fun β => by
      have e1 : fmult (homExt (rzS α)) ∘L fmult (homExt fun ω => conj (rzS β ω)) =
          fmult (fun ξ => homExt (rzS α) ξ * homExt (fun ω => conj (rzS β ω)) ξ) :=
        (fmult_mul (bdd_homExt (continuous_rzS α))
          (bdd_homExt (Complex.continuous_conj.comp (continuous_rzS β)))).symm
      have e2 : fmult (homExt fun ω : Rm m => (ω β : ℂ)) ∘L
          fmult (homExt fun ω : Rm m => (ω α : ℂ)) = fmult (fun ξ =>
            homExt (fun ω : Rm m => (ω β : ℂ)) ξ * homExt (fun ω : Rm m => (ω α : ℂ)) ξ) :=
        (fmult_mul (bdd_homExt_coord β) (bdd_homExt_coord α)).symm
      rw [e1, e2, ← homExt_mul, ← homExt_mul]
      congr 2
      funext ω
      simp only [rzS, map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination (-(ω α : ℂ) * (ω β : ℂ)) * Complex.I_sq
  rw [lam, map_sum]
  have e : ∀ β, fmult (homExt (rzS α)) (fmult (homExt fun ω => conj (rzS β ω))
      ((dS f β).toLp 2)) = fmult (homExt fun ω : Rm m => (ω β : ℂ))
        (fmult (homExt fun ω : Rm m => (ω β : ℂ)) ((dS f α).toLp 2)) := fun β => by
    have := congrArg (fun T : L2 m →L[ℂ] L2 m => T ((dS f β).toLp 2)) (hprod β)
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this, ← fmult_dS_symm]
  simp_rw [e]
  exact (sum_fmult_coord_sq _).symm

end Lambda


/-! ### Weak nullity of `∂h` by integration by parts -/

section WeakNull

open SchwartzMap

variable [NeZero m]

lemma WeaklyNull.finsetSum {κ : Type*} (s : Finset κ) {u : κ → ℕ → L2 m}
    (hu : ∀ i ∈ s, WeaklyNull (u i)) : WeaklyNull fun k => ∑ i ∈ s, u i k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0, fun _ => by simp⟩, fun _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

/-- A bounded sequence that is weakly null against a dense set is weakly null. -/
lemma weaklyNull_of_dense {u : ℕ → L2 m} (hb : ∃ C, ∀ k, ‖u k‖ ≤ C) {S : Set (L2 m)}
    (hS : Dense S) (h : ∀ w ∈ S, Tendsto (fun k => inner ℂ w (u k)) atTop (𝓝 0)) :
    WeaklyNull u := by
  refine ⟨hb, fun v => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw, hwS⟩ := Metric.dense_iff.mp hS v (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h w hwS) (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  have hvw : ‖v - w‖ < ε / (2 * (C + 1)) := by
    rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hw
  have h1 : ‖inner ℂ (v - w) (u k)‖ ≤ ε / (2 * (C + 1)) * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hvw.le (hC k) (norm_nonneg _) (by positivity))
  have h2 : ε / (2 * (C + 1)) * C < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h3 := hN k hk
  rw [dist_zero_right] at h3 ⊢
  calc ‖inner ℂ v (u k)‖ = ‖inner ℂ (v - w) (u k) + inner ℂ w (u k)‖ := by
        rw [inner_sub_left, sub_add_cancel]
    _ ≤ ‖inner ℂ (v - w) (u k)‖ + ‖inner ℂ w (u k)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (h1.trans h2.le) h3
    _ = ε := add_halves ε

/-- `⟨s, t⟩_{L²} = ∫ s̄ t` for Schwartz functions. -/
lemma inner_toLp_eq (s t : 𝓢(Rm m, ℂ)) :
    inner ℂ (s.toLp 2 : L2 m) (t.toLp 2) = ∫ x, conj (s x) * t x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [s.coeFn_toLp 2 (volume : Measure (Rm m)),
    t.coeFn_toLp 2 (volume : Measure (Rm m))] with x hs ht
  rw [hs, ht, RCLike.inner_apply]
  ring

/-- The `ℝ`-bilinear pairing `(a, b) ↦ ā b` on `ℂ`. -/
def conjMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

lemma conjMul_apply (a b : ℂ) : conjMul a b = conj a * b := rfl

/-- **Integration by parts**: `⟨s, ∂_α f⟩ = −⟨∂_α s, f⟩`. -/
lemma inner_toLp_dS (s f : 𝓢(Rm m, ℂ)) (α : Fin m) :
    inner ℂ (s.toLp 2 : L2 m) ((dS f α).toLp 2) = -inner ℂ ((dS s α).toLp 2 : L2 m) (f.toLp 2) := by
  rw [inner_toLp_eq, inner_toLp_eq]
  have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := (volume : Measure (Rm m)))
    s f conjMul (ev α)
  simpa only [conjMul_apply, dS] using h

/-- Schwartz functions are dense in `L²(ℝ^m)`. -/
lemma dense_range_schwartz_toLp :
    Dense (Set.range fun s : 𝓢(Rm m, ℂ) => (s.toLp 2 : L2 m)) := by
  have h : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Rm m))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact h

/-- **`∂_α h_k ⇀ 0`** (`weaklyNull` of Theorem 1 discharged): if `h_k → 0` in `L²` and
`sup_k ‖∂_α h_k‖_{L²} < ∞`, then `∂_α h_k` is weakly null in `L²(ℝ^m)`. -/
theorem weaklyNull_dS {f : ℕ → 𝓢(Rm m, ℂ)} (hf : Tendsto (fun k => ‖((f k).toLp 2 : L2 m)‖) atTop (𝓝 0))
    (α : Fin m) (hb : ∃ C, ∀ k, ‖((dS (f k) α).toLp 2 : L2 m)‖ ≤ C) :
    WeaklyNull fun k => ((dS (f k) α).toLp 2 : L2 m) := by
  refine weaklyNull_of_dense hb dense_range_schwartz_toLp ?_
  rintro _ ⟨s, rfl⟩
  have h0 : Tendsto (fun k => -inner ℂ ((dS s α).toLp 2 : L2 m) ((f k).toLp 2)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (squeeze_zero_norm (fun k => norm_inner_le_norm _ _) ?_)
    have := hf.const_mul ‖((dS s α).toLp 2 : L2 m)‖
    rwa [mul_zero] at this
  refine h0.congr fun k => ?_
  exact (inner_toLp_dS s (f k) α).symm

/-- `Λ h_k ⇀ 0` under the same hypotheses for every `α`. -/
theorem weaklyNull_lam {f : ℕ → 𝓢(Rm m, ℂ)} (hf : Tendsto (fun k => ‖((f k).toLp 2 : L2 m)‖) atTop (𝓝 0))
    (hb : ∀ α, ∃ C, ∀ k, ‖((dS (f k) α).toLp 2 : L2 m)‖ ≤ C) :
    WeaklyNull fun k => lam (f k) := by
  simp only [lam]
  exact WeaklyNull.finsetSum _ fun α _ => (weaklyNull_dS hf α (hb α)).map _

end WeakNull

/-! ### Uniqueness with smooth spatial tests -/

section SmoothTests

variable [NeZero m]

/-- Uniform approximation of a continuous compactly supported function by smooth compactly
supported ones. -/
lemma exists_smooth_approx {ψ : Rm m → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Rm m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ ∀ x, |ψ x - χ x| ≤ ε := by
  obtain ⟨g, hg, hgψ⟩ := (hψs.uniformContinuous_of_continuous hψ).exists_contDiff_dist_le hε
  obtain ⟨R₀, hR₀⟩ := hψs.isCompact.isBounded.subset_closedBall (0 : Rm m)
  set R := max R₀ 1
  let θ : ContDiffBump (0 : Rm m) := ⟨R, R + 1, by positivity, by linarith⟩
  refine ⟨fun x => θ x * g x, θ.contDiff.mul hg, θ.hasCompactSupport.mul_right, fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : Rm m) R
  · show |ψ x - θ x * g x| ≤ ε
    rw [θ.one_of_mem_closedBall hx, one_mul, ← Real.dist_eq, dist_comm]
    exact (hgψ x).le
  · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (closedBall_subset_closedBall (le_max_left _ _) (hR₀ h))
    have h1 := (hgψ x).le
    rw [hψx, Real.dist_eq, sub_zero] at h1
    show |ψ x - θ x * g x| ≤ ε
    rw [hψx, zero_sub, abs_neg, abs_mul, abs_of_nonneg (θ.nonneg' x)]
    calc θ x * |g x| ≤ 1 * |g x| := mul_le_mul_of_nonneg_right θ.le_one (abs_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact h1

/-- **Density uniqueness with smooth spatial tests.** -/
theorem ae_eq_zero_of_smoothTest {τ : Measure (Xs m)} [IsFiniteMeasure τ] {G : Xs m → ℂ}
    (hGm : Measurable G) (hG : Integrable G τ)
    (h : ∀ χ σ : Rm m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ → Continuous σ →
      (∀ x, 0 ≤ σ x ∧ σ x ≤ 1) → ∫ z, ((χ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ = 0) :
    G =ᵐ[τ] 0 := by
  refine ae_eq_zero_of_boxTest hGm hG fun ψ σ hψσ => ?_
  have hint : ∀ χ : Rm m → ℝ, Continuous χ → (∃ B, ∀ x, |χ x| ≤ B) →
      Integrable (fun z => ((χ z.1 * σ z.2 : ℝ) : ℂ) * G z) τ := fun χ hχ ⟨B, hB⟩ =>
    hG.bdd_mul (c := B) ((Complex.continuous_ofReal.comp ((hχ.comp continuous_fst).mul
      (hψσ.2.2.1.comp (continuous_subtype_val.comp continuous_snd)))).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hB _) (abs_le.mpr ⟨by linarith [(hψσ.2.2.2.2 z.2).1],
          (hψσ.2.2.2.2 z.2).2⟩) (abs_nonneg _) ((abs_nonneg _).trans (hB z.1))).trans
          (by rw [mul_one]))
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  set L := ∫ z, ‖G z‖ ∂τ
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨χ, hχ, hχs, hψχ⟩ := exists_smooth_approx hψσ.1 hψσ.2.1 (ε := ε / (L + 1))
    (by positivity)
  have hχB : ∃ B, ∀ x, |χ x| ≤ B := by
    obtain ⟨B, hB⟩ := hχ.continuous.bounded_above_of_compact_support hχs
    exact ⟨B, fun x => by simpa [Real.norm_eq_abs] using hB x⟩
  have hψB : ∃ B, ∀ x, |ψ x| ≤ B := ⟨1, fun x => by
    rw [abs_of_nonneg (hψσ.2.2.2.1 x).1]; exact (hψσ.2.2.2.1 x).2⟩
  have h0 := h χ σ hχ hχs hψσ.2.2.1 hψσ.2.2.2.2
  have hdiff : ∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ =
      ∫ z, (((ψ z.1 - χ z.1) * σ z.2 : ℝ) : ℂ) * G z ∂τ := by
    rw [← sub_zero (∫ z, ((ψ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ), ← h0,
      ← integral_sub (hint ψ hψσ.1 hψB) (hint χ hχ.continuous hχB)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    push_cast; ring
  rw [hdiff, zero_add]
  calc ‖∫ z, (((ψ z.1 - χ z.1) * σ z.2 : ℝ) : ℂ) * G z ∂τ‖
      ≤ ∫ z, ε / (L + 1) * ‖G z‖ ∂τ := by
        refine norm_integral_le_of_norm_le (hG.norm.const_mul _)
          (Eventually.of_forall fun z => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hσ1 : |σ z.2| ≤ 1 := by
          rw [abs_of_nonneg (hψσ.2.2.2.2 _).1]; exact (hψσ.2.2.2.2 _).2
        calc |ψ z.1 - χ z.1| * |σ z.2| ≤ ε / (L + 1) * 1 :=
              mul_le_mul (hψχ _) hσ1 (abs_nonneg _) (by positivity)
          _ = ε / (L + 1) := mul_one _
    _ = ε / (L + 1) * L := integral_const_mul _ _
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end SmoothTests


/-! ### Pointwise algebra: symbol matrices, the kernel of `P_g` and the physical trace

Field vectors are indexed by the entries `P = (a, c)` of a metric perturbation; a real bilinear
form `β` on arrays has the complex matrix `β(E_P, E_Q)` (`coefMat β`), and on a field vector `x`
with real and imaginary arrays `X₁, X₂` the sesquilinear form is
`x^* β x = β(X₁, X₁) + β(X₂, X₂) + i(β(X₁, X₂) − β(X₂, X₁))`. -/

section Pointwise

/-- The field index: entries `(a, c)` of a metric perturbation. -/
abbrev FI (m : ℕ) := Fin m × Fin m

/-- The matrix unit `E_P`. -/
abbrev Eu (P : FI m) : Mat m := Matrix.single P.1 P.2 1

/-- A real bilinear form on arrays. -/
structure IsBilinArr (β : Mat m → Mat m → ℝ) : Prop where
  add_left : ∀ U U' W, β (U + U') W = β U W + β U' W
  smul_left : ∀ (r : ℝ) U W, β (r • U) W = r * β U W
  add_right : ∀ U W W', β U (W + W') = β U W + β U W'
  smul_right : ∀ (r : ℝ) U W, β U (r • W) = r * β U W

namespace IsBilinArr

variable {β β' : Mat m → Mat m → ℝ} (hβ : IsBilinArr β)
include hβ

lemma expand_left (U W : Mat m) : β U W = ∑ P : FI m, U P.1 P.2 * β (Eu P) W := by
  conv_lhs => rw [mat_eq_sum_single U]
  rw [sum_of_additive (fun V => β V W) (fun a b => hβ.add_left a b W)]
  exact Finset.sum_congr rfl fun P _ => hβ.smul_left _ _ _

lemma expand_right (U W : Mat m) : β U W = ∑ Q : FI m, W Q.1 Q.2 * β U (Eu Q) := by
  conv_lhs => rw [mat_eq_sum_single W]
  rw [sum_of_additive (fun V => β U V) (fun a b => hβ.add_right U a b)]
  exact Finset.sum_congr rfl fun Q _ => hβ.smul_right _ _ _

lemma expand (U W : Mat m) :
    β U W = ∑ P : FI m, ∑ Q : FI m, U P.1 P.2 * W Q.1 Q.2 * β (Eu P) (Eu Q) := by
  rw [hβ.expand_left]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hβ.expand_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Q _ => by ring

lemma sub (hβ' : IsBilinArr β') : IsBilinArr fun U W => β U W - β' U W :=
  ⟨fun _ _ _ => by rw [hβ.add_left, hβ'.add_left]; ring,
    fun _ _ _ => by rw [hβ.smul_left, hβ'.smul_left]; ring,
    fun _ _ _ => by rw [hβ.add_right, hβ'.add_right]; ring,
    fun _ _ _ => by rw [hβ.smul_right, hβ'.smul_right]; ring⟩

lemma add (hβ' : IsBilinArr β') : IsBilinArr fun U W => β U W + β' U W :=
  ⟨fun _ _ _ => by rw [hβ.add_left, hβ'.add_left]; ring,
    fun _ _ _ => by rw [hβ.smul_left, hβ'.smul_left]; ring,
    fun _ _ _ => by rw [hβ.add_right, hβ'.add_right]; ring,
    fun _ _ _ => by rw [hβ.smul_right, hβ'.smul_right]; ring⟩

lemma const_mul (c : ℝ) : IsBilinArr fun U W => c * β U W :=
  ⟨fun _ _ _ => by rw [hβ.add_left]; ring, fun _ _ _ => by rw [hβ.smul_left]; ring,
    fun _ _ _ => by rw [hβ.add_right]; ring, fun _ _ _ => by rw [hβ.smul_right]; ring⟩

end IsBilinArr

lemma IsBilinArr.finset_sum {κ : Type*} (t : Finset κ) {β : κ → Mat m → Mat m → ℝ}
    (h : ∀ i, IsBilinArr (β i)) : IsBilinArr fun U W => ∑ i ∈ t, β i U W :=
  ⟨fun _ _ _ => by simp only [(h _).add_left, Finset.sum_add_distrib],
    fun _ _ _ => by simp only [(h _).smul_left, Finset.mul_sum],
    fun _ _ _ => by simp only [(h _).add_right, Finset.sum_add_distrib],
    fun _ _ _ => by simp only [(h _).smul_right, Finset.mul_sum]⟩

/-- The complex matrix `β(E_P, E_Q)` of a real bilinear form on arrays. -/
def coefMat (β : Mat m → Mat m → ℝ) : Matrix (FI m) (FI m) ℂ :=
  Matrix.of fun P Q => (β (Eu P) (Eu Q) : ℂ)

/-- The real array of a field vector. -/
def reArr (x : FI m → ℂ) : Mat m := Matrix.of fun a c => (x (a, c)).re
/-- The imaginary array of a field vector. -/
def imArr (x : FI m → ℂ) : Mat m := Matrix.of fun a c => (x (a, c)).im

/-- A field vector with symmetric array. -/
def IsSymVec (x : FI m → ℂ) : Prop := ∀ a c, x (a, c) = x (c, a)

lemma IsSymVec.re {x : FI m → ℂ} (hx : IsSymVec x) : IsSymmM (reArr x) := fun a c => by
  simp only [reArr, Matrix.of_apply, hx a c]

lemma IsSymVec.im {x : FI m → ℂ} (hx : IsSymVec x) : IsSymmM (imArr x) := fun a c => by
  simp only [imArr, Matrix.of_apply, hx a c]

/-- **The sesquilinear form of `coefMat β`.** -/
theorem IsBilinArr.star_coefMat_mulVec {β : Mat m → Mat m → ℝ} (hβ : IsBilinArr β)
    (x y : FI m → ℂ) :
    star x ⬝ᵥ (coefMat β *ᵥ y) = ((β (reArr x) (reArr y) + β (imArr x) (imArr y) : ℝ) : ℂ)
      + Complex.I * ((β (reArr x) (imArr y) - β (imArr x) (reArr y) : ℝ) : ℂ) := by
  have e : star x ⬝ᵥ (coefMat β *ᵥ y) =
      ∑ P, ∑ Q, (β (Eu P) (Eu Q) : ℂ) * (conj (x P) * y Q) := by
    simp only [dotProduct, Matrix.mulVec, coefMat, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring
  rw [e, hβ.expand (reArr x), hβ.expand (imArr x), hβ.expand (reArr x) (imArr y),
    hβ.expand (imArr x) (reArr y)]
  simp only [reArr, imArr, Matrix.of_apply, Prod.mk.eta]
  push_cast
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

variable [NeZero m]

/-! #### Bilinearity of the symbol forms -/

lemma isBilinArr_Pform (b : LorentzMetric m) (ξ : Cov m) : IsBilinArr (Pform_g b ξ) :=
  ⟨fun _ _ _ => by simp only [Pform_g, PformI, PcoreI_add_left]; ring,
    fun _ _ _ => by simp only [Pform_g, PformI, PcoreI_smul_left]; ring,
    fun _ _ _ => by simp only [Pform_g, PformI, PcoreI_add_right]; ring,
    fun _ _ _ => by simp only [Pform_g, PformI, PcoreI_smul_right]; ring⟩

lemma isBilinArr_dP (b : LorentzMetric m) (ξ ζ : Cov m) : IsBilinArr (dP_g b ξ ζ) :=
  ⟨fun _ _ _ => by simp only [dP_g, dPformI, dPcoreI_add_left]; ring,
    fun _ _ _ => by simp only [dP_g, dPformI, dPcoreI_smul_left]; ring,
    fun _ _ _ => by simp only [dP_g, dPformI, dPcoreI_add_right]; ring,
    fun _ _ _ => by simp only [dP_g, dPformI, dPcoreI_smul_right]; ring⟩

lemma isBilinArr_dMetricP (b : LorentzMetric m) {H : Mat m} (hH : IsSymmM H) (ξ : Cov m) :
    IsBilinArr (dMetricP_g b H ξ) := by
  have hP := isBilinArr_Pform b ξ
  have hd := isBilinArr_dP b ξ (contr_g b H ξ)
  refine ⟨fun U U' W => ?_, fun r U W => ?_, fun U W W' => ?_, fun r U W => ?_⟩ <;>
    simp only [cov1_g b hH, symVar_g_add_right, symVar_g_smul_right, hP.add_left, hP.add_right,
      hP.smul_left, hP.smul_right, hd.add_left, hd.add_right, hd.smul_left, hd.smul_right] <;>
    ring

lemma Vg_g_add (T ξ : Cov m) (U U' : Mat m) : Vg_g T ξ (U + U') = Vg_g T ξ U + Vg_g T ξ U' := by
  funext c
  simp only [Vg_g, Matrix.vecMul_add, Matrix.add_mulVec, dotProduct_add, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Vg_g_smul (T ξ : Cov m) (r : ℝ) (U : Mat m) : Vg_g T ξ (r • U) = r • Vg_g T ξ U := by
  funext c
  simp only [Vg_g, Matrix.vecMul_smul, Matrix.smul_mulVec, dotProduct_smul, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

lemma Ucirc_g_add (T ξ : Cov m) (U U' : Mat m) :
    Ucirc_g T ξ (U + U') = Ucirc_g T ξ U + Ucirc_g T ξ U' := by
  ext a c
  simp only [Ucirc_g, Vg_g_add, sym, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Pi.add_apply]
  ring

lemma Ucirc_g_smul (T ξ : Cov m) (r : ℝ) (U : Mat m) :
    Ucirc_g T ξ (r • U) = r • Ucirc_g T ξ U := by
  ext a c
  simp only [Ucirc_g, Vg_g_smul, sym, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The transverse screen pairing `⟨U°_T, W°_T⟩_b`. -/
def screen (b : LorentzMetric m) (T ξ : Cov m) (U W : Mat m) : ℝ :=
  ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W)

lemma isBilinArr_screen (b : LorentzMetric m) (T ξ : Cov m) : IsBilinArr (screen b T ξ) :=
  ⟨fun _ _ _ => by simp only [screen, Ucirc_g_add, ipb_g, ipbI_add_left],
    fun _ _ _ => by simp only [screen, Ucirc_g_smul, ipb_g, ipbI_smul_left],
    fun _ _ _ => by simp only [screen, Ucirc_g_add, ipb_g, ipbI_add_right],
    fun _ _ _ => by simp only [screen, Ucirc_g_smul, ipb_g, ipbI_smul_right]⟩

/-! #### The kernel of `P_b(ξ)` from `𝐏 x = 0` -/

/-- `P_b(ξ) U` is symmetric for symmetric `U`. -/
lemma Pop_g_isSymm (b : LorentzMetric m) (ξ : Cov m) {U : Mat m} (hU : IsSymmM U) :
    IsSymmM (Pop_g b ξ U) := by
  have hG := b.inv_symM
  have hGUG : ∀ a c, (b.inv * U * b.inv) a c = (b.inv * U * b.inv) c a := fun a c => by
    have ht : (b.inv * U * b.inv)ᵀ = b.inv * U * b.inv := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hG.transpose_eq, SymM.transpose_eq hU,
        Matrix.mul_assoc]
    have := congrFun (congrFun ht c) a
    rwa [Matrix.transpose_apply] at this
  intro a c
  simp only [Pop_g, PopI, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, hGUG a c, hG a c]
  ring

lemma eq_zero_of_frob_self {X : Mat m} (h : frob X X = 0) : X = 0 := by
  have h1 : ∀ a ∈ Finset.univ, ∑ c, X a c * X a c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun c _ => mul_self_nonneg _).mp h
  ext a c
  have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (X a c)).mp
    (h1 a (Finset.mem_univ _)) c (Finset.mem_univ _)
  simpa using this

/-- A real symmetric array annihilated by `𝐏` in the weak sense lies in `ker P_b(ξ)`. -/
lemma Pop_g_eq_zero_of_forall (b : LorentzMetric m) (ξ : Cov m) {U : Mat m} (hU : IsSymmM U)
    (h : ∀ P : FI m, Pform_g b ξ (Eu P) U = 0) : Pop_g b ξ U = 0 := by
  have hP := isBilinArr_Pform b ξ
  have hall : ∀ W, Pform_g b ξ W U = 0 := fun W => by
    rw [hP.expand_left]; exact Finset.sum_eq_zero fun P _ => by rw [h P, mul_zero]
  have hS := Pop_g_isSymm b ξ hU
  have := hall (Pop_g b ξ U)
  rw [Pform_g, PformI_symm b.jb ξ b.inv_symM, ← Pform_g, Pform_g_eq_frob b ξ U hS] at this
  exact eq_zero_of_frob_self this

/-- **`𝐏 x = 0` forces the real and imaginary arrays into `ker P_b(ξ)`.** -/
theorem Pop_g_eq_zero_of_coefMat (b : LorentzMetric m) (ξ : Cov m) {x : FI m → ℂ}
    (hx : IsSymVec x) (h0 : coefMat (Pform_g b ξ) *ᵥ x = 0) :
    Pop_g b ξ (reArr x) = 0 ∧ Pop_g b ξ (imArr x) = 0 := by
  have hP := isBilinArr_Pform b ξ
  have hrow : ∀ P, ∑ Q, (Pform_g b ξ (Eu P) (Eu Q) : ℂ) * x Q = 0 := fun P => by
    have := congrFun h0 P
    simpa only [Matrix.mulVec, dotProduct, coefMat, Matrix.of_apply, Pi.zero_apply] using this
  refine ⟨Pop_g_eq_zero_of_forall b ξ hx.re fun P => ?_,
    Pop_g_eq_zero_of_forall b ξ hx.im fun P => ?_⟩
  · have := congrArg Complex.re (hrow P)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at this
    rw [hP.expand_right]
    simpa only [reArr, Matrix.of_apply, Prod.mk.eta, mul_comm] using this
  · have := congrArg Complex.im (hrow P)
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at this
    rw [hP.expand_right]
    simpa only [imArr, Matrix.of_apply, Prod.mk.eta, mul_comm] using this

/-- **Trace of a kernel-proportional form**: if `𝐏 D = 0` for a Hermitian `D` with symmetric
range and `β = c S` on `ker P_b(ξ)`, then `tr(β D) = c tr(S D)`. -/
theorem trace_coefMat_eq (b : LorentzMetric m) (ξ : Cov m) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : coefMat (Pform_g b ξ) * D = 0)
    {β S : Mat m → Mat m → ℝ} (hβ : IsBilinArr β) (hS : IsBilinArr S) (c : ℝ)
    (hker : ∀ U W, IsSymmM U → IsSymmM W → Pop_g b ξ U = 0 → Pop_g b ξ W = 0 →
      β U W = c * S U W) :
    (coefMat β * D).trace = c * (coefMat S * D).trace := by
  have h0 := trace_mul_eq_zero_of_range (F := coefMat β - (c : ℂ) • coefMat S) hD
    (LinearMap.range (Matrix.mulVecLin D)) (fun y => ⟨y, rfl⟩) ?_
  · rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      sub_eq_zero] at h0
    exact h0
  rintro _ ⟨y, rfl⟩
  have hs := hsym y
  have hk := Pop_g_eq_zero_of_coefMat b ξ hs (by
    rw [Matrix.mulVec_mulVec, hP, Matrix.zero_mulVec])
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hβ.star_coefMat_mulVec, hS.star_coefMat_mulVec,
    hker _ _ hs.re hs.re hk.1 hk.1, hker _ _ hs.im hs.im hk.2 hk.2,
    hker _ _ hs.re hs.im hk.1 hk.2, hker _ _ hs.im hs.re hk.2 hk.1]
  push_cast
  ring

/-! #### Gauge arrays pair to zero with the kernel -/

/-- `ζ·∂_ξP_b(ξ)(ξ ⊙ v, W) = 0` for `W ∈ ker P_b(ξ)`. -/
lemma dP_g_gauge (b : LorentzMetric m) (ξ ζ v : Cov m) {W : Mat m} (hW : IsSymmM W)
    (hPW : Pop_g b ξ W = 0) : dP_g b ξ ζ (sym ξ v) W = 0 := by
  have h := dPcoreI_gauge ξ ζ v b.inv_symM hW
  have k : PcoreI b.inv ξ (symI ζ v) W = 0 := by
    rw [PcoreI_symm ξ b.inv_symM]; exact PcoreI_eq_zero_of_Pop_g b hPW (symI_symM _ _)
  rw [k, add_zero] at h
  rw [dP_g, dPformI, ← symI_eq_sym, h, mul_zero]

/-- `d_bP_b(ξ)[H](ξ ⊙ v, W) = 0` for `W ∈ ker P_b(ξ)`. -/
lemma dMetricP_g_gauge (b : LorentzMetric m) {H : Mat m} (hH : IsSymmM H) (ξ v : Cov m)
    {W : Mat m} (hW : IsSymmM W) (hPW : Pop_g b ξ W = 0) : dMetricP_g b H ξ (sym ξ v) W = 0 := by
  have h1 : Pform_g b ξ (sym ξ v) W = 0 := PformI_gauge_left b.jb ξ v b.inv_symM hW
  have h3 : Pform_g b ξ (symVar_g b H (sym ξ v)) W = 0 := by
    rw [Pform_g, PformI_symm b.jb ξ b.inv_symM, ← Pform_g,
      Pform_g_eq_frob b ξ W (symVar_g_isSymm b hH (sym_isSymm ξ v)), hPW]
    simp [frob]
  have h4 : Pform_g b ξ (sym ξ v) (symVar_g b H W) = 0 :=
    PformI_gauge_left b.jb ξ v b.inv_symM (symVar_g_isSymm b hH hW)
  rw [cov1_g b hH, h1, dP_g_gauge b ξ _ v hW hPW, h3, h4]
  ring

/-- **The trace of `d_bP[H]` against a kernel-valued density** (`(M5)`, metric half): on the cone it
is `−½ d_bq_b(ξ)[H] j_b tr(S_T D)`, off the cone it vanishes. -/
theorem trace_dMetricP (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {H : Mat m} (hH : IsSymmM H)
    {ξ : Cov m} (hξ : ξ ≠ 0) {T : Cov m} (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : coefMat (Pform_g b ξ) * D = 0) :
    (coefMat (dMetricP_g b H ξ) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * dqMetric_g b H ξ * b.jb : ℝ) : ℂ) * (coefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    exact trace_coefMat_eq b ξ hD hsym hP (isBilinArr_dMetricP b hH ξ) (isBilinArr_screen b T ξ)
      _ fun U W hU hW hPU hPW => by
        rw [dMetricP_g_null_kernel b hm hTξ hH hU hW hPU hPW, screen]; ring
  · have := trace_coefMat_eq b ξ hD hsym hP (isBilinArr_dMetricP b hH ξ)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        rw [dMetricP_g_gauge b hH ξ v hW hPW, zero_mul]
    rw [this, Complex.ofReal_zero, zero_mul]

/-- **The trace of `ζ·∂_ξP` against a kernel-valued density** (`(M5)`, `ξ`-half). -/
theorem trace_dP (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0) (ζ : Cov m)
    {T : Cov m} (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : coefMat (Pform_g b ξ) * D = 0) :
    (coefMat (dP_g b ξ ζ) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * (2 * bdot_g b ξ ζ) * b.jb : ℝ) : ℂ) * (coefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    exact trace_coefMat_eq b ξ hD hsym hP (isBilinArr_dP b ξ ζ) (isBilinArr_screen b T ξ)
      _ fun U W hU hW hPU hPW => by
        rw [dP_g_null_kernel b hm hTξ hU hW hPU hPW ζ, screen]; ring
  · have := trace_coefMat_eq b ξ hD hsym hP (isBilinArr_dP b ξ ζ)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        rw [dP_g_gauge b ξ ζ v hW hPW, zero_mul]
    rw [this, Complex.ofReal_zero, zero_mul]

/-- **Nonnegativity of the physical trace** on the cone: `tr(S_T D)` is a nonnegative real. -/
theorem screen_trace_nonneg (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (hq : qb_g b ξ = 0) {T : Cov m} (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.PosSemidef) (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : coefMat (Pform_g b ξ) * D = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (coefMat (screen b T ξ) * D).trace = r := by
  have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
  refine trace_mul_nonneg_of_range hD (LinearMap.range (Matrix.mulVecLin D)) (fun y => ⟨y, rfl⟩) ?_
  rintro _ ⟨y, rfl⟩
  have hs := hsym y
  have hk := Pop_g_eq_zero_of_coefMat b ξ hs (by
    rw [Matrix.mulVec_mulVec, hP, Matrix.zero_mulVec])
  simp only [Matrix.mulVecLin_apply]
  refine ⟨screen b T ξ (reArr (D *ᵥ y)) (reArr (D *ᵥ y)) +
    screen b T ξ (imArr (D *ᵥ y)) (imArr (D *ᵥ y)),
    add_nonneg (screen_norm_nonneg b hm hq hξ hTξ hs.re hk.1)
      (screen_norm_nonneg b hm hq hξ hTξ hs.im hk.2), ?_⟩
  have hsymm : screen b T ξ (reArr (D *ᵥ y)) (imArr (D *ᵥ y)) =
      screen b T ξ (imArr (D *ᵥ y)) (reArr (D *ᵥ y)) := by
    simp only [screen, ipb_g]; exact ipbI_comm b.inv_symM
  rw [(isBilinArr_screen b T ξ).star_coefMat_mulVec, hsymm, sub_self, Complex.ofReal_zero,
    mul_zero, add_zero]

end Pointwise


/-! ### Local uniqueness with smooth tests -/

section LocalUniqueness

variable [NeZero m]

lemma hasCompactSupport_fst {χ : Rm m → ℂ} (h : HasCompactSupport χ) (c : Xs m → ℂ) :
    HasCompactSupport fun z : Xs m => χ z.1 * c z :=
  HasCompactSupport.intro (h.isCompact.prod isCompact_univ) fun z hz => by
    have : z.1 ∉ tsupport χ := fun h' => hz ⟨h', Set.mem_univ _⟩
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

/-- **Density uniqueness with smooth compactly supported spatial tests**, for a density that is
only locally integrable in `x`. -/
theorem ae_eq_zero_of_smoothTest_loc {τ : Measure (Xs m)} [IsFiniteMeasure τ] {G : Xs m → ℂ}
    (hGm : Measurable G)
    (hint : ∀ χ : Rm m → ℝ, Continuous χ → HasCompactSupport χ →
      Integrable (fun z => (χ z.1 : ℂ) * G z) τ)
    (h : ∀ χ σ : Rm m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
      Continuous σ → (∀ x, 0 ≤ σ x ∧ σ x ≤ 1) → ∫ z, ((χ z.1 * σ z.2 : ℝ) : ℂ) * G z ∂τ = 0) :
    G =ᵐ[τ] 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ z ∂τ, ‖z.1‖ ≤ n → G z = 0 := by
    intro n
    let θ : ContDiffBump (0 : Rm m) := ⟨(n : ℝ) + 1, n + 2, by positivity, by linarith⟩
    have hθ : ∀ z : Xs m, ‖z.1‖ ≤ n → θ z.1 = 1 := fun z hz =>
      θ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; show ‖z.1‖ ≤ (n : ℝ) + 1; linarith)
    have key := ae_eq_zero_of_smoothTest (G := fun z => (θ z.1 : ℂ) * G z)
      ((Complex.continuous_ofReal.comp (θ.continuous.comp continuous_fst)).measurable.mul hGm)
      (hint θ θ.continuous θ.hasCompactSupport) fun χ σ hχ hχs hσ hσ01 => by
        have := h (fun x => χ x * θ x) σ (hχ.mul θ.contDiff) hχs.mul_right hσ hσ01
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        push_cast; ring
    filter_upwards [key] with z hz hzn
    simpa only [Pi.zero_apply, hθ z hzn, Complex.ofReal_one, one_mul] using hz
  filter_upwards [ae_all_iff.mpr hn] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
  exact hz n hn

end LocalUniqueness

/-! ### The gauge-free data and `P_g M = M P_g = 0` -/

section GaugeFree

open SchwartzMap

variable [NeZero m]

/-- A Euclidean direction as a covector. -/
def cv (ω : Rm m) : Cov m := fun α => ω α

lemma sum_sq_cv (z : Xs m) : ∑ α, cv (z.2 : Rm m) α ^ 2 = 1 := by
  have h1 : ‖(z.2 : Rm m)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
  simpa only [cv, Real.norm_eq_abs, sq_abs] using h1

lemma cv_ne_zero (z : Xs m) : cv (z.2 : Rm m) ≠ 0 := by
  intro h
  have := sum_sq_cv z
  simp [h] at this

/-- `b⁻¹(ξ, b ξ) = |ξ|²`. -/
lemma bdot_g_mat_mulVec (b : LorentzMetric m) (ξ : Cov m) :
    bdot_g b ξ (b.mat *ᵥ ξ) = ∑ α, ξ α ^ 2 := by
  have hm : b.matᵀ = b.mat := SymM.transpose_eq b.symm
  rw [bdot_g, bdotI_eq_raised b.inv_symM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hm, Matrix.mulVec_mulVec, b.mul_inv, Matrix.one_mulVec]
  simp only [dotProduct, sq]

/-- The coefficient expansion `P_b(ξ)(E_P, E_Q) = C^{αβ}_{PQ}(b) ξ_α ξ_β`. -/
lemma Pform_g_Eu (b : LorentzMetric m) (ξ : Cov m) (P Q : FI m) :
    Pform_g b ξ (Eu P) (Eu Q) = ∑ α, ∑ β, ξ α * ξ β * coefB b.inv b.jb α β P Q := by
  have hB : IsBilinCov fun x y => BformI b.inv b.jb x (Eu P) y (Eu Q) :=
    ⟨fun x x' y => BformI_add_ξ b.inv b.jb x x' y _ _,
      fun r x y => BformI_smul_ξ b.inv b.jb r x y _ _,
      fun x y y' => BformI_add_ζ b.inv b.jb x y y' _ _,
      fun r x y => BformI_smul_ζ b.inv b.jb r x y _ _⟩
  rw [Pform_g, ← BformI_diag, hB.expand]
  rfl

/-- The coefficient expansion `d_bP_b(ξ)[H](E_P, E_Q) = d_bC[H]^{αβ}_{PQ} ξ_α ξ_β`. -/
lemma dMetricP_g_Eu (b : LorentzMetric m) (H : Mat m) (ξ : Cov m) (P Q : FI m) :
    dMetricP_g b H ξ (Eu P) (Eu Q) = ∑ α, ∑ β, ξ α * ξ β *
      dBformI b.inv b.jb H (Pi.single α 1) (Eu P) (Pi.single β 1) (Eu Q) := by
  rw [← dBformI_diag, (isBilin_dBformI b.inv b.jb H (Eu P) (Eu Q)).expand]

/-- **The gauge-free data of Section 2** in one chart (no gauge, no coordinate condition): the
smooth limit metric `g`, the cut-off perturbations `h_k = g_k − g` with `h_k → 0` in `L²` and
`∂h_k` bounded in `L²`, the `(M6)` coefficients `C(g_k) → C(g)` uniformly, and the two inputs
taken from the variational structure of the action (see the module docstring):

* `m6`: the divergence-form vacuum equation `(M6)` paired with `Q h = χ σ(D) E_{PQ'} h` and
  integrated by parts, i.e. `Σ ⟨C^{αβ}_{PQ}(g_k) ∂_β h_Q, χ σ(D) ∂_α h_{Q'}⟩ → 0`;
* `first_var`: the exact first variation `S'_{g+h}[v] = 0`, whose degree-two part
  `½ Σ ⟨d_gC[v]^{αβ}_{PQ} ∂_β h_Q, ∂_α h_P⟩` converges to `∫ G^{ab}(g) v_{ab} dV_g`. -/
structure GaugeFreeData (m : ℕ) [NeZero m] where
  g : Rm m → LorentzMetric m
  inv_cont : Continuous fun x => (g x).inv
  mat_cont : Continuous fun x => (g x).mat
  jb_cont : Continuous fun x => (g x).jb
  dim : (m : ℝ) ≠ 2
  h : ℕ → FI m → 𝓢(Rm m, ℂ)
  h_symm : ∀ k a c, h k (a, c) = h k (c, a)
  h_L2 : ∀ P, Tendsto (fun k => ‖((h k P).toLp 2 : L2 m)‖) atTop (𝓝 0)
  dh_bdd : ∀ P α, ∃ C, ∀ k, ‖((dS (h k P) α).toLp 2 : L2 m)‖ ≤ C
  Ck : ℕ → Rm m → Fin m → Fin m → FI m → FI m → ℝ
  Ck_cont : ∀ k α β P Q, Continuous fun x => Ck k x α β P Q
  Ck_unif : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ k x α β P Q, |Ck k x α β P Q - coefB (g x).inv (g x).jb α β P Q| ≤ δ k
  m6 : ∀ χ σ : Rm m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
    Continuous σ → (∀ x, 0 ≤ σ x ∧ σ x ≤ 1) → ∀ P Q',
      Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf ((dS (h k Q) β).toLp 2) ((dS (h k Q') α).toLp 2)
        (fun x => ((χ x * Ck k x α β P Q : ℝ) : ℂ)) (fun ω => (σ ω : ℂ))) atTop (𝓝 0)
  einstein : (Rm m → Mat m) → ℝ
  first_var : ∀ v : Rm m → Mat m, Continuous v → HasCompactSupport v → (∀ x, IsSymmM (v x)) →
    Tendsto (fun k => (1 / 2 : ℂ) * ∑ P, ∑ Q, ∑ α, ∑ β,
      sf ((dS (h k Q) β).toLp 2) ((dS (h k P) α).toLp 2)
        (fun x => ((dBformI (g x).inv (g x).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1)
          (Eu Q) : ℝ) : ℂ)) 1) atTop (𝓝 (einstein v))

namespace GaugeFreeData

variable (H : GaugeFreeData m)

/-- The fields `Λ h_P`. -/
def w : FI m → ℕ → L2 m := fun P k => lam (H.h k P)

lemma weaklyNull_w (P : FI m) : WeaklyNull (H.w P) := weaklyNull_lam (H.h_L2 P) (H.dh_bdd P)

/-- **Gérard's matrix defect density** of `Λ h`. -/
def MD : MatrixDefect H.w := (exists_matrixDefect H.weaklyNull_w).some

instance : IsFiniteMeasure H.MD.τ := H.MD.finite

lemma continuous_coefB (α β : Fin m) (P Q : FI m) :
    Continuous fun x => coefB (H.g x).inv (H.g x).jb α β P Q := by
  have hG := H.inv_cont
  have hj := H.jb_cont
  simp only [coefB, BformI, BcoreI, bdotI, contrI, ipbI, trbI]
  fun_prop

lemma continuous_dBformI {v : Rm m → Mat m} (hv : Continuous v) (α β : Fin m) (P Q : FI m) :
    Continuous fun x => dBformI (H.g x).inv (H.g x).jb (v x) (Pi.single α 1) (Eu P)
      (Pi.single β 1) (Eu Q) := by
  have hG := H.inv_cont
  have hj := H.jb_cont
  simp only [dBformI, dBcoreI, BcoreI, BcoreVarI, ipb2I, bdotI, contrI, ipbI, trbI]
  fun_prop

lemma continuous_coord (α : Fin m) : Continuous fun z : Xs m => cv (z.2 : Rm m) α :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) α).continuous.comp
    (continuous_subtype_val.comp continuous_snd)

lemma continuous_P (P Q : FI m) :
    Continuous fun z : Xs m => Pform_g (H.g z.1) (cv (z.2 : Rm m)) (Eu P) (Eu Q) := by
  simp only [Pform_g_Eu]
  refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ =>
    ((continuous_coord α).mul (continuous_coord β)).mul
      ((H.continuous_coefB α β P Q).comp continuous_fst)

lemma integrable_mul_D {f : Xs m → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (Q Q' : FI m) : Integrable (fun z => f z * H.MD.D z Q Q') H.MD.τ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfs
  exact (H.MD.integrable Q Q').bdd_mul (c := C) hf.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- Gérard's limit for `⟨∂_β h_Q, ψ σ(D) ∂_α h_{Q'}⟩` along the defect subsequence. -/
theorem tendsto_sf_dS (Q Q' : FI m) (α β : Fin m) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => sf ((dS (H.h (H.MD.φ k) Q) β).toLp 2)
        ((dS (H.h (H.MD.φ k) Q') α).toLp 2) ψ σ) atTop
      (𝓝 (∫ z, ψ z.1 * (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σ z.2) *
        H.MD.D z Q Q' ∂H.MD.τ)) := by
  have h := H.MD.tendsto_sf_fmult H.weaklyNull_w (κ := Fin m × FI m) (fun p => rzS p.1)
    (fun p => continuous_rzS p.1) (fun p => p.2) (β, Q) (α, Q') hψ hψs hσ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e2 : ∀ z : Xs m, ψ z.1 * (conj (rzS β z.2) * σ z.2 * rzS α z.2) * H.MD.D z Q Q' =
      ψ z.1 * (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σ z.2) * H.MD.D z Q Q' :=
    fun z => by
      simp only [rzS, cv, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      linear_combination (-(ψ z.1 * ((z.2 : Rm m) β : ℂ) * ((z.2 : Rm m) α : ℂ) * σ z.2 *
        H.MD.D z Q Q')) * hI
  rw [integral_congr_ae (Eventually.of_forall e2)] at h
  refine h.congr fun k => ?_
  simp only [w, dS_eq_rz_lam]

/-- Replacement `C(g_k) → C(g)` at a cost `‖C(g_k) − C(g)‖_∞ ‖∂h‖²`. -/
lemma tendsto_sf_replace {x y : ℕ → L2 m} (hx : ∃ C, ∀ k, ‖x k‖ ≤ C)
    (hy : ∃ C, ∀ k, ‖y k‖ ≤ C) {ψ : ℕ → Rm m → ℂ} {ψ₀ : Rm m → ℂ} (hψ : ∀ k, Bdd (ψ k))
    (hψ₀ : Bdd ψ₀) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ k x, ‖ψ k x - ψ₀ x‖ ≤ ε k) {σ : Rm m → ℂ} (hσ : Continuous σ) :
    Tendsto (fun k => sf (x k) (y k) (ψ k) σ - sf (x k) (y k) ψ₀ σ) atTop (𝓝 0) := by
  obtain ⟨Cx, hCx⟩ := hx
  obtain ⟨Cy, hCy⟩ := hy
  have e : ∀ k, sf (x k) (y k) (ψ k) σ - sf (x k) (y k) ψ₀ σ =
      sf (x k) (y k) (fun z => ψ k z - ψ₀ z) σ := fun k => by
    simp only [sf, mulOp_sub (hψ k) hψ₀, sub_apply, inner_sub_right]
  simp_rw [e]
  refine squeeze_zero_norm (fun k => norm_sf_le _ _ ((hψ k).sub hψ₀)
    ((norm_nonneg _).trans (hle k 0)) (hle k) hσ) ?_
  have : Tendsto (fun k => Cx * Cy * (ε k * supS σ)) atTop (𝓝 (Cx * Cy * (0 * supS σ))) :=
    (hε.mul_const _).const_mul _
  rw [zero_mul, mul_zero] at this
  have hε0 : ∀ k, 0 ≤ ε k := fun k => (norm_nonneg _).trans (hle k 0)
  refine squeeze_zero (fun k => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (hε0 k) (supS_nonneg σ))) (fun k => ?_) this
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hCx k) (hCy k) (norm_nonneg _)
    ((norm_nonneg _).trans (hCx k))) (mul_nonneg (hε0 k) (supS_nonneg σ))

lemma w_symm (a c : Fin m) : H.w (a, c) = H.w (c, a) := by
  funext k; simp only [w, H.h_symm k a c]

/-- **Symmetry of the density in the field index** (`h` is a symmetric array). -/
theorem ae_D_symm : ∀ᵐ z ∂H.MD.τ, ∀ y, IsSymVec (H.MD.D z *ᵥ y) := by
  have hent : ∀ (a c : Fin m) (Q : FI m), ∀ᵐ z ∂H.MD.τ,
      H.MD.D z (a, c) Q = H.MD.D z (c, a) Q := by
    intro a c Q
    have h0 := ae_eq_zero_of_boxTest (τ := H.MD.τ)
      (G := fun z => H.MD.D z (a, c) Q - H.MD.D z (c, a) Q)
      ((H.MD.meas _ _).sub (H.MD.meas _ _)) ((H.MD.integrable _ _).sub (H.MD.integrable _ _))
      fun ψ σ hψσ => by
        have hψ := continuous_ofReal_comp hψσ.1
        have hψs := hasCompactSupport_ofReal_comp hψσ.2.1
        have hσ := continuous_ofReal_comp hψσ.2.2.1
        have l1 := H.MD.lim (a, c) Q _ _ hψ hψs hσ
        have l2 := H.MD.lim (c, a) Q _ _ hψ hψs hσ
        rw [H.w_symm a c] at l1
        have heq := tendsto_nhds_unique l1 l2
        have hi : ∀ P, Integrable (fun z : Xs m => (ψ z.1 : ℂ) * (σ z.2 : ℂ) * H.MD.D z P Q)
            H.MD.τ := fun P =>
          H.integrable_mul_D (continuous_prod_sph hψ hσ)
            (hasCompactSupport_prod (σ := fun x => (σ x : ℂ)) hψs) P Q
        rw [← sub_eq_zero, ← integral_sub (hi _) (hi _)] at heq
        rw [← heq]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        push_cast; ring
    filter_upwards [h0] with z hz
    exact sub_eq_zero.mp hz
  have hall : ∀ᵐ z ∂H.MD.τ, ∀ p : Fin m × Fin m × FI m,
      H.MD.D z (p.1, p.2.1) p.2.2 = H.MD.D z (p.2.1, p.1) p.2.2 :=
    ae_all_iff.mpr fun p => hent p.1 p.2.1 p.2.2
  filter_upwards [hall] with z hz y a c
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun Q _ => by rw [hz (a, c, Q)]

/-- The symbol matrix `𝐏(x, ω)_{PQ} = P_{g(x)}(ω)(E_P, E_Q)`. -/
def Psym (z : Xs m) : Matrix (FI m) (FI m) ℂ := coefMat (Pform_g (H.g z.1) (cv (z.2 : Rm m)))

/-- **`P_g M = 0`** (gauge-free, Proposition `prop:stress`, first step): from `(M6)` tested
against `Q h`, the replacement `C(g_k) → C(g)` and Gérard's theorem,
`∫ tr(P_g σ₀(Q) dM) = 0` for all symbols, hence `𝐏 D = 0` `τ`-almost everywhere. -/
theorem ae_P_mul_D : ∀ᵐ z ∂H.MD.τ, H.Psym z * H.MD.D z = 0 := by
  have hent : ∀ P Q', ∀ᵐ z ∂H.MD.τ, (H.Psym z * H.MD.D z) P Q' = 0 := by
    intro P Q'
    have hG : ∀ z, (H.Psym z * H.MD.D z) P Q' = ∑ Q,
        (Pform_g (H.g z.1) (cv (z.2 : Rm m)) (Eu P) (Eu Q) : ℂ) * H.MD.D z Q Q' := fun z => by
      simp only [Psym, Matrix.mul_apply, coefMat, Matrix.of_apply]
    refine ae_eq_zero_of_smoothTest_loc ?_ ?_ ?_
    · simp only [hG]
      exact Finset.measurable_sum _ fun Q _ =>
        (Complex.measurable_ofReal.comp (H.continuous_P P Q).measurable).mul (H.MD.meas Q Q')
    · intro χ hχ hχs
      simp only [hG, Finset.mul_sum]
      refine integrable_finsetSum _ fun Q _ => ?_
      have := H.integrable_mul_D (f := fun z : Xs m => (χ z.1 : ℂ) *
          (Pform_g (H.g z.1) (cv (z.2 : Rm m)) (Eu P) (Eu Q) : ℂ))
        (((continuous_ofReal_comp hχ).comp continuous_fst).mul
          (Complex.continuous_ofReal.comp (H.continuous_P P Q)))
        (hasCompactSupport_fst (hasCompactSupport_ofReal_comp hχs) _) Q Q'
      simpa only [mul_assoc] using this
    intro χ σ hχ hχs hσ hσ01
    set σc : Rm m → ℂ := fun ω => (σ ω : ℂ)
    have hσc : Continuous σc := continuous_ofReal_comp hσ
    set ψC : Fin m → Fin m → FI m → Rm m → ℂ := fun α β Q x =>
      ((χ x * coefB (H.g x).inv (H.g x).jb α β P Q : ℝ) : ℂ)
    have hψC : ∀ α β Q, Continuous (ψC α β Q) := fun α β Q =>
      continuous_ofReal_comp (hχ.continuous.mul (H.continuous_coefB α β P Q))
    have hψCs : ∀ α β Q, HasCompactSupport (ψC α β Q) := fun α β Q =>
      hasCompactSupport_ofReal_comp hχs.mul_right
    set u : FI m → Fin m → ℕ → L2 m := fun Q β k => (dS (H.h (H.MD.φ k) Q) β).toLp 2
    set L : ℂ := ∑ Q, ∑ α, ∑ β, ∫ z, ψC α β Q z.1 *
      (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2) * H.MD.D z Q Q' ∂H.MD.τ
    have hlim : Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k) (ψC α β Q) σc) atTop
        (𝓝 L) :=
      tendsto_finsetSum _ fun Q _ => tendsto_finsetSum _ fun α _ => tendsto_finsetSum _
        fun β _ => H.tendsto_sf_dS Q Q' α β (hψC α β Q) (hψCs α β Q) hσc
    have hm6 := (H.m6 χ σ hχ hχs hσ hσ01 P Q').comp H.MD.mono.tendsto_atTop
    obtain ⟨δ, hδ, hδle⟩ := H.Ck_unif
    obtain ⟨Mχ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hχs
    have hrep : Tendsto (fun k => ∑ Q, ∑ α, ∑ β,
        (sf (u Q β k) (u Q' α k) (fun x => ((χ x * H.Ck (H.MD.φ k) x α β P Q : ℝ) : ℂ)) σc -
          sf (u Q β k) (u Q' α k) (ψC α β Q) σc)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (s := Finset.univ) fun Q _ =>
        tendsto_finsetSum (s := Finset.univ) fun α _ => tendsto_finsetSum (s := Finset.univ)
          fun β _ => tendsto_sf_replace (x := u Q β) (y := u Q' α)
            (by obtain ⟨C, hC⟩ := H.dh_bdd Q β; exact ⟨C, fun k => hC _⟩)
            (by obtain ⟨C, hC⟩ := H.dh_bdd Q' α; exact ⟨C, fun k => hC _⟩)
            (ψ := fun k x => ((χ x * H.Ck (H.MD.φ k) x α β P Q : ℝ) : ℂ)) (ψ₀ := ψC α β Q)
            (fun k => bdd_of_compactSupport (continuous_ofReal_comp
              (hχ.continuous.mul (H.Ck_cont _ α β P Q))) (hasCompactSupport_ofReal_comp
                hχs.mul_right))
            (bdd_of_compactSupport (hψC α β Q) (hψCs α β Q))
            (ε := fun k => Mχ * δ (H.MD.φ k))
            (by simpa using (hδ.comp H.MD.mono.tendsto_atTop).const_mul Mχ)
            (fun k x => by
              simp only [ψC]
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
              exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMχ x) (hδle _ x α β P Q)
                (abs_nonneg _) ((norm_nonneg _).trans (hMχ x))) hσc
      simpa using this
    have hzero : Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k) (ψC α β Q) σc) atTop
        (𝓝 0) := by
      have := hm6.sub hrep
      rw [sub_zero] at this
      refine this.congr fun k => ?_
      simp only [Function.comp_apply, Finset.sum_sub_distrib, u]
      ring
    have hL : L = 0 := tendsto_nhds_unique hlim hzero
    rw [← hL]
    have hint : ∀ α β Q, Integrable (fun z : Xs m => ψC α β Q z.1 *
        (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2) * H.MD.D z Q Q') H.MD.τ :=
      fun α β Q => H.integrable_mul_D (f := fun z : Xs m => ψC α β Q z.1 *
        (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2))
        (((hψC α β Q).comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp ((continuous_coord β).mul (continuous_coord α))).mul
          (hσc.comp (continuous_subtype_val.comp continuous_snd))))
        (hasCompactSupport_fst (hψCs α β Q) _) Q Q'
    have e : L = ∫ z, ∑ Q, ∑ α, ∑ β, ψC α β Q z.1 *
        (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2) * H.MD.D z Q Q' ∂H.MD.τ := by
      rw [integral_finsetSum _ fun Q _ => integrable_finsetSum _ fun α _ =>
        integrable_finsetSum _ fun β _ => hint α β Q]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β Q]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => hint α β Q]
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hG z, Pform_g_Eu, ψC, σc]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    ring
  filter_upwards [ae_all_iff.mpr fun P => ae_all_iff.mpr (hent P)] with z hz
  ext P Q'
  exact hz P Q'

/-! #### The physical measure -/

/-- The null cone `{q_g(x, ξ) = 0}`. -/
def cone : Set (Xs m) := {z | qb_g (H.g z.1) (cv (z.2 : Rm m)) = 0}

lemma continuous_cv : Continuous fun z : Xs m => cv (z.2 : Rm m) :=
  continuous_pi fun α => continuous_coord α

lemma measurableSet_cone : MeasurableSet H.cone := by
  have hG : Continuous fun z : Xs m => (H.g z.1).inv := H.inv_cont.comp continuous_fst
  have hc := continuous_cv (m := m)
  have : Continuous fun z : Xs m => qb_g (H.g z.1) (cv (z.2 : Rm m)) := by
    simp only [qb_g, qbI, bdotI]
    fun_prop
  exact measurableSet_eq_fun this.measurable measurable_const

/-- The matrix of `(gξ)·∂_ξP_g(ξ)`, whose trace against `D` is `−j_g tr_phys D` on the cone. -/
def physMat (z : Xs m) : Matrix (FI m) (FI m) ℂ :=
  coefMat (dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)))

lemma continuous_physMat (P Q : FI m) : Continuous fun z : Xs m =>
    dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) (Eu P) (Eu Q) := by
  have hG : Continuous fun z : Xs m => (H.g z.1).inv := H.inv_cont.comp continuous_fst
  have hM : Continuous fun z : Xs m => (H.g z.1).mat := H.mat_cont.comp continuous_fst
  have hj : Continuous fun z : Xs m => (H.g z.1).jb := H.jb_cont.comp continuous_fst
  have hc := continuous_cv (m := m)
  simp only [dP_g, dPformI, dPcoreI, bdotI, contrI, ipbI, trbI, Matrix.mulVec, dotProduct]
  fun_prop

lemma trace_physMat (z : Xs m) : (H.physMat z * H.MD.D z).trace = ∑ P, ∑ Q,
    (dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) (Eu P) (Eu Q) : ℂ) *
      H.MD.D z Q P := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, physMat, coefMat, Matrix.of_apply]

/-- **The physical density** `ρ = ¼ j_g tr_phys(D)` on `{q_g = 0}` (and `0` elsewhere), in the
`T`-independent form `ρ = −¼ Re tr((gξ)·∂_ξP_g(ξ) D)` supplied by `(M5)`
(`physDensity_eq`). -/
def physDensity : Xs m → ℝ :=
  H.cone.indicator fun z => -(1 / 4) * (H.physMat z * H.MD.D z).trace.re

/-- **The exact physical measure** `dμ_phys = ¼ j_g tr_phys dM` on the null cone. -/
def muPhys : Measure (Xs m) := H.MD.τ.withDensity fun z => ENNReal.ofReal (H.physDensity z)

lemma measurable_physDensity : Measurable H.physDensity := by
  refine (Measurable.const_mul ?_ _).indicator H.measurableSet_cone
  simp only [trace_physMat]
  exact Complex.measurable_re.comp (Finset.measurable_sum _ fun P _ =>
    Finset.measurable_sum _ fun Q _ =>
      (Complex.measurable_ofReal.comp (H.continuous_physMat P Q).measurable).mul (H.MD.meas Q P))

/-- The density is PSD, has symmetric range and is annihilated by `𝐏`, `τ`-a.e. -/
theorem ae_good : ∀ᵐ z ∂H.MD.τ, (H.MD.D z).PosSemidef ∧ (∀ y, IsSymVec (H.MD.D z *ᵥ y)) ∧
    H.Psym z * H.MD.D z = 0 := by
  filter_upwards [H.MD.psd, H.ae_D_symm, H.ae_P_mul_D] with z h1 h2 h3 using ⟨h1, h2, h3⟩

/-- **`ρ = ¼ j_g tr_phys(D)`** on the cone, for every timelike transversal `T`, with
`tr_phys(D) = tr(S_T D) ≥ 0` (independent of `T`). -/
theorem physDensity_eq {z : Xs m} (hD : (H.MD.D z).PosSemidef)
    (hs : ∀ y, IsSymVec (H.MD.D z *ᵥ y)) (hP : H.Psym z * H.MD.D z = 0) (hq : z ∈ H.cone)
    {T : Cov m} (hT : IsTimelike (H.g z.1) T) :
    ∃ r : ℝ, 0 ≤ r ∧ (coefMat (screen (H.g z.1) T (cv (z.2 : Rm m))) * H.MD.D z).trace = r ∧
      H.physDensity z = 1 / 4 * (H.g z.1).jb * r := by
  obtain ⟨r, hr, hre⟩ := screen_trace_nonneg (H.g z.1) H.dim (cv_ne_zero z) hq hT hD hs hP
  refine ⟨r, hr, hre, ?_⟩
  have h := trace_dP (H.g z.1) H.dim (cv_ne_zero z) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) hT hD.1
    hs hP
  have hq' : qb_g (H.g z.1) (cv (z.2 : Rm m)) = 0 := hq
  simp only [hq', ↓reduceIte] at h
  rw [bdot_g_mat_mulVec, sum_sq_cv, hre, ← Complex.ofReal_mul] at h
  rw [physDensity, Set.indicator_of_mem hq, physMat, h, Complex.ofReal_re]
  ring

lemma ae_physDensity_nonneg : ∀ᵐ z ∂H.MD.τ, 0 ≤ H.physDensity z := by
  filter_upwards [H.ae_good] with z ⟨hD, hs, hP⟩
  by_cases hq : z ∈ H.cone
  · obtain ⟨r, hr, -, he⟩ := H.physDensity_eq hD hs hP hq (isTimelike_frameTime (H.g z.1))
    rw [he]
    exact mul_nonneg (mul_nonneg (by norm_num) (H.g z.1).jb_pos.le) hr
  · rw [physDensity, Set.indicator_of_notMem hq]

/-- `μ_phys` is carried by the null cone. -/
theorem muPhys_compl_cone : H.muPhys H.coneᶜ = 0 := by
  rw [muPhys, withDensity_apply _ H.measurableSet_cone.compl]
  rw [setLIntegral_congr_fun H.measurableSet_cone.compl (g := fun _ => 0) fun z hz => by
    simp only [physDensity, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]]
  exact lintegral_zero

/-- `μ_phys` is locally finite. -/
theorem muPhys_lt_top (R : ℝ) : H.muPhys {z | ‖z.1‖ ≤ R} < ⊤ := by
  let θ : ContDiffBump (0 : Rm m) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hθ1 : ∀ z : Xs m, ‖z.1‖ ≤ R → θ z.1 = 1 := fun z hz =>
    θ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; show ‖z.1‖ ≤ max R 0 + 1
      linarith [le_max_left R 0])
  have hS : MeasurableSet {z : Xs m | ‖z.1‖ ≤ R} :=
    measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
  have hf : Integrable (fun z => (θ z.1 : ℂ) * (H.physMat z * H.MD.D z).trace) H.MD.τ := by
    simp only [trace_physMat, Finset.mul_sum]
    refine integrable_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => ?_
    have := H.integrable_mul_D (f := fun z : Xs m => (θ z.1 : ℂ) *
        (dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) (Eu P) (Eu Q) : ℂ))
      (((continuous_ofReal_comp θ.continuous).comp continuous_fst).mul
        (Complex.continuous_ofReal.comp (H.continuous_physMat P Q)))
      (hasCompactSupport_fst (hasCompactSupport_ofReal_comp θ.hasCompactSupport) _) Q P
    simpa only [mul_assoc] using this
  have hint : Integrable (fun z => θ z.1 * H.physDensity z) H.MD.τ := by
    refine ((hf.re.const_mul (-(1 / 4))).indicator H.measurableSet_cone).congr
      (Eventually.of_forall fun z => ?_)
    by_cases hq : z ∈ H.cone
    · have hre : ∀ (a : ℝ) (t : ℂ), RCLike.re ((a : ℂ) * t) = a * t.re := fun a t =>
        Complex.re_ofReal_mul a t
      simp only [physDensity, Set.indicator_of_mem hq, hre]; ring
    · simp only [physDensity, Set.indicator_of_notMem hq, mul_zero]
  calc H.muPhys {z | ‖z.1‖ ≤ R}
      = ∫⁻ z in {z | ‖z.1‖ ≤ R}, ENNReal.ofReal (H.physDensity z) ∂H.MD.τ :=
        withDensity_apply _ hS
    _ = ∫⁻ z in {z | ‖z.1‖ ≤ R}, ENNReal.ofReal (θ z.1 * H.physDensity z) ∂H.MD.τ :=
        setLIntegral_congr_fun hS fun z hz => by rw [hθ1 z hz, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (θ z.1 * H.physDensity z) ∂H.MD.τ := setLIntegral_le_lintegral _ _
    _ < ⊤ := hint.lintegral_lt_top

/-- **Evenness**: under the reality symmetry `D(x, −ξ) = conj D(x, ξ)` of the density,
`ρ(x, −ξ) = ρ(x, ξ)`. -/
theorem physDensity_antipode {z z' : Xs m} (h1 : z'.1 = z.1)
    (h2 : (z'.2 : Rm m) = -(z.2 : Rm m)) (hD : ∀ P Q, H.MD.D z' P Q = conj (H.MD.D z P Q)) :
    H.physDensity z' = H.physDensity z := by
  have hcv : cv (z'.2 : Rm m) = -cv (z.2 : Rm m) := by funext α; simp [cv, h2]
  have hcone : z' ∈ H.cone ↔ z ∈ H.cone := by
    simp only [cone, Set.mem_ofPred_eq, h1, hcv, qb_g, qbI, bdotI, Pi.neg_apply, neg_mul,
      mul_neg, neg_neg]
  have hdP : ∀ P Q, dP_g (H.g z'.1) (cv (z'.2 : Rm m)) ((H.g z'.1).mat *ᵥ cv (z'.2 : Rm m))
      (Eu P) (Eu Q) = dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m))
      (Eu P) (Eu Q) := fun P Q => by
    have hb := isBilin_dP_g (H.g z.1) (Eu P) (Eu Q)
    rw [h1, hcv, Matrix.mulVec_neg, ← neg_one_smul ℝ (cv (z.2 : Rm m)),
      ← neg_one_smul ℝ ((H.g z.1).mat *ᵥ _), hb.smul_left, hb.smul_right]
    ring
  by_cases hq : z ∈ H.cone
  · simp only [physDensity, Set.indicator_of_mem hq, Set.indicator_of_mem (hcone.mpr hq),
      trace_physMat, hdP, hD, Complex.re_sum, Complex.re_ofReal_mul, Complex.conj_re]
  · simp only [physDensity, Set.indicator_of_notMem hq,
      Set.indicator_of_notMem (mt hcone.mp hq)]

/-! #### The stress identity -/

lemma dBformI_zero_H (G : Mat m) (j : ℝ) (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m) :
    dBformI G j 0 ξ U ζ W = 0 := by
  simp [dBformI, dBcoreI, BcoreVarI, ipb2I, bdotI, contrI, trbI]

/-- **The stress identity**, first identity of `(M2)` (Proposition `prop:stress`):
`∫ G^{ab}(g) v_{ab} dV_g = ∫ ξ^a ξ^b v_{ab} dμ_phys`, with `ξ^aξ^b v_{ab} = −d_gq_g[v]`, with the
exact factor `¼ j_g` and sign, for every continuous compactly supported symmetric `v`. -/
theorem stress_identity {v : Rm m → Mat m} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvsym : ∀ x, IsSymmM (v x)) :
    H.einstein v = ∫ z, -dqMetric_g (H.g z.1) (v z.1) (cv (z.2 : Rm m)) ∂H.muPhys := by
  set dC : Fin m → Fin m → FI m → FI m → Rm m → ℂ := fun α β P Q x =>
    ((dBformI (H.g x).inv (H.g x).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1) (Eu Q) : ℝ) : ℂ)
  have hdC : ∀ α β P Q, Continuous (dC α β P Q) := fun α β P Q =>
    Complex.continuous_ofReal.comp (H.continuous_dBformI hv α β P Q)
  have hdCs : ∀ α β P Q, HasCompactSupport (dC α β P Q) := fun α β P Q =>
    HasCompactSupport.intro hvs fun x hx => by
      simp only [dC, image_eq_zero_of_notMem_tsupport hx, dBformI_zero_H, Complex.ofReal_zero]
  set ω2 : Fin m → Fin m → Xs m → ℂ := fun α β z =>
    (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * (1 : Rm m → ℂ) z.2)
  have hint : ∀ α β P Q, Integrable (fun z : Xs m => dC α β P Q z.1 * ω2 α β z *
      H.MD.D z Q P) H.MD.τ := fun α β P Q =>
    H.integrable_mul_D (f := fun z => dC α β P Q z.1 * ω2 α β z)
      (((hdC α β P Q).comp continuous_fst).mul ((Complex.continuous_ofReal.comp
        ((continuous_coord β).mul (continuous_coord α))).mul continuous_const))
      (hasCompactSupport_fst (hdCs α β P Q) _) Q P
  -- Gérard limit of the degree-two term
  have hlim := (tendsto_finsetSum (s := Finset.univ) fun P _ =>
    tendsto_finsetSum (s := Finset.univ) fun Q _ => tendsto_finsetSum (s := Finset.univ)
      fun α _ => tendsto_finsetSum (s := Finset.univ) fun β _ =>
        H.tendsto_sf_dS Q P α β (σ := (1 : Rm m → ℂ)) (hdC α β P Q) (hdCs α β P Q)
          continuous_one).const_mul
    (1 / 2 : ℂ)
  have hfv := (H.first_var v hv hvs hvsym).comp H.MD.mono.tendsto_atTop
  have hE := tendsto_nhds_unique hfv hlim
  -- interchange of sums and integrals
  have e1 : ∑ P, ∑ Q, ∑ α, ∑ β, ∫ z, dC α β P Q z.1 * ω2 α β z * H.MD.D z Q P ∂H.MD.τ =
      ∫ z, (coefMat (dMetricP_g (H.g z.1) (v z.1) (cv (z.2 : Rm m))) * H.MD.D z).trace
        ∂H.MD.τ := by
    have e : ∑ P, ∑ Q, ∑ α, ∑ β, ∫ z, dC α β P Q z.1 * ω2 α β z * H.MD.D z Q P ∂H.MD.τ =
        ∫ z, ∑ P, ∑ Q, ∑ α, ∑ β, dC α β P Q z.1 * ω2 α β z * H.MD.D z Q P ∂H.MD.τ := by
      rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ =>
        integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β P Q]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [integral_finsetSum _ fun Q _ => integrable_finsetSum _ fun α _ =>
        integrable_finsetSum _ fun β _ => hint α β P Q]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β P Q]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => hint α β P Q]
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coefMat, Matrix.of_apply,
      dMetricP_g_Eu, dC, ω2, Pi.one_apply]
    push_cast
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  -- the pointwise `(M5)` identity
  have hpt : ∀ᵐ z ∂H.MD.τ, (1 / 2 : ℂ) *
      (coefMat (dMetricP_g (H.g z.1) (v z.1) (cv (z.2 : Rm m))) * H.MD.D z).trace =
      ((H.physDensity z * -dqMetric_g (H.g z.1) (v z.1) (cv (z.2 : Rm m)) : ℝ) : ℂ) := by
    filter_upwards [H.ae_good] with z ⟨hD, hs, hP⟩
    rw [trace_dMetricP (H.g z.1) H.dim (hvsym z.1) (cv_ne_zero z)
      (isTimelike_frameTime (H.g z.1)) hD.1 hs hP]
    split_ifs with hq
    · obtain ⟨r, -, hre, he⟩ := H.physDensity_eq hD hs hP hq (isTimelike_frameTime (H.g z.1))
      rw [hre, he]
      push_cast
      ring
    · rw [physDensity, Set.indicator_of_notMem hq]
      simp
  rw [e1, integral_congr_ae (Eventually.of_forall fun z => rfl), ← integral_const_mul,
    integral_congr_ae hpt, integral_complex_ofReal] at hE
  rw [Complex.ofReal_injective hE, muPhys, integral_withDensity_eq_integral_toReal_smul
    H.measurable_physDensity.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [H.ae_physDensity_nonneg] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]

end GaugeFreeData

end GaugeFree

end VacuumTransport.Microlocal
