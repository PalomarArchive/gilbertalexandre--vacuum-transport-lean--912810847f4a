module

public import VacuumTransport.CoordinateEinsteinM6M8

/-!
# Antipodal evenness of defect measures and the coordinate vacuum Euler–Lagrange identity

**Part 1 (`[M5]`).** For real-valued `L²` data the Gérard matrix defect densities satisfy the
antipodal conjugation symmetry `D_{αβ}(x, −ω) = conj D_{αβ}(x, ω)` in the weak sense
(`matrixDefect_antipodal_conj`, from `fourier_conj_antipode` and `inner_mulL_antipode_real`), so the
physical measure `μ_phys` of a symmetric gauge-free family with real perturbations is even in the
fibre variable: `∫ ψ(x) σ(−ω) dμ_phys = ∫ ψ(x) σ(ω) dμ_phys` (`physMeasure_even_of_real`).

**Part 2.** For a symmetric direction `H`, the jet Euler–Lagrange expression of `½ C(g) ∂g ∂g`
equals `−√|det g| (G Ric G − ½ R G)·H` (`ELjet_eq`, `jetEL_eq_ELjet`). Since `coordEL` varies in the
*non-symmetric* unit direction `E_{cd}`, only its symmetrization is tensorial:
`coordEL_{cd} + coordEL_{dc} = −√|det g| (G^{cd} + G^{dc})` (`coordEL_symm_eq_neg_einstein`), with
diagonal case `coordEL_{cc} = −√|det g| G^{cc}`. Ricci-flatness therefore gives the symmetrized
vacuum equation and the symmetrized `(M6)` divergence form (`ricci_flat_implies_M6_symm`).

The ordered identity `coordEL_{cd} = −√|det g| G^{cd}` is false for `c ≠ d`: the flat metric
pulled back by `y = (x₀ + x₁²/3 + x₂x₀/5, x₁ + x₀x₂/4, x₂ + x₀²/6 − x₁x₂/7)` has a nonzero
antisymmetric part of `coordEL` at `(1/10, −1/5, 1/3)`, so Ricci-flatness does not force
`coordEL = 0` componentwise.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### Conjugation symmetry of the Fourier transform -/

section Conjugation

/-- **Conjugation symmetry of the Fourier integral**: `𝓕 f̄ (ξ) = conj (𝓕 f (−ξ))` for every
function `f` (both sides are Bochner integrals; no integrability is needed). -/
theorem fourier_conj_eq (f : Rm m → ℂ) (ξ : Rm m) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, map_mul]
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- **`fourier_conj_antipode`**: for a real-valued Schwartz function, `𝓕f(−ξ) = conj (𝓕f(ξ))`. -/
theorem fourier_conj_antipode (f : 𝓢(Rm m, ℂ)) (hf : ∀ x, (f x).im = 0) (ξ : Rm m) :
    𝓕 f (-ξ) = conj (𝓕 f ξ) := by
  have hc : (fun x => conj (f x)) = (f : Rm m → ℂ) :=
    funext fun x => Complex.conj_eq_iff_im.mpr (hf x)
  have h := fourier_conj_eq (f : Rm m → ℂ) ξ
  rw [hc] at h
  rw [SchwartzMap.fourier_coe, h, Complex.conj_conj]

/-! ### Conjugation and reflection on `L²(ℝ^m)` -/

lemma measurePreserving_neg_Rm : MeasurePreserving (fun x : Rm m => -x) volume volume :=
  Measure.measurePreserving_neg (volume : Measure (Rm m))

/-- Almost-everywhere statements pull back along `x ↦ −x`. -/
lemma ae_comp_neg {p : Rm m → Prop} (h : ∀ᵐ x ∂(volume : Measure (Rm m)), p x) :
    ∀ᵐ x ∂(volume : Measure (Rm m)), p (-x) :=
  measurePreserving_neg_Rm.quasiMeasurePreserving.ae h

/-- **The reflection** `u ↦ u(−·)` on `L²(ℝ^m)`. -/
def reflL : L2 m →L[ℂ] L2 m :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Rm m => -x) measurePreserving_neg_Rm).toContinuousLinearMap

lemma coeFn_reflL (u : L2 m) : (reflL u : Rm m → ℂ) =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_neg_Rm

lemma coeFn_star_L2 (u : L2 m) :
    ((star u : L2 m) : Rm m → ℂ) =ᵐ[volume] fun x => conj (u x) :=
  (Lp.coeFn_star u).trans (Eventually.of_forall fun _ => rfl)

lemma star_add_L2 (u v : L2 m) : star (u + v) = star u + star v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_star_L2 (u + v), Lp.coeFn_add u v, coeFn_star_L2 u, coeFn_star_L2 v,
    Lp.coeFn_add (star u) (star v)] with x h1 h2 h3 h4 h5
  rw [h1, h5, h2, Pi.add_apply, Pi.add_apply, h3, h4, map_add]

lemma norm_star_L2 (u : L2 m) : ‖star u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (star u))
    (Lp.aestronglyMeasurable u) ?_]
  filter_upwards [coeFn_star_L2 u] with x hx
  rw [hx, Complex.norm_conj]

/-- `star` as an additive isometry of `L²`. -/
def starAddL2 : L2 m →+ L2 m := AddMonoidHom.mk' star star_add_L2

lemma continuous_star_L2 : Continuous (star : L2 m → L2 m) :=
  (AddMonoidHomClass.isometry_of_norm (starAddL2 (m := m)) norm_star_L2).continuous

/-- `star` is a real-linear isometric involution of `L²`; the inner product is conjugated. -/
lemma inner_star_star_L2 (u v : L2 m) : inner ℂ (star u) (star v) = conj (inner ℂ u v) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_star_L2 u, coeFn_star_L2 v] with x hu hv
  simp only [hu, hv, RCLike.inner_apply, map_mul]

/-- A real-valued `L²` function is fixed by conjugation. -/
lemma star_eq_self_of_ae_im {u : L2 m} (hu : ∀ᵐ x ∂(volume : Measure (Rm m)), (u x).im = 0) :
    star u = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_star_L2 u, hu] with x h1 h2
  rw [h1]
  exact Complex.conj_eq_iff_im.mpr h2

/-- **Conjugation symmetry of the `L²` Fourier transform**: `𝓕(ū) = conj ∘ (𝓕u)(−·)`, by density
of Schwartz functions from the Fourier-integral identity `fourier_conj_eq`. -/
theorem FTL_star (u : L2 m) : FTL m (star u) = star (reflL (FTL m u)) := by
  refine DenseRange.induction_on (p := fun u : L2 m => FTL m (star u) = star (reflL (FTL m u)))
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure (Rm m)))
      ENNReal.ofNat_ne_top) u (isClosed_eq ((FTL m).continuous.comp continuous_star_L2)
      (continuous_star_L2.comp (reflL.continuous.comp (FTL m).continuous))) fun f => ?_
  simp only [SchwartzMap.toLpCLM_apply]
  let fc : 𝓢(Rm m, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f
  have hfc : ∀ x, fc x = conj (f x) := fun x => rfl
  have hst : star (f.toLp 2 : L2 m) = fc.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_star_L2 (f.toLp 2 : L2 m), f.coeFn_toLp 2 (volume : Measure (Rm m)),
      fc.coeFn_toLp 2 (volume : Measure (Rm m))] with x h1 h2 h3
    rw [h1, h2, h3, hfc]
  rw [hst, FTL_toLp, FTL_toLp]
  refine Lp.ext ?_
  have h4 := (𝓕 f).coeFn_toLp 2 (volume : Measure (Rm m))
  filter_upwards [(𝓕 fc).coeFn_toLp 2 (volume : Measure (Rm m)),
    coeFn_star_L2 (reflL ((𝓕 f).toLp 2 : L2 m)), ae_comp_neg (coeFn_reflL ((𝓕 f).toLp 2)),
    coeFn_reflL ((𝓕 f).toLp 2 : L2 m), ae_comp_neg h4] with ξ h1 h2 h3 h5 h6
  rw [h1, h2, h5, h6, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have : (fc : Rm m → ℂ) = fun x => conj (f x) := funext hfc
  rw [this, fourier_conj_eq]

lemma star_FTiL (y : L2 m) : star (FTiL m y) = FTiL m (star (reflL y)) := by
  apply FTL_injective
  rw [FTL_star, FTL_FTiL, FTL_FTiL]

lemma Bdd.antipode {a : Rm m → ℂ} (ha : Bdd a) : Bdd fun ξ => conj (a (-ξ)) :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable
      (ha.1.comp_measurePreserving measurePreserving_neg_Rm),
    ha.2.choose, fun ξ => by rw [Complex.norm_conj]; exact ha.2.choose_spec (-ξ)⟩

/-- **Conjugating a Fourier multiplier**: `conj ∘ a(D) ∘ conj = ã(D)` with `ã(ξ) = conj (a(−ξ))`. -/
theorem star_fmult_star {a : Rm m → ℂ} (ha : Bdd a) (v : L2 m) :
    star (fmult a (star v)) = fmult (fun ξ => conj (a (-ξ))) v := by
  rw [fmult_apply, fmult_apply, FTL_star, star_FTiL]
  congr 1
  set w := FTL m v
  refine Lp.ext ?_
  filter_upwards [coeFn_star_L2 (reflL (mulOp a (star (reflL w)))),
    coeFn_reflL (mulOp a (star (reflL w))), ae_comp_neg (coeFn_mulOp ha.memLp (star (reflL w))),
    ae_comp_neg (coeFn_star_L2 (reflL w)), ae_comp_neg (coeFn_reflL w),
    coeFn_mulOp ha.antipode.memLp w] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, neg_neg, map_mul, Complex.conj_conj]

/-- **Conjugating a multiplication operator**: `conj ∘ ψ ∘ conj = ψ̄`. -/
theorem star_mulOp_star {ψ : Rm m → ℂ} (hψ : Bdd ψ) (v : L2 m) :
    star (mulOp ψ (star v)) = mulOp (fun x => conj (ψ x)) v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_star_L2 (mulOp ψ (star v)), coeFn_mulOp hψ.memLp (star v),
    coeFn_star_L2 v, coeFn_mulOp hψ.cconj.memLp v] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul, Complex.conj_conj]

lemma conj_homExt_conj_neg (σ : Rm m → ℂ) :
    (fun ξ => conj (homExt (fun ω => conj (σ ω)) (-ξ))) = homExt fun ω => σ (-ω) := by
  funext ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [homExt]
  · rw [homExt_of_ne (neg_ne_zero.mpr hξ), homExt_of_ne hξ, Complex.conj_conj, norm_neg, smul_neg]

/-- **`inner_mulL_antipode`**: for real-valued `u, v ∈ L²` (`ū = u`, `v̄ = v`), any bounded `ψ` and
continuous `σ`, `⟨u, ψ σ(−D/|D|) v⟩ = conj ⟨u, ψ̄ σ̄(D/|D|) v⟩`. -/
theorem sf_antipode {u v : L2 m} (hu : star u = u) (hv : star v = v) {ψ : Rm m → ℂ} (hψ : Bdd ψ)
    {σ : Rm m → ℂ} (hσ : Continuous σ) :
    sf u v ψ (fun ω => σ (-ω)) =
      conj (sf u v (fun x => conj (ψ x)) (fun ω => conj (σ ω))) := by
  have hσc : Continuous fun ω => conj (σ ω) := Complex.continuous_conj.comp hσ
  have key : mulOp ψ (fmult (homExt fun ω => σ (-ω)) v) =
      star (mulOp (fun x => conj (ψ x)) (fmult (homExt fun ω => conj (σ ω)) v)) := by
    conv_rhs => rw [← star_star (fmult (homExt fun ω => conj (σ ω)) v)]
    rw [star_mulOp_star hψ.cconj]
    simp only [Complex.conj_conj]
    congr 1
    conv_rhs => rw [← hv]
    rw [star_fmult_star (bdd_homExt hσc), conj_homExt_conj_neg]
  rw [sf, key]
  conv_lhs => rw [← hu]
  rw [inner_star_star_L2]
  rfl

/-- **`inner_mulL_antipode_real`**: for real-valued `u, v ∈ L²(ℝ^m; ℂ)`, real bounded `ψ` and
continuous `σ`, `⟨u, ψ σ(−D/|D|) v⟩ = conj ⟨u, ψ conj(σ)(D/|D|) v⟩`. -/
theorem inner_mulL_antipode_real {u v : L2 m}
    (hu : ∀ᵐ x ∂(volume : Measure (Rm m)), (u x).im = 0)
    (hv : ∀ᵐ x ∂(volume : Measure (Rm m)), (v x).im = 0) {ψ : Rm m → ℝ}
    (hψ : Bdd fun x => (ψ x : ℂ)) {σ : Rm m → ℂ} (hσ : Continuous σ) :
    inner ℂ u (mulOp (fun x => (ψ x : ℂ)) (fmult (homExt fun ω => σ (-ω)) v)) =
      conj (inner ℂ u (mulOp (fun x => (ψ x : ℂ)) (fmult (homExt fun ω => conj (σ ω)) v))) := by
  have h := sf_antipode (star_eq_self_of_ae_im hu) (star_eq_self_of_ae_im hv) hψ hσ
  simp only [Complex.conj_ofReal] at h
  exact h

end Conjugation

/-! ### Antipodal conjugation symmetry of Gérard matrix defect densities -/

section Defect

variable [NeZero m] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma integrable_conj_C {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) : Integrable (fun z => conj (f z)) μ :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun z => by rw [Complex.norm_conj])

/-- **`matrixDefect_antipodal_conj`** (product tests): for a family of real-valued weakly null
sequences with matrix defect density `(τ, D)`,
`∫ ψ(x) σ(−ω) D_{αβ} dτ = ∫ ψ(x) σ(ω) conj D_{αβ} dτ` for all continuous compactly supported `ψ`
(real or complex) and all continuous `σ`. -/
theorem matrixDefect_antipodal_conj {u : ι → ℕ → L2 m} (M : MatrixDefect u)
    (hreal : ∀ α k, ∀ᵐ x ∂(volume : Measure (Rm m)), (u α k x).im = 0) (α β : ι)
    {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    ∫ z, ψ z.1 * σ (-(z.2 : Rm m)) * M.D z α β ∂M.τ =
      ∫ z, ψ z.1 * σ z.2 * conj (M.D z α β) ∂M.τ := by
  have h1 := M.lim α β ψ (fun ω => σ (-ω)) hψ hψs (hσ.comp continuous_neg)
  have h2 := M.lim α β (fun x => conj (ψ x)) (fun ω => conj (σ ω))
    (Complex.continuous_conj.comp hψ) (hψs.comp_left (map_zero _))
    (Complex.continuous_conj.comp hσ)
  have h2' := (Complex.continuous_conj.tendsto _).comp h2
  have heq : (fun k => sf (u α (M.φ k)) (u β (M.φ k)) ψ (fun ω => σ (-ω))) =
      (starRingEnd ℂ) ∘ fun k => sf (u α (M.φ k)) (u β (M.φ k)) (fun x => conj (ψ x))
        (fun ω => conj (σ ω)) := by
    funext k
    exact sf_antipode (star_eq_self_of_ae_im (hreal α _)) (star_eq_self_of_ae_im (hreal β _))
      (bdd_of_compactSupport hψ hψs) hσ
  rw [heq] at h1
  rw [tendsto_nhds_unique h1 h2', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_conj]

/-- A bound on the unit-sphere bundle for a continuous `F` vanishing for `x ∉ K`. -/
lemma exists_bound_sph {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F))
    {K : Set (Rm m)} (hK : IsCompact K) (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) :
    ∃ C, 0 ≤ C ∧ ∀ x ω, ‖ω‖ = 1 → ‖F x ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : Rm m) 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ω hω => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC (x, ω) ⟨hx, mem_sphere_zero_iff_norm.mpr hω⟩).trans (le_max_left _ _)
  · rw [hFK x hx ω, norm_zero]; exact le_max_right _ _

/-- The tent interpolant `F_n(x, ω) = Σⱼ F(x, pⱼ) tentⱼ(ω)` in the direction variable. -/
def tentInterp (F : Rm m → Rm m → ℂ) (n : ℕ) (x ω : Rm m) : ℂ :=
  ∑ j ∈ box (n + 3), F x (pS n j) * (tn n j ω : ℂ)

/-- **Uniform approximation by sums of products** on the unit-sphere bundle. -/
lemma tentInterp_approx {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F))
    {K : Set (Rm m)} (hK : IsCompact K) (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ x ω, ‖ω‖ = 1 → ‖tentInterp F n x ω - F x ω‖ ≤ ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod (isCompact_sphere (0 : Rm m) 1)).uniformContinuousOn_of_continuous
      hF.continuousOn) ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_sqrt_mul_δn_lt (m := m)
    (lt_min (by positivity : 0 < η / 4) one_pos)
  refine ⟨n₀, fun x ω hω => ?_⟩
  have h1 := hn₀ n₀ le_rfl
  have hn1 : Real.sqrt m * δn n₀ < 1 := h1.trans_le (min_le_right _ _)
  have hn2 : Real.sqrt m * δn n₀ < η / 4 := h1.trans_le (min_le_left _ _)
  by_cases hx : x ∈ K
  · have e : tentInterp F n₀ x ω - F x ω =
        ∑ j ∈ box (n₀ + 3), (F x (pS n₀ j) - F x ω) * (tn n₀ j ω : ℂ) := by
      simp only [tentInterp, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Complex.ofReal_sum, sum_tn_sphere n₀ hω, Complex.ofReal_one, mul_one]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ box (n₀ + 3), ‖(F x (pS n₀ j) - F x ω) * (tn n₀ j ω : ℂ)‖
        ≤ ∑ j ∈ box (n₀ + 3), ε * tn n₀ j ω := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tn_nonneg n₀ j ω)]
          by_cases ht : tn n₀ j ω = 0
          · rw [ht, mul_zero, mul_zero]
          · obtain ⟨hy, hd⟩ := pS_near hn1 hω ht
            refine mul_le_mul_of_nonneg_right ?_ (tn_nonneg n₀ j ω)
            have := hηε (x, pS n₀ j) ⟨hx, hy⟩ (x, ω) ⟨hx, mem_sphere_zero_iff_norm.mpr hω⟩ (by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; linarith)
            simp only [Function.uncurry_apply_pair, dist_eq_norm] at this
            exact this.le
      _ = ε := by rw [← Finset.mul_sum, sum_tn_sphere n₀ hω, mul_one]
  · simp [tentInterp, hFK x hx]
    exact hε.le

lemma continuous_tentInterp {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F)) (n : ℕ) :
    Continuous (Function.uncurry (tentInterp F n)) := by
  simp only [Function.uncurry_def, tentInterp]
  refine continuous_finsetSum _ fun j _ => ?_
  exact (hF.comp (continuous_fst.prodMk continuous_const)).mul
    (Complex.continuous_ofReal.comp ((continuous_tn n j).comp continuous_snd))

lemma tentInterp_eq_zero {F : Rm m → Rm m → ℂ} {K : Set (Rm m)}
    (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) (n : ℕ) : ∀ x ∉ K, ∀ ω, tentInterp F n x ω = 0 :=
  fun x hx ω => by simp [tentInterp, hFK x hx]

/-- Continuity of `z ↦ F(x, ω)` and `z ↦ F(x, −ω)` on `ℝ^m × 𝕊^{m−1}`. -/
lemma continuous_sph_eval {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun z : Xs m => F z.1 (z.2 : Rm m) :=
  hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma continuous_sph_eval_neg {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun z : Xs m => F z.1 (-(z.2 : Rm m)) :=
  hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).neg)

/-- **`matrixDefect_antipodal_conj_cont`** (general tests): for real-valued families the complex
measure `A_*(D_{αβ} τ)` pushed forward by the antipode `A(x, ω) = (x, −ω)` is `conj D_{αβ} τ`:
`∫ F(x, −ω) D_{αβ} dτ = ∫ F(x, ω) conj D_{αβ} dτ` for every jointly continuous `F` vanishing for `x`
outside a compact set. Product tests are `matrixDefect_antipodal_conj`; the extension is by uniform
approximation with tent interpolants in `ω`. -/
theorem matrixDefect_antipodal_conj_cont {u : ι → ℕ → L2 m} (M : MatrixDefect u)
    (hreal : ∀ α k, ∀ᵐ x ∂(volume : Measure (Rm m)), (u α k x).im = 0) (α β : ι)
    {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F)) {K : Set (Rm m)}
    (hK : IsCompact K) (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) :
    ∫ z, F z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ = ∫ z, F z.1 z.2 * conj (M.D z α β) ∂M.τ := by
  have := M.finite
  have hD := M.integrable α β
  have hDc := integrable_conj_C hD
  obtain ⟨C, hC0, hC⟩ := exists_bound_sph hF hK hFK
  set I := ∫ z, ‖M.D z α β‖ ∂M.τ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hnorm2 : ∀ z : Xs m, ‖-(z.2 : Rm m)‖ = 1 := fun z => by
    rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp z.2.2
  have hnorm1 : ∀ z : Xs m, ‖(z.2 : Rm m)‖ = 1 := fun z => mem_sphere_zero_iff_norm.mp z.2.2
  refine eq_of_forall_dist_le fun ε hε => ?_
  set ε' := ε / (2 * (I + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨n, hn⟩ := tentInterp_approx hF hK hFK hε'0
  set Fn := tentInterp F n
  have hFn := continuous_tentInterp hF n
  have hFnb : ∀ x ω, ‖ω‖ = 1 → ‖Fn x ω‖ ≤ C + ε' := fun x ω hω => by
    have := hn x ω hω
    calc ‖Fn x ω‖ = ‖(Fn x ω - F x ω) + F x ω‖ := by rw [sub_add_cancel]
      _ ≤ ‖Fn x ω - F x ω‖ + ‖F x ω‖ := norm_add_le _ _
      _ ≤ ε' + C := add_le_add this (hC x ω hω)
      _ = C + ε' := add_comm _ _
  -- integrability
  have iF1 : Integrable (fun z : Xs m => F z.1 (-(z.2 : Rm m)) * M.D z α β) M.τ :=
    hD.bdd_mul (continuous_sph_eval_neg hF).aestronglyMeasurable
      (Eventually.of_forall fun z => hC _ _ (hnorm2 z))
  have iF2 : Integrable (fun z : Xs m => F z.1 z.2 * conj (M.D z α β)) M.τ :=
    hDc.bdd_mul (continuous_sph_eval hF).aestronglyMeasurable
      (Eventually.of_forall fun z => hC _ _ (hnorm1 z))
  have iG1 : Integrable (fun z : Xs m => Fn z.1 (-(z.2 : Rm m)) * M.D z α β) M.τ :=
    hD.bdd_mul (continuous_sph_eval_neg hFn).aestronglyMeasurable
      (Eventually.of_forall fun z => hFnb _ _ (hnorm2 z))
  have iG2 : Integrable (fun z : Xs m => Fn z.1 z.2 * conj (M.D z α β)) M.τ :=
    hDc.bdd_mul (continuous_sph_eval hFn).aestronglyMeasurable
      (Eventually.of_forall fun z => hFnb _ _ (hnorm1 z))
  -- the identity for the interpolant (a finite sum of product tests)
  have hprod : ∫ z, Fn z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ =
      ∫ z, Fn z.1 z.2 * conj (M.D z α β) ∂M.τ := by
    have hψ : ∀ j, Continuous fun x => F x (pS n j) := fun j =>
      hF.comp (continuous_id.prodMk continuous_const)
    have hψs : ∀ j, HasCompactSupport fun x => F x (pS n j) := fun j =>
      HasCompactSupport.intro hK fun x hx => hFK x hx _
    have hσ : ∀ j, Continuous fun ω : Rm m => ((tn n j ω : ℝ) : ℂ) := fun j =>
      Complex.continuous_ofReal.comp (continuous_tn n j)
    have hb : ∀ j, ∃ B, ∀ x, ‖F x (pS n j)‖ ≤ B := fun j =>
      (hψs j).exists_bound_of_continuous (hψ j)
    have ht1 : ∀ (j : Fin m → ℤ) (ω : Rm m), ‖((tn n j ω : ℝ) : ℂ)‖ ≤ 1 := fun j ω => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tn_nonneg n j ω)]
      exact tn_le_one n j ω
    have hi1 : ∀ j ∈ box (n + 3), Integrable (fun z : Xs m =>
        F z.1 (pS n j) * ((tn n j (-(z.2 : Rm m)) : ℝ) : ℂ) * M.D z α β) M.τ := fun j _ => by
      obtain ⟨B, hB⟩ := hb j
      refine hD.bdd_mul (c := B * 1) (((hψ j).comp continuous_fst).mul ((hσ j).comp
        (continuous_subtype_val.comp continuous_snd).neg)).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul]
      exact mul_le_mul (hB _) (ht1 _ _) (norm_nonneg _) ((norm_nonneg _).trans (hB z.1))
    have hi2 : ∀ j ∈ box (n + 3), Integrable (fun z : Xs m =>
        F z.1 (pS n j) * ((tn n j (z.2 : Rm m) : ℝ) : ℂ) * conj (M.D z α β)) M.τ := fun j _ => by
      obtain ⟨B, hB⟩ := hb j
      refine hDc.bdd_mul (c := B * 1) (((hψ j).comp continuous_fst).mul ((hσ j).comp
        (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul]
      exact mul_le_mul (hB _) (ht1 _ _) (norm_nonneg _) ((norm_nonneg _).trans (hB z.1))
    have e1 : (fun z : Xs m => Fn z.1 (-(z.2 : Rm m)) * M.D z α β) = fun z =>
        ∑ j ∈ box (n + 3), F z.1 (pS n j) * ((tn n j (-(z.2 : Rm m)) : ℝ) : ℂ) * M.D z α β := by
      funext z; simp only [Fn, tentInterp, Finset.sum_mul]
    have e2 : (fun z : Xs m => Fn z.1 z.2 * conj (M.D z α β)) = fun z =>
        ∑ j ∈ box (n + 3), F z.1 (pS n j) * ((tn n j (z.2 : Rm m) : ℝ) : ℂ) *
          conj (M.D z α β) := by
      funext z; simp only [Fn, tentInterp, Finset.sum_mul]
    rw [e1, e2, integral_finsetSum _ hi1, integral_finsetSum _ hi2]
    exact Finset.sum_congr rfl fun j _ => matrixDefect_antipodal_conj M hreal α β (hψ j) (hψs j)
      (hσ j)
  -- the two approximation errors
  have hint : Integrable (fun z => ε' * ‖M.D z α β‖) M.τ := hD.norm.const_mul ε'
  have hL : ‖∫ z, F z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ -
      ∫ z, Fn z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ‖ ≤ ε' * I := by
    rw [← integral_sub iF1 iG1, hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun z => ?_)
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hn _ _ (hnorm2 z)) (norm_nonneg _)
  have hR : ‖∫ z, Fn z.1 z.2 * conj (M.D z α β) ∂M.τ -
      ∫ z, F z.1 z.2 * conj (M.D z α β) ∂M.τ‖ ≤ ε' * I := by
    rw [← integral_sub iG2 iF2, hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun z => ?_)
    rw [← sub_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hn _ _ (hnorm1 z)) (norm_nonneg _)
  rw [dist_eq_norm]
  calc ‖∫ z, F z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ - ∫ z, F z.1 z.2 * conj (M.D z α β) ∂M.τ‖
      = ‖(∫ z, F z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ -
          ∫ z, Fn z.1 (-(z.2 : Rm m)) * M.D z α β ∂M.τ) +
        (∫ z, Fn z.1 z.2 * conj (M.D z α β) ∂M.τ -
          ∫ z, F z.1 z.2 * conj (M.D z α β) ∂M.τ)‖ := by rw [hprod]; congr 1; abel
    _ ≤ ε' * I + ε' * I := (norm_add_le _ _).trans (add_le_add hL hR)
    _ ≤ ε := by
      rw [hε', ← two_mul, ← mul_assoc, mul_div_assoc', div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith

lemma integrable_bdd_cont_mul {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f g : X → ℂ} (hg : Integrable g μ)
    (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) : Integrable (fun z => f z * g z) μ :=
  hg.bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hC)

/-- **The real part of a matrix defect density is antipodally even**: for real-valued families,
`∫ F(x, −ω) Re D_{αβ} dτ = ∫ F(x, ω) Re D_{αβ} dτ` for all jointly continuous `F` vanishing for `x`
outside a compact set. -/
theorem matrixDefect_antipodal_re {u : ι → ℕ → L2 m} (M : MatrixDefect u)
    (hreal : ∀ α k, ∀ᵐ x ∂(volume : Measure (Rm m)), (u α k x).im = 0) (α β : ι)
    {F : Rm m → Rm m → ℂ} (hF : Continuous (Function.uncurry F)) {K : Set (Rm m)}
    (hK : IsCompact K) (hFK : ∀ x ∉ K, ∀ ω, F x ω = 0) :
    ∫ z, F z.1 (-(z.2 : Rm m)) * ((M.D z α β).re : ℂ) ∂M.τ =
      ∫ z, F z.1 z.2 * ((M.D z α β).re : ℂ) ∂M.τ := by
  have := M.finite
  have hD := M.integrable α β
  have hDc := integrable_conj_C hD
  obtain ⟨C, -, hC⟩ := exists_bound_sph hF hK hFK
  have hnorm1 : ∀ z : Xs m, ‖(z.2 : Rm m)‖ = 1 := fun z => mem_sphere_zero_iff_norm.mp z.2.2
  have hnorm2 : ∀ z : Xs m, ‖-(z.2 : Rm m)‖ = 1 := fun z => by rw [norm_neg]; exact hnorm1 z
  have hcF : Continuous (Function.uncurry fun x ω => conj (F x ω)) :=
    Complex.continuous_conj.comp hF
  have h1 := matrixDefect_antipodal_conj_cont M hreal α β hF hK hFK
  have h2 := matrixDefect_antipodal_conj_cont M hreal α β hcF hK
    (fun x hx ω => by simp [hFK x hx ω])
  have h2' : ∫ z, F z.1 (-(z.2 : Rm m)) * conj (M.D z α β) ∂M.τ =
      ∫ z, F z.1 z.2 * M.D z α β ∂M.τ := by
    have h3 := congrArg conj h2
    rw [← integral_conj, ← integral_conj] at h3
    simp only [map_mul, Complex.conj_conj] at h3
    exact h3
  have e : ∀ G : Xs m → ℂ, (fun z => G z * ((M.D z α β).re : ℂ)) =
      fun z => (G z * M.D z α β + G z * conj (M.D z α β)) / 2 := fun G =>
    funext fun z => by rw [Complex.re_eq_add_conj]; ring
  have i1 := integrable_bdd_cont_mul hD (continuous_sph_eval_neg hF) fun z => hC _ _ (hnorm2 z)
  have i2 := integrable_bdd_cont_mul hDc (continuous_sph_eval_neg hF) fun z => hC _ _ (hnorm2 z)
  have i3 := integrable_bdd_cont_mul hD (continuous_sph_eval hF) fun z => hC _ _ (hnorm1 z)
  have i4 := integrable_bdd_cont_mul hDc (continuous_sph_eval hF) fun z => hC _ _ (hnorm1 z)
  rw [e (fun z => F z.1 (-(z.2 : Rm m))), e (fun z => F z.1 z.2), integral_div, integral_div,
    integral_add i1 i2, integral_add i3 i4, h1, h2']
  ring

end Defect

/-! ### Exact measure-level evenness of `μ_phys` for real perturbations (`[M5]`) -/

section PhysEven

variable [NeZero m]

lemma im_dS_eq_zero {f : 𝓢(Rm m, ℂ)} (hf : ∀ x, (f x).im = 0) (α : Fin m) (x : Rm m) :
    (dS f α x).im = 0 := by
  rw [dS_apply]
  have hd : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (f.differentiableAt.hasFDerivAt)
  have h0 : (fun y => (f y).im) = fun _ => (0 : ℝ) := funext hf
  rw [h0] at hd
  have h2 := congrArg (fun L : Rm m →L[ℝ] ℝ => L (ev α)) (hd.unique (hasFDerivAt_const 0 x))
  simpa using h2

lemma star_toLp_dS {f : 𝓢(Rm m, ℂ)} (hf : ∀ x, (f x).im = 0) (α : Fin m) :
    star ((dS f α).toLp 2 : L2 m) = (dS f α).toLp 2 := by
  refine star_eq_self_of_ae_im ?_
  filter_upwards [(dS f α).coeFn_toLp 2 (volume : Measure (Rm m))] with x hx
  rw [hx]
  exact im_dS_eq_zero hf α x

lemma star_sum_L2 {κ : Type*} (s : Finset κ) (v : κ → L2 m) :
    star (∑ i ∈ s, v i) = ∑ i ∈ s, star (v i) :=
  map_sum (starAddL2 (m := m)) v s

/-- The multipliers `−iD_α/|D|` of `Λ` satisfy `conj (a(−ξ)) = a(ξ)`. -/
lemma conj_neg_rzS_mult (α : Fin m) :
    (fun ξ => conj (homExt (fun ω => conj (rzS α ω)) (-ξ))) =
      homExt fun ω => conj (rzS α ω) := by
  rw [conj_homExt_conj_neg]
  congr 1
  funext ω
  simp only [rzS, map_mul, Complex.conj_I, Complex.conj_ofReal, PiLp.neg_apply,
    Complex.ofReal_neg]
  ring

/-- **`Λ h` is real for real `h`**. -/
theorem star_lam {f : 𝓢(Rm m, ℂ)} (hf : ∀ x, (f x).im = 0) : star (lam f) = lam f := by
  rw [lam, star_sum_L2]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs => rw [← star_toLp_dS hf α]
  rw [star_fmult_star (bdd_homExt (σ := fun ω => conj (rzS α ω))
    (Complex.continuous_conj.comp (continuous_rzS α))), conj_neg_rzS_mult]

lemma ae_im_eq_zero_of_star {u : L2 m} (hu : star u = u) :
    ∀ᵐ x ∂(volume : Measure (Rm m)), (u x).im = 0 := by
  filter_upwards [coeFn_star_L2 u] with x hx
  have h : conj (u x) = u x := by rw [← hx, hu]
  exact Complex.conj_eq_iff_im.mp h

namespace SymGaugeFreeData

variable (H : SymGaugeFreeData m)

/-- The coefficient `(g ξ)·∂_ξ P_g(ξ)(E_P, E_Q)` of the physical trace, at `(x, ω)`. -/
def physCoef (P Q : FI m) (x ω : Rm m) : ℝ :=
  dP_g (H.g x) (cv ω) ((H.g x).mat *ᵥ cv ω) (Eu P) (Eu Q)

lemma bdotI_neg_left' (G : Mat m) (x y : Cov m) : bdotI G (-x) y = -bdotI G x y := by
  simp [bdotI, Finset.sum_neg_distrib]

lemma bdotI_neg_right' (G : Mat m) (x y : Cov m) : bdotI G x (-y) = -bdotI G x y := by
  simp [bdotI, Finset.sum_neg_distrib]

lemma contrI_neg' (G U : Mat m) (x : Cov m) : contrI G U (-x) = -contrI G U x := by
  funext c; simp [contrI, Finset.sum_neg_distrib]

/-- `(ζ·∂_ξP)(ξ)` is bilinear in `(ξ, ζ)`, hence even under `(ξ, ζ) ↦ (−ξ, −ζ)`. -/
lemma dP_g_neg_neg (b : LorentzMetric m) (ξ ζ : Cov m) (U W : Mat m) :
    dP_g b (-ξ) (-ζ) U W = dP_g b ξ ζ U W := by
  simp only [dP_g, dPformI, dPcoreI, contrI_neg', bdotI_neg_left', bdotI_neg_right']
  ring

/-- **The physical coefficient is even in `ω`.** -/
lemma physCoef_neg (P Q : FI m) (x ω : Rm m) : H.physCoef P Q x (-ω) = H.physCoef P Q x ω := by
  have hc : cv (-ω) = -cv ω := funext fun α => by simp [cv]
  rw [physCoef, physCoef, hc, Matrix.mulVec_neg, dP_g_neg_neg]

lemma continuous_physCoef (P Q : FI m) : Continuous (Function.uncurry (H.physCoef P Q)) := by
  have hG : Continuous fun p : Rm m × Rm m => (H.g p.1).inv := H.inv_cont.comp continuous_fst
  have hM : Continuous fun p : Rm m × Rm m => (H.g p.1).mat := H.mat_cont.comp continuous_fst
  have hj : Continuous fun p : Rm m × Rm m => (H.g p.1).jb := H.jb_cont.comp continuous_fst
  have hc : Continuous fun p : Rm m × Rm m => cv p.2 :=
    continuous_pi fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp continuous_snd
  simp only [Function.uncurry_def, physCoef, dP_g, dPformI, dPcoreI, bdotI, contrI, ipbI, trbI,
    Matrix.mulVec, dotProduct]
  fun_prop

/-- **`ρ = −¼ Σ_{P,Q} c_{PQ} Re D_{QP}`** `τ`-a.e.: off the cone the physical trace vanishes by the
`(M5)` gauge pairing, so the cone indicator can be dropped. -/
theorem ae_physDensity_eq : ∀ᵐ z ∂H.MD.τ, H.physDensity z =
    -(1 / 4) * ∑ P, ∑ Q, H.physCoef P Q z.1 z.2 * (H.MD.D z Q P).re := by
  filter_upwards [H.ae_good] with z ⟨hD, hs, hP⟩
  have htr : (H.physMat z * H.MD.D z).trace.re =
      ∑ P, ∑ Q, H.physCoef P Q z.1 z.2 * (H.MD.D z Q P).re := by
    rw [H.trace_physMat]
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
    rfl
  by_cases hq : z ∈ H.cone
  · rw [physDensity, Set.indicator_of_mem hq, htr]
  · rw [physDensity, Set.indicator_of_notMem hq, ← htr]
    have h := trace_dP_sym (H.g z.1) H.dim (cv_ne_zero z) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m))
      (isTimelike_frameTime (H.g z.1)) hD.1 hs hP
    have hq' : qb_g (H.g z.1) (cv (z.2 : Rm m)) ≠ 0 := hq
    simp only [hq', ↓reduceIte] at h
    rw [physMat, trace_coefMat_eq_trace_symCoefMat hD.1 hs (isBilinArr_dP _ _ _), h]
    simp

/-- `∫ f dμ_phys = ∫ ρ f dτ`. -/
lemma integral_muPhys (f : Xs m → ℂ) :
    ∫ z, f z ∂H.muPhys = ∫ z, (H.physDensity z : ℂ) * f z ∂H.MD.τ := by
  rw [muPhys, integral_withDensity_eq_integral_toReal_smul H.measurable_physDensity.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [H.ae_physDensity_nonneg] with z hz
  rw [ENNReal.toReal_ofReal hz, Complex.real_smul]

/-- **`physMeasure_even_of_real` (`[M5]`)**: if the perturbations `h_k` are real-valued, the exact
physical measure is **antipodally even at the level of measures**:
`∫ ψ(x) σ(−ω) dμ_phys = ∫ ψ(x) σ(ω) dμ_phys` for all continuous compactly supported `ψ` and all
continuous `σ`, with no pointwise hypothesis on the density. The proof combines the conjugation
symmetry of `Λh` (`star_lam`), the antipodal identity for the real part of the defect density
(`matrixDefect_antipodal_re`) and the evenness of the physical coefficient in `ω`
(`physCoef_neg`). -/
theorem physMeasure_even_of_real (hreal : ∀ k P x, (H.h k P x).im = 0) {ψ σ : Rm m → ℂ}
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    ∫ z, ψ z.1 * σ (-(z.2 : Rm m)) ∂H.muPhys = ∫ z, ψ z.1 * σ z.2 ∂H.muPhys := by
  have hw : ∀ P k, ∀ᵐ x ∂(volume : Measure (Rm m)), (H.w P k x).im = 0 := fun P k =>
    ae_im_eq_zero_of_star (star_lam fun x => hreal k P x)
  set G : FI m → FI m → Rm m → Rm m → ℂ :=
    fun P Q x ω => ψ x * σ ω * (H.physCoef P Q x ω : ℂ) with hGdef
  have hG : ∀ P Q, Continuous (Function.uncurry (G P Q)) := fun P Q =>
    ((hψ.comp continuous_fst).mul (hσ.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp (H.continuous_physCoef P Q))
  have hK : IsCompact (tsupport ψ) := hψs
  have hGK : ∀ P Q, ∀ x ∉ tsupport ψ, ∀ ω, G P Q x ω = 0 := fun P Q x hx ω => by
    simp only [G, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hre : ∀ P Q, Integrable (fun z => ((H.MD.D z Q P).re : ℂ)) H.MD.τ := fun P Q =>
    (H.MD.integrable Q P).re.ofReal
  have hnorm1 : ∀ z : Xs m, ‖(z.2 : Rm m)‖ = 1 := fun z => mem_sphere_zero_iff_norm.mp z.2.2
  have hnorm2 : ∀ z : Xs m, ‖-(z.2 : Rm m)‖ = 1 := fun z => by rw [norm_neg]; exact hnorm1 z
  have iL : ∀ P Q, Integrable (fun z : Xs m => G P Q z.1 (-(z.2 : Rm m)) *
      ((H.MD.D z Q P).re : ℂ)) H.MD.τ := fun P Q => by
    obtain ⟨C, -, hC⟩ := exists_bound_sph (hG P Q) hK (hGK P Q)
    exact integrable_bdd_cont_mul (hre P Q) (continuous_sph_eval_neg (hG P Q))
      fun z => hC _ _ (hnorm2 z)
  have iR : ∀ P Q, Integrable (fun z : Xs m => G P Q z.1 z.2 *
      ((H.MD.D z Q P).re : ℂ)) H.MD.τ := fun P Q => by
    obtain ⟨C, -, hC⟩ := exists_bound_sph (hG P Q) hK (hGK P Q)
    exact integrable_bdd_cont_mul (hre P Q) (continuous_sph_eval (hG P Q))
      fun z => hC _ _ (hnorm1 z)
  have hL : ∀ᵐ z ∂H.MD.τ, (H.physDensity z : ℂ) * (ψ z.1 * σ (-(z.2 : Rm m))) =
      (-(1 / 4) : ℂ) * ∑ P, ∑ Q, G P Q z.1 (-(z.2 : Rm m)) * ((H.MD.D z Q P).re : ℂ) := by
    filter_upwards [H.ae_physDensity_eq] with z hz
    rw [hz]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    simp only [G, H.physCoef_neg]
    ring
  have hR : ∀ᵐ z ∂H.MD.τ, (H.physDensity z : ℂ) * (ψ z.1 * σ z.2) =
      (-(1 / 4) : ℂ) * ∑ P, ∑ Q, G P Q z.1 z.2 * ((H.MD.D z Q P).re : ℂ) := by
    filter_upwards [H.ae_physDensity_eq] with z hz
    rw [hz]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    simp only [G]
    ring
  rw [integral_muPhys, integral_muPhys, integral_congr_ae hL, integral_congr_ae hR,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => iL P Q,
    integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => iR P Q]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [integral_finsetSum _ fun Q _ => iL P Q, integral_finsetSum _ fun Q _ => iR P Q]
  exact Finset.sum_congr rfl fun Q _ =>
    matrixDefect_antipodal_re H.MD hw Q P (hG P Q) hK (hGK P Q)

end SymGaugeFreeData

end PhysEven

/-! ### The coordinate vacuum Euler–Lagrange identity -/

section CoordEL

open Finset

/-- The Christoffel symbols of the unit array `U^α = e_α ⊗ H` (`(U^α)_β = δ_{αβ} H`). -/
lemma ChrA_single (G H : Mat m) (α c a d : Fin m) :
    ChrA G (Pi.single α H) c a d = ((if a = α then (G * H) c d else 0) +
      (if d = α then (G * H) c a else 0) - G c α * H a d) / 2 := by
  have h1 : ∀ i j k : Fin m, (Pi.single α H : Arr m) i j k = if i = α then H j k else 0 :=
    fun i j k => by by_cases hi : i = α <;> simp [hi]
  simp only [ChrA, h1, ← Finset.sum_div, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Matrix.mul_apply]
  congr 1
  congr 1
  · congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · simp [mul_ite]

/-- **The closed form of the `(M6)` flux** `C(U^α, Y)/j = Q2(U^α, Y) + Q2(Y, U^α)`:
`N^{bc}Γ^α_{bc}(Y) − N^{αc}τ_c(Y) + ½ tr(GH)(G^{αc}τ_c(Y) − G^{ab}Γ^α_{ab}(Y))`, `N = GHG`. -/
def fluxC (G H : Mat m) (Y : Arr m) (α : Fin m) : ℝ :=
  ∑ b, ∑ c, (G * H * G) b c * ChrA G Y α b c - ∑ c, (G * H * G) α c * trChr G Y c
    + (G * H).trace / 2 * (∑ c, G α c * trChr G Y c - ∑ a, ∑ b, G a b * ChrA G Y α a b)

lemma symM_GHG {G H : Mat m} (hG : SymM G) (hH : SymM H) : SymM (G * H * G) := fun a c => by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hG a x, hH x y, hG y c]; ring

lemma sum_G_H {G H : Mat m} (hG : SymM G) (a b : Fin m) :
    ∑ x, G x a * H x b = (G * H) a b := by
  rw [Matrix.mul_apply]; exact sum_congr rfl fun x _ => by rw [hG x a]

lemma sum_GH_G (G H : Mat m) (a b : Fin m) : ∑ x, (G * H) a x * G x b = (G * H * G) a b := by
  rw [Matrix.mul_apply]

lemma sum4_first_last (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ y, ∑ z, ∑ w, ∑ x, f x y z w := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun z _ => Finset.sum_comm

lemma sum3_first_last (f : Fin m → Fin m → Fin m → ℝ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => Finset.sum_comm

lemma sum4_sw12 (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ y, ∑ x, ∑ z, ∑ w, f x y z w := Finset.sum_comm

lemma sum4_sw23 (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ x, ∑ z, ∑ y, ∑ w, f x y z w :=
  sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum4_sw34 (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ x, ∑ y, ∑ w, ∑ z, f x y z w :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm

theorem flux_closed {G H : Mat m} (hG : SymM G) (hH : SymM H) {Y : Arr m}
    (hY : ∀ c, SymM (Y c)) (α : Fin m) :
    Q2 G (Pi.single α H) Y + Q2 G Y (Pi.single α H) = fluxC G H Y α := by
  have hΓ : ∀ a b c, ChrA G Y a b c = ChrA G Y a c b := ChrA_symm hY
  have hN := symM_GHG hG hH
  simp only [Q2, ChrA_single, add_div, sub_div, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add, mul_sub, ite_mul, zero_mul, div_mul_eq_mul_div,
    Finset.mul_sum, ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_div_assoc']
  -- the four "gauge" terms cancel pairwise
  have e13 : ∑ x, ∑ y, ∑ z, G α x * ((G * H) y z * ChrA G Y z x y) / 2 =
      ∑ x, ∑ y, ∑ z, ∑ w, G x y * (G z α * H x w * ChrA G Y w y z) / 2 := by
    have hin : ∀ y z w, ∑ x, G x y * (G z α * H x w * ChrA G Y w y z) / 2 =
        G α z * ((G * H) y w * ChrA G Y w z y) / 2 := fun y z w => by
      rw [← sum_G_H hG y w, hG z α, hΓ w z y, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact sum_congr rfl fun x _ => by ring
    rw [sum4_first_last]
    simp only [hin]
    exact Finset.sum_comm
  have e79 : ∑ x, ∑ y, ∑ z, G x α * (ChrA G Y y x z * (G * H) z y) / 2 =
      ∑ x, ∑ y, ∑ z, ∑ w, G x y * (ChrA G Y z x w * (G w α * H y z)) / 2 := by
    have hin : ∀ x z w, ∑ y, G x y * (ChrA G Y z x w * (G w α * H y z)) / 2 =
        G w α * (ChrA G Y z w x * (G * H) x z) / 2 := fun x z w => by
      rw [Matrix.mul_apply, hΓ z w x, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact sum_congr rfl fun y _ => by ring
    have h2 : ∑ x, ∑ y, ∑ z, ∑ w, G x y * (ChrA G Y z x w * (G w α * H y z)) / 2 =
        ∑ x, ∑ z, ∑ w, G w α * (ChrA G Y z w x * (G * H) x z) / 2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum3_first_last]
      exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => hin x z w
    rw [h2, sum3_first_last, Finset.sum_comm]
  have e1112 : ∑ x, ∑ y, ∑ z, G x y * (ChrA G Y z x y * (G * H) α z) / 2 =
      ∑ x, ∑ y, ∑ z, ∑ w, G x y * (ChrA G Y z x y * (G w α * H z w)) / 2 := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact sum_congr rfl fun w _ => by rw [hG α w, hH w z]
  have hT : ∀ c, ∑ d, ChrA G Y d c d = trChr G Y c := fun c =>
    sum_congr rfl fun d _ => hΓ d c d
  have e28 : ∑ x, ∑ y, ∑ z, G x y * ((G * H) z x * ChrA G Y α y z) / 2 +
      ∑ x, ∑ y, ∑ z, G x y * (ChrA G Y α x z * (G * H) z y) / 2 =
      ∑ b, ∑ c, (G * H * G) b c * ChrA G Y α b c := by
    have h1 : ∑ x, ∑ y, ∑ z, G x y * ((G * H) z x * ChrA G Y α y z) / 2 =
        ∑ b, ∑ c, (G * H * G) b c * ChrA G Y α b c / 2 := by
      rw [sum3_first_last]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [hN y z, ← sum_GH_G, Finset.sum_mul, Finset.sum_div]
      exact sum_congr rfl fun x _ => by ring
    have h2 : ∑ x, ∑ y, ∑ z, G x y * (ChrA G Y α x z * (G * H) z y) / 2 =
        ∑ b, ∑ c, (G * H * G) b c * ChrA G Y α b c / 2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [hN x z, ← sum_GH_G, Finset.sum_mul, Finset.sum_div]
      exact sum_congr rfl fun y _ => by rw [hG x y]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  have e45 : ∑ x, ∑ y, ∑ z, G α x * ((G * H) y x * ChrA G Y z y z) / 2 +
      ∑ x, ∑ y, ∑ z, G x α * ((G * H) y x * ChrA G Y z y z) / 2 =
      ∑ c, (G * H * G) α c * trChr G Y c := by
    have h1 : ∀ v : Fin m → Fin m → ℝ, ∑ x, ∑ y, ∑ z, v α x * ((G * H) y x * ChrA G Y z y z) / 2 =
        ∑ y, (∑ x, (G * H) y x * v α x) * trChr G Y y / 2 := fun v => by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← hT y, Finset.sum_mul, Finset.sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact sum_congr rfl fun z _ => by ring
    have hs1 : ∀ y, ∑ x, (G * H) y x * G α x = (G * H * G) α y := fun y => by
      rw [hN α y, ← sum_GH_G]; exact sum_congr rfl fun x _ => by rw [hG α x]
    have hs2 : ∀ y, ∑ x, (G * H) y x * G x α = (G * H * G) α y := fun y => by
      rw [hN α y, ← sum_GH_G]
    rw [h1 (fun a b => G a b), h1 (fun a b => G b a), ← Finset.sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hs1 y, hs2 y]; ring
  have htr : (G * H).trace = ∑ x, ∑ y, G x y * H x y := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hH y x]
  have e6 : ∑ x, ∑ y, ∑ z, ∑ w, G x y * (G z α * H x y * ChrA G Y w z w) / 2 =
      (G * H).trace / 2 * ∑ c, G α c * trChr G Y c := by
    rw [htr]
    simp only [trChr, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [sum4_first_last, sum4_first_last]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun w _ => ?_
    rw [hG x α, hΓ y x y]; ring
  have e10 : ∑ x, ∑ y, ∑ z, G x y * (ChrA G Y α x y * (G * H) z z) / 2 =
      (G * H).trace / 2 * ∑ a, ∑ b, G a b * ChrA G Y α a b := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  simp only [fluxC]
  linear_combination e13 + e79 - e1112 + e28 - e45 + e6 - e10

/-- The metric variation of `fluxC` in the direction `B`. -/
def dfluxC (G B H : Mat m) (Y : Arr m) (α : Fin m) : ℝ :=
  ∑ b, ∑ c, ((B * H * G + G * H * B) b c * ChrA G Y α b c + (G * H * G) b c * ChrA B Y α b c)
    - ∑ c, ((B * H * G + G * H * B) α c * trChr G Y c + (G * H * G) α c * trChr B Y c)
    + ((B * H).trace / 2 * (∑ c, G α c * trChr G Y c - ∑ a, ∑ b, G a b * ChrA G Y α a b)
      + (G * H).trace / 2 * (∑ c, (B α c * trChr G Y c + G α c * trChr B Y c)
        - ∑ a, ∑ b, (B a b * ChrA G Y α a b + G a b * ChrA B Y α a b)))

lemma hasDerivAt_fluxC (G B H : Mat m) (Y : Arr m) (α : Fin m) :
    HasDerivAt (fun t : ℝ => fluxC (G + t • B) H Y α) (dfluxC G B H Y α) 0 := by
  have hl := hasMatDeriv_line G B
  have hGH : HasMatDeriv (fun t : ℝ => (G + t • B) * H) (B * H) := fun a c =>
    ((hl.mul (hasMatDeriv_const H)) a c).congr_deriv (by simp)
  have hN : HasMatDeriv (fun t : ℝ => (G + t • B) * H * (G + t • B)) (B * H * G + G * H * B) :=
    fun a c => ((hGH.mul hl) a c).congr_deriv (by simp)
  have hC := hasDerivAt_ChrA_metric hl Y
  have hT : ∀ c, HasDerivAt (fun t : ℝ => trChr (G + t • B) Y c) (trChr B Y c) 0 := fun c =>
    HasDerivAt.fun_sum fun d _ => hC d d c
  have hk : HasDerivAt (fun t : ℝ => ((G + t • B) * H).trace) ((B * H).trace) 0 :=
    HasDerivAt.fun_sum fun i _ => hGH i i
  have hG0 : ∀ a c, HasDerivAt (fun t : ℝ => (G + t • B) a c) (B a c) 0 := hl
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun c _ => (hN b c).fun_mul (hC α b c)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (hN α c).fun_mul (hT c)
  have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (hG0 α c).fun_mul (hT c)
  have h4 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun b _ => (hG0 a b).fun_mul (hC α a b)
  have h := (h1.fun_sub h2).fun_add ((hk.div_const 2).fun_mul (h3.fun_sub h4))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, dfluxC]

theorem flux_var {G H B : Mat m} (hG : SymM G) (hH : SymM H) (hB : SymM B) {Y : Arr m}
    (hY : ∀ c, SymM (Y c)) (α : Fin m) :
    Q2var G B (Pi.single α H) Y + Q2var G B Y (Pi.single α H) = dfluxC G B H Y α := by
  have hl := hasMatDeriv_line G B
  have hL := (hasDerivAt_Q2_path hl (Pi.single α H) Y).fun_add
    (hasDerivAt_Q2_path hl Y (Pi.single α H))
  have hpath : (fun t : ℝ => Q2 (G + t • B) (Pi.single α H) Y + Q2 (G + t • B) Y (Pi.single α H))
      = fun t => fluxC (G + t • B) H Y α := funext fun t =>
    flux_closed (fun a c => by simp only [Matrix.add_apply, Matrix.smul_apply, hG a c, hB a c])
      hH hY α
  rw [hpath] at hL
  have := hL.unique (hasDerivAt_fluxC G B H Y α)
  simpa only [zero_smul, add_zero] using this

/-! #### Named contractions of the 2-jet -/

namespace ELJet

variable (G H : Mat m) (X : Arr m) (Z : Fin m → Arr m)

/-- `K^c_f Γ^f_{ad}` with `K = GH`. -/
def KChr (c a d : Fin m) : ℝ := ∑ f, (G * H) c f * ChrA G X f a d

/-- `V^a = G^{bc}Γ^a_{bc}`. -/
def Vc (a : Fin m) : ℝ := ∑ b, ∑ c, G b c * ChrA G X a b c

def c1 : ℝ := ∑ a, ∑ b, (G * H * G) a b * ∑ c, ∑ d, ChrA G X c a d * ChrA G X d b c
def c2 : ℝ := ∑ a, ∑ b, (G * H * G) a b * ∑ c, ChrA G X c a b * trChr G X c
def c3 : ℝ := ∑ a, ∑ b, G a b * ∑ c, ∑ d, KChr G H X c a d * ChrA G X d b c
def c4 : ℝ := ∑ c, (∑ f, (G * H) c f * Vc G X f) * trChr G X c
def c5 : ℝ := ∑ c, Vc G X c * ∑ d, KChr G H X d c d
def c6 : ℝ := ∑ a, trChr G X a * ∑ b, ∑ c, (G * H * G) b c * ChrA G X a b c
def c7 : ℝ := ∑ a, ∑ c, (G * H * G) a c * trChr G X a * trChr G X c
def c8 : ℝ := ∑ c, ∑ d, G c d * trChr G X c * ∑ a, KChr G H X a a d
def d1 : ℝ := ∑ a, ∑ b, G a b * ∑ c, ∑ d, ChrA G X c a d * ChrA G X d b c
def d2 : ℝ := ∑ c, Vc G X c * trChr G X c
def d3 : ℝ := ∑ c, ∑ d, G c d * trChr G X c * trChr G X d
def e1 : ℝ := ∑ b, ∑ c, (G * H * G) b c * ∑ a, dChrJ G X Z a a b c
def e2 : ℝ := ∑ b, ∑ c, (G * H * G) b c * ∑ a, dChrJ G X Z c a a b
def e3 : ℝ := ∑ b, ∑ c, G b c * ∑ a, dChrJ G X Z a a b c
def e4 : ℝ := ∑ b, ∑ c, G b c * ∑ a, dChrJ G X Z c a a b

variable {G H X}

lemma chrA_GHG (c a d : Fin m) : ChrA (G * H * G) X c a d = KChr G H X c a d := by
  simp only [ChrA, KChr, ← sum_GH_G, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun f _ => sum_congr rfl fun e _ => by ring

lemma KChr_symm (hX : ∀ c, SymM (X c)) (c a d : Fin m) : KChr G H X c a d = KChr G H X c d a :=
  sum_congr rfl fun f _ => by rw [ChrA_symm hX f a d]

lemma sum_chr_trace (hX : ∀ c, SymM (X c)) (c : Fin m) : ∑ d, ChrA G X d c d = trChr G X c :=
  sum_congr rfl fun d _ => ChrA_symm hX d c d

lemma Q2_self_eq (hX : ∀ c, SymM (X c)) : Q2 G X X = d1 G X - d2 G X := by
  simp only [Q2, d1, d2, Vc, sum_chr_trace hX, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum3_first_last, sum3_first_last]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

lemma Q2tri_N_eq (hX : ∀ c, SymM (X c)) : Q2tri (G * H * G) G G X X = c1 G H X - c2 G H X := by
  simp only [Q2tri, c1, c2, sum_chr_trace hX, mul_sub, Finset.sum_sub_distrib]

lemma Q2tri_G1_eq (hX : ∀ c, SymM (X c)) : Q2tri G (G * H * G) G X X = c3 G H X - c4 G H X := by
  simp only [Q2tri, c3, c4, chrA_GHG, sum_chr_trace hX, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [KChr, Vc, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_first_last, sum4_first_last]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun f _ => by ring

lemma Q2tri_G2_eq (hG : SymM G) : Q2tri G G (G * H * G) X X = c3 G H X - c5 G H X := by
  simp only [Q2tri, chrA_GHG, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [c3]
    conv_lhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [hG a b, Finset.sum_comm]
    exact congrArg _ (sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring)
  · simp only [c5, Vc, Finset.mul_sum, Finset.sum_mul]
    rw [sum4_first_last, sum4_first_last]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun f _ => by ring

lemma Q2var_neg (G N : Mat m) (X Y : Arr m) :
    Q2var G (-N) X Y = -(Q2tri N G G X Y + Q2tri G N G X Y + Q2tri G G N X Y) := by
  rw [← neg_one_smul ℝ N, Q2var, Q2tri_smul_G0, Q2tri_smul_G1, Q2tri_smul_G2]; ring

lemma sum_tau_flux :
    ∑ α, trChr G X α * fluxC G H X α =
      c6 G H X - c7 G H X + (G * H).trace / 2 * (d3 G X - d2 G X) := by
  simp only [fluxC, c6, c7, d3, d2, Vc, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∑ α, ∑ c, trChr G X α * ((G * H * G) α c * trChr G X c) =
      ∑ a, ∑ c, (G * H * G) a c * trChr G X a * trChr G X c :=
    sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  have h2 : ∑ x, ∑ i, trChr G X x * ((G * H).trace / 2 * (G x i * trChr G X i)) =
      ∑ x, ∑ i, (G * H).trace / 2 * (G x i * trChr G X x * trChr G X i) :=
    sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
  have h3 : ∑ x, ∑ y, ∑ i, trChr G X x * ((G * H).trace / 2 * (G y i * ChrA G X x y i)) =
      ∑ i, (G * H).trace / 2 * ((∑ b, ∑ c, G b c * ChrA G X i b c) * trChr G X i) := by
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun c _ => by ring
  rw [h1, h2, h3]

lemma B_entry (hG : SymM G) (hX : ∀ c, SymM (X c)) (α a b : Fin m) :
    (-(G * X α * G)) a b = -∑ d, (G a d * ChrA G X b α d + G b d * ChrA G X a α d) := by
  rw [← dInvJ_eq_mat, dInvJ_eq hG hX]

lemma mul_HG_entry (hG : SymM G) (hH : SymM H) (B : Mat m) (b c : Fin m) :
    (B * H * G) b c = ∑ f, B b f * (G * H) c f := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun e _ => by rw [hH f e, hG e c]; ring

lemma GHB_entry (hG : SymM G) (hH : SymM H) {B : Mat m} (hB : SymM B) (b c : Fin m) :
    (G * H * B) b c = (B * H * G) c b := by
  have hT : ∀ M : Mat m, SymM M → Mᵀ = M := fun M hM => Matrix.ext fun a c => hM c a
  rw [← Matrix.transpose_apply (B * H * G), Matrix.transpose_mul, Matrix.transpose_mul, hT G hG,
    hT H hH, hT B hB, Matrix.mul_assoc]

lemma BHG_entry (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) (α b c : Fin m) :
    (-(G * X α * G) * H * G) b c =
      -(∑ d, G b d * KChr G H X c α d + ∑ d, (G * H * G) c d * ChrA G X b α d) := by
  rw [mul_HG_entry hG hH]
  simp only [B_entry hG hX, KChr, neg_mul, Finset.sum_neg_distrib, neg_add, Finset.sum_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1; rw [Finset.sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun f _ => by ring
  · congr 1; rw [Finset.sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_GH_G, Finset.sum_mul]
    exact sum_congr rfl fun f _ => by rw [hG f d]; ring

lemma trace_BH (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) (α : Fin m) :
    (-(G * X α * G) * H).trace / 2 = -∑ d, KChr G H X d d α := by
  have h1 : ∑ a, ∑ b, ∑ d, G a d * ChrA G X b α d * H b a = ∑ d, KChr G H X d d α := by
    simp only [KChr, Matrix.mul_apply, Finset.sum_mul]
    conv_lhs => rw [sum3_first_last, Finset.sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [hG a d, hH b a, ChrA_symm hX b α d]; ring
  have h2 : ∑ a, ∑ b, ∑ d, G b d * ChrA G X a α d * H b a = ∑ d, KChr G H X d d α := by
    simp only [KChr, Matrix.mul_apply, Finset.sum_mul]
    conv_lhs => rw [sum3_first_last, sum3_first_last]
    refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [hG a d, ChrA_symm hX b α d]; ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := -(G * X α * G)), B_entry hG hX,
    neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [h1, h2]; ring

lemma chr_dChrJ (Z : Fin m → Arr m) (α a b c : Fin m) :
    ChrA (-(G * X α * G)) X a b c + ChrA G (Z α) a b c = dChrJ G X Z α a b c := by
  simp only [ChrA, dChrJ, dInvJ_eq_mat]

lemma trChr_dChrJ (Z : Fin m → Arr m) (α c : Fin m) :
    trChr (-(G * X α * G)) X c + trChr G (Z α) c = ∑ d, dChrJ G X Z α d d c := by
  simp only [trChr, ← Finset.sum_add_distrib, chr_dChrJ]

lemma symM_B (hG : SymM G) (hX : ∀ c, SymM (X c)) (α : Fin m) : SymM (-(G * X α * G)) :=
  (symM_GHG hG (hX α)).neg

/-! #### The pieces of `Σ_α (dflux + flux(∂_α∂g))` -/

section Pieces

variable (G H X)

def R1f (α : Fin m) : ℝ :=
  ∑ b, ∑ c, (-(G * X α * G) * H * G + G * H * -(G * X α * G)) b c * ChrA G X α b c
def R2f (α : Fin m) : ℝ :=
  ∑ c, (-(G * X α * G) * H * G + G * H * -(G * X α * G)) α c * trChr G X c
def R3f (α : Fin m) : ℝ := (-(G * X α * G) * H).trace / 2 * ∑ c, G α c * trChr G X c
def R4f (α : Fin m) : ℝ :=
  (-(G * X α * G) * H).trace / 2 * ∑ a, ∑ b, G a b * ChrA G X α a b
def R5af (α : Fin m) : ℝ := ∑ c, (-(G * X α * G)) α c * trChr G X c
def R5bf (α : Fin m) : ℝ := ∑ a, ∑ b, (-(G * X α * G)) a b * ChrA G X α a b
def D1f (α : Fin m) : ℝ :=
  ∑ b, ∑ c, (G * H * G) b c * (ChrA (-(G * X α * G)) X α b c + ChrA G (Z α) α b c)
def D2f (α : Fin m) : ℝ :=
  ∑ c, (G * H * G) α c * (trChr (-(G * X α * G)) X c + trChr G (Z α) c)
def D3f (α : Fin m) : ℝ := ∑ c, G α c * (trChr (-(G * X α * G)) X c + trChr G (Z α) c)
def D4f (α : Fin m) : ℝ :=
  ∑ a, ∑ b, G a b * (ChrA (-(G * X α * G)) X α a b + ChrA G (Z α) α a b)

end Pieces

lemma dflux_decomp (α : Fin m) :
    dfluxC G (-(G * X α * G)) H X α + fluxC G H (Z α) α =
      R1f G H X α - R2f G H X α + R3f G H X α - R4f G H X α
        + (G * H).trace / 2 * R5af G X α - (G * H).trace / 2 * R5bf G X α
        + (D1f G H X Z α - D2f G H X Z α + (G * H).trace / 2 * D3f G X Z α
          - (G * H).trace / 2 * D4f G X Z α) := by
  simp only [dfluxC, fluxC, R1f, R2f, R3f, R4f, R5af, R5bf, D1f, D2f, D3f, D4f,
    Finset.sum_add_distrib, mul_add]
  ring

lemma sum_BHG (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) :
    ∑ α, ∑ b, ∑ c, (-(G * X α * G) * H * G) b c * ChrA G X α b c =
      -(c1 G H X + c3 G H X) := by
  have hA : ∑ α, ∑ b, ∑ c, ∑ d, G b d * KChr G H X c α d * ChrA G X α b c = c3 G H X := by
    simp only [c3, Finset.mul_sum]
    conv_lhs => rw [sum4_sw34, sum4_sw23, sum4_sw12, sum4_sw23, sum4_sw34]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    rw [hG b a, KChr_symm hX c d a]; ring
  have hB : ∑ α, ∑ b, ∑ c, ∑ d, (G * H * G) c d * ChrA G X b α d * ChrA G X α b c =
      c1 G H X := by
    have hN := symM_GHG hG hH
    simp only [c1, Finset.mul_sum]
    conv_lhs => rw [sum4_sw12, sum4_sw23, sum4_sw34, sum4_sw12, sum4_sw23, sum4_sw12]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    rw [hN b a, ChrA_symm hX c d a, ChrA_symm hX d c b]; ring
  have hterm : ∀ α b c, (-(G * X α * G) * H * G) b c * ChrA G X α b c =
      -(∑ d, G b d * KChr G H X c α d * ChrA G X α b c +
        ∑ d, (G * H * G) c d * ChrA G X b α d * ChrA G X α b c) := fun α b c => by
    rw [BHG_entry hG hH hX, neg_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  simp only [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, hA, hB]
  ring

lemma sum_R1 (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) :
    ∑ α, R1f G H X α = -2 * (c1 G H X + c3 G H X) := by
  have hsw : ∀ α, ∑ b, ∑ c, (G * H * -(G * X α * G)) b c * ChrA G X α b c =
      ∑ b, ∑ c, (-(G * X α * G) * H * G) b c * ChrA G X α b c := fun α => by
    simp only [GHB_entry hG hH (symM_B hG hX α)]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by rw [ChrA_symm hX α c b]
  simp only [R1f, Matrix.add_apply, add_mul, Finset.sum_add_distrib, hsw, sum_BHG hG hH hX]
  ring

lemma sum_R2 (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) :
    ∑ α, R2f G H X α = -(c4 G H X + c7 G H X + c8 G H X + c6 G H X) := by
  have hN := symM_GHG hG hH
  have hT1 : ∑ α, ∑ c, ∑ d, G α d * KChr G H X c α d * trChr G X c = c4 G H X := by
    simp only [c4, Vc, KChr, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [sum4_sw12, sum4_sw34, sum4_sw23]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    ring
  have hT2 : ∑ α, ∑ c, ∑ d, (G * H * G) c d * ChrA G X α α d * trChr G X c = c7 G H X := by
    simp only [c7]
    conv_lhs => rw [sum3_first_last]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [show trChr G X c = ∑ d, ChrA G X d d c from rfl, Finset.mul_sum]
    exact sum_congr rfl fun d _ => by ring
  have hT3 : ∑ α, ∑ c, ∑ d, G c d * KChr G H X α α d * trChr G X c = c8 G H X := by
    simp only [c8]
    conv_lhs => rw [sum3_first_last]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have hT4 : ∑ α, ∑ c, ∑ d, (G * H * G) α d * ChrA G X c α d * trChr G X c = c6 G H X := by
    simp only [c6, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  have hterm : ∀ α c, (-(G * X α * G) * H * G + G * H * -(G * X α * G)) α c * trChr G X c =
      -(∑ d, G α d * KChr G H X c α d * trChr G X c
        + ∑ d, (G * H * G) c d * ChrA G X α α d * trChr G X c
        + (∑ d, G c d * KChr G H X α α d * trChr G X c
          + ∑ d, (G * H * G) α d * ChrA G X c α d * trChr G X c)) := fun α c => by
    rw [Matrix.add_apply, GHB_entry hG hH (symM_B hG hX α), BHG_entry hG hH hX,
      BHG_entry hG hH hX]
    simp only [Finset.sum_mul, neg_mul, add_mul, neg_add]
  simp only [R2f, hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, hT1, hT2, hT3, hT4]
  ring

lemma sum_R3 (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) :
    ∑ α, R3f G H X α = -c8 G H X := by
  simp only [R3f, trace_BH hG hH hX]
  simp only [neg_mul, Finset.sum_neg_distrib, c8, Finset.sum_mul, Finset.mul_sum]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
  rw [hG d c]; ring

lemma sum_R4 (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) :
    ∑ α, R4f G H X α = -c5 G H X := by
  have hK : ∀ α, ∑ d, KChr G H X d d α = ∑ d, KChr G H X d α d := fun α =>
    sum_congr rfl fun d _ => KChr_symm hX d d α
  rw [c5, ← Finset.sum_neg_distrib]
  simp only [R4f, trace_BH hG hH hX, hK]
  exact sum_congr rfl fun α _ => by simp only [Vc]; ring

lemma sum_R5a (hG : SymM G) (hX : ∀ c, SymM (X c)) :
    ∑ α, R5af G X α = -(d2 G X + d3 G X) := by
  have h1 : ∑ α, ∑ c, ∑ d, G α d * ChrA G X c α d * trChr G X c = d2 G X := by
    simp only [d2, Vc, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
  have h2 : ∑ α, ∑ c, ∑ d, G c d * ChrA G X α α d * trChr G X c = d3 G X := by
    simp only [d3]
    conv_lhs => rw [sum3_first_last]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [show trChr G X d = ∑ a, ChrA G X a a d from rfl, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp only [R5af, B_entry hG hX, neg_mul, add_mul, Finset.sum_mul, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, h1, h2]

lemma sum_R5b (hG : SymM G) (hX : ∀ c, SymM (X c)) :
    ∑ α, R5bf G X α = -(2 * d1 G X) := by
  have h1 : ∑ α, ∑ a, ∑ b, ∑ d, G a d * ChrA G X b α d * ChrA G X α a b = d1 G X := by
    simp only [d1, Finset.mul_sum]
    conv_lhs => rw [sum4_sw34, sum4_sw23, sum4_sw12, sum4_sw23, sum4_sw34]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    rw [hG b a, ChrA_symm hX c d a]; ring
  have h2 : ∑ α, ∑ a, ∑ b, ∑ d, G b d * ChrA G X a α d * ChrA G X α a b = d1 G X := by
    simp only [d1, Finset.mul_sum]
    conv_lhs => rw [sum4_sw12, sum4_sw23, sum4_sw34, sum4_sw12, sum4_sw23, sum4_sw12]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    rw [hG b a, ChrA_symm hX c d a, ChrA_symm hX d c b]; ring
  simp only [R5bf, B_entry hG hX, neg_mul, add_mul, Finset.sum_mul, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, h1, h2]
  ring

lemma sum_D1 : ∑ α, D1f G H X Z α = e1 G H X Z := by
  simp only [D1f, chr_dChrJ, e1, Finset.mul_sum]
  rw [sum3_first_last]

lemma sum_D2 (hG : SymM G) (hH : SymM H) : ∑ α, D2f G H X Z α = e2 G H X Z := by
  have hN := symM_GHG hG hH
  simp only [D2f, trChr_dChrJ, e2, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun a _ => by
    rw [hN c b]

lemma sum_D3 (hG : SymM G) : ∑ α, D3f G X Z α = e4 G X Z := by
  simp only [D3f, trChr_dChrJ, e4, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun a _ => by
    rw [hG c b]

lemma sum_D4 : ∑ α, D4f G X Z α = e3 G X Z := by
  simp only [D4f, chr_dChrJ, e3, Finset.mul_sum]
  rw [sum3_first_last]

lemma c2_eq_c6 : c2 G H X = c6 G H X := by
  simp only [c2, c6, Finset.mul_sum]
  conv_lhs => rw [sum3_first_last, sum3_first_last]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

lemma sum_M_RicJ {M : Mat m} (hM : SymM M) (hX : ∀ c, SymM (X c)) :
    ∑ b, ∑ c, M b c * RicJ G X Z b c =
      ∑ b, ∑ c, M b c * ∑ a, dChrJ G X Z a a b c - ∑ b, ∑ c, M b c * ∑ a, dChrJ G X Z c a a b
        + ∑ a, ∑ b, M a b * ∑ c, ChrA G X c a b * trChr G X c
        - ∑ a, ∑ b, M a b * ∑ c, ∑ d, ChrA G X c a d * ChrA G X d b c := by
  have hP : ∀ b c, ∑ a, ∑ d, ChrA G X a a d * ChrA G X d b c =
      ∑ d, ChrA G X d b c * trChr G X d := fun b c => by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [show trChr G X d = ∑ a, ChrA G X a a d from rfl, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have hQ : ∑ b, ∑ c, M b c * ∑ a, ∑ d, ChrA G X a c d * ChrA G X d a b =
      ∑ a, ∑ b, M a b * ∑ c, ∑ d, ChrA G X c a d * ChrA G X d b c := by
    simp only [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_
    rw [hM b a, ChrA_symm hX d c b]
  simp only [RicJ, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP]
  rw [hQ]

lemma sum_N_RicJ (hG : SymM G) (hH : SymM H) (hX : ∀ c, SymM (X c)) :
    ∑ b, ∑ c, (G * H * G) b c * RicJ G X Z b c =
      e1 G H X Z - e2 G H X Z + c2 G H X - c1 G H X :=
  sum_M_RicJ Z (symM_GHG hG hH) hX

lemma sum_G_RicJ (hG : SymM G) (hX : ∀ c, SymM (X c)) :
    ∑ b, ∑ c, G b c * RicJ G X Z b c = e3 G X Z - e4 G X Z + d2 G X - d1 G X := by
  have h : ∑ a, ∑ b, G a b * ∑ c, ChrA G X c a b * trChr G X c = d2 G X := by
    simp only [d2, Vc, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [sum3_first_last, sum3_first_last]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  rw [sum_M_RicJ Z hG hX, h]; rfl

end ELJet

open ELJet in
/-- The jet Euler–Lagrange expression `½ ∂_H C(∂g, ∂g) − ∂_α(C E^α ∂g)` divided by `√|det g|`, for
a symmetric direction `H`, written at the 2-jet `(G = g⁻¹, X = ∂g, Z = ∂²g)`. -/
def ELjet (G H : Mat m) (X : Arr m) (Z : Fin m → Arr m) : ℝ :=
  (G * H).trace / 2 * Q2 G X X + Q2var G (-(G * H * G)) X X
    - ∑ α, (trChr G X α * fluxC G H X α
      + (dfluxC G (-(G * X α * G)) H X α + fluxC G H (Z α) α))

open ELJet in
/-- **The vacuum Euler–Lagrange identity at the level of 2-jets**: for symmetric `G`, `H`, `∂g`,
the jet EL expression is `−(G Ric G)·H + ½ R tr(G H)`, i.e. `−G^{ab}_{Einstein} H_{ab}` when
`G = g⁻¹`. Pure polynomial identity; `G` need not be invertible. -/
theorem ELjet_eq {G H : Mat m} {X : Arr m} (Z : Fin m → Arr m) (hG : SymM G) (hH : SymM H)
    (hX : ∀ c, SymM (X c)) :
    ELjet G H X Z = -∑ b, ∑ c, (G * H * G) b c * RicJ G X Z b c
      + (G * H).trace / 2 * ∑ b, ∑ c, G b c * RicJ G X Z b c := by
  rw [ELjet]
  simp only [dflux_decomp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_tau_flux, sum_R1 hG hH hX, sum_R2 hG hH hX, sum_R3 hG hH hX, sum_R4 hG hH hX,
    sum_R5a hG hX, sum_R5b hG hX, sum_D1, sum_D2 Z hG hH, sum_D3 Z hG, sum_D4, Q2_self_eq hX,
    Q2var_neg, Q2tri_N_eq hX, Q2tri_G1_eq hX, Q2tri_G2_eq hG, sum_N_RicJ Z hG hH hX,
    sum_G_RicJ Z hG hX, c2_eq_c6]
  ring

/-- **The jet Euler–Lagrange expression of `½ C(g) ∂g ∂g` in a symmetric direction `H`**:
`½ d_AC[H](X, X) − Σ_α (d_AC[X_α](E^α, X) + C(A)(E^α, Z_α)) = √|det A| · ELjet`, `E^α = δ^α H`. -/
theorem jetEL_eq_ELjet {A H : Mat m} {X : Arr m} {Z : Fin m → Arr m} (hG : SymM A⁻¹)
    (hH : SymM H) (hX : ∀ c, SymM (X c)) (hZ : ∀ α c, SymM (Z α c)) :
    dCform A H X X / 2 -
        ∑ α, (dCform A (X α) (Pi.single α H) X + Cform A (Pi.single α H) (Z α)) =
      Real.sqrt |A.det| * ELjet A⁻¹ H X Z := by
  have hterm : ∀ α, dCform A (X α) (Pi.single α H) X + Cform A (Pi.single α H) (Z α) =
      Real.sqrt |A.det| * (trChr A⁻¹ X α * fluxC A⁻¹ H X α
        + (dfluxC A⁻¹ (-(A⁻¹ * X α * A⁻¹)) H X α + fluxC A⁻¹ H (Z α) α)) := fun α => by
    have htr : (A⁻¹ * X α).trace = 2 * trChr A⁻¹ X α := by
      rw [trace_mul_eq_trbI _ (hX α), trChr_eq hG hX, trbI]; ring
    rw [dCform, Cform, Qpol, flux_closed hG hH hX α,
      flux_var hG hH (ELJet.symM_B hG hX α) hX α, flux_closed hG hH (hZ α) α, htr]
    ring
  simp only [hterm, ← Finset.mul_sum]
  rw [dCform, ELjet]
  ring

lemma mul_single_mul_apply (G : Mat m) (c d p q : Fin m) :
    (G * Matrix.single c d (1 : ℝ) * G) p q = G p c * G d q := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, ite_mul]

lemma trace_mul_single (G : Mat m) (c d : Fin m) :
    (G * Matrix.single c d (1 : ℝ)).trace = G d c := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-! #### The coordinate statements -/

variable {g : (Fin m → ℝ) → Mat m}

lemma ricF_eq_ricJ (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) {x : Fin m → ℝ}
    (hx : (g x).det ≠ 0) (b c : Fin m) :
    RicF g x b c = RicJ (GF g x) (dgF g x) (ddgF g x) b c := by
  have hP : ∀ e a b c, pdv e (fun y => ChrF g y a b c) x
      = dChrJ (GF g x) (dgF g x) (ddgF g x) e a b c := fun e a b c =>
    (hasDerivAt_ChrF_line hC2 hx e a b c).deriv
  simp only [RicF, RicJ, hP]
  rfl

lemma symM_single_add (c d : Fin m) :
    SymM (Matrix.single c d (1 : ℝ) + Matrix.single d c 1) := fun p q => by
  simp only [Matrix.add_apply, Matrix.single_apply]
  rw [add_comm]
  congr 1 <;> simp only [and_comm]

/-- The symmetrized coordinate EL expression `coordEL_{cd} + coordEL_{dc}` in jet form. -/
lemma coordEL_symm_jet (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) {x : Fin m → ℝ}
    (hx : (g x).det ≠ 0) (c d : Fin m) :
    coordEL g (c, d) x + coordEL g (d, c) x =
      dCform (g x) (Matrix.single c d 1 + Matrix.single d c 1) (dgF g x) (dgF g x) / 2
        - ∑ α, (dCform (g x) (dgF g x α) (Pi.single α (Matrix.single c d 1 + Matrix.single d c 1))
            (dgF g x)
          + Cform (g x) (Pi.single α (Matrix.single c d 1 + Matrix.single d c 1)) (ddgF g x α)) := by
  have hU : ∀ α : Fin m, Pi.single α (Matrix.single c d (1 : ℝ) + Matrix.single d c 1) =
      unitArr α c d + unitArr α d c := fun α => by
    simp only [unitArr, Pi.single_add]
  simp only [coordEL, coordDiv_eq hC2 hC2 hx, hU, dCform_add_dir, dCform_add_left, Cform_add_left,
    Finset.sum_add_distrib]
  ring

/-- **The coordinate vacuum Euler–Lagrange identity (symmetrized).** For a `C²` field of symmetric
matrices `g` on `ℝ^m` with `det g(x) ≠ 0`,
`coordEL_{cd} + coordEL_{dc} = −√|det g| (G^{cd} + G^{dc})` with `G^{ab}` the contravariant
coordinate Einstein tensor built from the coordinate Ricci tensor `RicF` of `g`. -/
theorem coordEL_symm_eq_neg_einstein (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hsym : ∀ y, IsSymmM (g y)) {x : Fin m → ℝ} (hx : (g x).det ≠ 0) (c d : Fin m) :
    coordEL g (c, d) x + coordEL g (d, c) x = -(jF g x * (EinUpF g x c d + EinUpF g x d c)) := by
  have hG : SymM (g x)⁻¹ := isSymm_GF hsym x
  have hR : ∀ b c, RicJ (g x)⁻¹ (dgF g x) (ddgF g x) b c = RicF g x b c := fun b c =>
    (ricF_eq_ricJ hC2 hx b c).symm
  have hinv : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)
  have hGgG : ∀ a b, ∑ p, ∑ q, (g x)⁻¹ a p * (scalF g x * g x p q / 2) * (g x)⁻¹ q b =
      scalF g x / 2 * (g x)⁻¹ a b := fun a b => by
    have h1 : ((g x)⁻¹ * g x * (g x)⁻¹) a b = (g x)⁻¹ a b := by rw [hinv, Matrix.one_mul]
    simp only [Matrix.mul_apply, Finset.sum_mul] at h1
    rw [Finset.sum_comm] at h1
    rw [← h1, Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have hs : ∑ b, ∑ c, (g x)⁻¹ b c * RicF g x b c = scalF g x := rfl
  have h1 : ∑ p, ∑ q, (g x)⁻¹ p c * (g x)⁻¹ d q * RicF g x p q =
      ∑ p, ∑ q, (g x)⁻¹ c p * RicF g x p q * (g x)⁻¹ q d :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hG p c, hG d q]; ring
  have h2 : ∑ p, ∑ q, (g x)⁻¹ p d * (g x)⁻¹ c q * RicF g x p q =
      ∑ p, ∑ q, (g x)⁻¹ d p * RicF g x p q * (g x)⁻¹ q c :=
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hG p d, hG c q]; ring
  rw [coordEL_symm_jet hC2 hx, jetEL_eq_ELjet hG (symM_single_add c d) (isSymm_dgF hsym x)
      (isSymm_ddgF hsym x),
    ELjet_eq (G := (g x)⁻¹) _ hG (symM_single_add c d) (isSymm_dgF hsym x)]
  simp only [hR, hs, Matrix.mul_add, Matrix.add_apply, mul_single_mul_apply,
    Matrix.trace_add, trace_mul_single, add_mul, Finset.sum_add_distrib, h1, h2]
  simp only [EinUpF, EinF, GF, mul_sub, sub_mul, Finset.sum_sub_distrib, hGgG, jF, hG d c]
  ring

/-- The diagonal components: `coordEL_{cc} = −√|det g| G^{cc}`. -/
theorem coordEL_diag_eq_neg_einstein (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hsym : ∀ y, IsSymmM (g y)) {x : Fin m → ℝ} (hx : (g x).det ≠ 0) (c : Fin m) :
    coordEL g (c, c) x = -(jF g x * EinUpF g x c c) := by
  have h := coordEL_symm_eq_neg_einstein hC2 hsym hx c c
  linarith

/-- **Ricci-flat ⇒ symmetrized coordinate EL vanishes.** -/
theorem coord_vacuum_implies_coordEL_symm_zero (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hsym : ∀ y, IsSymmM (g y)) {x : Fin m → ℝ} (hx : (g x).det ≠ 0)
    (hRic : ∀ b c, RicF g x b c = 0) (c d : Fin m) :
    coordEL g (c, d) x + coordEL g (d, c) x = 0 := by
  rw [coordEL_symm_eq_neg_einstein hC2 hsym hx]
  simp [EinUpF, EinF, scalF, hRic]

lemma coordEL_add_eq {g h : (Fin m → ℝ) → Mat m} (hg : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hh : ∀ a b, ContDiff ℝ 2 fun y => h y a b) {x : Fin m → ℝ} (hx : ((g + h) x).det ≠ 0)
    (E : Fin m × Fin m) :
    coordEL (g + h) E x = coordF (g + h) g E x - coordDiv (g + h) h E x := by
  have hgh := contDiff_add_entries hg hh
  have hsplit : coordDiv (g + h) (g + h) E x =
      coordDiv (g + h) g E x + coordDiv (g + h) h E x := by
    rw [coordDiv_eq hgh hgh hx, coordDiv_eq hgh hg hx, coordDiv_eq hgh hh hx,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [dgF_add hg hh x, ddgF_add hg hh x]
    simp only [Pi.add_apply, dCform_add_right, Cform_add_right]
    ring
  simp only [coordEL, coordF, hsplit]
  ring

/-- **Ricci-flat ⇒ the symmetrized `(M6)` divergence form.** If `g_i = g + h` is Ricci-flat at `x`,
the symmetrized flux divergence `∂_α(C^{αβ}(g_i)∂_βh)_{(cd)}` equals the symmetrized forcing,
which is bounded by `2K(1 + |∂h|²)` on `{‖g_i‖ ≤ R, |det g_i| ≥ δ, |∂g|, |∂²g| ≤ R}`. -/
theorem ricci_flat_implies_M6_symm (R δ : ℝ) (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ (g h : (Fin m → ℝ) → Mat m),
      (∀ a b, ContDiff ℝ 2 fun y => g y a b) → (∀ a b, ContDiff ℝ 2 fun y => h y a b) →
      (∀ y, IsSymmM ((g + h) y)) → ∀ x, ((g + h) x).det ≠ 0 →
        ((∀ b c, RicF (g + h) x b c = 0) → ∀ c d,
          coordDiv (g + h) h (c, d) x + coordDiv (g + h) h (d, c) x =
            coordF (g + h) g (c, d) x + coordF (g + h) g (d, c) x) ∧
        (‖toArr ((g + h) x)‖ ≤ R → δ ≤ |((g + h) x).det| → arrAbs (dgF g x) ≤ R →
          (∀ α, arrAbs (ddgF g x α) ≤ R) → ∀ c d,
            |coordF (g + h) g (c, d) x + coordF (g + h) g (d, c) x| ≤
              2 * K * (1 + arrAbs (dgF h x) ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := coord_vacuum_divergence_form_M6 (m := m) R δ hδ
  refine ⟨K, hK0, fun g h hg hh hsym x hx => ⟨fun hRic c d => ?_, fun h1 h2 h3 h4 c d => ?_⟩⟩
  · have hz := coord_vacuum_implies_coordEL_symm_zero (contDiff_add_entries hg hh) hsym hx hRic c d
    rw [coordEL_add_eq hg hh hx, coordEL_add_eq hg hh hx] at hz
    linarith
  · have hb := (hK g h hg hh x hx).2 h1 h2 h3 h4
    calc _ ≤ |coordF (g + h) g (c, d) x| + |coordF (g + h) g (d, c) x| := abs_add_le _ _
      _ ≤ _ := by linarith [hb (c, d), hb (d, c)]

end CoordEL

end VacuumTransport.Microlocal
