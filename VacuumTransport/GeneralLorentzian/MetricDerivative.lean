module

public import VacuumTransport.GeneralLorentzian.PathDeriv

/-!
# The metric derivative of the Hessian symbol (`(M5)`, Lemma cov(1)) for every constant `b`

* `hasDerivAt_det_one_add_smul`: `d/dt det(1 + tB)|₀ = tr B`;
* `hasMatDeriv_inv_line`: `d/dt (g + tH)⁻¹|₀ = −g⁻¹Hg⁻¹` (entrywise, for `det g ≠ 0`);
* `hasDerivAt_jb_line`: `d/dt √|det(b + tH)| |₀ = ½ j_b tr_b H`;
* `hasDerivAt_metricPform`: the symbol of the metric `b + tH` has derivative `dMetricP_g b H` at
  `t = 0`, with `dMetricP_g` explicit;
* `cov1_g` (**Lemma cov(1)**): `d_bP_b(n)[U₁](U₂,U₃) = ½ tr_bU₁ P_b(n)(U₂,U₃)
  − ½ (U₁(n♯,·)·∂_ξP_b)(n)(U₂,U₃) − P_b(n)(S(U₁,U₂),U₃) − P_b(n)(U₂,S(U₁,U₃))` with
  `S(U₁,U) = ½(U₁b⁻¹U + Ub⁻¹U₁)`, from the differentiated `gl(m)` identity;
* `dMetricP_g_null_kernel` (**`(M5)`, metric half**):
  on the kernel, `d_bP_b(ξ)[H](U,W) = −½ (d_bq_b(ξ)[H]) j_b ⟨U°,W°⟩_b`, `d_bq_b(ξ)[H] = −H(ξ♯,ξ♯)`;
* `offdiag_unreduced_mem_ideal`: `α d_bP_b(n)[U₁] + β (U₁(n♯,·)·∂_ξP_b)(n) ∈ 𝒥₁+𝒥₂+𝒥₃+𝒥₄`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix Filter Topology

namespace VacuumTransport

/-! ### Determinant and inverse along a line -/

section lines

variable {m : ℕ}

/-- `d/dt det(1 + tB)` at `0` is `tr B`. -/
theorem hasDerivAt_det_one_add_smul (B : Mat m) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
  set p := (det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX
  have hl : HasDerivAt (fun t : ℝ => 1 + B.trace * t) B.trace 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul B.trace).const_add 1
  have hr : HasDerivAt (fun t : ℝ => p.eval t * t ^ 2) 0 0 := by
    simpa using (p.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))
  have h := hl.fun_add hr
  rw [add_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => det_one_add_smul t B)

/-- `d/dt det(g + tH)` at `0` is `det g · tr(g⁻¹H)`. -/
theorem hasDerivAt_det_line {g : Mat m} (hg : IsUnit g.det) (H : Mat m) :
    HasDerivAt (fun t : ℝ => (g + t • H).det) (g.det * (g⁻¹ * H).trace) 0 := by
  refine ((hasDerivAt_det_one_add_smul (g⁻¹ * H)).const_mul g.det).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  show (g + t • H).det = g.det * (1 + t • (g⁻¹ * H)).det
  rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ _ hg]

/-- **Derivative of the inverse along a line**: `d/dt (g + tH)⁻¹ = −g⁻¹ H g⁻¹` at `0`. -/
theorem hasMatDeriv_inv_line {g : Mat m} (hg : g.det ≠ 0) (H : Mat m) :
    HasMatDeriv (fun t : ℝ => (g + t • H)⁻¹) (-(g⁻¹ * H * g⁻¹)) := by
  have hgU : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have hcont : Continuous fun t : ℝ => g + t • H :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg0 : (g + (0 : ℝ) • H).det ≠ 0 := by simpa using hg
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (g + t • H).det ≠ 0 :=
    hcont.matrix_det.continuousAt.eventually_ne hg0
  have hinv : ContinuousAt (fun t : ℝ => (g + t • H)⁻¹) 0 := by
    have h0 : ContinuousAt Ring.inverse (g + (0 : ℝ) • H).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hg0
    exact ContinuousAt.comp (f := fun t : ℝ => g + t • H) (x := 0) (continuousAt_matrix_inv _ h0)
      hcont.continuousAt
  intro a c
  rw [hasDerivAt_iff_tendsto_slope]
  have hF : Continuous fun X : Mat m => -((X * H * g⁻¹) a c) :=
    (((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).matrix_elem a c).neg
  have hlim : Tendsto (fun t : ℝ => -(((g + t • H)⁻¹ * H * g⁻¹) a c)) (𝓝[≠] 0)
      (𝓝 ((-(g⁻¹ * H * g⁻¹)) a c)) := by
    have := (hF.continuousAt.comp hinv).tendsto
    simp only [Function.comp_def, zero_smul, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdet] with t ht hdt
  have hX : (g + t • H)⁻¹ * (g + t • H) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt)
  have e : g⁻¹ = (g + t • H)⁻¹ + t • ((g + t • H)⁻¹ * H * g⁻¹) := by
    calc g⁻¹ = (g + t • H)⁻¹ * (g + t • H) * g⁻¹ := by rw [hX, Matrix.one_mul]
      _ = (g + t • H)⁻¹ + t • ((g + t • H)⁻¹ * H * g⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ g, mul_nonsing_inv _ hgU,
          Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  have ht' : t ≠ 0 := ht
  rw [slope_def_field]
  simp only [zero_smul, add_zero, sub_zero]
  rw [congrFun (congrFun e a) c, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- `tr(G H) = tr_G H` for symmetric `H`. -/
lemma trace_mul_eq_trbI (G : Mat m) {H : Mat m} (hH : IsSymmM H) : (G * H).trace = trbI G H := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, trbI]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hH c a]

end lines

variable {m : ℕ} [NeZero m]

/-! ### The metric derivative of the symbol -/

section metric

variable (b : LorentzMetric m)

lemma mat_inv_eq : b.mat⁻¹ = b.inv := inv_eq_right_inv b.mul_inv

lemma jb_eq_sqrt_neg_det : b.jb = Real.sqrt (-b.mat.det) := by
  rw [b.jb_eq_sqrt, abs_of_neg b.det_mat_neg]

/-- **Derivative of the density** `√|det(b + tH)|` at `0`: `½ j_b tr_b H`. -/
theorem hasDerivAt_jb_line {H : Mat m} (hH : IsSymmM H) :
    HasDerivAt (fun t : ℝ => Real.sqrt |(b.mat + t • H).det|) ((1 / 2) * b.jb * trbI b.inv H) 0 := by
  have hgU : IsUnit b.mat.det := isUnit_iff_ne_zero.mpr b.det_mat_neg.ne
  have hcont : Continuous fun t : ℝ => (b.mat + t • H).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), (b.mat + t • H).det < 0 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa using b.det_mat_neg)
  have hpos : -(b.mat + (0 : ℝ) • H).det ≠ 0 := by simpa using b.det_mat_neg.ne
  have hs := (hasDerivAt_det_line hgU H).fun_neg.sqrt hpos
  have hev : (fun t : ℝ => Real.sqrt |(b.mat + t • H).det|)
      =ᶠ[𝓝 0] fun t => Real.sqrt (-(b.mat + t • H).det) := by
    filter_upwards [hneg] with t ht
    rw [abs_of_neg ht]
  refine (hs.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [← jb_eq_sqrt_neg_det, mat_inv_eq, trace_mul_eq_trbI _ hH]
  have hj : b.mat.det = -(b.jb ^ 2) := by
    rw [jb_eq_sqrt_neg_det, Real.sq_sqrt (neg_nonneg.mpr b.det_mat_neg.le), neg_neg]
  rw [hj]
  field_simp [b.jb_ne_zero]

/-- The Hessian symbol of an arbitrary matrix `g` regarded as a metric
(`P_g(ξ)(U,W)` with `g⁻¹` and `√|det g|`); it is only evaluated near `b`, where `g` is
invertible. -/
def metricPform (g : Mat m) (ξ : Cov m) (U W : Mat m) : ℝ :=
  PformI g⁻¹ (Real.sqrt |g.det|) ξ U W

lemma metricPform_mat (ξ : Cov m) (U W : Mat m) : metricPform b.mat ξ U W = Pform_g b ξ U W := by
  rw [metricPform, mat_inv_eq, ← b.jb_eq_sqrt, Pform_g]

/-- The metric derivative `d_b P_b(ξ)[H](U, W)`: density variation plus the variation of
`b⁻¹` in the direction `−b⁻¹ H b⁻¹`. -/
def dMetricP_g (H : Mat m) (ξ : Cov m) (U W : Mat m) : ℝ :=
  (1 / 2) * b.jb * trbI b.inv H * PcoreI b.inv ξ U W
    + b.jb * PcoreVarI b.inv (-(b.inv * H * b.inv)) ξ U W

/-- **The metric derivative of the symbol**: along `t ↦ b + tH`,
`d/dt P_{b+tH}(ξ)(U,W)|₀ = dMetricP_g b H ξ U W`. -/
theorem hasDerivAt_metricPform {H : Mat m} (hH : IsSymmM H) (ξ : Cov m) (U W : Mat m) :
    HasDerivAt (fun t : ℝ => metricPform (b.mat + t • H) ξ U W) (dMetricP_g b H ξ U W) 0 := by
  have hP := hasDerivAt_PcoreI_path (hasMatDeriv_inv_line b.det_mat_neg.ne H)
    (hasVecDeriv_const ξ) (hasMatDeriv_const U) (hasMatDeriv_const W)
  refine ((hasDerivAt_jb_line b hH).fun_mul hP).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [mat_inv_eq, ← b.jb_eq_sqrt, dMetricP_g, PcoreVarI]

/-- The metric derivative of `q_b(ξ)`: `d_b q_b(ξ)[H] = −H(ξ♯, ξ♯)`. -/
def dqMetric_g (H : Mat m) (ξ : Cov m) : ℝ := -bdot_g b (contr_g b H ξ) ξ

theorem hasDerivAt_metric_qb (H : Mat m) (ξ : Cov m) :
    HasDerivAt (fun t : ℝ => qbI (b.mat + t • H)⁻¹ ξ) (dqMetric_g b H ξ) 0 := by
  refine (hasDerivAt_bdotI_path (hasMatDeriv_inv_line b.det_mat_neg.ne H) (hasVecDeriv_const ξ)
    (hasVecDeriv_const ξ)).congr_deriv ?_
  simp only [bdotD, bdotI_zero_left, bdotI_zero_right, add_zero, bdotI_negG, mat_inv_eq,
    bdotI_mulG, dqMetric_g, bdot_g, contr_g]

/-! ### Lemma cov(1) -/

/-- `S(U₁, U) = ½ (U₁ b⁻¹ U + U b⁻¹ U₁)`. -/
def symVar_g (U₁ U : Mat m) : Mat m := (1 / 2 : ℝ) • (U₁ * b.inv * U + U * b.inv * U₁)

lemma symVar_g_isSymm {U₁ U : Mat m} (hU₁ : IsSymmM U₁) (hU : IsSymmM U) :
    IsSymmM (symVar_g b U₁ U) := by
  have ht : (symVar_g b U₁ U)ᵀ = symVar_g b U₁ U := by
    rw [symVar_g, transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_mul,
      transpose_mul, SymM.transpose_eq hU₁, SymM.transpose_eq hU, SymM.transpose_eq b.inv_symM,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_comm]
  intro a c
  rw [← ht, transpose_apply, ht]

/-- **Lemma cov(1) for every constant Lorentzian `b`** (the infinitesimal `GL(m)` identity at
`B = −½ b⁻¹U₁`). -/
theorem cov1_g {U₁ : Mat m} (hU₁ : IsSymmM U₁) (n : Cov m) (U₂ U₃ : Mat m) :
    dMetricP_g b U₁ n U₂ U₃
      = (1 / 2) * trb_g b U₁ * Pform_g b n U₂ U₃ - (1 / 2) * dP_g b n (contr_g b U₁ n) U₂ U₃
        - Pform_g b n (symVar_g b U₁ U₂) U₃ - Pform_g b n U₂ (symVar_g b U₁ U₃) := by
  have hGt : b.invᵀ = b.inv := SymM.transpose_eq b.inv_symM
  have hUt : U₁ᵀ = U₁ := SymM.transpose_eq hU₁
  have hBt : ((-(1 / 2 : ℝ)) • (b.inv * U₁))ᵀ = (-(1 / 2 : ℝ)) • (U₁ * b.inv) := by
    rw [transpose_smul, transpose_mul, hGt, hUt]
  have hB1 : (-(1 / 2 : ℝ)) • (b.inv * U₁) * b.inv + b.inv * ((-(1 / 2 : ℝ)) • (b.inv * U₁))ᵀ
      = -(b.inv * U₁ * b.inv) := by
    rw [hBt, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]; module
  have hB2 : ((-(1 / 2 : ℝ)) • (b.inv * U₁))ᵀ *ᵥ n = (-(1 / 2 : ℝ)) • contrI b.inv U₁ n := by
    rw [hBt, smul_mulVec, ← mulVec_mulVec, contrI_eq_mulVec n b.inv_symM hU₁]
  have hB3 : ∀ U : Mat m, ((-(1 / 2 : ℝ)) • (b.inv * U₁))ᵀ * U + U * ((-(1 / 2 : ℝ)) • (b.inv * U₁))
      = (-1 : ℝ) • symVar_g b U₁ U := by
    intro U
    rw [hBt, symVar_g, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]; module
  have h := gl_identity b.inv_symM ((-(1 / 2 : ℝ)) • (b.inv * U₁)) n U₂ U₃
  rw [hB1, hB2, hB3, hB3, dPcoreI_smul_dir, PcoreI_smul_left, PcoreI_smul_right] at h
  simp only [dMetricP_g, Pform_g, PformI, dP_g, dPformI, trb_g, contr_g]
  rw [h]
  ring

/-! ### `(M5)`, metric half -/

lemma Pform_g_eq_frob (ξ : Cov m) (U : Mat m) {X : Mat m} (hX : IsSymmM X) :
    Pform_g b ξ U X = frob X (Pop_g b ξ U) :=
  (frobI_PopI b.jb ξ b.inv_symM U hX).symm

/-- **`(M5)`, metric half, for every `b` and every `T` with `ξ(T) ≠ 0`**: on the kernel,
`d_b P_b(ξ)[H](U, W) = −½ (d_b q_b(ξ)[H]) j_b ⟨U°_T, W°_T⟩_b`. -/
theorem dMetricP_g_null_kernel (hm : (m : ℝ) ≠ 2) {ξ T : Cov m} (hT : ξ ⬝ᵥ T ≠ 0) {H : Mat m}
    (hH : IsSymmM H) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop_g b ξ U = 0)
    (hPW : Pop_g b ξ W = 0) :
    dMetricP_g b H ξ U W
      = -(1 / 2) * dqMetric_g b H ξ * (b.jb * ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W)) := by
  have h1 : Pform_g b ξ U W = 0 := by rw [Pform_g_eq_frob b ξ U hW, hPU]; simp [frob]
  have h2 : Pform_g b ξ (symVar_g b H U) W = 0 := by
    rw [Pform_g, PformI_symm b.jb ξ b.inv_symM, ← Pform_g, Pform_g_eq_frob b ξ W
      (symVar_g_isSymm b hH hU), hPW]
    simp [frob]
  have h3 : Pform_g b ξ U (symVar_g b H W) = 0 := by
    rw [Pform_g_eq_frob b ξ U (symVar_g_isSymm b hH hW), hPU]; simp [frob]
  rw [cov1_g b hH ξ U W, h1, h2, h3, dP_g_null_kernel b hm hT hU hW hPU hPW, dqMetric_g, bdot_g,
    bdot_g, bdotI_comm ξ _ b.inv_symM]
  ring

/-! ### Unreduced off-diagonal ideal membership -/

@[simp] lemma symVar_g_add_left (U₁ U₁' U : Mat m) :
    symVar_g b (U₁ + U₁') U = symVar_g b U₁ U + symVar_g b U₁' U := by
  simp only [symVar_g, Matrix.add_mul, Matrix.mul_add]; module
@[simp] lemma symVar_g_smul_left (r : ℝ) (U₁ U : Mat m) :
    symVar_g b (r • U₁) U = r • symVar_g b U₁ U := by
  simp only [symVar_g, Matrix.smul_mul, Matrix.mul_smul]; module
@[simp] lemma symVar_g_add_right (U₁ U U' : Mat m) :
    symVar_g b U₁ (U + U') = symVar_g b U₁ U + symVar_g b U₁ U' := by
  simp only [symVar_g, Matrix.add_mul, Matrix.mul_add]; module
@[simp] lemma symVar_g_smul_right (r : ℝ) (U₁ U : Mat m) :
    symVar_g b U₁ (r • U) = r • symVar_g b U₁ U := by
  simp only [symVar_g, Matrix.smul_mul, Matrix.mul_smul]; module

@[simp] lemma trb_g_add (U U' : Mat m) : trb_g b (U + U') = trb_g b U + trb_g b U' := by
  simp only [trb_g, trbI_add]
@[simp] lemma trb_g_smul (r : ℝ) (U : Mat m) : trb_g b (r • U) = r * trb_g b U := by
  simp only [trb_g, trbI_smul]

/-- **Unreduced off-diagonal ideal membership for every constant Lorentzian `b`**: on each region
`b⁻¹(e,n) ≠ 0`, `q_b(n) ≠ 0`, `q_b(e) ≠ 0`,
`α d_bP_b(n)[U₁](U₂,U₃) + β (U₁(n♯,·)·∂_ξP_b)(n)(U₂,U₃) ∈ 𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`. -/
theorem offdiag_unreduced_mem_ideal (hm : (m : ℝ) ≠ 2) {e n : Cov m} (α β : ℝ)
    (hreg : bdot_g b e n ≠ 0 ∨ qb_g b n ≠ 0 ∨ qb_g b e ≠ 0) :
    InIdeal_g b e n (fun U₁ U₂ U₃ =>
      α * dMetricP_g b U₁ n U₂ U₃ + β * dP_g b n (contr_g b U₁ n) U₂ U₃) := by
  have hΨ := psi_mem_ideal_g b hm (α - 2 * β) hreg
  have hF₂ : J₂_g b n (fun U₁ U₂ U₃ => (α / 2) * trb_g b U₁ * frob U₃ (Pop_g b n U₂)
      - α * frob (symVar_g b U₁ U₃) (Pop_g b n U₂)) :=
    ⟨fun U₁ X U₃ => (α / 2) * trb_g b U₁ * frob U₃ X - α * frob (symVar_g b U₁ U₃) X,
      ⟨fun _ _ _ _ => by simp; ring, fun _ _ _ _ => by simp; ring,
        fun _ _ _ _ => by simp; ring, fun _ _ _ _ => by simp; ring,
        fun _ _ _ _ => by simp; ring, fun _ _ _ _ => by simp; ring⟩, fun _ _ _ => rfl⟩
  have hF₃ : J₃_g b n (fun U₁ U₂ U₃ => -α * frob (symVar_g b U₁ U₂) (Pop_g b n U₃)) :=
    ⟨fun U₁ U₂ X => -α * frob (symVar_g b U₁ U₂) X,
      ⟨fun _ _ _ _ => by simp; ring, fun _ _ _ _ => by simp; ring,
        fun _ _ _ _ => by simp; ring, fun _ _ _ _ => by simp; ring,
        fun _ _ _ _ => by simp; ring, fun _ _ _ _ => by simp; ring⟩, fun _ _ _ => rfl⟩
  refine ((hΨ.add_J₂ hF₂).add_J₃ hF₃).congr fun U₁ U₂ U₃ h₁ h₂ h₃ => ?_
  have e1 : Pform_g b n U₂ U₃ = frob U₃ (Pop_g b n U₂) := Pform_g_eq_frob b n U₂ h₃
  have e2 : Pform_g b n (symVar_g b U₁ U₂) U₃ = frob (symVar_g b U₁ U₂) (Pop_g b n U₃) := by
    rw [Pform_g, PformI_symm b.jb n b.inv_symM, ← Pform_g]
    exact Pform_g_eq_frob b n U₃ (symVar_g_isSymm b h₁ h₂)
  have e3 : Pform_g b n U₂ (symVar_g b U₁ U₃) = frob (symVar_g b U₁ U₃) (Pop_g b n U₂) :=
    Pform_g_eq_frob b n U₂ (symVar_g_isSymm b h₁ h₃)
  simp only [Pi.add_apply, PsiRed_g]
  rw [cov1_g b h₁, e1, e2, e3]
  ring

end metric

end VacuumTransport

end
