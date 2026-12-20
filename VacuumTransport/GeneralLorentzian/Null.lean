module

public import VacuumTransport.GeneralLorentzian.API

/-!
# The null cone of an arbitrary constant Lorentzian metric (Lemma kernel(3)–(4), Prop. 22)

For a covector `ξ` and a vector `T` with `ξ(T) ≠ 0`, `(M4)` defines the gauge vector
`V_T = U(T,·)/ξ(T) − ξ U(T,T)/(2 ξ(T)²)` and the screen representative `U°_T = U − ξ ⊙ V_T`.

* `Ucirc_g_row`: `U°_T(T, ·) = 0`;
* `Ucirc_g_transverse`: on `ker P_b(ξ)`, `U°_T` is trace-free and transverse;
* `dP_g_null_kernel`: the `ξ`-derivative case of `(M5)` for every `b` and every such `T`;
* `screen_ip_indep`: `⟨U°_T, W°_T⟩_b` does not depend on `T`;
* `screen_norm_nonneg_eq_zero_iff`: `⟨U°_T, U°_T⟩_b ≥ 0`, vanishing iff `U ∈ 𝒢_ξ` (by reduction to
  Minkowski through the frame of `b`);
* `pairing_ne_zero_of_null_timelike`: a nonzero null covector pairs nontrivially with every
  timelike vector;
* `null_triangle_collinear_g`, `projected_ricci_g`, `tendsto_q_R_of_tendsto_Pop_g`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix Filter Topology

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

/-- A vector `T` is timelike for `b` when `b(T, T) < 0`. -/
def IsTimelike (b : LorentzMetric m) (T : Cov m) : Prop := T ⬝ᵥ (b.mat *ᵥ T) < 0

/-- The gauge vector of `(M4)` for a transversal vector `T`:
`V_T = U(T,·)/ξ(T) − ξ U(T,T)/(2 ξ(T)²)`. -/
def Vg_g (T ξ : Cov m) (U : Mat m) : Cov m :=
  (ξ ⬝ᵥ T)⁻¹ • (T ᵥ* U) - ((T ⬝ᵥ (U *ᵥ T)) / (2 * (ξ ⬝ᵥ T) ^ 2)) • ξ

/-- The screen representative `U°_T = U − ξ ⊙ V_T` of `(M4)`. -/
def Ucirc_g (T ξ : Cov m) (U : Mat m) : Mat m := U - sym ξ (Vg_g T ξ U)

/-! ### The time row and transversality -/

section transverse

variable {T ξ : Cov m}

lemma vecMul_sym (x y z : Cov m) : z ᵥ* sym x y = (z ⬝ᵥ x) • y + (z ⬝ᵥ y) • x := by
  rw [← symI_eq_sym, symI_eq_vecMulVec, vecMul_add, vecMul_vecMulVec, vecMul_vecMulVec]

/-- `U°_T(T, ·) = 0`. -/
lemma Ucirc_g_row (hT : ξ ⬝ᵥ T ≠ 0) (U : Mat m) : T ᵥ* Ucirc_g T ξ U = 0 := by
  have hTU : T ⬝ᵥ (T ᵥ* U) = T ⬝ᵥ (U *ᵥ T) := by rw [dotProduct_comm, dotProduct_mulVec]
  rw [Ucirc_g, vecMul_sub, vecMul_sym, Vg_g]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hTU, dotProduct_comm T ξ]
  funext c
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

lemma Ucirc_g_isSymm {U : Mat m} (hU : IsSymmM U) : IsSymmM (Ucirc_g T ξ U) :=
  isSymm_sub hU (sym_isSymm _ _)

lemma Ucirc_g_col (hT : ξ ⬝ᵥ T ≠ 0) {U : Mat m} (hU : IsSymmM U) : Ucirc_g T ξ U *ᵥ T = 0 := by
  rw [← vecMul_transpose, SymM.transpose_eq (Ucirc_g_isSymm (T := T) (ξ := ξ) hU),
    Ucirc_g_row hT]

lemma Ucirc_g_decomp (U : Mat m) : U = Ucirc_g T ξ U + sym ξ (Vg_g T ξ U) := by
  simp [Ucirc_g]

lemma PopI_sub (G : Mat m) (j : ℝ) (ξ : Cov m) (U U' : Mat m) :
    PopI G j ξ (U - U') = PopI G j ξ U - PopI G j ξ U' := by
  ext d c
  simp only [PopI, contrI_sub_left, trbI_sub, bdotI_sub_right, mulVec_sub, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

lemma Pop_g_Ucirc (b : LorentzMetric m) (U : Mat m) : Pop_g b ξ (Ucirc_g T ξ U) = Pop_g b ξ U := by
  rw [Pop_g, Ucirc_g, PopI_sub, ← symI_eq_sym, PopI_gauge _ _ _ b.inv_symM, sub_zero, Pop_g]

/-- **Transverse trace-free screen representative** on `ker P_b(ξ)`, for every `b` and every `T`
with `ξ(T) ≠ 0` (no null condition is needed: off the cone the kernel is pure gauge). -/
theorem Ucirc_g_transverse (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) (hT : ξ ⬝ᵥ T ≠ 0) {U : Mat m} (hU : IsSymmM U) (hP : Pop_g b ξ U = 0) :
    trb_g b (Ucirc_g T ξ U) = 0 ∧ contr_g b (Ucirc_g T ξ U) ξ = 0 := by
  set V := Ucirc_g T ξ U with hV
  have hR : RicI b.inv ξ V = 0 :=
    (PopI_eq_zero_iff_RicI _ _ b.inv_symM b.mul_inv b.inv_mul hm b.trbI_inv_mat
      b.jb_ne_zero).mp (by rw [hV, ← Pop_g, Pop_g_Ucirc, hP])
  have hrow : T ᵥ* V = 0 := Ucirc_g_row hT U
  have hcol : V *ᵥ T = 0 := Ucirc_g_col hT hU
  set w := contrI b.inv V ξ with hw
  have hwT : w ⬝ᵥ T = 0 := by
    rw [hw, contrI_eq, ← dotProduct_mulVec, hcol, dotProduct_zero]
  have hRT : T ᵥ* RicI b.inv ξ V
      = (1 / 2 : ℝ) • (qbI b.inv ξ • (T ᵥ* V) + (trbI b.inv V * (T ⬝ᵥ ξ)) • ξ
          - (T ⬝ᵥ ξ) • w - (T ⬝ᵥ w) • ξ) := by
    rw [RicI, vecMul_smul, vecMul_sub, vecMul_sub, vecMul_add, vecMul_smul, vecMul_smul,
      vecMul_vecMulVec, vecMul_vecMulVec, vecMul_vecMulVec, smul_smul]
  rw [hR, vecMul_zero, hrow, smul_zero, zero_add] at hRT
  have htr : trbI b.inv V = 0 := by
    have h := congrArg (· ⬝ᵥ T) hRT
    simp only [zero_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul, hwT,
      dotProduct_comm w T ▸ hwT, mul_zero, sub_zero] at h
    have hs : (T ⬝ᵥ ξ) * (ξ ⬝ᵥ T) ≠ 0 := by
      rw [dotProduct_comm T ξ]; exact mul_ne_zero hT hT
    have : trbI b.inv V * ((T ⬝ᵥ ξ) * (ξ ⬝ᵥ T)) = 0 := by linear_combination -2 * h
    exact (mul_eq_zero.mp this).resolve_right hs
  refine ⟨htr, ?_⟩
  rw [htr, zero_mul, zero_smul, zero_sub, dotProduct_comm T w, hwT, zero_smul, sub_zero,
    smul_neg] at hRT
  have h2 : (T ⬝ᵥ ξ) • w = 0 := by
    have := congrArg (fun z => (-2 : ℝ) • z) hRT
    simpa [smul_smul] using this.symm
  rw [dotProduct_comm T ξ] at h2
  exact (smul_eq_zero.mp h2).resolve_left hT

end transverse

/-! ### `(M5)`: the `ξ`-derivative of the symbol on the kernel -/

section M5

variable {T ξ : Cov m}

/-- On `ker P_b(ξ)` the core symbol vanishes against every symmetric tensor. -/
lemma PcoreI_eq_zero_of_Pop_g (b : LorentzMetric m) {W : Mat m} (hP : Pop_g b ξ W = 0)
    {X : Mat m} (hX : IsSymmM X) : PcoreI b.inv ξ W X = 0 := by
  have h := frobI_PopI b.jb ξ b.inv_symM W hX
  rw [← Pop_g, hP] at h
  simp only [frobI, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, PformI] at h
  exact (mul_eq_zero.mp h.symm).resolve_left b.jb_ne_zero

/-- **`(M5)`, `ξ`-derivative half, for every `b` and every `T` with `ξ(T) ≠ 0`**: on the kernel,
`(ζ·∂_ξ P_b)(ξ)(U, W) = −½ (ζ·∂_ξ q_b)(ξ) j_b ⟨U°_T, W°_T⟩_b` with `ζ·∂_ξ q_b(ξ) = 2 b⁻¹(ξ, ζ)`. -/
theorem dP_g_null_kernel (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) (hT : ξ ⬝ᵥ T ≠ 0)
    {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop_g b ξ U = 0)
    (hPW : Pop_g b ξ W = 0) (ζ : Cov m) :
    dP_g b ξ ζ U W
      = -(1 / 2) * (2 * bdot_g b ξ ζ) * (b.jb * ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W)) := by
  obtain ⟨htU, hcU⟩ := Ucirc_g_transverse b hm hT hU hPU
  obtain ⟨htW, hcW⟩ := Ucirc_g_transverse b hm hT hW hPW
  have hG := b.inv_symM
  have hUc : IsSymmM (Ucirc_g T ξ U) := Ucirc_g_isSymm hU
  have kerU : PcoreI b.inv ξ (Ucirc_g T ξ U) (symI ζ (Vg_g T ξ W)) = 0 :=
    PcoreI_eq_zero_of_Pop_g b (by rw [Pop_g_Ucirc, hPU]) (symI_symM _ _)
  have kerW : PcoreI b.inv ξ W (symI ζ (Vg_g T ξ U)) = 0 :=
    PcoreI_eq_zero_of_Pop_g b hPW (symI_symM _ _)
  have g1 : dPcoreI b.inv ξ ζ (symI ξ (Vg_g T ξ U)) W = 0 := by
    have h := dPcoreI_gauge ξ ζ (Vg_g T ξ U) hG hW
    rwa [PcoreI_symm ξ hG, kerW, add_zero] at h
  have g2 : dPcoreI b.inv ξ ζ (Ucirc_g T ξ U) (symI ξ (Vg_g T ξ W)) = 0 := by
    have h := dPcoreI_gauge ξ ζ (Vg_g T ξ W) hG hUc
    rwa [PcoreI_symm ξ hG, kerU, add_zero, dPcoreI_symm ξ ζ hG] at h
  have hcU' : contrI b.inv (Ucirc_g T ξ U) ξ = 0 := hcU
  have hcW' : contrI b.inv (Ucirc_g T ξ W) ξ = 0 := hcW
  have htU' : trbI b.inv (Ucirc_g T ξ U) = 0 := htU
  have htW' : trbI b.inv (Ucirc_g T ξ W) = 0 := htW
  have key : dPcoreI b.inv ξ ζ (Ucirc_g T ξ U) (Ucirc_g T ξ W)
      = -bdotI b.inv ξ ζ * ipbI b.inv (Ucirc_g T ξ U) (Ucirc_g T ξ W) := by
    simp only [dPcoreI, hcU', hcW', htU', htW', bdotI_zero_left, bdotI_zero_right]; ring
  have step1 : dPcoreI b.inv ξ ζ U W = dPcoreI b.inv ξ ζ (Ucirc_g T ξ U) W := by
    conv_lhs => rw [Ucirc_g_decomp (T := T) (ξ := ξ) U]
    rw [← symI_eq_sym, dPcoreI_add_left, g1, add_zero]
  have step2 : dPcoreI b.inv ξ ζ (Ucirc_g T ξ U) W
      = dPcoreI b.inv ξ ζ (Ucirc_g T ξ U) (Ucirc_g T ξ W) := by
    conv_lhs => rw [Ucirc_g_decomp (T := T) (ξ := ξ) W]
    rw [← symI_eq_sym, dPcoreI_add_right, g2, add_zero]
  rw [dP_g, dPformI, step1, step2, key, bdot_g, ipb_g]; ring

end M5

/-! ### Independence of the screen inner product from the transversal -/

section screen

variable {ξ : Cov m}

/-- **The screen inner product does not depend on the transversal**: on `ker P_b(ξ)`,
`⟨U°_T, W°_T⟩_b = ⟨U°_{T'}, W°_{T'}⟩_b` whenever `ξ(T) ≠ 0 ≠ ξ(T')`. -/
theorem screen_ip_indep (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {T T' : Cov m}
    (hT : ξ ⬝ᵥ T ≠ 0) (hT' : ξ ⬝ᵥ T' ≠ 0) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W)
    (hPU : Pop_g b ξ U = 0) (hPW : Pop_g b ξ W = 0) :
    ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W) = ipb_g b (Ucirc_g T' ξ U) (Ucirc_g T' ξ W) := by
  have hcW : contrI b.inv (Ucirc_g T ξ W) ξ = 0 := (Ucirc_g_transverse b hm hT hW hPW).2
  have hcU : contrI b.inv (Ucirc_g T' ξ U) ξ = 0 := (Ucirc_g_transverse b hm hT' hU hPU).2
  have dU : Ucirc_g T ξ U = Ucirc_g T' ξ U + symI ξ (Vg_g T' ξ U - Vg_g T ξ U) := by
    simp only [Ucirc_g, ← symI_eq_sym, symI_sub_right]; abel
  have dW : Ucirc_g T ξ W = Ucirc_g T' ξ W + symI ξ (Vg_g T' ξ W - Vg_g T ξ W) := by
    simp only [Ucirc_g, ← symI_eq_sym, symI_sub_right]; abel
  rw [ipb_g, ipb_g]
  conv_lhs => rw [dU]
  rw [ipbI_add_left, ipbI_symI_left _ _ (Ucirc_g_isSymm hW), hcW, bdotI_zero_right, mul_zero,
    add_zero, dW, ipbI_add_right, ipbI_symI_right _ _ b.inv_symM (Ucirc_g_isSymm hU), hcU,
    bdotI_zero_right, mul_zero, add_zero]

end screen

/-! ### Frame reduction to Minkowski -/

section frame

variable (b : LorentzMetric m)

lemma dotProduct_bmat_mulVec (x y : Cov m) : x ⬝ᵥ ((bmat : Mat m) *ᵥ y) = bdot x y := by
  unfold bdot
  simp only [dotProduct, mulVec, bmat, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_univ, ite_true]
  exact sum_congr rfl fun a _ => by ring

lemma frame_transpose_inv_mulVec (x : Cov m) : b.frameᵀ *ᵥ (b.frame⁻¹ᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ b.isUnit_frame, transpose_one,
    one_mulVec]

lemma frame_inv_transpose_mulVec (x : Cov m) : b.frame⁻¹ᵀ *ᵥ (b.frameᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ b.isUnit_frame, transpose_one,
    one_mulVec]

/-- In the orthonormal frame of `b`, `b⁻¹` is the Minkowski pairing. -/
lemma bdot_g_frame (x y : Cov m) :
    bdot_g b x y = bdot (b.frame⁻¹ᵀ *ᵥ x) (b.frame⁻¹ᵀ *ᵥ y) := by
  have h := bdot_g_pullback b b.det_frame_inv_ne_zero x y
  rw [pullback_frame_inv, bdot_g_minkowski] at h
  exact h.symm

lemma qb_g_frame (x : Cov m) : qb_g b x = qb (b.frame⁻¹ᵀ *ᵥ x) := bdot_g_frame b x x

lemma ipb_g_frame (U W : Mat m) :
    ipb_g b U W = ipb (b.frame⁻¹ᵀ * U * b.frame⁻¹) (b.frame⁻¹ᵀ * W * b.frame⁻¹) := by
  have h := ipb_g_pullback b b.det_frame_inv_ne_zero U W
  rw [pullback_frame_inv, ipb_g_minkowski] at h
  exact h.symm

/-- Timelike vectors in the orthonormal frame of `b`. -/
lemma isTimelike_iff_frame (T : Cov m) : IsTimelike b T ↔ qb (b.frame *ᵥ T) < 0 := by
  rw [IsTimelike, b.mat_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, dotProduct_bmat_mulVec, qb]

lemma pairing_frame (ξ T : Cov m) : ξ ⬝ᵥ T = (b.frame⁻¹ᵀ *ᵥ ξ) ⬝ᵥ (b.frame *ᵥ T) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, frame_transpose_inv_mulVec]

/-- **A nonzero Minkowski-null covector pairs nontrivially with every timelike vector**
(reverse Cauchy–Schwarz). -/
lemma minkowski_pairing_ne_zero {x T : Cov m} (hq : qb x = 0) (hx : x ≠ 0) (hT : qb T < 0) :
    x ⬝ᵥ T ≠ 0 := by
  have h0 := time_ne_zero_of_null hq hx
  intro hxT
  have hsplit : ∀ f : Fin m → ℝ, ∑ i, f i = f 0 + ∑ i ∈ univ.erase 0, f i :=
    fun f => (add_sum_erase _ _ (mem_univ 0)).symm
  rw [qb_eq_sum_sq, hsplit] at hq hT
  rw [dotProduct, hsplit] at hxT
  have hCS := sum_mul_sq_le_sq_mul_sq (univ.erase (0 : Fin m)) x T
  set A := ∑ i ∈ univ.erase 0, x i ^ 2
  set B := ∑ i ∈ univ.erase 0, T i ^ 2
  set C := ∑ i ∈ univ.erase 0, x i * T i
  have hA : A = x 0 ^ 2 := by linarith
  have hB : B < T 0 ^ 2 := by linarith
  have hC : C = -(x 0 * T 0) := by linarith
  have hx0 : 0 < x 0 ^ 2 := by positivity
  rw [hC, hA] at hCS
  have := mul_lt_mul_of_pos_left hB hx0
  nlinarith

/-- **A nonzero `b`-null covector pairs nontrivially with every `b`-timelike vector.** -/
theorem pairing_ne_zero_of_null_timelike {ξ T : Cov m} (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0)
    (hT : IsTimelike b T) : ξ ⬝ᵥ T ≠ 0 := by
  rw [pairing_frame b]
  refine minkowski_pairing_ne_zero (by rwa [← qb_g_frame]) ?_ ((isTimelike_iff_frame b T).mp hT)
  intro h
  apply hξ
  rw [← frame_transpose_inv_mulVec b ξ, h, mulVec_zero]

/-- The frame time vector `T₀ = F⁻¹ e₀` of `b`. -/
def frameTime : Cov m := b.frame⁻¹ *ᵥ Pi.single 0 1

lemma frame_mulVec_frameTime : b.frame *ᵥ frameTime b = Pi.single 0 1 := by
  rw [frameTime, mulVec_mulVec, mul_nonsing_inv _ b.isUnit_frame, one_mulVec]

lemma inv_inv_frame_mulVec_frameTime : b.frame⁻¹⁻¹ *ᵥ frameTime b = Pi.single 0 1 := by
  rw [nonsing_inv_nonsing_inv _ b.isUnit_frame, frame_mulVec_frameTime]

theorem isTimelike_frameTime : IsTimelike b (frameTime b) := by
  rw [isTimelike_iff_frame, frame_mulVec_frameTime, qb, bdot]
  simp [η, Pi.single_apply]

lemma dotProduct_frameTime (ξ : Cov m) : ξ ⬝ᵥ frameTime b = (b.frame⁻¹ᵀ *ᵥ ξ) 0 := by
  rw [pairing_frame, frame_mulVec_frameTime, dotProduct_single, mul_one]

end frame

/-! ### Congruence covariance of the screen representative -/

section cov

variable {M : Mat m} (hM : IsUnit M.det)
include hM

lemma Vg_g_cov (T ξ : Cov m) (U : Mat m) :
    Vg_g (M⁻¹ *ᵥ T) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) = Mᵀ *ᵥ Vg_g T ξ U := by
  have hMM : M *ᵥ (M⁻¹ *ᵥ T) = T := by rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have h1 : (Mᵀ *ᵥ ξ) ⬝ᵥ (M⁻¹ *ᵥ T) = ξ ⬝ᵥ T := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hMM]
  have h2 : (M⁻¹ *ᵥ T) ᵥ* (Mᵀ * U * M) = Mᵀ *ᵥ (T ᵥ* U) := by
    rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, hMM, mulVec_transpose]
  have h3 : (M⁻¹ *ᵥ T) ⬝ᵥ ((Mᵀ * U * M) *ᵥ (M⁻¹ *ᵥ T)) = T ⬝ᵥ (U *ᵥ T) := by
    rw [← mulVec_mulVec, hMM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hMM]
  rw [Vg_g, Vg_g, h1, h2, h3, mulVec_sub, mulVec_smul, mulVec_smul]

/-- **Covariance of the screen representative**: `(M⁻¹T, Mᵀξ, MᵀUM) ↦ Mᵀ U°_T M`. -/
lemma Ucirc_g_cov (T ξ : Cov m) (U : Mat m) :
    Ucirc_g (M⁻¹ *ᵥ T) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) = Mᵀ * Ucirc_g T ξ U * M := by
  rw [Ucirc_g, Ucirc_g, Vg_g_cov hM, ← symI_eq_sym, ← symI_eq_sym, Matrix.mul_sub,
    Matrix.sub_mul, symI_cov]

/-- Gauge tensors correspond under congruence. -/
lemma gauge_iff_cov (ξ : Cov m) (U : Mat m) :
    (∃ v, U = sym ξ v) ↔ ∃ v, Mᵀ * U * M = sym (Mᵀ *ᵥ ξ) v := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨Mᵀ *ᵥ v, by rw [← symI_eq_sym, symI_cov]; rfl⟩
  · rintro ⟨v, hv⟩
    have hinv : M⁻¹ᵀ *ᵥ (Mᵀ *ᵥ ξ) = ξ := by
      rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ hM, transpose_one, one_mulVec]
    refine ⟨M⁻¹ᵀ *ᵥ v, ?_⟩
    have h : M⁻¹ᵀ * (Mᵀ * U * M) * M⁻¹ = M⁻¹ᵀ * sym (Mᵀ *ᵥ ξ) v * M⁻¹ := by rw [hv]
    rw [← symI_eq_sym, symI_cov, hinv] at h
    rw [← symI_eq_sym, ← h, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.one_mul]

end cov

lemma Ucirc_g_single (ξ : Cov m) (U : Mat m) : Ucirc_g (Pi.single 0 1) ξ U = Ucirc ξ U := by
  have h2 : Pi.single 0 1 ᵥ* U = fun c => U 0 c := by
    funext c; simp [vecMul, dotProduct, Pi.single_apply]
  have h3 : Pi.single 0 1 ⬝ᵥ (U *ᵥ Pi.single 0 1) = U 0 0 := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [Ucirc_g, Ucirc, Vg_g, dotProduct_single, mul_one, h2, h3]
  congr 2
  funext c
  simp only [Vg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Positivity of the screen norm -/

section positivity

variable (b : LorentzMetric m) {ξ : Cov m}

/-- At the frame time vector, the screen inner product is the Minkowski one in frame components. -/
lemma screen_ip_frameTime (U W : Mat m) :
    ipb_g b (Ucirc_g (frameTime b) ξ U) (Ucirc_g (frameTime b) ξ W)
      = ipb (Ucirc (b.frame⁻¹ᵀ *ᵥ ξ) (b.frame⁻¹ᵀ * U * b.frame⁻¹))
          (Ucirc (b.frame⁻¹ᵀ *ᵥ ξ) (b.frame⁻¹ᵀ * W * b.frame⁻¹)) := by
  have hN : IsUnit b.frame⁻¹.det := isUnit_iff_ne_zero.mpr b.det_frame_inv_ne_zero
  rw [ipb_g_frame, ← Ucirc_g_cov hN, ← Ucirc_g_cov hN, inv_inv_frame_mulVec_frameTime,
    Ucirc_g_single, Ucirc_g_single]

/-- Positivity of the screen norm at the frame time vector, for every symmetric `U`. -/
theorem screen_norm_frameTime_nonneg (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) {U : Mat m}
    (hU : IsSymmM U) : 0 ≤ ipb_g b (Ucirc_g (frameTime b) ξ U) (Ucirc_g (frameTime b) ξ U) := by
  have h0 : (b.frame⁻¹ᵀ *ᵥ ξ) 0 ≠ 0 := by
    rw [← dotProduct_frameTime]
    exact pairing_ne_zero_of_null_timelike b hq hξ (isTimelike_frameTime b)
  rw [screen_ip_frameTime]
  exact ipb_Ucirc_nonneg h0 (isSymmM_congr hU _)

/-- At the frame time vector the screen norm vanishes exactly on the gauge space. -/
theorem screen_norm_frameTime_eq_zero_iff (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) {U : Mat m}
    (hU : IsSymmM U) :
    ipb_g b (Ucirc_g (frameTime b) ξ U) (Ucirc_g (frameTime b) ξ U) = 0 ↔ ∃ v, U = sym ξ v := by
  have h0 : (b.frame⁻¹ᵀ *ᵥ ξ) 0 ≠ 0 := by
    rw [← dotProduct_frameTime]
    exact pairing_ne_zero_of_null_timelike b hq hξ (isTimelike_frameTime b)
  have hN : IsUnit b.frame⁻¹.det := isUnit_iff_ne_zero.mpr b.det_frame_inv_ne_zero
  rw [screen_ip_frameTime, ipb_Ucirc_eq_zero_iff h0 (isSymmM_congr hU _)]
  exact (gauge_iff_cov hN ξ U).symm

/-- **Positivity of the transverse screen norm** on `ker P_b(ξ)` at a nonzero null `ξ`, for every
transversal `T`. -/
theorem screen_norm_nonneg (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) {T : Cov m}
    (hT : ξ ⬝ᵥ T ≠ 0) {U : Mat m} (hU : IsSymmM U) (hP : Pop_g b ξ U = 0) :
    0 ≤ ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ U) := by
  rw [screen_ip_indep b hm hT (pairing_ne_zero_of_null_timelike b hq hξ (isTimelike_frameTime b))
    hU hU hP hP]
  exact screen_norm_frameTime_nonneg b hq hξ hU

/-- **The screen norm vanishes exactly on `𝒢_ξ`** (on `ker P_b(ξ)`, nonzero null `ξ`, any `T`). -/
theorem screen_norm_eq_zero_iff (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) {T : Cov m}
    (hT : ξ ⬝ᵥ T ≠ 0) {U : Mat m} (hU : IsSymmM U) (hP : Pop_g b ξ U = 0) :
    ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ U) = 0 ↔ ∃ v, U = sym ξ v := by
  rw [screen_ip_indep b hm hT (pairing_ne_zero_of_null_timelike b hq hξ (isTimelike_frameTime b))
    hU hU hP hP]
  exact screen_norm_frameTime_eq_zero_iff b hq hξ hU

/-- Timelike-vector independence of the screen inner product, in the form used by the paper. -/
theorem screen_ip_indep_timelike (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0)
    {T T' : Cov m} (hT : IsTimelike b T) (hT' : IsTimelike b T') {U W : Mat m}
    (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop_g b ξ U = 0) (hPW : Pop_g b ξ W = 0) :
    ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W) = ipb_g b (Ucirc_g T' ξ U) (Ucirc_g T' ξ W) :=
  screen_ip_indep b hm (pairing_ne_zero_of_null_timelike b hq hξ hT)
    (pairing_ne_zero_of_null_timelike b hq hξ hT') hU hW hPU hPW

end positivity

/-! ### Null triangles and the projected Ricci identity -/

section triangles

variable (b : LorentzMetric m)

/-- **Null-triangle collinearity for every constant Lorentzian `b`.** -/
theorem null_triangle_collinear_g {ξ₁ ξ₂ ξ₃ : Cov m} (h₁ : qb_g b ξ₁ = 0) (h₂ : qb_g b ξ₂ = 0)
    (h₃ : qb_g b ξ₃ = 0) (hs : ξ₁ + ξ₂ + ξ₃ = 0) :
    ∃ l : Cov m, qb_g b l = 0 ∧ ∃ c₁ c₂ c₃ : ℝ, ξ₁ = c₁ • l ∧ ξ₂ = c₂ • l ∧ ξ₃ = c₃ • l := by
  rw [qb_g_frame] at h₁ h₂ h₃
  have hs' : b.frame⁻¹ᵀ *ᵥ ξ₁ + b.frame⁻¹ᵀ *ᵥ ξ₂ + b.frame⁻¹ᵀ *ᵥ ξ₃ = 0 := by
    rw [← mulVec_add, ← mulVec_add, hs, mulVec_zero]
  obtain ⟨l, hl, c₁, c₂, c₃, e₁, e₂, e₃⟩ := null_triangle_collinear h₁ h₂ h₃ hs'
  refine ⟨b.frameᵀ *ᵥ l, by rw [qb_g_frame, frame_inv_transpose_mulVec]; exact hl,
    c₁, c₂, c₃, ?_, ?_, ?_⟩ <;>
  · rw [← mulVec_smul]
    first
      | rw [← e₁, frame_transpose_inv_mulVec]
      | rw [← e₂, frame_transpose_inv_mulVec]
      | rw [← e₃, frame_transpose_inv_mulVec]

variable {ξ : Cov m}

/-- **Universal projected Ricci identity**: for every linear map `R` killing the gauge space
`𝒢_ξ`, `2 R(Ric'_b(ξ) U) = q_b(ξ) R(U)`. -/
theorem projected_ricci_g (Rp : Mat m →ₗ[ℝ] Mat m) (hRp : ∀ v, Rp (sym ξ v) = 0) (U : Mat m) :
    (2 : ℝ) • Rp (Ric_g b ξ U) = qb_g b ξ • Rp U := by
  rw [← map_smul, Ric_g, two_RicI, map_sub, map_smul, symI_eq_sym, hRp, sub_zero]; rfl

/-- The Euclidean normal-equation projection `R_ξ` as a linear map. -/
def RprojL (ξ : Cov m) : Mat m →ₗ[ℝ] Mat m where
  toFun := Rproj ξ
  map_add' U W := Rproj_add U W
  map_smul' r U := Rproj_smul r U

/-- The projected Ricci identity for every `b` with the metric-free Euclidean projection. -/
theorem projected_ricci_euclid_g (hξ : ξ ≠ 0) (U : Mat m) :
    (2 : ℝ) • Rproj ξ (Ric_g b ξ U) = qb_g b ξ • Rproj ξ U :=
  projected_ricci_g (ξ := ξ) b (RprojL ξ) (fun v => Rproj_gauge hξ v) U

/-- `X ↦ trRev⁻¹_b(X♭♭)` as a linear map. -/
def trRevInvLowerL : Mat m →ₗ[ℝ] Mat m where
  toFun X := trRevInv_g b (lower_g b X)
  map_add' X Y := by
    ext a c
    simp only [trRevInv_g, trRevInvI, lower_g, lowerI, Matrix.mul_add, Matrix.add_mul, trbI_add,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' r X := by
    ext a c
    simp only [trRevInv_g, trRevInvI, lower_g, lowerI, Matrix.mul_smul, Matrix.smul_mul,
      trbI_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The division-free linear map sending `P_b(ξ) U` to `q_b(ξ) R(U)`. -/
def QL_g (Rp : Mat m →ₗ[ℝ] Mat m) : Mat m →ₗ[ℝ] Mat m :=
  (-2 * b.jb⁻¹) • (Rp ∘ₗ trRevInvLowerL b)

/-- `q_b(ξ) R(U)` is an explicit linear function of `P_b(ξ) U` (no division by `q_b(ξ)`). -/
theorem q_R_eq_QL_Pop_g (hm : (m : ℝ) ≠ 2) (Rp : Mat m →ₗ[ℝ] Mat m)
    (hRp : ∀ v, Rp (sym ξ v) = 0) (U : Mat m) :
    qb_g b ξ • Rp U = QL_g b Rp (Pop_g b ξ U) := by
  rw [← projected_ricci_g b Rp hRp U, (hessian_eq_neg_raise_trRev_ricci_g b ξ U).2 hm, map_smul,
    smul_smul]
  simp only [QL_g, LinearMap.smul_apply, LinearMap.comp_apply, trRevInvLowerL, LinearMap.coe_mk,
    AddHom.coe_mk]
  congr 1; ring

/-- **No-division transfer for every `b`**: `P_b(ξ) U_i → 0 ⟹ q_b(ξ) R(U_i) → 0`. -/
theorem tendsto_q_R_of_tendsto_Pop_g (hm : (m : ℝ) ≠ 2) (Rp : Mat m →ₗ[ℝ] Mat m)
    (hRp : ∀ v, Rp (sym ξ v) = 0) {ι : Type*} {l : Filter ι} {U : ι → Mat m}
    (hP : Tendsto (fun i => Pop_g b ξ (U i)) l (𝓝 0)) :
    Tendsto (fun i => qb_g b ξ • Rp (U i)) l (𝓝 0) := by
  have hc : Continuous (QL_g b Rp) := LinearMap.continuous_of_finiteDimensional _
  have := (hc.tendsto 0).comp hP
  simp only [map_zero] at this
  refine this.congr fun i => ?_
  simp only [Function.comp]; rw [q_R_eq_QL_Pop_g b hm Rp hRp]

end triangles

end VacuumTransport

end
