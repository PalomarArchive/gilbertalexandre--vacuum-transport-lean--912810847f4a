module

public import VacuumTransport.GeneralLorentzian.Metric

/-!
# The Hessian symbol of an arbitrary constant Lorentzian metric

Contractions, forms and operators of Section 2 of the paper for a `LorentzMetric` `b`, as the
general-metric layer evaluated at `G = b⁻¹` and `j = j_b`:

* `bdot_g b x y = Σ b⁻¹_ac x_a y_c`, `qb_g`, `contr_g`, `trb_g`, `ipb_g`;
* `Chr_g`, `ggDensity_g` (with the factor `j_b`), `Bform_g`, `Pform_g`, `Pop_g`, `dP_g`;
* `Ric_g`, `trRev_g`, `trRevInv_g`, `raise_g`, `lower_g`.

Main results: Minkowski compatibility (`*_minkowski`), exact `GL(m)` covariance
(`ggDensity_g_pullback`, `Pform_g_pullback`, `Pop_g_pullback`), the `ΓΓ` polarization, the
trace-reversed Ricci form of the Hessian and the off-cone kernel for every `b`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

section Defs

variable (b : LorentzMetric m)

/-- `b⁻¹(x, y) = Σ_{a,c} b⁻¹_ac x_a y_c`. -/
def bdot_g (x y : Cov m) : ℝ := bdotI b.inv x y
/-- `q_b(ξ) = b⁻¹(ξ, ξ)`. -/
def qb_g (x : Cov m) : ℝ := qbI b.inv x
/-- `U_x = U(x♯, ·)`, `(U_x)_c = Σ_{a,d} b⁻¹_ad x_a U_dc`. -/
def contr_g (U : Mat m) (x : Cov m) : Cov m := contrI b.inv U x
/-- `tr_b U = Σ_{a,c} b⁻¹_ac U_ac`. -/
def trb_g (U : Mat m) : ℝ := trbI b.inv U
/-- `⟨U, W⟩_b = Σ b⁻¹_{a₁c₁} b⁻¹_{a₂c₂} U_{a₁a₂} W_{c₁c₂}`. -/
def ipb_g (U W : Mat m) : ℝ := ipbI b.inv U W
/-- The frozen Christoffel symbol `Γ^c_{ad} = ½ b^{ce}(ξ_a U_ed + ξ_d U_ea − ξ_e U_ad)`. -/
def Chr_g (ξ : Cov m) (U : Mat m) (c a d : Fin m) : ℝ := ChrI b.inv ξ U c a d
/-- The first-derivative Einstein density `j_b b^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd})`. -/
def ggDensity_g (ξ : Cov m) (U : Mat m) : ℝ := ggDensityI b.inv b.jb ξ U
/-- The two-covector Hessian form `C^{αβ}_{AB}(b) ξ_α ζ_β U_A W_B`. -/
def Bform_g (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m) : ℝ := BformI b.inv b.jb ξ U ζ W
/-- The Hessian symbol `P_b(ξ)(U, W)` of Lemma P, including `j_b`. -/
def Pform_g (ξ : Cov m) (U W : Mat m) : ℝ := PformI b.inv b.jb ξ U W
/-- The Hessian operator `P_b(ξ) U`, with `frob W (Pop_g b ξ U) = Pform_g b ξ U W`. -/
def Pop_g (ξ : Cov m) (U : Mat m) : Mat m := PopI b.inv b.jb ξ U
/-- The `ξ`-derivative `(ζ·∂_ξ P_b)(ξ)(U, W)`. -/
def dP_g (ξ ζ : Cov m) (U W : Mat m) : ℝ := dPformI b.inv b.jb ξ ζ U W
/-- The linearized Ricci symbol `Ric'_b(ξ) U`. -/
def Ric_g (ξ : Cov m) (U : Mat m) : Mat m := RicI b.inv ξ U
/-- Trace reversal `X ↦ X − ½ (tr_b X) b`. -/
def trRev_g (X : Mat m) : Mat m := trRevI b.mat b.inv X
/-- Inverse trace reversal `X ↦ X − (tr_b X)/(m − 2) · b`. -/
def trRevInv_g (X : Mat m) : Mat m := trRevInvI b.mat b.inv X
/-- Raising both indices `X ↦ b⁻¹ X b⁻¹`. -/
def raise_g (X : Mat m) : Mat m := raiseI b.inv X
/-- Lowering both indices `X ↦ b X b`. -/
def lower_g (X : Mat m) : Mat m := lowerI b.mat X

end Defs

/-! ### Compatibility with the Minkowski layer -/

section Minkowski

variable (x y ξ ζ : Cov m) (U W : Mat m)

lemma bdotI_bmat : bdotI (bmat : Mat m) x y = bdot x y := by
  simp [bdotI, bdot, bmat, ite_mul, Finset.sum_ite_eq]

lemma contrI_bmat : contrI (bmat : Mat m) U x = contr U x := by
  funext c; simp [contrI, contr, bmat, ite_mul, Finset.sum_ite_eq]

lemma trbI_bmat : trbI (bmat : Mat m) U = trb U := by
  simp [trbI, trb, bmat, ite_mul, Finset.sum_ite_eq]

lemma ipbI_bmat : ipbI (bmat : Mat m) U W = ipb U W := by
  simp only [ipbI, ipb, bmat, of_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    mem_univ, ite_true]

lemma symI_eq_sym : symI x y = sym x y := rfl
lemma frobI_eq_frob : frobI U W = frob U W := rfl

lemma bdot_g_minkowski : bdot_g minkowskiMetric x y = bdot x y := bdotI_bmat x y
lemma qb_g_minkowski : qb_g minkowskiMetric x = qb x := bdotI_bmat x x
lemma contr_g_minkowski : contr_g minkowskiMetric U x = contr U x := contrI_bmat x U
lemma trb_g_minkowski : trb_g minkowskiMetric U = trb U := trbI_bmat U
lemma ipb_g_minkowski : ipb_g minkowskiMetric U W = ipb U W := ipbI_bmat U W

lemma PcoreI_bmat : PcoreI (bmat : Mat m) ξ U W = Pform ξ U W := by
  simp only [PcoreI, Pform, qbI, bdotI_bmat, contrI_bmat, trbI_bmat, ipbI_bmat, qb]

lemma dPcoreI_bmat : dPcoreI (bmat : Mat m) ξ ζ U W = dP ξ ζ U W := by
  simp only [dPcoreI, dP, bdotI_bmat, contrI_bmat, trbI_bmat, ipbI_bmat]

lemma Pform_g_minkowski : Pform_g minkowskiMetric ξ U W = Pform ξ U W := by
  rw [Pform_g, PformI, jb_minkowski, one_mul]; exact PcoreI_bmat ξ U W

lemma dP_g_minkowski : dP_g minkowskiMetric ξ ζ U W = dP ξ ζ U W := by
  rw [dP_g, dPformI, jb_minkowski, one_mul]; exact dPcoreI_bmat ξ ζ U W

lemma Pop_g_minkowski : Pop_g minkowskiMetric ξ U = Pop ξ U := by
  ext d c
  simp only [Pop_g, PopI, jb_minkowski, minkowskiMetric_inv, qbI, Pop, bmat_eq_diagonal, mulVec_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, Matrix.diagonal_apply, of_apply]
  rw [← bmat_eq_diagonal]
  simp only [bdotI_bmat, contrI_bmat, trbI_bmat, qb]
  split_ifs with h
  · subst h; ring
  · ring

lemma Ric_g_minkowski : Ric_g minkowskiMetric ξ U = Ric ξ U := by
  ext a c
  simp only [Ric_g, RicI, minkowskiMetric_inv, qbI, bdotI_bmat, contrI_bmat, trbI_bmat, Ric,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, of_apply,
    qb]
  ring

lemma ChrI_bmat (c a d : Fin m) : ChrI (bmat : Mat m) ξ U c a d = Chr ξ U c a d := by
  simp only [ChrI, Chr, bmat, of_apply, ite_mul, zero_mul, ← Finset.sum_div, Finset.sum_ite_eq,
    mem_univ, ite_true]

lemma ggDensity_g_minkowski : ggDensity_g minkowskiMetric ξ U = ggDensity ξ U := by
  simp only [ggDensity_g, ggDensityI, jb_minkowski, minkowskiMetric_inv, one_mul, ChrI_bmat,
    ggDensity]
  simp [bmat, ite_mul, Finset.sum_ite_eq]

end Minkowski

/-! ### Exact `GL(m)` congruence covariance -/

section Pullback

variable (b : LorentzMetric m) {M : Mat m} (hM : M.det ≠ 0)

lemma isSymmM_congr {U : Mat m} (hU : IsSymmM U) (M : Mat m) : IsSymmM (Mᵀ * U * M) := by
  intro a c
  have h : (Mᵀ * U * M)ᵀ = Mᵀ * U * M := by
    rw [transpose_mul, transpose_mul, transpose_transpose, (show Uᵀ = U from (SymM.transpose_eq hU)),
      Matrix.mul_assoc]
  simpa [Matrix.transpose_apply] using congrFun (congrFun h c) a

include hM

lemma pullback_inv' : (b.pullback M hM).inv = M⁻¹ * b.inv * Mᵀ⁻¹ := b.pullback_inv M hM

lemma bdot_g_pullback (x y : Cov m) :
    bdot_g (b.pullback M hM) (Mᵀ *ᵥ x) (Mᵀ *ᵥ y) = bdot_g b x y := by
  rw [bdot_g, bdot_g, pullback_inv']; exact bdotI_cov (isUnit_iff_ne_zero.mpr hM) x y

lemma qb_g_pullback (x : Cov m) : qb_g (b.pullback M hM) (Mᵀ *ᵥ x) = qb_g b x :=
  bdot_g_pullback b hM x x

lemma contr_g_pullback (U : Mat m) (x : Cov m) :
    contr_g (b.pullback M hM) (Mᵀ * U * M) (Mᵀ *ᵥ x) = Mᵀ *ᵥ contr_g b U x := by
  rw [contr_g, contr_g, pullback_inv']; exact contrI_cov (isUnit_iff_ne_zero.mpr hM) U x

lemma trb_g_pullback (U : Mat m) : trb_g (b.pullback M hM) (Mᵀ * U * M) = trb_g b U := by
  rw [trb_g, trb_g, pullback_inv']; exact trbI_cov (isUnit_iff_ne_zero.mpr hM) U

lemma ipb_g_pullback (U W : Mat m) :
    ipb_g (b.pullback M hM) (Mᵀ * U * M) (Mᵀ * W * M) = ipb_g b U W := by
  rw [ipb_g, ipb_g, pullback_inv']; exact ipbI_cov (isUnit_iff_ne_zero.mpr hM) U W

/-- **Covariance of the Hessian symbol**:
`P_{Mᵀ b M}(Mᵀ ξ)(Mᵀ U M, Mᵀ W M) = |det M| P_b(ξ)(U, W)`. -/
theorem Pform_g_pullback (ξ : Cov m) (U W : Mat m) :
    Pform_g (b.pullback M hM) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) (Mᵀ * W * M) = |M.det| * Pform_g b ξ U W := by
  rw [Pform_g, Pform_g, PformI, PformI, pullback_inv', b.pullback_jb M hM,
    PcoreI_cov (isUnit_iff_ne_zero.mpr hM)]
  ring

theorem Bform_g_pullback (ξ ζ : Cov m) (U W : Mat m) :
    Bform_g (b.pullback M hM) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) (Mᵀ *ᵥ ζ) (Mᵀ * W * M)
      = |M.det| * Bform_g b ξ U ζ W := by
  rw [Bform_g, Bform_g, BformI, BformI, pullback_inv', b.pullback_jb M hM,
    BcoreI_cov (isUnit_iff_ne_zero.mpr hM)]
  ring

theorem dP_g_pullback (ξ ζ : Cov m) (U W : Mat m) :
    dP_g (b.pullback M hM) (Mᵀ *ᵥ ξ) (Mᵀ *ᵥ ζ) (Mᵀ * U * M) (Mᵀ * W * M)
      = |M.det| * dP_g b ξ ζ U W := by
  rw [dP_g, dP_g, dPformI, dPformI, pullback_inv', b.pullback_jb M hM,
    dPcoreI_cov (isUnit_iff_ne_zero.mpr hM)]
  ring

/-- **Covariance of the Hessian operator**:
`P_{Mᵀ b M}(Mᵀ ξ)(Mᵀ U M) = |det M| · M⁻¹ P_b(ξ)U M⁻ᵀ`. -/
theorem Pop_g_pullback (ξ : Cov m) (U : Mat m) :
    Pop_g (b.pullback M hM) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) = |M.det| • (M⁻¹ * Pop_g b ξ U * Mᵀ⁻¹) := by
  have hj : ∀ (c j : ℝ) (G : Mat m) (ξ : Cov m) (U : Mat m),
      PopI G (j * c) ξ U = c • PopI G j ξ U := by
    intro c j G ξ U; rw [PopI, PopI, smul_smul, mul_comm]
  rw [Pop_g, Pop_g, pullback_inv', b.pullback_jb M hM, hj,
    PopI_cov (isUnit_iff_ne_zero.mpr hM)]

/-- **Covariance of the `ΓΓ` density**:
`ggDensity_{Mᵀ b M}(Mᵀ ξ, Mᵀ U M) = |det M| ggDensity_b(ξ, U)` (symmetric `U`). -/
theorem ggDensity_g_pullback (ξ : Cov m) {U : Mat m} (hU : IsSymmM U) :
    ggDensity_g (b.pullback M hM) (Mᵀ *ᵥ ξ) (Mᵀ * U * M) = |M.det| * ggDensity_g b ξ U := by
  rw [ggDensity_g, ggDensity_g,
    ggDensityI_eq_half_PformI _ _ (b.pullback M hM).inv_symM (isSymmM_congr hU M),
    ggDensityI_eq_half_PformI _ _ b.inv_symM hU]
  have := Pform_g_pullback b hM ξ U U
  rw [Pform_g, Pform_g] at this
  rw [this]; ring

end Pullback

/-! ### Lemma P, trace reversal and the off-cone kernel for every `b` -/

section Hessian

variable (b : LorentzMetric m) (ξ : Cov m)

/-- **Lemma P / `(M3)` for an arbitrary constant Lorentzian metric**: polarization of the `ΓΓ`
density, symmetry, the Hessian operator, and gauge invariance. -/
theorem gammaGamma_polarization_g :
    (∀ U : Mat m, IsSymmM U → ggDensity_g b ξ U = Pform_g b ξ U U / 2) ∧
    (∀ U W : Mat m, Pform_g b ξ U W = Pform_g b ξ W U) ∧
    (∀ U W : Mat m, IsSymmM W → frob W (Pop_g b ξ U) = Pform_g b ξ U W) ∧
    (∀ v : Cov m, Pop_g b ξ (sym ξ v) = 0) :=
  ⟨fun _ hU => ggDensityI_eq_half_PformI _ _ b.inv_symM hU,
    fun U W => PformI_symm _ _ b.inv_symM U W,
    fun U _ hW => frobI_PopI _ _ b.inv_symM U hW,
    fun v => PopI_gauge _ _ v b.inv_symM⟩

/-- The two-covector form polarizes the `ΓΓ` density for every `b`. -/
theorem gammaGamma_polarization_two_g {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W)
    (ζ : Cov m) :
    ggPolI b.inv b.jb ξ U ζ W = Bform_g b ξ U ζ W ∧ Bform_g b ξ U ξ W = Pform_g b ξ U W :=
  ⟨ggPolI_eq_BformI _ _ _ b.inv_symM hU hW, BformI_diag _ _ U W⟩

lemma inv_mat_inv (b : LorentzMetric m) : b.inv * b.mat * b.inv = b.inv := by
  rw [b.inv_mul, Matrix.one_mul]

/-- **Hessian = trace-reversed linearized Ricci** for every `b`, with linear recovery for
`m ≠ 2`. -/
theorem hessian_eq_neg_raise_trRev_ricci_g (U : Mat m) :
    Pop_g b ξ U = -b.jb • raise_g b (trRev_g b (Ric_g b ξ U)) ∧
    ((m : ℝ) ≠ 2 → Ric_g b ξ U = -b.jb⁻¹ • trRevInv_g b (lower_g b (Pop_g b ξ U))) :=
  ⟨PopI_eq_neg_raise_trRev_RicI _ _ b.inv_symM (inv_mat_inv b),
    fun hm => RicI_eq_neg_trRevInv_lower_PopI _ _ b.inv_symM b.mul_inv b.inv_mul hm
      b.trbI_inv_mat b.jb_ne_zero⟩

/-- **Off-cone kernel for every `b`** (`m ≠ 2`, `q_b(ξ) ≠ 0`): `ker P_b(ξ) = {ξ ⊙ v}`. -/
theorem kernel_offcone_iff_g (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ ≠ 0) (U : Mat m) :
    Pop_g b ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v :=
  kernel_offcone_iffI _ _ b.inv_symM b.mul_inv b.inv_mul hm b.trbI_inv_mat b.jb_ne_zero hq U

end Hessian

end VacuumTransport

end
