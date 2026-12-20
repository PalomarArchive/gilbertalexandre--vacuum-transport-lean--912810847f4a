module

public import VacuumTransport.GeneralLorentzian.Algebra

/-!
# The `ΓΓ` Hessian symbol for an arbitrary inverse metric (Lemma P, `(M3)`)

For a symmetric inverse metric `G = b⁻¹` and density factor `j` (in the paper `j = j_b`):

* `BformI G j ξ U ζ W` is the two-covector Hessian form `C^{αβ}_{AB} ξ_α ζ_β U_A W_B`, i.e. the
  polarization of the first-derivative Einstein density on the arrays `ξ ⊗ U` and `ζ ⊗ W`;
* `PformI G j ξ U W = BformI G j ξ U ξ W` is the symbol `P_b(ξ)(U, W)` of Lemma P;
* `dPformI G j ξ ζ U W` is its `ξ`-derivative in the direction `ζ`;
* `PopI G j ξ U` is the Hessian operator, `frobI W (PopI G j ξ U) = PformI G j ξ U W`;
* `RicI`, `trRevI`, `trRevInvI` are the linearized Ricci symbol and trace reversal.

`ggPolI_eq_BformI` proves that `BformI` is the polarization of the textbook density
`j g^{ab}(Γ^c_{ad} Γ^d_{bc} − Γ^c_{ab} Γ^d_{cd})` with frozen Christoffel symbols
`∂_α g_cd ↦ ξ_α U_cd`, for every symmetric `G` (not only the Minkowski metric).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

section Symbol

variable {R : Type*} [Field R] [CharZero R] {m : ℕ}

/-- The two-covector Hessian form divided by `j`:
`⟨U_ζ, W_ξ⟩ − ½ b⁻¹(ξ,ζ)⟨U,W⟩ − ½ U(ξ♯,ζ♯) tr W − ½ W(ζ♯,ξ♯) tr U + ½ b⁻¹(ξ,ζ) tr U tr W`. -/
def BcoreI (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  bdotI G (contrI G U ζ) (contrI G W ξ) - bdotI G ξ ζ * ipbI G U W / 2
    - bdotI G ζ (contrI G U ξ) * trbI G W / 2 - bdotI G ξ (contrI G W ζ) * trbI G U / 2
    + bdotI G ξ ζ * trbI G U * trbI G W / 2

/-- The two-covector Hessian form `C^{αβ}_{AB} ξ_α ζ_β U_A W_B = j · BcoreI`. -/
def BformI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  j * BcoreI G ξ U ζ W

/-- `j⁻¹ P_b(ξ)(U, W)`, exactly the displayed formula of Lemma P. -/
def PcoreI (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U W : Matrix (Fin m) (Fin m) R) : R :=
  bdotI G (contrI G U ξ) (contrI G W ξ) - qbI G ξ * ipbI G U W / 2
    - bdotI G ξ (contrI G U ξ) * trbI G W / 2 - bdotI G ξ (contrI G W ξ) * trbI G U / 2
    + qbI G ξ * trbI G U * trbI G W / 2

/-- The Hessian symbol `P_b(ξ)(U, W)` including the density factor `j`. -/
def PformI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ : Fin m → R)
    (U W : Matrix (Fin m) (Fin m) R) : R :=
  j * PcoreI G ξ U W

/-- `j⁻¹ (ζ·∂_ξ P_b)(ξ)(U, W)`. -/
def dPcoreI (G : Matrix (Fin m) (Fin m) R) (ξ ζ : Fin m → R) (U W : Matrix (Fin m) (Fin m) R) :
    R :=
  bdotI G (contrI G U ζ) (contrI G W ξ) + bdotI G (contrI G U ξ) (contrI G W ζ)
    - bdotI G ξ ζ * ipbI G U W
    - (bdotI G ζ (contrI G U ξ) + bdotI G ξ (contrI G U ζ)) * trbI G W / 2
    - (bdotI G ζ (contrI G W ξ) + bdotI G ξ (contrI G W ζ)) * trbI G U / 2
    + bdotI G ξ ζ * trbI G U * trbI G W

/-- The directional `ξ`-derivative `(ζ·∂_ξ P_b)(ξ)(U, W)` including `j`. -/
def dPformI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ ζ : Fin m → R)
    (U W : Matrix (Fin m) (Fin m) R) : R :=
  j * dPcoreI G ξ ζ U W

/-- The Hessian operator `P_b(ξ) U` (a contravariant two-tensor), with
`frobI W (PopI G j ξ U) = PformI G j ξ U W` for symmetric `W`. -/
def PopI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  j • ((1 / 2 : R) • (vecMulVec (G *ᵥ ξ) (G *ᵥ contrI G U ξ)
        + vecMulVec (G *ᵥ contrI G U ξ) (G *ᵥ ξ))
      - (qbI G ξ / 2) • (G * U * G) - (trbI G U / 2) • vecMulVec (G *ᵥ ξ) (G *ᵥ ξ)
      + ((qbI G ξ * trbI G U - bdotI G ξ (contrI G U ξ)) / 2) • G)

/-- The linearized Ricci symbol
`2 Ric'_b(ξ) U = q_b(ξ) U + tr_b U ξ ⊗ ξ − ξ ⊗ U_ξ − U_ξ ⊗ ξ`. -/
def RicI (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  (1 / 2 : R) • (qbI G ξ • U + trbI G U • vecMulVec ξ ξ - vecMulVec ξ (contrI G U ξ)
    - vecMulVec (contrI G U ξ) ξ)

/-- Trace reversal `X ↦ X − ½ (tr_b X) b` for the covariant metric `g` with inverse `G`. -/
def trRevI (g G X : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  X - (trbI G X / 2) • g

/-- The inverse of trace reversal, `X ↦ X − (tr_b X)/(m − 2) · b` (for `m ≠ 2`). -/
def trRevInvI (g G X : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  X - (trbI G X / ((m : R) - 2)) • g

/-- Raising both indices, `X ↦ b⁻¹ X b⁻¹`. -/
def raiseI (G X : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R := G * X * G

/-- Lowering both indices, `X ↦ b X b`. -/
def lowerI (g X : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R := g * X * g

/-- The frozen Christoffel symbol `Γ^c_{ad} = ½ G^{ce}(ξ_a U_ed + ξ_d U_ea − ξ_e U_ad)` after the
substitution `∂_α g_cd ↦ ξ_α U_cd`. -/
def ChrI (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (c a d : Fin m) : R :=
  ∑ e, G c e * (ξ a * U e d + ξ d * U e a - ξ e * U a d) / 2

/-- The first `ΓΓ` contraction `g^{ab} Γ^c_{ad}(ξ,U) Γ^d_{bc}(ζ,W)`. -/
def F1I (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  ∑ a, ∑ b, G a b * ∑ c, ∑ d, ChrI G ξ U c a d * ChrI G ζ W d b c

/-- The second `ΓΓ` contraction `g^{ab} Γ^c_{ab}(ξ,U) Γ^d_{cd}(ζ,W)`. -/
def F2I (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  ∑ a, ∑ b, G a b * (∑ c, ChrI G ξ U c a b * ∑ d, ChrI G ζ W d c d)

/-- The first-derivative Einstein density `j g^{ab}(Γ^c_{ad} Γ^d_{bc} − Γ^c_{ab} Γ^d_{cd})` with
frozen Christoffel symbols. -/
def ggDensityI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ : Fin m → R)
    (U : Matrix (Fin m) (Fin m) R) : R :=
  j * ∑ a, ∑ b, G a b * ((∑ c, ∑ d, ChrI G ξ U c a d * ChrI G ξ U d b c)
    - ∑ c, ChrI G ξ U c a b * ∑ d, ChrI G ξ U d c d)

/-- The polarized density `C(g)(ξ ⊗ U, ζ ⊗ W)`, i.e. `Q(D + D') − Q(D) − Q(D')` for the density
`Q`: both orderings of each `ΓΓ` contraction. -/
def ggPolI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  j * (F1I G ξ U ζ W + F1I G ζ W ξ U - F2I G ξ U ζ W - F2I G ζ W ξ U)

variable {G g : Matrix (Fin m) (Fin m) R} (j : R) (ξ ζ v : Fin m → R)
  {U W : Matrix (Fin m) (Fin m) R}

/-! ### Elementary relations between the forms -/

lemma BcoreI_diag (U W : Matrix (Fin m) (Fin m) R) : BcoreI G ξ U ξ W = PcoreI G ξ U W := by
  unfold BcoreI PcoreI qbI; ring

lemma BformI_diag (U W : Matrix (Fin m) (Fin m) R) : BformI G j ξ U ξ W = PformI G j ξ U W := by
  rw [BformI, PformI, BcoreI_diag]

/-- The paired symmetry `C^{αβ}_{AB} = C^{βα}_{BA}` of the Hessian form. -/
lemma BcoreI_symm (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    BcoreI G ξ U ζ W = BcoreI G ζ W ξ U := by
  unfold BcoreI
  rw [bdotI_comm (contrI G U ζ) _ hG, ipbI_comm hG, bdotI_comm ζ ξ hG]; ring

lemma BformI_symm (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    BformI G j ξ U ζ W = BformI G j ζ W ξ U := by
  rw [BformI, BformI, BcoreI_symm ξ ζ hG]

lemma PcoreI_symm (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    PcoreI G ξ U W = PcoreI G ξ W U := by
  rw [← BcoreI_diag, BcoreI_symm ξ ξ hG, BcoreI_diag]

lemma PformI_symm (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    PformI G j ξ U W = PformI G j ξ W U := by
  rw [PformI, PformI, PcoreI_symm ξ hG]

/-- The `ξ`-derivative of `P_b` is the symmetrization of the two-covector form. -/
lemma dPcoreI_eq_BcoreI (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    dPcoreI G ξ ζ U W = BcoreI G ξ U ζ W + BcoreI G ζ U ξ W := by
  unfold dPcoreI BcoreI; rw [bdotI_comm ζ ξ hG]; ring

lemma dPcoreI_self (U W : Matrix (Fin m) (Fin m) R) : dPcoreI G ξ ξ U W = 2 * PcoreI G ξ U W := by
  unfold dPcoreI PcoreI qbI; ring

/-- `P_b` is quadratic in `ξ`: exact expansion along a line. -/
lemma PcoreI_line (hG : SymM G) (t : R) (U W : Matrix (Fin m) (Fin m) R) :
    PcoreI G (ξ + t • ζ) U W = PcoreI G ξ U W + t * dPcoreI G ξ ζ U W + t ^ 2 * PcoreI G ζ U W := by
  simp only [PcoreI, dPcoreI, qbI, contrI_add_right, contrI_smul_right, bdotI_add_left,
    bdotI_add_right, bdotI_smul_left, bdotI_smul_right, bdotI_comm ζ ξ hG]
  ring

lemma dPcoreI_comm (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    dPcoreI G ξ ζ U W = dPcoreI G ζ ξ U W := by
  unfold dPcoreI; rw [bdotI_comm ζ ξ hG]; ring

lemma dPcoreI_symm (hG : SymM G) (U W : Matrix (Fin m) (Fin m) R) :
    dPcoreI G ξ ζ U W = dPcoreI G ξ ζ W U := by
  unfold dPcoreI
  rw [bdotI_comm (contrI G U ζ) _ hG, bdotI_comm (contrI G U ξ) _ hG, ipbI_comm hG]; ring

/-! ### Linearity of the forms -/

section linear

variable (U U' W W' : Matrix (Fin m) (Fin m) R) (r : R)

@[simp] lemma PcoreI_add_left : PcoreI G ξ (U + U') W = PcoreI G ξ U W + PcoreI G ξ U' W := by
  simp only [PcoreI, contrI_add_left, bdotI_add_left, bdotI_add_right, ipbI_add_left, trbI_add]
  ring
@[simp] lemma PcoreI_add_right : PcoreI G ξ U (W + W') = PcoreI G ξ U W + PcoreI G ξ U W' := by
  simp only [PcoreI, contrI_add_left, bdotI_add_right, ipbI_add_right, trbI_add]
  ring
@[simp] lemma PcoreI_smul_left : PcoreI G ξ (r • U) W = r * PcoreI G ξ U W := by
  simp only [PcoreI, contrI_smul_left, bdotI_smul_left, bdotI_smul_right, ipbI_smul_left,
    trbI_smul]
  ring
@[simp] lemma PcoreI_smul_right : PcoreI G ξ U (r • W) = r * PcoreI G ξ U W := by
  simp only [PcoreI, contrI_smul_left, bdotI_smul_right, ipbI_smul_right, trbI_smul]
  ring
@[simp] lemma PcoreI_sub_left : PcoreI G ξ (U - U') W = PcoreI G ξ U W - PcoreI G ξ U' W := by
  simp only [PcoreI, contrI_sub_left, bdotI_sub_left, bdotI_sub_right, ipbI_sub_left, trbI_sub]
  ring
@[simp] lemma PcoreI_sub_right : PcoreI G ξ U (W - W') = PcoreI G ξ U W - PcoreI G ξ U W' := by
  simp only [PcoreI, contrI_sub_left, bdotI_sub_right, ipbI_sub_right, trbI_sub]
  ring

@[simp] lemma dPcoreI_add_left :
    dPcoreI G ξ ζ (U + U') W = dPcoreI G ξ ζ U W + dPcoreI G ξ ζ U' W := by
  simp only [dPcoreI, contrI_add_left, bdotI_add_left, bdotI_add_right, ipbI_add_left, trbI_add]
  ring
@[simp] lemma dPcoreI_add_right :
    dPcoreI G ξ ζ U (W + W') = dPcoreI G ξ ζ U W + dPcoreI G ξ ζ U W' := by
  simp only [dPcoreI, contrI_add_left, bdotI_add_right, ipbI_add_right, trbI_add]
  ring
@[simp] lemma dPcoreI_smul_left : dPcoreI G ξ ζ (r • U) W = r * dPcoreI G ξ ζ U W := by
  simp only [dPcoreI, contrI_smul_left, bdotI_smul_left, bdotI_smul_right, ipbI_smul_left,
    trbI_smul]
  ring
@[simp] lemma dPcoreI_smul_right : dPcoreI G ξ ζ U (r • W) = r * dPcoreI G ξ ζ U W := by
  simp only [dPcoreI, contrI_smul_left, bdotI_smul_right, ipbI_smul_right, trbI_smul]
  ring
@[simp] lemma dPcoreI_sub_left :
    dPcoreI G ξ ζ (U - U') W = dPcoreI G ξ ζ U W - dPcoreI G ξ ζ U' W := by
  simp only [dPcoreI, contrI_sub_left, bdotI_sub_left, bdotI_sub_right, ipbI_sub_left, trbI_sub]
  ring
@[simp] lemma dPcoreI_sub_right :
    dPcoreI G ξ ζ U (W - W') = dPcoreI G ξ ζ U W - dPcoreI G ξ ζ U W' := by
  simp only [dPcoreI, contrI_sub_left, bdotI_sub_right, ipbI_sub_right, trbI_sub]
  ring
@[simp] lemma dPcoreI_add_dir (ζ' : Fin m → R) :
    dPcoreI G ξ (ζ + ζ') U W = dPcoreI G ξ ζ U W + dPcoreI G ξ ζ' U W := by
  simp only [dPcoreI, contrI_add_right, bdotI_add_left, bdotI_add_right]; ring
@[simp] lemma dPcoreI_sub_dir (ζ' : Fin m → R) :
    dPcoreI G ξ (ζ - ζ') U W = dPcoreI G ξ ζ U W - dPcoreI G ξ ζ' U W := by
  simp only [dPcoreI, contrI_sub_right, bdotI_sub_left, bdotI_sub_right]; ring
@[simp] lemma dPcoreI_smul_dir : dPcoreI G ξ (r • ζ) U W = r * dPcoreI G ξ ζ U W := by
  simp only [dPcoreI, contrI_smul_right, bdotI_smul_left, bdotI_smul_right]; ring

end linear

/-! ### The Hessian operator -/

lemma symI_eq_vecMulVec (x y : Fin m → R) : symI x y = vecMulVec x y + vecMulVec y x := by
  ext a c; simp only [symI, of_apply, Matrix.add_apply, vecMulVec_apply]

lemma frobI_vecMulVec (W : Matrix (Fin m) (Fin m) R) (p q : Fin m → R) :
    frobI W (vecMulVec p q) = p ⬝ᵥ (W *ᵥ q) := by
  simp only [frobI, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mul_vecMulVec_mul (hG : SymM G) (p q : Fin m → R) :
    G * vecMulVec p q * G = vecMulVec (G *ᵥ p) (G *ᵥ q) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hG.transpose_eq]

/-- `contrI` for symmetric `G`, `U` in mulVec form. -/
lemma contrI_eq_mulVec' (hG : SymM G) (hU : SymM U) (x : Fin m → R) :
    contrI G U x = U *ᵥ (G *ᵥ x) := contrI_eq_mulVec x hG hU

lemma bdotI_eq_raised (hG : SymM G) (x y : Fin m → R) : bdotI G x y = (G *ᵥ x) ⬝ᵥ y := by
  rw [bdotI_eq, dotProduct_mulVec, ← mulVec_transpose, hG.transpose_eq]

lemma frobI_PopI (hG : SymM G) (U : Matrix (Fin m) (Fin m) R) (hW : SymM W) :
    frobI W (PopI G j ξ U) = PformI G j ξ U W := by
  have hcW : contrI G W ξ = W *ᵥ (G *ᵥ ξ) := contrI_eq_mulVec ξ hG hW
  have e1 : (G *ᵥ ξ) ⬝ᵥ (W *ᵥ (G *ᵥ contrI G U ξ)) = bdotI G (contrI G U ξ) (contrI G W ξ) := by
    rw [hcW, dotProduct_mulVec_symm _ _ hW, bdotI_eq_raised hG]
  have e2 : (G *ᵥ contrI G U ξ) ⬝ᵥ (W *ᵥ (G *ᵥ ξ)) = bdotI G (contrI G U ξ) (contrI G W ξ) := by
    rw [hcW, bdotI_eq_raised hG]
  have e3 : frobI W (G * U * G) = ipbI G U W := by
    rw [ipbI_comm hG, ipbI_eq, hG.transpose_eq]
  have e4 : (G *ᵥ ξ) ⬝ᵥ (W *ᵥ (G *ᵥ ξ)) = bdotI G ξ (contrI G W ξ) := by
    rw [hcW, bdotI_eq_raised hG]
  have e5 : frobI W G = trbI G W := by rw [trbI_eq, frobI_comm]
  simp only [PopI, frobI_smul_right, frobI_add_right, frobI_sub_right, frobI_vecMulVec, e1, e2,
    e3, e4, e5, PformI, PcoreI]
  ring

/-- **Gauge invariance** `P_b(ξ)(ξ ⊙ v) = 0` as an operator identity. -/
theorem PopI_gauge (hG : SymM G) : PopI G j ξ (symI ξ v) = 0 := by
  have hc : contrI G (symI ξ v) ξ = qbI G ξ • v + bdotI G v ξ • ξ := by
    rw [contrI_symI ξ v ξ hG, qbI]
  have hGsym : G * symI ξ v * G = vecMulVec (G *ᵥ ξ) (G *ᵥ v) + vecMulVec (G *ᵥ v) (G *ᵥ ξ) := by
    rw [symI_eq_vecMulVec, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec_mul hG,
      mul_vecMulVec_mul hG]
  have htr : trbI G (symI ξ v) = 2 * bdotI G ξ v := trbI_symI ξ v hG
  have hb : bdotI G ξ (contrI G (symI ξ v) ξ) = 2 * qbI G ξ * bdotI G ξ v := by
    rw [hc, bdotI_add_right, bdotI_smul_right, bdotI_smul_right, bdotI_comm v ξ hG, qbI]; ring
  rw [PopI, hGsym, htr, hb, hc, mulVec_add, mulVec_smul, mulVec_smul, bdotI_comm v ξ hG]
  ext d c
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

theorem PformI_gauge_left (hG : SymM G) (hW : SymM W) : PformI G j ξ (symI ξ v) W = 0 := by
  rw [← frobI_PopI j ξ hG _ hW, PopI_gauge j ξ v hG]; simp [frobI]

theorem PformI_gauge_right (hG : SymM G) (hU : SymM U) : PformI G j ξ U (symI ξ v) = 0 := by
  rw [PformI_symm j ξ hG]; exact PformI_gauge_left j ξ v hG hU

lemma PcoreI_gauge_left (hG : SymM G) (hW : SymM W) : PcoreI G ξ (symI ξ v) W = 0 := by
  have h := PformI_gauge_left 1 ξ v hG hW
  rwa [PformI, one_mul] at h

/-- **Differentiated gauge identity**: differentiating `P_b(ξ)(ξ ⊙ v) = 0` in `ξ`. -/
theorem dPcoreI_gauge (hG : SymM G) (hW : SymM W) :
    dPcoreI G ξ ζ (symI ξ v) W + PcoreI G ξ (symI ζ v) W = 0 := by
  simp only [dPcoreI, PcoreI, contrI_symI _ _ _ hG, trbI_symI _ _ hG, bdotI_add_left,
    bdotI_add_right, bdotI_smul_left, bdotI_smul_right, ipbI_symI_left _ _ hW, qbI,
    bdotI_comm v ξ hG, bdotI_comm v ζ hG, bdotI_comm ζ ξ hG, bdotI_contrI_swap ξ ζ hW]
  ring

/-! ### Linearized Ricci symbol and trace reversal -/

lemma two_RicI : (2 : R) • RicI G ξ U = qbI G ξ • U - symI ξ (contrI G U ξ - (trbI G U / 2) • ξ) := by
  ext a c
  simp only [RicI, symI, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply,
    of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma trbI_vecMulVec (x y : Fin m → R) : trbI G (vecMulVec x y) = bdotI G x y := by
  simp only [trbI, bdotI, vecMulVec_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma trbI_RicI (hG : SymM G) :
    trbI G (RicI G ξ U) = qbI G ξ * trbI G U - bdotI G ξ (contrI G U ξ) := by
  simp only [RicI, trbI_smul, trbI_add, trbI_sub, trbI_vecMulVec, bdotI_comm (contrI G U ξ) ξ hG,
    qbI]
  ring

/-- `P_b(ξ) U = −j · b⁻¹ (trRev Ric'_b(ξ) U) b⁻¹` for symmetric `G` with `G g G = G`. -/
theorem PopI_eq_neg_raise_trRev_RicI (hG : SymM G) (hGg : G * g * G = G) :
    PopI G j ξ U = -j • raiseI G (trRevI g G (RicI G ξ U)) := by
  rw [trRevI, raiseI, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hGg,
    trbI_RicI ξ hG, RicI, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul hG,
    mul_vecMulVec_mul hG, mul_vecMulVec_mul hG]
  ext d c
  simp only [PopI, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
    smul_eq_mul]
  ring

/-- Trace reversal is invertible for `m ≠ 2`. -/
theorem trRevInvI_trRevI (hm : (m : R) ≠ 2) (htr : trbI G g = m) (X : Matrix (Fin m) (Fin m) R) :
    trRevInvI g G (trRevI g G X) = X := by
  have h2 : (m : R) - 2 ≠ 0 := sub_ne_zero.mpr hm
  simp only [trRevInvI, trRevI, trbI_sub, trbI_smul, htr]
  ext a c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem trRevI_trRevInvI (hm : (m : R) ≠ 2) (htr : trbI G g = m) (X : Matrix (Fin m) (Fin m) R) :
    trRevI g G (trRevInvI g G X) = X := by
  have h2 : (m : R) - 2 ≠ 0 := sub_ne_zero.mpr hm
  simp only [trRevInvI, trRevI, trbI_sub, trbI_smul, htr]
  ext a c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma lowerI_raiseI (hgG : g * G = 1) (hGg : G * g = 1) (X : Matrix (Fin m) (Fin m) R) :
    lowerI g (raiseI G X) = X := by
  rw [lowerI, raiseI, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgG, Matrix.one_mul, Matrix.mul_assoc,
    hGg, Matrix.mul_one]

lemma lowerI_smul (s : R) (X : Matrix (Fin m) (Fin m) R) : lowerI g (s • X) = s • lowerI g X := by
  rw [lowerI, lowerI, Matrix.mul_smul, Matrix.smul_mul]

lemma trRevInvI_smul (s : R) (X : Matrix (Fin m) (Fin m) R) :
    trRevInvI g G (s • X) = s • trRevInvI g G X := by
  ext a c
  simp only [trRevInvI, trbI_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The linearized Ricci symbol is an invertible linear function of `P_b(ξ) U` for `m ≠ 2`. -/
theorem RicI_eq_neg_trRevInv_lower_PopI (hG : SymM G) (hgG : g * G = 1) (hGg : G * g = 1)
    (hm : (m : R) ≠ 2) (htr : trbI G g = m) (hj : j ≠ 0) :
    RicI G ξ U = -j⁻¹ • trRevInvI g G (lowerI g (PopI G j ξ U)) := by
  have hGgG : G * g * G = G := by rw [hGg, Matrix.one_mul]
  rw [PopI_eq_neg_raise_trRev_RicI j ξ hG hGgG, lowerI_smul, lowerI_raiseI hgG hGg,
    trRevInvI_smul, trRevInvI_trRevI hm htr, smul_smul, neg_mul_neg, inv_mul_cancel₀ hj, one_smul]

lemma PopI_eq_zero_iff_RicI (hG : SymM G) (hgG : g * G = 1) (hGg : G * g = 1)
    (hm : (m : R) ≠ 2) (htr : trbI G g = m) (hj : j ≠ 0) :
    PopI G j ξ U = 0 ↔ RicI G ξ U = 0 := by
  constructor
  · intro h
    rw [RicI_eq_neg_trRevInv_lower_PopI j ξ hG hgG hGg hm htr hj, h]
    ext a c; simp [lowerI, trRevInvI]
  · intro h
    have hGgG : G * g * G = G := by rw [hGg, Matrix.one_mul]
    rw [PopI_eq_neg_raise_trRev_RicI j ξ hG hGgG, h]
    ext a c; simp [raiseI, trRevI]

/-! ### Off-cone splitting and kernel -/

/-- The off-cone gauge vector `Y = q_b(ξ)⁻¹ (U_ξ − ½ tr_b U ξ)`. -/
def YofI (G : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R) :
    Fin m → R :=
  (qbI G ξ)⁻¹ • (contrI G U ξ - (trbI G U / 2) • ξ)

/-- The recovery map `X ↦ −2 (q_b(ξ) j)⁻¹ trRev⁻¹(b X b)` with `U = ξ ⊙ Y + Φ(P_b(ξ) U)`. -/
def PhiI (g G : Matrix (Fin m) (Fin m) R) (j : R) (ξ : Fin m → R)
    (X : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  (-(2 / (qbI G ξ * j))) • trRevInvI g G (lowerI g X)

/-- **Off-cone decomposition** `U = ξ ⊙ Y(U) + Φ(P_b(ξ) U)` (`q_b(ξ) ≠ 0`, `m ≠ 2`). -/
theorem decomp_offconeI (hG : SymM G) (hgG : g * G = 1) (hGg : G * g = 1) (hm : (m : R) ≠ 2)
    (htr : trbI G g = m) (hj : j ≠ 0) (hq : qbI G ξ ≠ 0) (U : Matrix (Fin m) (Fin m) R) :
    U = symI ξ (YofI G ξ U) + PhiI g G j ξ (PopI G j ξ U) := by
  have h := two_RicI ξ (G := G) (U := U)
  rw [RicI_eq_neg_trRevInv_lower_PopI j ξ hG hgG hGg hm htr hj] at h
  ext a c
  have hac := congrFun (congrFun h a) c
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hac
  simp only [YofI, PhiI, symI_smul_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set T := trRevInvI g G (lowerI g (PopI G j ξ U)) a c
  set S := symI ξ (contrI G U ξ - (trbI G U / 2) • ξ) a c
  have hT : T = j * (S - qbI G ξ * U a c) / 2 := by
    field_simp at hac
    linear_combination (-1 / 2 : R) * hac
  rw [hT]
  field_simp
  ring

/-- **Off the cone `ker P_b(ξ) = 𝒢_ξ`** (`q_b(ξ) ≠ 0`, `m ≠ 2`). -/
theorem kernel_offcone_iffI (hG : SymM G) (hgG : g * G = 1) (hGg : G * g = 1)
    (hm : (m : R) ≠ 2) (htr : trbI G g = m) (hj : j ≠ 0) (hq : qbI G ξ ≠ 0)
    (U : Matrix (Fin m) (Fin m) R) : PopI G j ξ U = 0 ↔ ∃ v, U = symI ξ v := by
  constructor
  · intro hP
    refine ⟨YofI G ξ U, ?_⟩
    have := decomp_offconeI j ξ hG hgG hGg hm htr hj hq U
    rw [hP] at this
    simpa [PhiI, lowerI, trRevInvI] using this
  · rintro ⟨v, rfl⟩; exact PopI_gauge j ξ v hG

end Symbol

end VacuumTransport

end
