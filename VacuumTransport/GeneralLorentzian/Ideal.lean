module

public import VacuumTransport.GeneralLorentzian.Null

/-!
# Infinitesimal Lorentz covariance and the off-diagonal ideal for every constant `b`

* `lorentz_invarianceI` / `lorentz_identityI`: for every symmetric inverse metric `G` and the
  infinitesimal `b`-Lorentz generator `Bᵀx = b⁻¹(c,x) a − b⁻¹(a,x) c`,
  `(Bᵀn)·∂_ξP(n)(U,W) + P(n)(δ_BU,W) + P(n)(U,δ_BW) = 0` (Lemma 30(2)).
* `J₁_g`, …, `J₄_g`, `InIdeal_g`: the four relations built from `P_b` and `∂_ξ P_b`.
* `psi_mem_ideal_g`: on each region `b⁻¹(e,n) ≠ 0`, `q_b(n) ≠ 0`, `q_b(e) ≠ 0`, the reduced
  off-diagonal form `Ψ = σ(−½)(U₁(n♯,·)·∂_ξP_b)(n)(U₂,U₃)` lies in `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`;
  `InIdeal_g.add_J₂`, `InIdeal_g.add_J₃`, `InIdeal_g.congr` give closure of the ideal.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

/-! ### Infinitesimal Lorentz covariance for a general inverse metric -/

section LorentzI

variable {R : Type*} [Field R] [CharZero R] {m : ℕ}
variable {G : Matrix (Fin m) (Fin m) R} (a c : Fin m → R)

/-- `Bᵀx = b⁻¹(c, x) a − b⁻¹(a, x) c`, an infinitesimal Lorentz transformation of `G`. -/
def lvecI (G : Matrix (Fin m) (Fin m) R) (a c x : Fin m → R) : Fin m → R :=
  bdotI G c x • a - bdotI G a x • c

/-- `δ_B U = a ⊙ U_c − c ⊙ U_a`, the induced variation of a symmetric two-tensor. -/
def lvarI (G : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (U : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  symI a (contrI G U c) - symI c (contrI G U a)

lemma lvecI_skew (hG : SymM G) (x y : Fin m → R) :
    bdotI G (lvecI G a c x) y + bdotI G x (lvecI G a c y) = 0 := by
  simp only [lvecI, bdotI_sub_left, bdotI_smul_left, bdotI_sub_right, bdotI_smul_right,
    bdotI_comm x a hG, bdotI_comm x c hG]
  ring

lemma lvecI_self (hG : SymM G) (x : Fin m → R) : bdotI G x (lvecI G a c x) = 0 := by
  simp only [lvecI, bdotI_sub_right, bdotI_smul_right, bdotI_comm x a hG, bdotI_comm x c hG]
  ring

lemma lvarI_symM (U : Matrix (Fin m) (Fin m) R) : SymM (lvarI G a c U) :=
  SymM.sub (symI_symM _ _) (symI_symM _ _)

lemma contrI_lvarI (hG : SymM G) {U : Matrix (Fin m) (Fin m) R} (hU : SymM U) (x : Fin m → R) :
    contrI G (lvarI G a c U) x = lvecI G a c (contrI G U x) - contrI G U (lvecI G a c x) := by
  have r1 : bdotI G (contrI G U c) x = bdotI G c (contrI G U x) := by
    rw [bdotI_comm _ _ hG, bdotI_contrI_swap c x hU]
  have r2 : bdotI G (contrI G U a) x = bdotI G a (contrI G U x) := by
    rw [bdotI_comm _ _ hG, bdotI_contrI_swap a x hU]
  simp only [lvarI, lvecI, contrI_sub_left, contrI_symI _ _ _ hG, contrI_sub_right,
    contrI_smul_right, r1, r2]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma trbI_lvarI (hG : SymM G) {U : Matrix (Fin m) (Fin m) R} (hU : SymM U) :
    trbI G (lvarI G a c U) = 0 := by
  rw [lvarI, trbI_sub, trbI_symI _ _ hG, trbI_symI _ _ hG, bdotI_contrI_swap c a hU, sub_self]

lemma ipbI_lvarI (hG : SymM G) {U W : Matrix (Fin m) (Fin m) R} (hU : SymM U) (hW : SymM W) :
    ipbI G (lvarI G a c U) W + ipbI G U (lvarI G a c W) = 0 := by
  simp only [lvarI, ipbI_sub_left, ipbI_sub_right, ipbI_symI_left _ _ hW,
    ipbI_symI_right _ _ hG hU]
  rw [bdotI_comm (contrI G W c) _ hG, bdotI_comm (contrI G W a) _ hG]
  ring

/-- **Infinitesimal Lorentz invariance** of the Hessian symbol for every symmetric `G`. -/
theorem lorentz_invarianceI (hG : SymM G) (n : Fin m → R) {U W : Matrix (Fin m) (Fin m) R}
    (hU : SymM U) (hW : SymM W) :
    dPcoreI G n (lvecI G a c n) U W + PcoreI G n (lvarI G a c U) W
      + PcoreI G n U (lvarI G a c W) = 0 := by
  have h0 : bdotI G n (lvecI G a c n) = 0 := lvecI_self a c hG n
  have hU1 := lvecI_skew a c hG (contrI G U n) (contrI G W n)
  have hU2 := lvecI_skew a c hG n (contrI G U n)
  have hW2 := lvecI_skew a c hG n (contrI G W n)
  have hI := ipbI_lvarI a c hG hU hW
  simp only [PcoreI, dPcoreI, qbI, contrI_lvarI a c hG hU, contrI_lvarI a c hG hW,
    trbI_lvarI a c hG hU, trbI_lvarI a c hG hW, bdotI_sub_left, bdotI_sub_right]
  linear_combination hU1 + (trbI G U * trbI G W - ipbI G U W) * h0 - bdotI G n n / 2 * hI
    - trbI G W / 2 * hU2 - trbI G U / 2 * hW2

/-- **Lorentz identity (Lemma 30(2))** for every symmetric inverse metric. -/
theorem lorentz_identityI (hG : SymM G) (n : Fin m → R) {U W : Matrix (Fin m) (Fin m) R}
    (hU : SymM U) (hW : SymM W) :
    bdotI G c n * dPcoreI G n a U W - bdotI G a n * dPcoreI G n c U W
      = -PcoreI G n (lvarI G a c U) W - PcoreI G n U (lvarI G a c W) := by
  have h := lorentz_invarianceI a c hG n hU hW
  simp only [lvecI, dPcoreI_sub_dir, dPcoreI_smul_dir] at h
  linear_combination h

end LorentzI

/-! ### The `LorentzMetric` layer -/

variable {m : ℕ} [NeZero m]

section Lorentz

variable (b : LorentzMetric m)

/-- The infinitesimal `b`-Lorentz generator applied to a covector. -/
def lvec_g (a c x : Cov m) : Cov m := lvecI b.inv a c x
/-- The induced variation `δ_B U` of a symmetric two-tensor. -/
def lvar_g (a c : Cov m) (U : Mat m) : Mat m := lvarI b.inv a c U

lemma lvar_g_isSymm (a c : Cov m) (U : Mat m) : IsSymmM (lvar_g b a c U) := lvarI_symM a c U

/-- **Infinitesimal Lorentz invariance of `P_b`** for every constant Lorentzian `b`. -/
theorem lorentz_invariance_g (a c n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    dP_g b n (lvec_g b a c n) U W + Pform_g b n (lvar_g b a c U) W
      + Pform_g b n U (lvar_g b a c W) = 0 := by
  have h := lorentz_invarianceI a c b.inv_symM n hU hW
  simp only [dP_g, Pform_g, dPformI, PformI, lvec_g, lvar_g]
  linear_combination b.jb * h

/-- **Lorentz identity (Lemma 30(2)) for every constant Lorentzian `b`**:
`b⁻¹(c,n) (a·∂_ξP_b)(n)(U,W) − b⁻¹(a,n) (c·∂_ξP_b)(n)(U,W)
 = −⟨δ_BU, P_b(n)W⟩_F − ⟨δ_BW, P_b(n)U⟩_F`. -/
theorem lorentz_identity_g (a c n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    bdot_g b c n * dP_g b n a U W - bdot_g b a n * dP_g b n c U W
      = -frob (lvar_g b a c U) (Pop_g b n W) - frob (lvar_g b a c W) (Pop_g b n U) := by
  have h := lorentz_identityI a c b.inv_symM n hU hW
  rw [← frobI_eq_frob, ← frobI_eq_frob, Pop_g, Pop_g, lvar_g, lvar_g,
    frobI_PopI b.jb n b.inv_symM _ (lvarI_symM a c U),
    frobI_PopI b.jb n b.inv_symM _ (lvarI_symM a c W), PformI, PformI,
    PcoreI_symm n b.inv_symM W]
  simp only [bdot_g, dP_g, dPformI]
  linear_combination b.jb * h

end Lorentz

/-! ### Linearity in the `LorentzMetric` layer -/

section linear

variable (b : LorentzMetric m) (ξ ζ ζ' x : Cov m) (U U' W W' : Mat m) (r : ℝ)

@[simp] lemma contr_g_add_left : contr_g b (U + U') x = contr_g b U x + contr_g b U' x := by
  simp only [contr_g, contrI_add_left]
@[simp] lemma contr_g_smul_left : contr_g b (r • U) x = r • contr_g b U x := by
  simp only [contr_g, contrI_smul_left]

@[simp] lemma dP_g_add_left : dP_g b ξ ζ (U + U') W = dP_g b ξ ζ U W + dP_g b ξ ζ U' W := by
  simp only [dP_g, dPformI, dPcoreI_add_left]; ring
@[simp] lemma dP_g_add_right : dP_g b ξ ζ U (W + W') = dP_g b ξ ζ U W + dP_g b ξ ζ U W' := by
  simp only [dP_g, dPformI, dPcoreI_add_right]; ring
@[simp] lemma dP_g_smul_left : dP_g b ξ ζ (r • U) W = r * dP_g b ξ ζ U W := by
  simp only [dP_g, dPformI, dPcoreI_smul_left]; ring
@[simp] lemma dP_g_smul_right : dP_g b ξ ζ U (r • W) = r * dP_g b ξ ζ U W := by
  simp only [dP_g, dPformI, dPcoreI_smul_right]; ring
@[simp] lemma dP_g_add_dir : dP_g b ξ (ζ + ζ') U W = dP_g b ξ ζ U W + dP_g b ξ ζ' U W := by
  simp only [dP_g, dPformI, dPcoreI_add_dir]; ring
@[simp] lemma dP_g_smul_dir : dP_g b ξ (r • ζ) U W = r * dP_g b ξ ζ U W := by
  simp only [dP_g, dPformI, dPcoreI_smul_dir]; ring

@[simp] lemma lvar_g_add_left (a a' c : Cov m) :
    lvar_g b (a + a') c U = lvar_g b a c U + lvar_g b a' c U := by
  simp only [lvar_g, lvarI, symI_add_left, contrI_add_right, symI_add_right]; abel
@[simp] lemma lvar_g_smul_left (a c : Cov m) : lvar_g b (r • a) c U = r • lvar_g b a c U := by
  simp only [lvar_g, lvarI, symI_smul_left, contrI_smul_right, symI_smul_right, smul_sub]
@[simp] lemma lvar_g_add_U (a c : Cov m) :
    lvar_g b a c (U + U') = lvar_g b a c U + lvar_g b a c U' := by
  simp only [lvar_g, lvarI, contrI_add_left, symI_add_right]; abel
@[simp] lemma lvar_g_smul_U (a c : Cov m) : lvar_g b a c (r • U) = r • lvar_g b a c U := by
  simp only [lvar_g, lvarI, contrI_smul_left, symI_smul_right, smul_sub]

/-- The off-cone gauge vector `Y = q_b(ξ)⁻¹ (U_ξ − ½ tr_b U ξ)`. -/
def Yof_g (ξ : Cov m) (U : Mat m) : Cov m := YofI b.inv ξ U
/-- The off-cone recovery map `X ↦ −2 (q_b(ξ) j_b)⁻¹ trRev⁻¹_b(b X b)`. -/
def Phi_g (ξ : Cov m) (X : Mat m) : Mat m := PhiI b.mat b.inv b.jb ξ X

@[simp] lemma Yof_g_add : Yof_g b ξ (U + U') = Yof_g b ξ U + Yof_g b ξ U' := by
  funext i
  simp only [Yof_g, YofI, contrI_add_left, trbI_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring
@[simp] lemma Yof_g_smul : Yof_g b ξ (r • U) = r • Yof_g b ξ U := by
  funext i
  simp only [Yof_g, YofI, contrI_smul_left, trbI_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
@[simp] lemma Phi_g_add : Phi_g b ξ (U + U') = Phi_g b ξ U + Phi_g b ξ U' := by
  ext a c
  simp only [Phi_g, PhiI, trRevInvI, lowerI, Matrix.mul_add, Matrix.add_mul, trbI_add,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring
@[simp] lemma Phi_g_smul : Phi_g b ξ (r • U) = r • Phi_g b ξ U := by
  ext a c
  simp only [Phi_g, PhiI, trRevInvI, lowerI, Matrix.mul_smul, Matrix.smul_mul, trbI_smul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Off-cone decomposition for every `b`**: `U = ξ ⊙ Y(U) + Φ(P_b(ξ) U)`. -/
theorem decomp_offcone_g (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ ≠ 0) :
    U = sym ξ (Yof_g b ξ U) + Phi_g b ξ (Pop_g b ξ U) :=
  decomp_offconeI b.jb ξ b.inv_symM b.mul_inv b.inv_mul hm b.trbI_inv_mat b.jb_ne_zero hq U

end linear

/-! ### The four relations and the three off-diagonal regions -/

section ideal

variable (b : LorentzMetric m)

/-- `𝒥₁`: forms factoring through `P_b(e) U₁` by a trilinear map. -/
def J₁_g (e : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Tri m, IsTrilinear Θ ∧ ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ (Pop_g b e U₁) U₂ U₃
/-- `𝒥₂`: forms factoring through `P_b(n) U₂`. -/
def J₂_g (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Tri m, IsTrilinear Θ ∧ ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ (Pop_g b n U₂) U₃
/-- `𝒥₃`: forms factoring through `P_b(n) U₃`. -/
def J₃_g (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Tri m, IsTrilinear Θ ∧ ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ U₂ (Pop_g b n U₃)
/-- `𝒥₄`: mixed-test forms `X(U₁) · (e·∂_ξ P_b)(n)(U₂, U₃)` with `X` linear. -/
def J₄_g (e n : Cov m) (F : Tri m) : Prop :=
  ∃ X : Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = X U₁ * dP_g b n e U₂ U₃

/-- Membership in `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄` for the metric `b` (as forms on symmetric tensors). -/
def InIdeal_g (e n : Cov m) (Ψ : Tri m) : Prop :=
  ∃ F₁ F₂ F₃ F₄ : Tri m, J₁_g b e F₁ ∧ J₂_g b n F₂ ∧ J₃_g b n F₃ ∧ J₄_g b e n F₄ ∧
    ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      Ψ U₁ U₂ U₃ = F₁ U₁ U₂ U₃ + F₂ U₁ U₂ U₃ + F₃ U₁ U₂ U₃ + F₄ U₁ U₂ U₃

/-- The reduced off-diagonal form `Ψ = σ (−½) (U₁(n♯,·)·∂_ξ P_b)(n)(U₂, U₃)`. -/
def PsiRed_g (n : Cov m) (σ : ℝ) : Tri m := fun U₁ U₂ U₃ =>
  σ * (-(1 / 2)) * dP_g b n (contr_g b U₁ n) U₂ U₃

lemma PsiRed_g_minkowski (n : Cov m) (σ : ℝ) : PsiRed_g minkowskiMetric n σ = PsiRed n σ := by
  funext U₁ U₂ U₃
  simp only [PsiRed_g, PsiRed, dP_g_minkowski, contr_g_minkowski]

lemma IsTrilinear.add {Θ Θ' : Tri m} (h : IsTrilinear Θ) (h' : IsTrilinear Θ') :
    IsTrilinear (Θ + Θ') where
  add₁ U U' V W := by simp only [Pi.add_apply, h.add₁, h'.add₁]; ring
  smul₁ r U V W := by simp only [Pi.add_apply, h.smul₁, h'.smul₁]; ring
  add₂ U V V' W := by simp only [Pi.add_apply, h.add₂, h'.add₂]; ring
  smul₂ r U V W := by simp only [Pi.add_apply, h.smul₂, h'.smul₂]; ring
  add₃ U V W W' := by simp only [Pi.add_apply, h.add₃, h'.add₃]; ring
  smul₃ r U V W := by simp only [Pi.add_apply, h.smul₃, h'.smul₃]; ring

variable {b}

lemma J₂_g.add {n : Cov m} {F F' : Tri m} (hF : J₂_g b n F) (hF' : J₂_g b n F') :
    J₂_g b n (F + F') := by
  obtain ⟨Θ, hΘ, eF⟩ := hF
  obtain ⟨Θ', hΘ', eF'⟩ := hF'
  exact ⟨Θ + Θ', hΘ.add hΘ', fun U₁ U₂ U₃ => by simp only [Pi.add_apply, eF, eF']⟩

lemma J₃_g.add {n : Cov m} {F F' : Tri m} (hF : J₃_g b n F) (hF' : J₃_g b n F') :
    J₃_g b n (F + F') := by
  obtain ⟨Θ, hΘ, eF⟩ := hF
  obtain ⟨Θ', hΘ', eF'⟩ := hF'
  exact ⟨Θ + Θ', hΘ.add hΘ', fun U₁ U₂ U₃ => by simp only [Pi.add_apply, eF, eF']⟩

/-- The ideal is closed under adding `𝒥₂` forms. -/
theorem InIdeal_g.add_J₂ {e n : Cov m} {Ψ F : Tri m} (hΨ : InIdeal_g b e n Ψ)
    (hF : J₂_g b n F) : InIdeal_g b e n (Ψ + F) := by
  obtain ⟨F₁, F₂, F₃, F₄, j₁, j₂, j₃, j₄, hsum⟩ := hΨ
  refine ⟨F₁, F₂ + F, F₃, F₄, j₁, j₂.add hF, j₃, j₄, fun U₁ U₂ U₃ h₁ h₂ h₃ => ?_⟩
  simp only [Pi.add_apply, hsum U₁ U₂ U₃ h₁ h₂ h₃]; ring

/-- The ideal is closed under adding `𝒥₃` forms. -/
theorem InIdeal_g.add_J₃ {e n : Cov m} {Ψ F : Tri m} (hΨ : InIdeal_g b e n Ψ)
    (hF : J₃_g b n F) : InIdeal_g b e n (Ψ + F) := by
  obtain ⟨F₁, F₂, F₃, F₄, j₁, j₂, j₃, j₄, hsum⟩ := hΨ
  refine ⟨F₁, F₂, F₃ + F, F₄, j₁, j₂, j₃.add hF, j₄, fun U₁ U₂ U₃ h₁ h₂ h₃ => ?_⟩
  simp only [Pi.add_apply, hsum U₁ U₂ U₃ h₁ h₂ h₃]; ring

/-- Membership only depends on the values on symmetric tensors. -/
theorem InIdeal_g.congr {e n : Cov m} {Ψ Ψ' : Tri m} (hΨ : InIdeal_g b e n Ψ)
    (h : ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ → Ψ' U₁ U₂ U₃ = Ψ U₁ U₂ U₃) :
    InIdeal_g b e n Ψ' := by
  obtain ⟨F₁, F₂, F₃, F₄, j₁, j₂, j₃, j₄, hsum⟩ := hΨ
  exact ⟨F₁, F₂, F₃, F₄, j₁, j₂, j₃, j₄, fun U₁ U₂ U₃ h₁ h₂ h₃ => by
    rw [h U₁ U₂ U₃ h₁ h₂ h₃, hsum U₁ U₂ U₃ h₁ h₂ h₃]⟩

variable (b)

/-- The linear functional `U₁ ↦ k · b⁻¹(w(U₁), n)` for a linear vector map `w`. -/
def linFun_g (k : ℝ) (w : Mat m → Cov m) (hadd : ∀ U U', w (U + U') = w U + w U')
    (hsmul : ∀ (r : ℝ) U, w (r • U) = r • w U) (n : Cov m) : Mat m →ₗ[ℝ] ℝ where
  toFun U := k * bdot_g b (w U) n
  map_add' U U' := by simp only [bdot_g, hadd, bdotI_add_left]; ring
  map_smul' r U := by
    simp only [bdot_g, hsmul, bdotI_smul_left, RingHom.id_apply, smul_eq_mul]; ring

/-- Trilinearity of `(U₁, U₂, X) ↦ k · frob (δ_{w(U₁), e} U₂) X`. -/
lemma isTrilinear_frob_lvar_g (k : ℝ) (w : Mat m → Cov m)
    (hadd : ∀ U U', w (U + U') = w U + w U') (hsmul : ∀ (r : ℝ) U, w (r • U) = r • w U)
    (e : Cov m) : IsTrilinear (fun U₁ U₂ X => k * frob (lvar_g b (w U₁) e U₂) X) where
  add₁ U U' V W := by simp only [hadd, lvar_g_add_left, frob_add_left]; ring
  smul₁ r U V W := by simp only [hsmul, lvar_g_smul_left, frob_smul_left]; ring
  add₂ U V V' W := by simp only [lvar_g_add_U, frob_add_left]; ring
  smul₂ r U V W := by simp only [lvar_g_smul_U, frob_smul_left]; ring
  add₃ U V W W' := by simp only [frob_add_right]; ring
  smul₃ r U V W := by simp only [frob_smul_right]; ring

lemma isTrilinear_swap₂₃ {Θ : Tri m} (h : IsTrilinear Θ) :
    IsTrilinear (fun U₁ X U₃ => Θ U₁ U₃ X) :=
  ⟨fun U U' V W => h.add₁ U U' W V, fun r U V W => h.smul₁ r U W V,
    fun U V V' W => h.add₃ U W V V', fun r U V W => h.smul₃ r U W V,
    fun U V W W' => h.add₂ U W W' V, fun r U V W => h.smul₂ r U W V⟩

lemma contr_g_add_n (n : Cov m) (U U' : Mat m) :
    contr_g b (U + U') n = contr_g b U n + contr_g b U' n := contr_g_add_left b n U U'
lemma contr_g_smul_n (n : Cov m) (r : ℝ) (U : Mat m) : contr_g b (r • U) n = r • contr_g b U n :=
  contr_g_smul_left b n U r

lemma isTrilinear_zero : IsTrilinear (0 : Tri m) :=
  ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩

/-- **Region (i)** `b⁻¹(e, n) ≠ 0`. -/
theorem psi_mem_ideal_of_bdot_ne_zero_g (e n : Cov m) (σ : ℝ) (he : bdot_g b e n ≠ 0) :
    InIdeal_g b e n (PsiRed_g b n σ) := by
  set k := σ * (-(1 / 2)) with hk
  refine ⟨0, fun U₁ U₂ U₃ => (-(k / bdot_g b e n)) * frob (lvar_g b (contr_g b U₁ n) e U₃)
      (Pop_g b n U₂),
    fun U₁ U₂ U₃ => (-(k / bdot_g b e n)) * frob (lvar_g b (contr_g b U₁ n) e U₂) (Pop_g b n U₃),
    fun U₁ U₂ U₃ => linFun_g b (k / bdot_g b e n) (fun U => contr_g b U n) (contr_g_add_n b n)
      (contr_g_smul_n b n) n U₁ * dP_g b n e U₂ U₃, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, isTrilinear_zero, fun _ _ _ => rfl⟩
  · exact ⟨_, isTrilinear_swap₂₃ (isTrilinear_frob_lvar_g b (-(k / bdot_g b e n))
      (fun U => contr_g b U n) (contr_g_add_n b n) (contr_g_smul_n b n) e), fun _ _ _ => rfl⟩
  · exact ⟨_, isTrilinear_frob_lvar_g b (-(k / bdot_g b e n)) (fun U => contr_g b U n)
      (contr_g_add_n b n) (contr_g_smul_n b n) e, fun _ _ _ => rfl⟩
  · exact ⟨_, fun _ _ _ => rfl⟩
  · intro U₁ U₂ U₃ _ h₂ h₃
    have hL := lorentz_identity_g b (contr_g b U₁ n) e n h₂ h₃
    simp only [PsiRed_g, linFun_g, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_add]
    rw [← hk]
    field_simp
    linear_combination k * hL

/-- **Region (ii)** `q_b(n) ≠ 0`. -/
theorem psi_mem_ideal_of_qn_ne_zero_g (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ)
    (hq : qb_g b n ≠ 0) : InIdeal_g b e n (PsiRed_g b n σ) := by
  set k := σ * (-(1 / 2)) with hk
  refine ⟨0, fun U₁ U₂ U₃ => k * dP_g b n (contr_g b U₁ n) (Phi_g b n (Pop_g b n U₂)) U₃,
    fun U₁ U₂ U₃ => k * dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) (Phi_g b n (Pop_g b n U₃)),
    0, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, isTrilinear_zero, fun _ _ _ => rfl⟩
  · refine ⟨fun U₁ X U₃ => k * dP_g b n (contr_g b U₁ n) (Phi_g b n X) U₃,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩ <;> intros <;> simp <;> ring
  · refine ⟨fun U₁ U₂ X => k * dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) (Phi_g b n X),
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩ <;> intros <;>
      simp [← symI_eq_sym, symI_add_right, symI_smul_right] <;> ring
  · exact ⟨0, fun _ _ _ => by simp⟩
  · intro U₁ U₂ U₃ _ _ _
    have hzero : dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) (sym n (Yof_g b n U₃)) = 0 := by
      have h := dPcoreI_gauge n (contr_g b U₁ n) (Yof_g b n U₂) b.inv_symM
        (symI_symM n (Yof_g b n U₃))
      rw [PcoreI_symm n b.inv_symM, PcoreI_gauge_left n (Yof_g b n U₃) b.inv_symM
        (symI_symM _ _), add_zero] at h
      rw [dP_g, dPformI, ← symI_eq_sym, ← symI_eq_sym, h, mul_zero]
    have e2 := decomp_offcone_g b n U₂ hm hq
    have e3 := decomp_offcone_g b n U₃ hm hq
    simp only [PsiRed_g, Pi.zero_apply, zero_add, add_zero]
    conv_lhs => rw [e2, dP_g_add_left, e3, dP_g_add_right, hzero]
    rw [← hk, ← e3]; ring

/-- **Region (iii)** `q_b(e) ≠ 0`. -/
theorem psi_mem_ideal_of_qe_ne_zero_g (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ)
    (hq : qb_g b e ≠ 0) : InIdeal_g b e n (PsiRed_g b n σ) := by
  set k := σ * (-(1 / 2)) with hk
  have hYadd : ∀ U U' : Mat m, Yof_g b e (U + U') = Yof_g b e U + Yof_g b e U' :=
    fun U U' => Yof_g_add b e U U'
  have hYsmul : ∀ (r : ℝ) (U : Mat m), Yof_g b e (r • U) = r • Yof_g b e U :=
    fun r U => Yof_g_smul b e U r
  refine ⟨fun U₁ U₂ U₃ => k * dP_g b n (contr_g b (Phi_g b e (Pop_g b e U₁)) n) U₂ U₃,
    fun U₁ U₂ U₃ => (-k) * frob (lvar_g b (Yof_g b e U₁) e U₃) (Pop_g b n U₂),
    fun U₁ U₂ U₃ => (-k) * frob (lvar_g b (Yof_g b e U₁) e U₂) (Pop_g b n U₃),
    fun U₁ U₂ U₃ => linFun_g b (2 * k) (Yof_g b e) hYadd hYsmul n U₁ * dP_g b n e U₂ U₃,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun X U₂ U₃ => k * dP_g b n (contr_g b (Phi_g b e X) n) U₂ U₃,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩ <;> intros <;> simp <;> ring
  · exact ⟨_, isTrilinear_swap₂₃ (isTrilinear_frob_lvar_g b (-k) (Yof_g b e) hYadd hYsmul e),
      fun _ _ _ => rfl⟩
  · exact ⟨_, isTrilinear_frob_lvar_g b (-k) (Yof_g b e) hYadd hYsmul e, fun _ _ _ => rfl⟩
  · exact ⟨_, fun _ _ _ => rfl⟩
  · intro U₁ U₂ U₃ _ h₂ h₃
    have e1 := decomp_offcone_g b e U₁ hm hq
    have hL := lorentz_identity_g b (Yof_g b e U₁) e n h₂ h₃
    have hv : contr_g b (sym e (Yof_g b e U₁)) n
        = bdot_g b e n • Yof_g b e U₁ + bdot_g b (Yof_g b e U₁) n • e :=
      contrI_symI _ _ _ b.inv_symM
    simp only [PsiRed_g, linFun_g, LinearMap.coe_mk, AddHom.coe_mk]
    conv_lhs => rw [e1, contr_g_add_left, dP_g_add_dir, hv, dP_g_add_dir, dP_g_smul_dir,
      dP_g_smul_dir]
    rw [← hk]
    linear_combination k * hL

/-- **Off-diagonal ideal membership for every constant Lorentzian `b`.** -/
theorem psi_mem_ideal_g (hm : (m : ℝ) ≠ 2) {e n : Cov m} (σ : ℝ)
    (hreg : bdot_g b e n ≠ 0 ∨ qb_g b n ≠ 0 ∨ qb_g b e ≠ 0) :
    InIdeal_g b e n (PsiRed_g b n σ) := by
  rcases hreg with h | h | h
  · exact psi_mem_ideal_of_bdot_ne_zero_g b e n σ h
  · exact psi_mem_ideal_of_qn_ne_zero_g b hm e n σ h
  · exact psi_mem_ideal_of_qe_ne_zero_g b hm e n σ h

/-- **Pairings annihilating `𝒥₁, …, 𝒥₄` vanish on the ideal.** -/
theorem pairing_vanishes_g {e n : Cov m} (T : Tri m →ₗ[ℝ] ℝ)
    (hT : ∀ F G : Tri m, (∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      F U₁ U₂ U₃ = G U₁ U₂ U₃) → T F = T G)
    (h₁ : ∀ F, J₁_g b e F → T F = 0) (h₂ : ∀ F, J₂_g b n F → T F = 0)
    (h₃ : ∀ F, J₃_g b n F → T F = 0) (h₄ : ∀ F, J₄_g b e n F → T F = 0) {Ψ : Tri m}
    (hΨ : InIdeal_g b e n Ψ) : T Ψ = 0 := by
  obtain ⟨F₁, F₂, F₃, F₄, j₁, j₂, j₃, j₄, hsum⟩ := hΨ
  have : T Ψ = T (F₁ + F₂ + F₃ + F₄) := hT _ _ fun U₁ U₂ U₃ a b c => by
    simp only [Pi.add_apply]; exact hsum U₁ U₂ U₃ a b c
  rw [this, map_add, map_add, map_add, h₁ _ j₁, h₂ _ j₂, h₃ _ j₃, h₄ _ j₄]; ring

end ideal

end VacuumTransport

end
