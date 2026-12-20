module

public import VacuumTransport.GeneralLorentzian.Symbol

/-!
# `(M3)` for an arbitrary inverse metric: the `ΓΓ` density polarizes to `B` and `P`

With frozen Christoffel symbols `Γ^c_{ad} = ½ G^{ce}(ξ_a U_ed + ξ_d U_ea − ξ_e U_ad)`:

* `F1I_eq`: `g^{ab} Γ^c_{ad}(ξ,U) Γ^d_{bc}(ζ,W) = ¼ (2⟨U_ζ, W_ξ⟩ − b⁻¹(ξ,ζ) ⟨U, W⟩)`;
* `F2I_eq`: `g^{ab} Γ^c_{ab}(ξ,U) Γ^d_{cd}(ζ,W) = ½ tr W (U(ξ♯,ζ♯) − ½ b⁻¹(ξ,ζ) tr U)`;
* `ggPolI_eq_BformI`: the polarized density equals the two-covector Hessian form `BformI`;
* `ggDensityI_eq_half_PformI`: the density itself equals `½ P_b(ξ)(U, U)`.

The proofs expand the nine products of the closed-form Christoffel symbols and identify each
four-fold sum with a contraction of `G`, `U`, `W`, `ξ`, `ζ`; only symmetry of `G`, `U`, `W` is used.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

section terms

variable {R : Type*} [Field R] {m : ℕ}

section perm
variable {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → Fin m → Fin m → M)

/-! Permutations of four-fold sums. -/
lemma sum3_cab (F : Fin m → Fin m → Fin m → M) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := sum_comm

lemma sum4_cdba : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ b, ∑ a, F a b c d := by
  rw [sum_block_swap]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
lemma sum4_bcda : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, F a b c d := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
lemma sum4_dcab : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ c, ∑ a, ∑ b, F a b c d := by
  rw [sum_block_swap]; exact sum_comm
lemma sum4_cabd : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := sum_comm
lemma sum4_dacb : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ c, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, F a b c d := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, F a b c d := sum_comm
lemma sum4_adcb : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ d, ∑ c, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, F a b c d := sum_congr rfl fun _ _ => sum_comm
lemma sum4_adbc : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d := sum_congr rfl fun _ _ => sum_comm
end perm

/-! The nine four-fold sums produced by the two closed-form Christoffel symbols. -/

variable (G A B U W : Matrix (Fin m) (Fin m) R) (ξ ζ xs zs : Fin m → R)

/-- Close a four-fold sum identity leafwise by `ring`. -/
macro "leaf_ring" : tactic => `(tactic| exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
lemma polTerm1 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ a * A c d * ζ b * B d c
    = (ξ ⬝ᵥ (G *ᵥ ζ)) * trace (A * B) := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [sum_block_swap]
  leaf_ring
lemma polTerm2 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ a * A c d * ζ c * B d b
    = ζ ⬝ᵥ (A *ᵥ (B *ᵥ (ξ ᵥ* G))) := by
  simp only [dotProduct, mulVec, vecMul, Finset.mul_sum]
  conv_lhs => rw [sum4_cdba]
  leaf_ring
lemma polTerm3 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ a * A c d * zs d * W b c
    = (ξ ᵥ* G) ⬝ᵥ (W *ᵥ (A *ᵥ zs)) := by
  simp only [dotProduct, mulVec, vecMul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [sum4_bcda]
  leaf_ring
lemma polTerm4 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ d * A c a * ζ b * B d c
    = ξ ⬝ᵥ (B *ᵥ (A *ᵥ (G *ᵥ ζ))) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [sum4_dcab]
  leaf_ring
lemma polTerm5 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ d * A c a * ζ c * B d b
    = ζ ⬝ᵥ (A *ᵥ (G *ᵥ (ξ ᵥ* B))) := by
  simp only [dotProduct, mulVec, vecMul, Finset.mul_sum]
  conv_lhs => rw [sum4_cabd]
  leaf_ring
lemma polTerm6 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ d * A c a * zs d * W b c
    = trace (G * W * A) * (ξ ⬝ᵥ zs) := by
  simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs => rw [sum4_dacb]
  leaf_ring
lemma polTerm7 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * xs c * U a d * ζ b * B d c
    = (G *ᵥ ζ) ⬝ᵥ (U *ᵥ (B *ᵥ xs)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [sum4_adcb]
  leaf_ring
lemma polTerm8 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * xs c * U a d * ζ c * B d b
    = trace (U * B * Gᵀ) * (xs ⬝ᵥ ζ) := by
  simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [sum4_cabd]
  leaf_ring
lemma polTerm9 : ∑ a, ∑ b, ∑ c, ∑ d, G a b * xs c * U a d * zs d * W b c
    = (U *ᵥ zs) ⬝ᵥ (G *ᵥ (W *ᵥ xs)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  leaf_ring

end terms

section Polarization

variable {R : Type*} [Field R] [CharZero R] {m : ℕ}
variable {G U W : Matrix (Fin m) (Fin m) R} (j : R) (ξ ζ : Fin m → R)

/-- Closed form of the frozen Christoffel symbol. -/
lemma ChrI_eq (c a d : Fin m) :
    ChrI G ξ U c a d = (ξ a * (G * U) c d + ξ d * (G * U) c a - (G *ᵥ ξ) c * U a d) / 2 := by
  simp only [ChrI, Matrix.mul_apply, mulVec, dotProduct, ← sum_div, Finset.mul_sum, Finset.sum_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact congrArg (· / 2) (sum_congr rfl fun _ _ => by ring)

/-- The trace contraction `Σ_d Γ^d_{cd}(ζ, W) = ½ ζ_c tr_b W`. -/
lemma ChrI_trace (hG : SymM G) (hW : SymM W) (c : Fin m) :
    ∑ d, ChrI G ζ W d c d = ζ c * trbI G W / 2 := by
  simp only [ChrI, trbI, ← sum_div, Finset.mul_sum]
  congr 1
  have h1 : ∑ d, ∑ e, G d e * (ζ d * W e c) = ∑ d, ∑ e, G d e * (ζ e * W c d) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hG, hW]
  have h2 : ∑ d, ∑ e, G d e * (ζ c * W e d) = ∑ d, ∑ e, ζ c * (G d e * W d e) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hW]; ring
  calc ∑ d, ∑ e, G d e * (ζ c * W e d + ζ d * W e c - ζ e * W c d)
      = ∑ d, ∑ e, G d e * (ζ c * W e d) + (∑ d, ∑ e, G d e * (ζ d * W e c)
          - ∑ d, ∑ e, G d e * (ζ e * W c d)) := by
        simp only [← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ d, ∑ e, ζ c * (G d e * W d e) := by rw [h1, sub_self, add_zero, h2]

/-- The trace-side contraction `Σ_{a,b} G_ab Γ^c_{ab}(ξ, U) = (G (U_ξ − ½ tr_b U ξ))_c`. -/
lemma ChrI_contract (hG : SymM G) (hU : SymM U) (c : Fin m) :
    ∑ a, ∑ b, G a b * ChrI G ξ U c a b = (G *ᵥ (contrI G U ξ - (trbI G U / 2) • ξ)) c := by
  rw [mulVec_sub, mulVec_smul, contrI_eq_mulVec ξ hG hU, mulVec_mulVec]
  simp only [ChrI_eq]
  set A := G * U
  set xs := G *ᵥ ξ
  have t1 : ∑ a, ∑ b, G a b * ξ a * A c b = (A *ᵥ xs) c := by
    rw [sum_comm]
    simp only [xs, mulVec, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hG a b]; ring
  have t2 : ∑ a, ∑ b, G a b * ξ b * A c a = (A *ᵥ xs) c := by
    simp only [xs, mulVec, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have t3 : ∑ a, ∑ b, G a b * (xs c * U a b) = xs c * trbI G U := by
    simp only [trbI, Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  calc ∑ a, ∑ b, G a b * ((ξ a * A c b + ξ b * A c a - xs c * U a b) / 2)
      = ((∑ a, ∑ b, G a b * ξ a * A c b) + (∑ a, ∑ b, G a b * ξ b * A c a)
          - ∑ a, ∑ b, G a b * (xs c * U a b)) / 2 := by
        simp only [← sum_add_distrib, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = (A *ᵥ xs - (trbI G U / 2) • xs) c := by
        rw [t1, t2, t3]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring


lemma vecMul_symM {M : Matrix (Fin m) (Fin m) R} (hM : SymM M) (v : Fin m → R) :
    v ᵥ* M = M *ᵥ v := by rw [← mulVec_transpose, hM.transpose_eq]

lemma mulVec_dot_symM {M : Matrix (Fin m) (Fin m) R} (hM : SymM M) (v w : Fin m → R) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_symM hM]

/-- **First `ΓΓ` contraction**: `g^{ab} Γ^c_{ad}(ξ,U) Γ^d_{bc}(ζ,W) = ¼(2⟨U_ζ,W_ξ⟩ − b⁻¹(ξ,ζ)⟨U,W⟩)`. -/
theorem F1I_eq (hG : SymM G) (hU : SymM U) (hW : SymM W) :
    F1I G ξ U ζ W = (2 * bdotI G (contrI G U ζ) (contrI G W ξ) - bdotI G ξ ζ * ipbI G U W) / 4 := by
  set A := G * U with hA
  set B := G * W with hB
  set xs := G *ᵥ ξ with hxs
  set zs := G *ᵥ ζ with hzs
  have expand : F1I G ξ U ζ W =
      ((∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ a * A c d * ζ b * B d c)
        + (∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ a * A c d * ζ c * B d b)
        - (∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ a * A c d * zs d * W b c)
        + (∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ d * A c a * ζ b * B d c)
        + (∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ d * A c a * ζ c * B d b)
        - (∑ a, ∑ b, ∑ c, ∑ d, G a b * ξ d * A c a * zs d * W b c)
        - (∑ a, ∑ b, ∑ c, ∑ d, G a b * xs c * U a d * ζ b * B d c)
        - (∑ a, ∑ b, ∑ c, ∑ d, G a b * xs c * U a d * ζ c * B d b)
        + (∑ a, ∑ b, ∑ c, ∑ d, G a b * xs c * U a d * zs d * W b c)) / 4 := by
    simp only [F1I, ChrI_eq, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [expand, polTerm1, polTerm2, polTerm3, polTerm4, polTerm5, polTerm6, polTerm7, polTerm8,
    polTerm9]
  have key : ξ ⬝ᵥ (G *ᵥ (W *ᵥ (G *ᵥ (U *ᵥ (G *ᵥ ζ))))) =
      ζ ⬝ᵥ (G *ᵥ (U *ᵥ (G *ᵥ (W *ᵥ (G *ᵥ ξ))))) := by
    rw [← mulVec_dot_symM hG, ← mulVec_dot_symM hW, ← mulVec_dot_symM hG, ← mulVec_dot_symM hU,
      ← mulVec_dot_symM hG, dotProduct_comm]
  have hc : bdotI G (contrI G U ζ) (contrI G W ξ) = ζ ⬝ᵥ (G *ᵥ (U *ᵥ (G *ᵥ (W *ᵥ (G *ᵥ ξ))))) := by
    rw [bdotI_eq, contrI_eq_mulVec ζ hG hU, contrI_eq_mulVec ξ hG hW, mulVec_dot_symM hU,
      mulVec_dot_symM hG]
  have he : bdotI G ξ ζ = ξ ⬝ᵥ (G *ᵥ ζ) := bdotI_eq G ξ ζ
  have hip : ipbI G U W = trace (U * (G * W * G)) := by
    rw [ipbI_eq, frobI_eq_trace, hG.transpose_eq, transpose_mul, transpose_mul, hG.transpose_eq,
      hW.transpose_eq, Matrix.mul_assoc]
  have tr1 : trace (A * B) = ipbI G U W := by
    rw [hip, hA, hB]
    calc trace (G * U * (G * W)) = trace (G * (U * (G * W))) := by rw [Matrix.mul_assoc]
      _ = trace (U * (G * W) * G) := Matrix.trace_mul_comm _ _
      _ = trace (U * (G * W * G)) := by simp only [Matrix.mul_assoc]
  have tr6 : trace (G * W * A) = ipbI G U W := by
    rw [hip, hA, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have tr8 : trace (U * B * Gᵀ) = ipbI G U W := by
    rw [hip, hB, hG.transpose_eq, Matrix.mul_assoc]
  have he8 : xs ⬝ᵥ ζ = bdotI G ξ ζ := by rw [he, hxs, mulVec_dot_symM hG]
  rw [tr1, tr6, tr8, he8, ← he, hc]
  simp only [hA, hB, hxs, hzs, ← vecMul_vecMul, vecMul_symM hG, vecMul_symM hW, ← mulVec_mulVec,
    mulVec_dot_symM hG, mulVec_dot_symM hU, key]
  ring

/-- **Second `ΓΓ` contraction**: `g^{ab} Γ^c_{ab}(ξ,U) Γ^d_{cd}(ζ,W) = ½ tr W (U(ξ♯,ζ♯) − ½ b⁻¹(ξ,ζ) tr U)`. -/
theorem F2I_eq (hG : SymM G) (hU : SymM U) (hW : SymM W) :
    F2I G ξ U ζ W =
      trbI G W / 2 * (bdotI G ζ (contrI G U ξ) - trbI G U / 2 * bdotI G ζ ξ) := by
  have h1 : F2I G ξ U ζ W = ∑ c, ζ c * trbI G W / 2 * ∑ a, ∑ b, G a b * ChrI G ξ U c a b := by
    simp only [F2I, ChrI_trace ζ hG hW, Finset.mul_sum]
    conv_lhs => rw [sum3_cab]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1]
  simp only [ChrI_contract ξ hG hU]
  have h2 : ∑ c, ζ c * trbI G W / 2 * (G *ᵥ (contrI G U ξ - (trbI G U / 2) • ξ)) c
      = trbI G W / 2 * bdotI G ζ (contrI G U ξ - (trbI G U / 2) • ξ) := by
    rw [bdotI_eq, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h2, bdotI_sub_right, bdotI_smul_right]

/-- **`(M3)` for an arbitrary inverse metric**: the polarized first-derivative Einstein density
`C(g)(ξ ⊗ U, ζ ⊗ W)` equals the two-covector Hessian form `BformI`. -/
theorem ggPolI_eq_BformI (hG : SymM G) (hU : SymM U) (hW : SymM W) :
    ggPolI G j ξ U ζ W = BformI G j ξ U ζ W := by
  rw [ggPolI, F1I_eq ξ ζ hG hU hW, F1I_eq ζ ξ hG hW hU, F2I_eq ξ ζ hG hU hW, F2I_eq ζ ξ hG hW hU,
    BformI, BcoreI, bdotI_comm (contrI G W ξ) _ hG, bdotI_comm ζ ξ hG, ipbI_comm hG (U := W)]
  ring

/-- **The density itself**: `j g^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd}) = ½ P_b(ξ)(U, U)`. -/
theorem ggDensityI_eq_half_PformI (hG : SymM G) (hU : SymM U) :
    ggDensityI G j ξ U = PformI G j ξ U U / 2 := by
  have h : ggDensityI G j ξ U = j * (F1I G ξ U ξ U - F2I G ξ U ξ U) := by
    simp only [ggDensityI, F1I, F2I, mul_sub, sum_sub_distrib]
  rw [h, F1I_eq ξ ξ hG hU hU, F2I_eq ξ ξ hG hU hU, PformI, PcoreI, qbI]
  ring

/-- The polarized density is twice the density on the diagonal. -/
theorem ggPolI_diag (hG : SymM G) (hU : SymM U) :
    ggPolI G j ξ U ξ U = 2 * ggDensityI G j ξ U := by
  rw [ggPolI_eq_BformI j ξ ξ hG hU hU, ggDensityI_eq_half_PformI j ξ hG hU, BformI_diag]; ring

end Polarization

end VacuumTransport

end
