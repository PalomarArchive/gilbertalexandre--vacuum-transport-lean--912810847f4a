module

public import VacuumTransport.Defs

/-!
# Contractions with an arbitrary inverse metric

The finite-dimensional algebra of Section 2 of the paper for an arbitrary symmetric inverse metric
`G = b⁻¹` over any field `R` of characteristic zero (in practice `ℝ`, and `ℂ` for Fourier modes).
Covectors are `Fin m → R` and covariant two-tensors are `Matrix (Fin m) (Fin m) R`.

* `bdotI G x y = b⁻¹(x, y)`, `qbI G ξ = q_b(ξ)`, `contrI G U x = U(x♯, ·)`, `trbI G U = tr_b U`,
  `ipbI G U W = ⟨U, W⟩_b`, `symI x y = x ⊙ y`, `frobI U W = Σ U_ac W_ac`.
* Each primitive has an exact matrix form (`bdotI_eq`, `contrI_eq`, `trbI_eq`, `ipbI_eq`), which is
  how linear covariance is proved later.

No assumption is made on `G` in the definitions; symmetry `SymM G` is a hypothesis of the lemmas
that need it.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

section Primitives

variable {R : Type*} [Field R] {m : ℕ}

/-- Exchanging two blocks of a four-fold sum. -/
lemma sum_block_swap {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → Fin m → Fin m → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := sum_congr rfl fun _ _ => sum_comm

/-- Symmetry of a square array over `R`: `A a c = A c a`. -/
def SymM (A : Matrix (Fin m) (Fin m) R) : Prop := ∀ a c, A a c = A c a

/-- The inverse-metric pairing `b⁻¹(x, y) = Σ_{a,c} G_ac x_a y_c`. -/
def bdotI (G : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) : R := ∑ a, ∑ c, G a c * x a * y c

/-- The quadratic form `q_b(ξ) = b⁻¹(ξ, ξ)`. -/
def qbI (G : Matrix (Fin m) (Fin m) R) (x : Fin m → R) : R := bdotI G x x

/-- The contraction `U_x = U(x♯, ·)`, `(U_x)_c = Σ_{a,d} G_ad x_a U_dc`. -/
def contrI (G U : Matrix (Fin m) (Fin m) R) (x : Fin m → R) : Fin m → R :=
  fun c => ∑ a, ∑ d, G a d * x a * U d c

/-- The metric trace `tr_b U = Σ_{a,c} G_ac U_ac`. -/
def trbI (G U : Matrix (Fin m) (Fin m) R) : R := ∑ a, ∑ c, G a c * U a c

/-- The metric inner product `⟨U, W⟩_b = Σ G_{a₁c₁} G_{a₂c₂} U_{a₁a₂} W_{c₁c₂}`. -/
def ipbI (G U W : Matrix (Fin m) (Fin m) R) : R :=
  ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂, G a₁ c₁ * G a₂ c₂ * U a₁ a₂ * W c₁ c₂

/-- The symmetrized product `x ⊙ y = x ⊗ y + y ⊗ x`. -/
def symI (x y : Fin m → R) : Matrix (Fin m) (Fin m) R := Matrix.of fun a c => x a * y c + y a * x c

/-- The Euclidean (Frobenius) pairing `Σ_{a,c} U_ac W_ac`. -/
def frobI (U W : Matrix (Fin m) (Fin m) R) : R := ∑ a, ∑ c, U a c * W a c

variable (G H U U' W W' : Matrix (Fin m) (Fin m) R) (x x' y y' z : Fin m → R) (r : R)

/-! ### Matrix forms -/

lemma bdotI_eq : bdotI G x y = x ⬝ᵥ (G *ᵥ y) := by
  simp only [bdotI, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma contrI_eq : contrI G U x = (x ᵥ* G) ᵥ* U := by
  funext c
  simp only [contrI, vecMul, dotProduct, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma trbI_eq : trbI G U = frobI G U := rfl

lemma frobI_comm : frobI U W = frobI W U := by
  unfold frobI; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma frobI_eq_trace : frobI U W = trace (U * Wᵀ) := by
  simp only [frobI, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

lemma ipbI_eq : ipbI G U W = frobI U (G * W * Gᵀ) := by
  simp only [ipbI, frobI, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-! ### Linearity -/

@[simp] lemma bdotI_add_left : bdotI G (x + x') y = bdotI G x y + bdotI G x' y := by
  simp only [bdotI, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_add_right : bdotI G x (y + y') = bdotI G x y + bdotI G x y' := by
  simp only [bdotI, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_sub_left : bdotI G (x - x') y = bdotI G x y - bdotI G x' y := by
  simp only [bdotI, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_sub_right : bdotI G x (y - y') = bdotI G x y - bdotI G x y' := by
  simp only [bdotI, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_smul_left : bdotI G (r • x) y = r * bdotI G x y := by
  simp only [bdotI, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_smul_right : bdotI G x (r • y) = r * bdotI G x y := by
  simp only [bdotI, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_neg_left : bdotI G (-x) y = - bdotI G x y := by
  simpa using bdotI_smul_left G x y (-1)
@[simp] lemma bdotI_neg_right : bdotI G x (-y) = - bdotI G x y := by
  simpa using bdotI_smul_right G x y (-1)
@[simp] lemma bdotI_zero_left : bdotI G 0 y = 0 := by simp [bdotI]
@[simp] lemma bdotI_zero_right : bdotI G x 0 = 0 := by simp [bdotI]

/-- Linearity of `bdotI` in the inverse metric. -/
@[simp] lemma bdotI_addG : bdotI (G + H) x y = bdotI G x y + bdotI H x y := by
  simp only [bdotI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_negG : bdotI (-G) x y = - bdotI G x y := by
  simp only [bdotI, Matrix.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma bdotI_smulG : bdotI (r • G) x y = r * bdotI G x y := by
  simp only [bdotI, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma contrI_add_left : contrI G (U + U') x = contrI G U x + contrI G U' x := by
  funext c; simp only [contrI, Pi.add_apply, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_sub_left : contrI G (U - U') x = contrI G U x - contrI G U' x := by
  funext c; simp only [contrI, Pi.sub_apply, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_smul_left : contrI G (r • U) x = r • contrI G U x := by
  funext c; simp only [contrI, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_neg_left : contrI G (-U) x = - contrI G U x := by
  simpa using contrI_smul_left G U x (-1)
@[simp] lemma contrI_zero_left : contrI G 0 x = 0 := by funext c; simp [contrI]
@[simp] lemma contrI_add_right : contrI G U (x + x') = contrI G U x + contrI G U x' := by
  funext c; simp only [contrI, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_sub_right : contrI G U (x - x') = contrI G U x - contrI G U x' := by
  funext c; simp only [contrI, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_smul_right : contrI G U (r • x) = r • contrI G U x := by
  funext c; simp only [contrI, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_neg_right : contrI G U (-x) = - contrI G U x := by
  simpa using contrI_smul_right G U x (-1)
@[simp] lemma contrI_zero_right : contrI G U 0 = 0 := by funext c; simp [contrI]
@[simp] lemma contrI_addG : contrI (G + H) U x = contrI G U x + contrI H U x := by
  funext c; simp only [contrI, Pi.add_apply, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma contrI_negG : contrI (-G) U x = - contrI G U x := by
  funext c; simp only [contrI, Pi.neg_apply, Matrix.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma trbI_add : trbI G (U + U') = trbI G U + trbI G U' := by
  simp only [trbI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma trbI_sub : trbI G (U - U') = trbI G U - trbI G U' := by
  simp only [trbI, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma trbI_smul : trbI G (r • U) = r * trbI G U := by
  simp only [trbI, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma trbI_neg : trbI G (-U) = - trbI G U := by simpa using trbI_smul G U (-1)
@[simp] lemma trbI_zero : trbI G 0 = 0 := by simp [trbI]
@[simp] lemma trbI_addG : trbI (G + H) U = trbI G U + trbI H U := by
  simp only [trbI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma trbI_negG : trbI (-G) U = - trbI G U := by
  simp only [trbI, Matrix.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma ipbI_add_left : ipbI G (U + U') W = ipbI G U W + ipbI G U' W := by
  simp only [ipbI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring
@[simp] lemma ipbI_sub_left : ipbI G (U - U') W = ipbI G U W - ipbI G U' W := by
  simp only [ipbI, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring
@[simp] lemma ipbI_smul_left : ipbI G (r • U) W = r * ipbI G U W := by
  simp only [ipbI, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring
@[simp] lemma ipbI_neg_left : ipbI G (-U) W = - ipbI G U W := by
  simpa using ipbI_smul_left G U W (-1)
@[simp] lemma ipbI_add_right : ipbI G U (W + W') = ipbI G U W + ipbI G U W' := by
  simp only [ipbI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring
@[simp] lemma ipbI_sub_right : ipbI G U (W - W') = ipbI G U W - ipbI G U W' := by
  simp only [ipbI, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring
@[simp] lemma ipbI_smul_right : ipbI G U (r • W) = r * ipbI G U W := by
  simp only [ipbI, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring
@[simp] lemma ipbI_neg_right : ipbI G U (-W) = - ipbI G U W := by
  simpa using ipbI_smul_right G U W (-1)
@[simp] lemma ipbI_zero_left : ipbI G 0 W = 0 := by simp [ipbI]
@[simp] lemma ipbI_zero_right : ipbI G U 0 = 0 := by simp [ipbI]

@[simp] lemma symI_add_left : symI (x + x') y = symI x y + symI x' y := by
  ext a c; simp only [symI, of_apply, Pi.add_apply, Matrix.add_apply]; ring
@[simp] lemma symI_add_right : symI x (y + y') = symI x y + symI x y' := by
  ext a c; simp only [symI, of_apply, Pi.add_apply, Matrix.add_apply]; ring
@[simp] lemma symI_sub_left : symI (x - x') y = symI x y - symI x' y := by
  ext a c; simp only [symI, of_apply, Pi.sub_apply, Matrix.sub_apply]; ring
@[simp] lemma symI_sub_right : symI x (y - y') = symI x y - symI x y' := by
  ext a c; simp only [symI, of_apply, Pi.sub_apply, Matrix.sub_apply]; ring
@[simp] lemma symI_smul_left : symI (r • x) y = r • symI x y := by
  ext a c; simp only [symI, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
@[simp] lemma symI_smul_right : symI x (r • y) = r • symI x y := by
  ext a c; simp only [symI, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
@[simp] lemma symI_neg_left : symI (-x) y = - symI x y := by simpa using symI_smul_left x y (-1)
@[simp] lemma symI_neg_right : symI x (-y) = - symI x y := by simpa using symI_smul_right x y (-1)
@[simp] lemma symI_zero_left : symI 0 y = 0 := by ext; simp [symI]
@[simp] lemma symI_zero_right : symI x 0 = 0 := by ext; simp [symI]

lemma symI_comm : symI x y = symI y x := by ext a c; simp only [symI, of_apply]; ring

lemma symI_symM : SymM (symI x y) := fun a c => by simp only [symI, of_apply]; ring

@[simp] lemma frobI_add_left : frobI (U + U') W = frobI U W + frobI U' W := by
  simp only [frobI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frobI_smul_left : frobI (r • U) W = r * frobI U W := by
  simp only [frobI, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frobI_add_right : frobI U (W + W') = frobI U W + frobI U W' := by
  simp only [frobI, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frobI_smul_right : frobI U (r • W) = r * frobI U W := by
  simp only [frobI, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frobI_sub_right : frobI U (W - W') = frobI U W - frobI U W' := by
  simp only [frobI, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frobI_sub_left : frobI (U - U') W = frobI U W - frobI U' W := by
  simp only [frobI, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frobI_neg_right : frobI U (-W) = - frobI U W := by
  simpa using frobI_smul_right U W (-1)
@[simp] lemma frobI_zero_right : frobI U 0 = 0 := by simp [frobI]

lemma SymM.add {U W : Matrix (Fin m) (Fin m) R} (hU : SymM U) (hW : SymM W) : SymM (U + W) :=
  fun a c => by simp [hU a c, hW a c]
lemma SymM.sub {U W : Matrix (Fin m) (Fin m) R} (hU : SymM U) (hW : SymM W) : SymM (U - W) :=
  fun a c => by simp [hU a c, hW a c]
lemma SymM.smul {U : Matrix (Fin m) (Fin m) R} (s : R) (hU : SymM U) : SymM (s • U) :=
  fun a c => by simp [hU a c]
lemma SymM.neg {U : Matrix (Fin m) (Fin m) R} (hU : SymM U) : SymM (-U) :=
  fun a c => by simp [hU a c]

lemma SymM.transpose_eq {U : Matrix (Fin m) (Fin m) R} (hU : SymM U) : Uᵀ = U := by
  ext a c; exact hU c a

/-! ### Symmetric identities -/

variable {G U W}

lemma bdotI_comm (hG : SymM G) : bdotI G x y = bdotI G y x := by
  unfold bdotI; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hG]; ring

/-- `(x ⊙ y)(z♯, ·) = b⁻¹(x, z) y + b⁻¹(y, z) x`. -/
lemma contrI_symI (hG : SymM G) :
    contrI G (symI x y) z = bdotI G x z • y + bdotI G y z • x := by
  rw [bdotI_comm x z hG, bdotI_comm y z hG]
  funext c
  simp only [contrI, symI, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bdotI, mul_add,
    sum_add_distrib, sum_mul]
  congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `tr_b (x ⊙ y) = 2 b⁻¹(x, y)`. -/
lemma trbI_symI (hG : SymM G) : trbI G (symI x y) = 2 * bdotI G x y := by
  have h : trbI G (symI x y) = bdotI G x y + bdotI G y x := by
    simp only [trbI, bdotI, symI, of_apply, mul_add, sum_add_distrib]
    congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h, bdotI_comm y x hG]; ring

/-- `contrI` for symmetric `G` and `U` is `U(G x)`. -/
lemma contrI_eq_mulVec (hG : SymM G) (hU : SymM U) : contrI G U x = U *ᵥ (G *ᵥ x) := by
  rw [contrI_eq, ← mulVec_transpose, ← mulVec_transpose, hG.transpose_eq, hU.transpose_eq]

/-- `U(x♯, y♯)` is symmetric in `x, y` for symmetric `U`. -/
lemma bdotI_contrI_swap (hU : SymM U) :
    bdotI G y (contrI G U x) = bdotI G x (contrI G U y) := by
  simp only [bdotI, contrI, Finset.mul_sum]
  conv_rhs => rw [sum_block_swap]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun a' _ =>
    sum_congr rfl fun d _ => by rw [hU d c]; ring

lemma ipbI_comm (hG : SymM G) : ipbI G U W = ipbI G W U := by
  unfold ipbI
  conv_rhs => rw [sum_block_swap]
  exact sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => sum_congr rfl fun c₁ _ =>
    sum_congr rfl fun c₂ _ => by rw [hG c₁ a₁, hG c₂ a₂]; ring


/-- `U(x♯, y♯) = y · (G Uᵀ Gᵀ x)`, without any symmetry assumption. -/
lemma bdotI_contrI_eq : bdotI G y (contrI G U x) = y ⬝ᵥ ((G * Uᵀ * Gᵀ) *ᵥ x) := by
  rw [bdotI_eq, contrI_eq, vecMul_vecMul, ← mulVec_transpose, mulVec_mulVec, transpose_mul,
    Matrix.mul_assoc]

/-- For a symmetric array, `x · (M y) = y · (M x)`. -/
lemma dotProduct_mulVec_symm {M : Matrix (Fin m) (Fin m) R} (hM : SymM M) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.transpose_eq, dotProduct_comm]

lemma frobI_symI_left (M : Matrix (Fin m) (Fin m) R) :
    frobI (symI x y) M = x ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (M *ᵥ x) := by
  simp only [frobI, symI, of_apply, dotProduct, mulVec, add_mul, sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma SymM.mul_mul_transpose (hW : SymM W) (G : Matrix (Fin m) (Fin m) R) :
    SymM (G * W * Gᵀ) := by
  intro a c
  have h := congrFun (congrFun (show (G * W * Gᵀ)ᵀ = G * W * Gᵀ by
    rw [transpose_mul, transpose_mul, transpose_transpose, hW.transpose_eq, Matrix.mul_assoc])
    c) a
  simpa [Matrix.transpose_apply] using h

/-- `⟨x ⊙ y, W⟩_b = 2 b⁻¹(y, W_x)` for symmetric `W`. -/
lemma ipbI_symI_left (hW : SymM W) :
    ipbI G (symI x y) W = 2 * bdotI G y (contrI G W x) := by
  rw [ipbI_eq, frobI_symI_left, bdotI_contrI_eq, hW.transpose_eq,
    dotProduct_mulVec_symm x y (hW.mul_mul_transpose G)]
  ring

lemma ipbI_symI_right (hG : SymM G) (hU : SymM U) :
    ipbI G U (symI x y) = 2 * bdotI G y (contrI G U x) := by
  rw [ipbI_comm hG, ipbI_symI_left x y hU]

/-! ### Inserting a matrix between two inverse metrics -/

/-- `b⁻¹ H b⁻¹` paired with two covectors is `H(x♯, y♯)`. -/
lemma bdotI_mulG : bdotI (G * H * G) x y = bdotI G (contrI G H x) y := by
  rw [bdotI_eq, bdotI_eq, contrI_eq, ← dotProduct_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma contrI_mulG : contrI (G * H * G) U x = contrI G U (contrI G H x) := by
  rw [contrI_eq, contrI_eq, contrI_eq, vecMul_vecMul, vecMul_vecMul, vecMul_vecMul,
    vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc]

lemma trbI_mulG (hG : SymM G) : trbI (G * H * G) U = ipbI G H U := by
  simp only [trbI, ipbI, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [sum_block_swap]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hG a]; ring

end Primitives

end VacuumTransport

end
