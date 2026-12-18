module

public import VacuumTransport.Defs

/-!
# The Einstein `ΓΓ` action Hessian on Minkowski space: `(M3)–(M5)`

We work on `ℝ^m` with the flat Minkowski metric `b = diag(-1, +1, …, +1)` (so `b = b⁻¹` and
`j_b = √|det b| = 1`).  Covectors are `Fin m → ℝ`, covariant two-tensors are `m × m` real
matrices.  Metric contractions are written with the inverse metric `b⁻¹ = diag(η)`, alongside the
Euclidean Frobenius pairing `frob`:

* `bdot x y = b⁻¹(x, y)`, `qb ξ = q_b(ξ)`;
* `contr U ξ = U(ξ♯, ·) = U_ξ`, `bdot ξ (contr U ξ) = U_{ξξ}`;
* `trb U = tr_b U`, `ipb U W = ⟨U, W⟩_b`;
* `sym ξ v = ξ ⊙ v = ξ ⊗ v + v ⊗ ξ`;
* `frob U W = Σ U_ab W_ab` (Euclidean Frobenius pairing).

The bilinear symbol (`Pform`) is exactly the displayed polarisation of `(M3)` in the paper:
`j_b⁻¹ P_b(ξ)(U,W) = ⟨U_ξ,W_ξ⟩_b − ½ q ⟨U,W⟩_b − ½ U_{ξξ} tr W − ½ W_{ξξ} tr U + ½ q tr U tr W`,
and `ggDensity` proves that it is the polarisation of the `ΓΓ` density with
`∂_α g_cd ↦ ξ_α U_cd`.  `Pop ξ U` is the (contravariant) operator satisfying
`frob W (Pop ξ U) = Pform ξ U W` for symmetric `W`.

The definitions themselves live in `VacuumTransport.Defs`.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

@[simp] lemma η_mul_self (i : Fin m) : η i * η i = 1 := by
  unfold η; split_ifs <;> norm_num

lemma η_zero : η (0 : Fin m) = -1 := by simp [η]

lemma η_ne_zero {i : Fin m} (h : i ≠ 0) : η i = 1 := by simp [η, h]

/-! ### Linearity of the primitive contractions -/

section prim

lemma bdot_comm (x y : Cov m) : bdot x y = bdot y x := by
  unfold bdot; exact sum_congr rfl fun _ _ => by ring

@[simp] lemma bdot_add_left (x x' y : Cov m) : bdot (x + x') y = bdot x y + bdot x' y := by
  unfold bdot; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

@[simp] lemma bdot_add_right (x y y' : Cov m) : bdot x (y + y') = bdot x y + bdot x y' := by
  rw [bdot_comm, bdot_add_left, bdot_comm y, bdot_comm y']

@[simp] lemma bdot_sub_left (x x' y : Cov m) : bdot (x - x') y = bdot x y - bdot x' y := by
  unfold bdot; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring

@[simp] lemma bdot_sub_right (x y y' : Cov m) : bdot x (y - y') = bdot x y - bdot x y' := by
  rw [bdot_comm, bdot_sub_left, bdot_comm y, bdot_comm y']

@[simp] lemma bdot_smul_left (r : ℝ) (x y : Cov m) : bdot (r • x) y = r * bdot x y := by
  unfold bdot; rw [mul_sum]; exact sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma bdot_smul_right (r : ℝ) (x y : Cov m) : bdot x (r • y) = r * bdot x y := by
  rw [bdot_comm, bdot_smul_left, bdot_comm]

@[simp] lemma bdot_neg_left (x y : Cov m) : bdot (-x) y = - bdot x y := by
  have := bdot_smul_left (-1) x y; simpa using this

@[simp] lemma bdot_neg_right (x y : Cov m) : bdot x (-y) = - bdot x y := by
  rw [bdot_comm, bdot_neg_left, bdot_comm]

@[simp] lemma bdot_zero_left (y : Cov m) : bdot 0 y = 0 := by simp [bdot]
@[simp] lemma bdot_zero_right (y : Cov m) : bdot y 0 = 0 := by simp [bdot]

@[simp] lemma contr_add_left (U U' : Mat m) (x : Cov m) :
    contr (U + U') x = contr U x + contr U' x := by
  funext c; simp only [contr, Pi.add_apply, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma contr_sub_left (U U' : Mat m) (x : Cov m) :
    contr (U - U') x = contr U x - contr U' x := by
  funext c; simp only [contr, Pi.sub_apply, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma contr_smul_left (r : ℝ) (U : Mat m) (x : Cov m) :
    contr (r • U) x = r • contr U x := by
  funext c; simp only [contr, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma contr_neg_left (U : Mat m) (x : Cov m) : contr (-U) x = - contr U x := by
  have := contr_smul_left (-1) U x; simpa using this

@[simp] lemma contr_add_right (U : Mat m) (x x' : Cov m) :
    contr U (x + x') = contr U x + contr U x' := by
  funext c; simp only [contr, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma contr_sub_right (U : Mat m) (x x' : Cov m) :
    contr U (x - x') = contr U x - contr U x' := by
  funext c; simp only [contr, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma contr_smul_right (r : ℝ) (U : Mat m) (x : Cov m) :
    contr U (r • x) = r • contr U x := by
  funext c; simp only [contr, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma contr_neg_right (U : Mat m) (x : Cov m) : contr U (-x) = - contr U x := by
  have := contr_smul_right (-1) U x; simpa using this

@[simp] lemma contr_zero_left (x : Cov m) : contr (0 : Mat m) x = 0 := by
  funext c; simp [contr]

@[simp] lemma contr_zero_right (U : Mat m) : contr U (0 : Cov m) = 0 := by
  funext c; simp [contr]

@[simp] lemma trb_add (U U' : Mat m) : trb (U + U') = trb U + trb U' := by
  simp only [trb, Matrix.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

@[simp] lemma trb_sub (U U' : Mat m) : trb (U - U') = trb U - trb U' := by
  simp only [trb, Matrix.sub_apply, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

@[simp] lemma trb_smul (r : ℝ) (U : Mat m) : trb (r • U) = r * trb U := by
  simp only [trb, Matrix.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

@[simp] lemma trb_neg (U : Mat m) : trb (-U) = - trb U := by
  have := trb_smul (-1) U; simpa using this

@[simp] lemma trb_zero : trb (0 : Mat m) = 0 := by simp [trb]

lemma ipb_comm (U W : Mat m) : ipb U W = ipb W U := by
  unfold ipb; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma ipb_add_left (U U' W : Mat m) : ipb (U + U') W = ipb U W + ipb U' W := by
  simp only [ipb, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma ipb_sub_left (U U' W : Mat m) : ipb (U - U') W = ipb U W - ipb U' W := by
  simp only [ipb, Matrix.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma ipb_smul_left (r : ℝ) (U W : Mat m) : ipb (r • U) W = r * ipb U W := by
  simp only [ipb, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma ipb_add_right (U W W' : Mat m) : ipb U (W + W') = ipb U W + ipb U W' := by
  rw [ipb_comm, ipb_add_left, ipb_comm W, ipb_comm W']

@[simp] lemma ipb_sub_right (U W W' : Mat m) : ipb U (W - W') = ipb U W - ipb U W' := by
  rw [ipb_comm, ipb_sub_left, ipb_comm W, ipb_comm W']

@[simp] lemma ipb_smul_right (r : ℝ) (U W : Mat m) : ipb U (r • W) = r * ipb U W := by
  rw [ipb_comm, ipb_smul_left, ipb_comm]

@[simp] lemma ipb_zero_left (W : Mat m) : ipb 0 W = 0 := by simp [ipb]
@[simp] lemma ipb_zero_right (W : Mat m) : ipb W 0 = 0 := by simp [ipb]

@[simp] lemma sym_add_right (x y y' : Cov m) : sym x (y + y') = sym x y + sym x y' := by
  ext a c; simp only [sym, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; ring

@[simp] lemma sym_add_left (x x' y : Cov m) : sym (x + x') y = sym x y + sym x' y := by
  ext a c; simp only [sym, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; ring

@[simp] lemma sym_sub_right (x y y' : Cov m) : sym x (y - y') = sym x y - sym x y' := by
  ext a c; simp only [sym, Matrix.of_apply, Pi.sub_apply, Matrix.sub_apply]; ring

@[simp] lemma sym_sub_left (x x' y : Cov m) : sym (x - x') y = sym x y - sym x' y := by
  ext a c; simp only [sym, Matrix.of_apply, Pi.sub_apply, Matrix.sub_apply]; ring

@[simp] lemma sym_smul_right (r : ℝ) (x y : Cov m) : sym x (r • y) = r • sym x y := by
  ext a c; simp only [sym, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp] lemma sym_smul_left (r : ℝ) (x y : Cov m) : sym (r • x) y = r • sym x y := by
  ext a c; simp only [sym, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp] lemma sym_neg_right (x y : Cov m) : sym x (-y) = - sym x y := by
  have := sym_smul_right (-1) x y; simpa using this

@[simp] lemma sym_neg_left (x y : Cov m) : sym (-x) y = - sym x y := by
  have := sym_smul_left (-1) x y; simpa using this

@[simp] lemma sym_zero_right (x : Cov m) : sym x 0 = 0 := by ext; simp [sym]
@[simp] lemma sym_zero_left (x : Cov m) : sym 0 x = 0 := by ext; simp [sym]

lemma sym_comm (x y : Cov m) : sym x y = sym y x := by
  ext a c; simp only [sym, Matrix.of_apply]; ring

lemma sym_isSymm (x y : Cov m) : IsSymmM (sym x y) := by
  intro a c; simp only [sym, Matrix.of_apply]; ring

lemma isSymm_add {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) : IsSymmM (U + W) := by
  intro a c; simp [hU a c, hW a c]

lemma isSymm_sub {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) : IsSymmM (U - W) := by
  intro a c; simp [hU a c, hW a c]

lemma isSymm_smul (r : ℝ) {U : Mat m} (hU : IsSymmM U) : IsSymmM (r • U) := by
  intro a c; simp [hU a c]

/-- `(x ⊙ y)(z♯, ·) = b⁻¹(x,z) y + b⁻¹(y,z) x`. -/
lemma contr_sym (x y z : Cov m) : contr (sym x y) z = bdot x z • y + bdot y z • x := by
  funext c
  simp only [contr, sym, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bdot,
    mul_add, sum_add_distrib, sum_mul]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

/-- `tr_b(x ⊙ y) = 2 b⁻¹(x, y)`. -/
lemma trb_sym (x y : Cov m) : trb (sym x y) = 2 * bdot x y := by
  simp only [trb, sym, Matrix.of_apply, bdot, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- `U(x♯, y♯)` is symmetric in `x, y` for a symmetric `U`. -/
lemma bdot_contr_swap {U : Mat m} (hU : IsSymmM U) (x y : Cov m) :
    bdot y (contr U x) = bdot x (contr U y) := by
  simp only [bdot, contr, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hU c a]; ring

/-- `⟨x ⊙ y, W⟩_b = 2 b⁻¹(y, W_x)` for symmetric `W`. -/
lemma ipb_sym_left {W : Mat m} (hW : IsSymmM W) (x y : Cov m) :
    ipb (sym x y) W = 2 * bdot y (contr W x) := by
  simp only [ipb, sym, Matrix.of_apply, bdot, contr, mul_sum, mul_add, add_mul, sum_add_distrib]
  have h1 : ∑ a, ∑ c, η a * η c * (y a * x c) * W a c
      = ∑ a, ∑ c, η c * y c * (η a * x a * W a c) := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hW c a]; ring
  have h2 : ∑ a, ∑ c, η a * η c * (x a * y c) * W a c
      = ∑ a, ∑ c, η c * y c * (η a * x a * W a c) := by
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
  rw [h1, h2, sum_comm (f := fun a c => η c * y c * (η a * x a * W a c)), ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma ipb_sym_right {U : Mat m} (hU : IsSymmM U) (x y : Cov m) :
    ipb U (sym x y) = 2 * bdot y (contr U x) := by
  rw [ipb_comm, ipb_sym_left hU]

end prim

/-! ### The bilinear Hessian symbol and the Hessian operator -/

section ops

lemma frob_Pop (ξ : Cov m) (U : Mat m) {W : Mat m} (hW : IsSymmM W) :
    frob W (Pop ξ U) = Pform ξ U W := by
  have key : ∀ X : Cov m, bdot X (contr W ξ) = ∑ c, ∑ d, η c * X c * (η d * ξ d * W d c) := by
    intro X; simp only [bdot, contr, mul_sum]
  have e1 : ∑ d, ∑ c, W d c * (η d * η c * ξ d * contr U ξ c)
      = bdot (contr U ξ) (contr W ξ) := by
    generalize contr U ξ = X; rw [key, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e2 : ∑ d, ∑ c, W d c * (η d * η c * ξ c * contr U ξ d)
      = bdot (contr U ξ) (contr W ξ) := by
    generalize contr U ξ = X; rw [key]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hW]; ring
  have e3 : ∑ d, ∑ c, W d c * (η d * η c * U d c) = ipb U W := by
    simp only [ipb]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e4 : ∑ d, ∑ c, W d c * (η d * η c * ξ d * ξ c) = bdot ξ (contr W ξ) := by
    rw [key, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e5 : ∑ d, ∑ c, W d c * (if d = c then η d else 0) = trb W := by
    simp only [trb, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun _ _ => by ring
  have : frob W (Pop ξ U) = (1/2) * (∑ d, ∑ c, W d c * (η d * η c * ξ d * contr U ξ c))
      + (1/2) * (∑ d, ∑ c, W d c * (η d * η c * ξ c * contr U ξ d))
      - qb ξ / 2 * (∑ d, ∑ c, W d c * (η d * η c * U d c))
      - trb U / 2 * (∑ d, ∑ c, W d c * (η d * η c * ξ d * ξ c))
      + (qb ξ * trb U - bdot ξ (contr U ξ)) / 2 * (∑ d, ∑ c, W d c * (if d = c then η d else 0))
      := by
    simp only [frob, Pop, Matrix.of_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this, e1, e2, e3, e4, e5]; unfold Pform; ring

/-- **Self-adjointness** of the bilinear symbol (for all two-tensors). -/
theorem Pform_symm (ξ : Cov m) (U W : Mat m) : Pform ξ U W = Pform ξ W U := by
  unfold Pform; rw [bdot_comm (contr U ξ), ipb_comm]; ring

/-- **Self-adjointness** of the Hessian operator under the Frobenius pairing. -/
theorem frob_Pop_symm (ξ : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    frob W (Pop ξ U) = frob U (Pop ξ W) := by
  rw [frob_Pop ξ U hW, frob_Pop ξ W hU, Pform_symm]

lemma Pop_isSymm (ξ : Cov m) {U : Mat m} (hU : IsSymmM U) : IsSymmM (Pop ξ U) := by
  intro d c
  simp only [Pop, Matrix.of_apply, hU d c]
  by_cases h : d = c
  · subst h; ring
  · simp only [h, Ne.symm h, ite_false]; ring

@[simp] lemma Pform_add_left (ξ : Cov m) (U U' W : Mat m) :
    Pform ξ (U + U') W = Pform ξ U W + Pform ξ U' W := by
  simp only [Pform, contr_add_left, bdot_add_left, bdot_add_right, ipb_add_left, trb_add]; ring

@[simp] lemma Pform_sub_left (ξ : Cov m) (U U' W : Mat m) :
    Pform ξ (U - U') W = Pform ξ U W - Pform ξ U' W := by
  simp only [Pform, contr_sub_left, bdot_sub_left, bdot_sub_right, ipb_sub_left, trb_sub]; ring

@[simp] lemma Pform_smul_left (ξ : Cov m) (r : ℝ) (U W : Mat m) :
    Pform ξ (r • U) W = r * Pform ξ U W := by
  simp only [Pform, contr_smul_left, bdot_smul_left, bdot_smul_right, ipb_smul_left, trb_smul]; ring

@[simp] lemma Pform_add_right (ξ : Cov m) (U W W' : Mat m) :
    Pform ξ U (W + W') = Pform ξ U W + Pform ξ U W' := by
  rw [Pform_symm, Pform_add_left, Pform_symm ξ W, Pform_symm ξ W']

@[simp] lemma Pform_sub_right (ξ : Cov m) (U W W' : Mat m) :
    Pform ξ U (W - W') = Pform ξ U W - Pform ξ U W' := by
  rw [Pform_symm, Pform_sub_left, Pform_symm ξ W, Pform_symm ξ W']

@[simp] lemma Pform_smul_right (ξ : Cov m) (r : ℝ) (U W : Mat m) :
    Pform ξ U (r • W) = r * Pform ξ U W := by
  rw [Pform_symm, Pform_smul_left, Pform_symm]

@[simp] lemma Pop_add (ξ : Cov m) (U U' : Mat m) : Pop ξ (U + U') = Pop ξ U + Pop ξ U' := by
  ext d c; simp only [Pop, Matrix.of_apply, Matrix.add_apply, contr_add_left, Pi.add_apply,
    trb_add, bdot_add_right]; ring

@[simp] lemma Pop_sub (ξ : Cov m) (U U' : Mat m) : Pop ξ (U - U') = Pop ξ U - Pop ξ U' := by
  ext d c; simp only [Pop, Matrix.of_apply, Matrix.sub_apply, contr_sub_left, Pi.sub_apply,
    trb_sub, bdot_sub_right]; ring

@[simp] lemma Pop_smul (ξ : Cov m) (r : ℝ) (U : Mat m) : Pop ξ (r • U) = r • Pop ξ U := by
  ext d c; simp only [Pop, Matrix.of_apply, Matrix.smul_apply, contr_smul_left, Pi.smul_apply,
    trb_smul, bdot_smul_right, smul_eq_mul]; ring

@[simp] lemma Pop_zero (ξ : Cov m) : Pop ξ (0 : Mat m) = 0 := by
  have := Pop_smul ξ 0 0; simpa using this

/-- **Gauge invariance** `P_b(ξ)(ξ ⊙ v) = 0`, as an identity of operators, for all `ξ, v`. -/
theorem Pop_gauge (ξ v : Cov m) : Pop ξ (sym ξ v) = 0 := by
  ext d c
  simp only [Pop, Matrix.of_apply, contr_sym, trb_sym, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, bdot_add_right, bdot_smul_right, Matrix.zero_apply]
  simp only [sym, Matrix.of_apply, qb, bdot_comm v ξ]
  ring

/-- Gauge invariance for the bilinear form, in either slot. -/
theorem Pform_gauge_left (ξ v : Cov m) {W : Mat m} (hW : IsSymmM W) :
    Pform ξ (sym ξ v) W = 0 := by
  rw [← frob_Pop _ _ hW, Pop_gauge]; simp [frob]

theorem Pform_gauge_right (ξ v : Cov m) {U : Mat m} (hU : IsSymmM U) :
    Pform ξ U (sym ξ v) = 0 := by
  rw [Pform_symm]; exact Pform_gauge_left ξ v hU

/-- The Hessian symbol is quadratic in `ξ`: exact expansion along a line. -/
theorem Pform_line (ξ ζ : Cov m) (t : ℝ) (U W : Mat m) :
    Pform (ξ + t • ζ) U W = Pform ξ U W + t * dP ξ ζ U W + t ^ 2 * Pform ζ U W := by
  simp only [Pform, dP, qb, contr_add_right, contr_smul_right, bdot_add_left, bdot_add_right,
    bdot_smul_left, bdot_smul_right, bdot_comm ζ ξ]; ring

/-- `dP ξ ζ` is the directional derivative of `ξ ↦ P_b(ξ)(U, W)` in direction `ζ`. -/
theorem hasDerivAt_Pform (ξ ζ : Cov m) (U W : Mat m) :
    HasDerivAt (fun t : ℝ => Pform (ξ + t • ζ) U W) (dP ξ ζ U W) 0 := by
  have h : (fun t : ℝ => Pform (ξ + t • ζ) U W)
      = fun t => Pform ξ U W + t * dP ξ ζ U W + t ^ 2 * Pform ζ U W := by
    funext t; exact Pform_line ξ ζ t U W
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => t * dP ξ ζ U W) (dP ξ ζ U W) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dP ξ ζ U W)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * Pform ζ U W) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (Pform ζ U W))
  have h3 := ((hasDerivAt_const (0 : ℝ) (Pform ξ U W)).add h1).add h2
  convert h3 using 1; ring

lemma dP_self (ξ : Cov m) (U W : Mat m) : dP ξ ξ U W = 2 * Pform ξ U W := by
  unfold dP Pform qb; ring

lemma dP_comm (ξ ζ : Cov m) (U W : Mat m) : dP ξ ζ U W = dP ζ ξ U W := by
  unfold dP; rw [bdot_comm ζ ξ]; ring

/-- `dP` is symmetric in the two tensor slots, for all two-tensors. -/
theorem dP_symm (ξ ζ : Cov m) (U W : Mat m) : dP ξ ζ U W = dP ξ ζ W U := by
  unfold dP; rw [bdot_comm (contr U ζ), bdot_comm (contr U ξ), ipb_comm]; ring

@[simp] lemma dP_add_left (ξ ζ : Cov m) (U U' W : Mat m) :
    dP ξ ζ (U + U') W = dP ξ ζ U W + dP ξ ζ U' W := by
  simp only [dP, contr_add_left, bdot_add_left, bdot_add_right, ipb_add_left, trb_add]; ring

@[simp] lemma dP_sub_left (ξ ζ : Cov m) (U U' W : Mat m) :
    dP ξ ζ (U - U') W = dP ξ ζ U W - dP ξ ζ U' W := by
  simp only [dP, contr_sub_left, bdot_sub_left, bdot_sub_right, ipb_sub_left, trb_sub]; ring

@[simp] lemma dP_smul_left (ξ ζ : Cov m) (r : ℝ) (U W : Mat m) :
    dP ξ ζ (r • U) W = r * dP ξ ζ U W := by
  simp only [dP, contr_smul_left, bdot_smul_left, bdot_smul_right, ipb_smul_left, trb_smul]; ring

@[simp] lemma dP_add_right (ξ ζ : Cov m) (U W W' : Mat m) :
    dP ξ ζ U (W + W') = dP ξ ζ U W + dP ξ ζ U W' := by
  rw [dP_symm, dP_add_left, dP_symm _ _ W, dP_symm _ _ W']

@[simp] lemma dP_sub_right (ξ ζ : Cov m) (U W W' : Mat m) :
    dP ξ ζ U (W - W') = dP ξ ζ U W - dP ξ ζ U W' := by
  rw [dP_symm, dP_sub_left, dP_symm _ _ W, dP_symm _ _ W']

@[simp] lemma dP_smul_right (ξ ζ : Cov m) (r : ℝ) (U W : Mat m) :
    dP ξ ζ U (r • W) = r * dP ξ ζ U W := by
  rw [dP_symm, dP_smul_left, dP_symm]

@[simp] lemma dP_add_dir (ξ ζ ζ' : Cov m) (U W : Mat m) :
    dP ξ (ζ + ζ') U W = dP ξ ζ U W + dP ξ ζ' U W := by
  simp only [dP, contr_add_right, bdot_add_left, bdot_add_right]; ring

@[simp] lemma dP_sub_dir (ξ ζ ζ' : Cov m) (U W : Mat m) :
    dP ξ (ζ - ζ') U W = dP ξ ζ U W - dP ξ ζ' U W := by
  simp only [dP, contr_sub_right, bdot_sub_left, bdot_sub_right]; ring

@[simp] lemma dP_smul_dir (ξ ζ : Cov m) (r : ℝ) (U W : Mat m) :
    dP ξ (r • ζ) U W = r * dP ξ ζ U W := by
  simp only [dP, contr_smul_right, bdot_smul_left, bdot_smul_right]; ring

/-- `dP` is odd in the base covector: `D P_b(-n) = - D P_b(n)`. -/
theorem dP_neg_base (ξ ζ : Cov m) (U W : Mat m) : dP (-ξ) ζ U W = - dP ξ ζ U W := by
  rw [dP_comm, dP_comm ξ]
  have := dP_smul_dir ζ ξ (-1) U W
  simpa using this

/-- **Differentiated gauge identity**: differentiating `P_b(ξ)(ξ ⊙ v) = 0` in `ξ`. -/
theorem dP_gauge (ξ ζ v : Cov m) {W : Mat m} (hW : IsSymmM W) :
    dP ξ ζ (sym ξ v) W + Pform ξ (sym ζ v) W = 0 := by
  simp only [dP, Pform, contr_sym, trb_sym, bdot_add_left, bdot_add_right, bdot_smul_left,
    bdot_smul_right, ipb_sym_left hW, qb, bdot_comm v ξ, bdot_comm v ζ, bdot_comm ζ ξ,
    bdot_contr_swap hW ξ ζ]
  ring

end ops

/-! ### Linearised Ricci symbol and trace reversal -/

section ricci

lemma η_cases (i : Fin m) : η i = -1 ∨ η i = 1 := by
  unfold η; split_ifs <;> simp

lemma trb_bmat : trb (bmat : Mat m) = m := by
  simp [trb, bmat]

lemma raise_raise (X : Mat m) : raise (raise X) = X := by
  ext a c; simp only [raise, Matrix.of_apply]
  rcases η_cases a with h | h <;> rcases η_cases c with h' | h' <;> rw [h, h'] <;> ring

@[simp] lemma raise_neg (X : Mat m) : raise (-X) = - raise X := by
  ext a c; simp [raise]

@[simp] lemma raise_add (X Y : Mat m) : raise (X + Y) = raise X + raise Y := by
  ext a c; simp only [raise, Matrix.of_apply, Matrix.add_apply]; ring

@[simp] lemma raise_smul (r : ℝ) (X : Mat m) : raise (r • X) = r • raise X := by
  ext a c; simp only [raise, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp] lemma raise_zero : raise (0 : Mat m) = 0 := by ext; simp [raise]

@[simp] lemma trRevInv_neg (X : Mat m) : trRevInv (-X) = - trRevInv X := by
  ext a c; simp [trRevInv]; ring

@[simp] lemma trRevInv_add (X Y : Mat m) : trRevInv (X + Y) = trRevInv X + trRevInv Y := by
  ext a c; simp only [trRevInv, trb_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

@[simp] lemma trRevInv_smul (r : ℝ) (X : Mat m) : trRevInv (r • X) = r • trRevInv X := by
  ext a c; simp only [trRevInv, trb_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp] lemma trRevInv_zero : trRevInv (0 : Mat m) = 0 := by ext; simp [trRevInv]

/-- Trace reversal is invertible for `m ≠ 2` (in particular for every `m ≥ 3`). -/
theorem trRev_trRevInv (hm : (m : ℝ) ≠ 2) (X : Mat m) : trRev (trRevInv X) = X := by
  have h2 : (m : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hm
  ext a c
  simp only [trRev, trRevInv, trb_sub, trb_smul, trb_bmat, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  field_simp; ring

theorem trRevInv_trRev (hm : (m : ℝ) ≠ 2) (X : Mat m) : trRevInv (trRev X) = X := by
  have h2 : (m : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hm
  ext a c
  simp only [trRev, trRevInv, trb_sub, trb_smul, trb_bmat, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  field_simp; ring

lemma trb_Ric (ξ : Cov m) (U : Mat m) :
    trb (Ric ξ U) = qb ξ * trb U - bdot ξ (contr U ξ) := by
  rw [trb]
  simp only [Ric, Matrix.of_apply]
  have h1 : trb U = ∑ a, η a * U a a := rfl
  have h2 : qb ξ = ∑ a, η a * ξ a * ξ a := rfl
  have h3 : bdot ξ (contr U ξ) = ∑ a, η a * ξ a * contr U ξ a := rfl
  set s := qb ξ
  set t := trb U
  calc _ = (s * ∑ a, η a * U a a + t * ∑ a, η a * ξ a * ξ a
          - 2 * ∑ a, η a * ξ a * contr U ξ a) / 2 := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← h1, ← h2, ← h3]; ring

/-- `P_b(ξ)` is minus the raised trace reversal of the linearised Ricci symbol. -/
theorem Pop_eq_neg_raise_trRev_Ric (ξ : Cov m) (U : Mat m) :
    Pop ξ U = - raise (trRev (Ric ξ U)) := by
  ext d c
  simp only [Pop, raise, trRev, trb_Ric, Matrix.of_apply, Matrix.neg_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Ric, bmat, Matrix.of_apply]
  by_cases h : d = c
  · subst h; simp only [ite_true]
    rcases η_cases d with h' | h' <;> rw [h'] <;> ring
  · simp only [h, ite_false]; ring

/-- The linearised Ricci symbol is an invertible linear function of `P_b(ξ)U` (no division by
`q_b(ξ)`). -/
theorem Ric_eq_neg_trRevInv_raise_Pop (hm : (m : ℝ) ≠ 2) (ξ : Cov m) (U : Mat m) :
    Ric ξ U = - trRevInv (raise (Pop ξ U)) := by
  rw [Pop_eq_neg_raise_trRev_Ric, raise_neg, raise_raise, trRevInv_neg, trRevInv_trRev hm, neg_neg]

lemma Pop_eq_zero_iff_Ric (hm : (m : ℝ) ≠ 2) (ξ : Cov m) (U : Mat m) :
    Pop ξ U = 0 ↔ Ric ξ U = 0 := by
  constructor
  · intro h; rw [Ric_eq_neg_trRevInv_raise_Pop hm, h]; simp
  · intro h; rw [Pop_eq_neg_raise_trRev_Ric, h]; ext; simp [trRev, raise]

/-- `2 Ric'_b(ξ)U = q_b(ξ) U − ξ ⊙ (U_ξ − ½ tr_b U ξ)`: everything except `q U` is pure gauge. -/
theorem two_Ric (ξ : Cov m) (U : Mat m) :
    (2 : ℝ) • Ric ξ U = qb ξ • U - sym ξ (contr U ξ - (trb U / 2) • ξ) := by
  ext a c
  simp only [Ric, sym, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Off-cone gauge vector `Y` and recovery map `Φ`. -/
def Yof (ξ : Cov m) (U : Mat m) : Cov m := (qb ξ)⁻¹ • (contr U ξ - (trb U / 2) • ξ)
def Phi (ξ : Cov m) (X : Mat m) : Mat m := (-(2 / qb ξ)) • trRevInv (raise X)

/-- **Off-cone decomposition** `U = ξ ⊙ Y(U) + Φ(P_b(ξ)U)` (`q_b(ξ) ≠ 0`, constructive). -/
theorem decomp_offcone (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ ≠ 0) (U : Mat m) :
    U = sym ξ (Yof ξ U) + Phi ξ (Pop ξ U) := by
  have h := two_Ric ξ U
  rw [Ric_eq_neg_trRevInv_raise_Pop hm] at h
  ext a c
  have hac := congrFun (congrFun h a) c
  simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul] at hac
  simp only [Yof, Phi, sym_smul_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (-1 : ℝ) * hac

/-- **Off the cone `ker P_b(ξ) = 𝒢_ξ`**. -/
theorem kernel_offcone (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ ≠ 0) {U : Mat m}
    (hP : Pop ξ U = 0) : U = sym ξ (Yof ξ U) := by
  have := decomp_offcone hm hq U
  rw [hP] at this; simpa [Phi] using this

end ricci

/-! ### The null cone: transverse part `(M4)` and the derivative identity `(M5)` -/

section null

lemma qb_eq_sum_sq (ξ : Cov m) : qb ξ = ∑ i, ξ i ^ 2 - 2 * ξ 0 ^ 2 := by
  have : ∀ i, η i * ξ i * ξ i = ξ i ^ 2 - (if i = 0 then 2 * ξ i ^ 2 else 0) := by
    intro i; unfold η; split_ifs <;> ring
  simp only [qb, bdot, this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

/-- A nonzero null covector has nonzero time component. -/
lemma time_ne_zero_of_null {ξ : Cov m} (hq : qb ξ = 0) (hξ : ξ ≠ 0) : ξ 0 ≠ 0 := by
  intro h0
  apply hξ
  rw [qb_eq_sum_sq, h0] at hq
  have hs : ∑ i, ξ i ^ 2 = 0 := by linarith
  funext i
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (ξ i))).mp hs i (mem_univ i)
  simpa using this

/-- For `ξ 0 ≠ 0`, the time row of `U°` vanishes (without assuming `U` is symmetric). -/
lemma Ucirc_row {ξ : Cov m} (h0 : ξ 0 ≠ 0) (U : Mat m) (c : Fin m) : Ucirc ξ U 0 c = 0 := by
  simp only [Ucirc, Vg, sym, Matrix.sub_apply, Matrix.of_apply]
  field_simp; ring

lemma Ucirc_isSymm (ξ : Cov m) {U : Mat m} (hU : IsSymmM U) : IsSymmM (Ucirc ξ U) :=
  isSymm_sub hU (sym_isSymm _ _)

/-- For `ξ 0 ≠ 0` and symmetric `U`, the time column of `U°` also vanishes. -/
lemma Ucirc_col {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m} (hU : IsSymmM U) (c : Fin m) :
    Ucirc ξ U c 0 = 0 := by
  rw [Ucirc_isSymm ξ hU]; exact Ucirc_row h0 U c

lemma Pop_Ucirc (ξ : Cov m) (U : Mat m) : Pop ξ (Ucirc ξ U) = Pop ξ U := by
  simp [Ucirc, Pop_gauge]

lemma Ucirc_decomp (ξ : Cov m) (U : Mat m) : U = Ucirc ξ U + sym ξ (Vg ξ U) := by
  simp [Ucirc]

/-- On `ker P_b(ξ)` at `q_b(ξ) = 0`, the transverse part is trace-free and `ξ`-transverse. -/
theorem Ucirc_trace_transverse (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ = 0) (h0 : ξ 0 ≠ 0)
    {U : Mat m} (hU : IsSymmM U) (hP : Pop ξ U = 0) :
    trb (Ucirc ξ U) = 0 ∧ contr (Ucirc ξ U) ξ = 0 := by
  set V := Ucirc ξ U with hVdef
  have hR : Ric ξ V = 0 := (Pop_eq_zero_iff_Ric hm ξ V).mp (by rw [hVdef, Pop_Ucirc, hP])
  have hrow : ∀ c, V 0 c = 0 := Ucirc_row h0 U
  have hcol : ∀ c, V c 0 = 0 := Ucirc_col h0 hU
  have hc0 : contr V ξ 0 = 0 := by simp [contr, hcol]
  have htr : trb V = 0 := by
    have := congrFun (congrFun hR 0) 0
    simp only [Ric, Matrix.of_apply, Matrix.zero_apply, hq, hrow, hc0] at this
    have h2 : ξ 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
    have : trb V * ξ 0 ^ 2 = 0 := by linear_combination 2 * this
    exact (mul_eq_zero.mp this).resolve_right h2
  refine ⟨htr, ?_⟩
  funext c
  have := congrFun (congrFun hR 0) c
  simp only [Ric, Matrix.of_apply, Matrix.zero_apply, hq, hrow, hc0, htr] at this
  have : ξ 0 * contr V ξ c = 0 := by linear_combination -2 * this
  simpa [h0] using this

/-- **`(M5)`**: on the null kernel the `ξ`-derivative of the symbol is
`D_ζ P_b(ξ)(U, W) = −½ (D_ζ q_b(ξ)) ⟨U°, W°⟩_b`, with `D_ζ q_b(ξ) = 2 b⁻¹(ξ, ζ)`; gauge parts drop
out. -/
theorem dP_null_kernel (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ = 0) (hξ : ξ ≠ 0)
    {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop ξ U = 0) (hPW : Pop ξ W = 0)
    (ζ : Cov m) :
    dP ξ ζ U W = -(1 / 2) * (2 * bdot ξ ζ) * ipb (Ucirc ξ U) (Ucirc ξ W) := by
  have h0 := time_ne_zero_of_null hq hξ
  obtain ⟨htU, hcU⟩ := Ucirc_trace_transverse hm hq h0 hU hPU
  obtain ⟨htW, hcW⟩ := Ucirc_trace_transverse hm hq h0 hW hPW
  have hUc := Ucirc_isSymm ξ hU
  -- remove the gauge part of the first slot
  have g1 : dP ξ ζ (sym ξ (Vg ξ U)) W = 0 := by
    have := dP_gauge ξ ζ (Vg ξ U) hW
    rw [Pform_symm, ← frob_Pop _ _ (sym_isSymm _ _), hPW] at this
    simpa [frob] using this
  -- remove the gauge part of the second slot
  have g2 : dP ξ ζ (Ucirc ξ U) (sym ξ (Vg ξ W)) = 0 := by
    rw [dP_symm]
    have := dP_gauge ξ ζ (Vg ξ W) hUc
    rw [Pform_symm, ← frob_Pop _ _ (sym_isSymm _ _), Pop_Ucirc, hPU] at this
    simpa [frob] using this
  have key : dP ξ ζ (Ucirc ξ U) (Ucirc ξ W) = - bdot ξ ζ * ipb (Ucirc ξ U) (Ucirc ξ W) := by
    simp only [dP, hcU, hcW, htU, htW, bdot_zero_left, bdot_zero_right]; ring
  have hUe := Ucirc_decomp ξ U
  have hWe := Ucirc_decomp ξ W
  set U0 := Ucirc ξ U
  set W0 := Ucirc ξ W
  have step1 : dP ξ ζ U W = dP ξ ζ U0 W := by
    conv_lhs => rw [hUe]
    rw [dP_add_left, g1, add_zero]
  have step2 : dP ξ ζ U0 W = dP ξ ζ U0 W0 := by
    conv_lhs => rw [hWe]
    rw [dP_add_right, g2, add_zero]
  rw [step1, step2, key]; ring

/-- For `ξ 0 ≠ 0` and symmetric `U`, the physical transverse norm is a sum of squares (`U°` has
vanishing `T`-row and `T`-column). -/
theorem ipb_Ucirc_eq_sum_sq {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m} (hU : IsSymmM U) :
    ipb (Ucirc ξ U) (Ucirc ξ U) = ∑ a, ∑ c, (Ucirc ξ U a c) ^ 2 := by
  unfold ipb
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  by_cases ha : a = 0
  · subst ha; rw [Ucirc_row h0]; ring
  by_cases hc : c = 0
  · subst hc; rw [Ucirc_col h0 hU]; ring
  rw [η_ne_zero ha, η_ne_zero hc]; ring

theorem ipb_Ucirc_nonneg {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m} (hU : IsSymmM U) :
    0 ≤ ipb (Ucirc ξ U) (Ucirc ξ U) := by
  rw [ipb_Ucirc_eq_sum_sq h0 hU]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- **Physical positivity**: the transverse norm vanishes exactly on the gauge space `𝒢_ξ`. -/
theorem ipb_Ucirc_eq_zero_iff {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m} (hU : IsSymmM U) :
    ipb (Ucirc ξ U) (Ucirc ξ U) = 0 ↔ ∃ v, U = sym ξ v := by
  constructor
  · intro h
    rw [ipb_Ucirc_eq_sum_sq h0 hU] at h
    refine ⟨Vg ξ U, ?_⟩
    have hz : Ucirc ξ U = 0 := by
      ext a c
      have h1 := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun c _ =>
        sq_nonneg (Ucirc ξ U a c))).mp h a (mem_univ a)
      have h2 := (sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg (Ucirc ξ U a c))).mp h1 c
        (mem_univ c)
      simpa using h2
    have := Ucirc_decomp ξ U
    rw [hz, zero_add] at this; exact this
  · rintro ⟨v, rfl⟩
    set w := v - Vg ξ (sym ξ v)
    have hw : Ucirc ξ (sym ξ v) = sym ξ w := by simp [Ucirc, w]
    have hrow : ∀ c, sym ξ w 0 c = 0 := fun c => by rw [← hw]; exact Ucirc_row h0 _ c
    have hw0 : w 0 = 0 := by
      have := hrow 0; simp only [sym, Matrix.of_apply] at this
      have : 2 * ξ 0 * w 0 = 0 := by linarith
      simpa [h0] using this
    have hwz : w = 0 := by
      funext c
      have := hrow c; simp only [sym, Matrix.of_apply, hw0, zero_mul, add_zero] at this
      simpa [h0] using this
    rw [hw, hwz]; simp

end null

/-! ### `(M3)`: the symbol is the polarised `ΓΓ` density -/

section gamma

lemma sum3_rev (F : Fin m → Fin m → Fin m → ℝ) :
    ∑ a, ∑ c, ∑ d, F a c d = ∑ d, ∑ c, ∑ a, F a c d := by
  calc ∑ a, ∑ c, ∑ d, F a c d = ∑ c, ∑ a, ∑ d, F a c d := sum_comm
    _ = ∑ c, ∑ d, ∑ a, F a c d := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d, ∑ c, ∑ a, F a c d := sum_comm

/-- **`(M3)`**: substituting `∂_α g_cd ↦ ξ_α U_cd` into the `ΓΓ` density gives
`½ P_b(ξ)(U, U)`. -/
theorem ggDensity_eq_half_Pform (ξ : Cov m) {U : Mat m} (hU : IsSymmM U) :
    ggDensity ξ U = Pform ξ U U / 2 := by
  -- the second contraction
  have hΓ2 : ∀ c, ∑ d, Chr ξ U d c d = ξ c * trb U / 2 := by
    intro c; simp only [Chr, trb, mul_sum, sum_div]
    exact sum_congr rfl fun d _ => by rw [hU d c]; ring
  have T2 : ∑ a, η a * ∑ c, Chr ξ U c a a * ∑ d, Chr ξ U d c d
      = trb U / 2 * (bdot ξ (contr U ξ) - qb ξ * trb U / 2) := by
    simp only [hΓ2]
    have e1 : bdot ξ (contr U ξ) = ∑ a, ∑ c, η a * η c * ξ a * ξ c * U c a := by
      simp only [bdot, contr, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hU]; ring
    have e2 : qb ξ * trb U = ∑ a, ∑ c, η a * η c * ξ c * ξ c * U a a := by
      rw [qb, bdot, trb, sum_mul_sum, sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [mul_sub, e1, mul_div_assoc', e2]
    simp only [mul_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold Chr; ring
  -- the first contraction, pointwise
  have hpt : ∀ a c d, η a * (Chr ξ U c a d * Chr ξ U d a c)
      = (η a * η c * η d * (ξ a * ξ a * (U c d * U c d))
        - η a * η c * η d * (ξ d * ξ d * (U c a * U c a))
        - η a * η c * η d * (ξ c * ξ c * (U a d * U a d))
        + 2 * (η a * η c * η d * (ξ d * U c a * (ξ c * U a d)))) / 4 := by
    intro a c d; unfold Chr; rw [hU d c, hU d a, hU a c]; ring
  have hqi : qb ξ * ipb U U
      = ∑ x, ∑ y, ∑ z, η x * ξ x * ξ x * (η y * η z * U y z * U y z) := by
    rw [qb, bdot, ipb, sum_mul_sum]; simp only [mul_sum]
  have S1 : ∑ a, ∑ c, ∑ d, η a * η c * η d * (ξ a * ξ a * (U c d * U c d))
      = qb ξ * ipb U U := by
    rw [hqi]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have S2 : ∑ a, ∑ c, ∑ d, η a * η c * η d * (ξ d * ξ d * (U c a * U c a))
      = qb ξ * ipb U U := by
    rw [hqi, sum3_rev]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have S3 : ∑ a, ∑ c, ∑ d, η a * η c * η d * (ξ c * ξ c * (U a d * U a d))
      = qb ξ * ipb U U := by
    rw [hqi, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have S4 : ∑ a, ∑ c, ∑ d, η a * η c * η d * (ξ d * U c a * (ξ c * U a d))
      = bdot (contr U ξ) (contr U ξ) := by
    unfold bdot
    refine sum_congr rfl fun a _ => ?_
    simp only [contr]
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun d _ => ?_
    rw [hU d a]; ring
  have T1 : ∑ a, η a * ∑ c, ∑ d, Chr ξ U c a d * Chr ξ U d a c
      = (2 * bdot (contr U ξ) (contr U ξ) - qb ξ * ipb U U) / 4 := by
    have : ∑ a, η a * ∑ c, ∑ d, Chr ξ U c a d * Chr ξ U d a c
        = ∑ a, ∑ c, ∑ d, η a * (Chr ξ U c a d * Chr ξ U d a c) := by
      simp only [mul_sum]
    rw [this]; simp only [hpt]
    simp only [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, S1, S2, S3, S4]
    ring
  unfold ggDensity
  simp only [mul_sub, sum_sub_distrib]
  rw [T1, T2]; unfold Pform; ring

end gamma

/-! ### Self-adjointness for the `b`-inner product -/

lemma ipb_raise (W X : Mat m) : ipb W (raise X) = frob W X := by
  unfold ipb frob raise
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [Matrix.of_apply]
  rcases η_cases a with h | h <;> rcases η_cases c with h' | h' <;> rw [h, h'] <;> ring

/-- **Self-adjointness** for the `b`-inner product: with `P_b(ξ)U` lowered to a covariant tensor,
`⟨W, P_b(ξ)U⟩_b = ⟨P_b(ξ)W, U⟩_b`. -/
theorem ipb_Pop_symm (ξ : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    ipb W (raise (Pop ξ U)) = ipb (raise (Pop ξ W)) U := by
  rw [ipb_raise, ipb_comm, ipb_raise, frob_Pop_symm ξ hU hW]

/-! ### The null kernel in `m = 4` is six-dimensional -/

section four

lemma η_four : η (0 : Fin 4) = -1 ∧ η (1 : Fin 4) = 1 ∧ η (2 : Fin 4) = 1 ∧ η (3 : Fin 4) = 1 := by
  refine ⟨by simp [η], by simp [η], ?_, ?_⟩ <;> simp [η]

/-- Transverse trace-free polarisations `e₂² − e₃²` and `e₂e₃ + e₃e₂`. -/
def TT₁ : Mat 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
def TT₂ : Mat 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

lemma qb_ξ4 : qb ξ4 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η_four
  simp [qb, bdot, Fin.sum_univ_four, ξ4, h0, h1, h2, h3]

lemma Pop_TT₁ : Pop ξ4 TT₁ = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η_four
  have hc : contr TT₁ ξ4 = 0 := by
    funext c; fin_cases c <;> simp [contr, Fin.sum_univ_four, TT₁, ξ4, h0, h1, h2, h3]
  have ht : trb TT₁ = 0 := by simp [trb, Fin.sum_univ_four, TT₁, h0, h1, h2, h3]
  ext d c; simp [Pop, hc, ht, qb_ξ4]

lemma Pop_TT₂ : Pop ξ4 TT₂ = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η_four
  have hc : contr TT₂ ξ4 = 0 := by
    funext c; fin_cases c <;> simp [contr, Fin.sum_univ_four, TT₂, ξ4, h0, h1, h2, h3]
  have ht : trb TT₂ = 0 := by simp [trb, Fin.sum_univ_four, TT₂, h0, h1, h2, h3]
  ext d c; simp [Pop, hc, ht, qb_ξ4]

/-- The parametrisation `(v, α, β) ↦ ξ ⊙ v + α TT₁ + β TT₂` of the null kernel. -/
def kerParam : (Cov 4 × ℝ × ℝ) →ₗ[ℝ] Mat 4 where
  toFun x := sym ξ4 x.1 + x.2.1 • TT₁ + x.2.2 • TT₂
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, sym_add_right, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sym_smul_right, RingHom.id_apply,
      smul_add, mul_smul]

/-- The symmetric part of `ker P_b(ξ)` at the null covector `ξ = (1,1,0,0)`. -/
def nullKernel4 : Submodule ℝ (Mat 4) where
  carrier := {U | IsSymmM U ∧ Pop ξ4 U = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨isSymm_add h1 h3, by rw [Pop_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, Pop_zero _⟩
  smul_mem' := fun r _ ⟨h1, h2⟩ => ⟨isSymm_smul r h1, by rw [Pop_smul, h2, smul_zero]⟩

theorem kerParam_injective : Function.Injective kerParam := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, α, β⟩ h
  have e : ∀ i j, ξ4 i * v j + v i * ξ4 j + α * TT₁ i j + β * TT₂ i j = 0 := fun i j => by
    have := congrFun (congrFun h i) j
    simp only [kerParam, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at this
    exact this
  have h22 := e 2 2; have h23 := e 2 3; have h00 := e 0 0
  have h01 := e 0 1; have h02 := e 0 2; have h03 := e 0 3
  simp [TT₁, TT₂, ξ4] at h22 h23 h00 h01 h02 h03
  have hv0 : v 0 = 0 := by linarith
  have hv : v = 0 := by
    funext i; fin_cases i
    · exact hv0
    · simp; linarith
    · simp; linarith
    · simp; linarith
  subst hv
  simp_all

theorem range_kerParam : LinearMap.range kerParam = nullKernel4 := by
  obtain ⟨h0, h1, h2, h3⟩ := η_four
  ext U
  constructor
  · rintro ⟨⟨v, α, β⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j
      simp only [kerParam, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply]
      rw [sym_isSymm ξ4 v i j]
      fin_cases i <;> fin_cases j <;> simp [TT₁, TT₂]
    · simp [kerParam, Pop_gauge, Pop_TT₁, Pop_TT₂]
  · rintro ⟨hU, hP⟩
    have hξ : ξ4 ≠ 0 := fun h => by have := congrFun h 0; simp [ξ4] at this
    have hξ0 : ξ4 0 ≠ 0 := by simp [ξ4]
    obtain ⟨htr, hc⟩ :=
      Ucirc_trace_transverse (by norm_num : ((4 : ℕ) : ℝ) ≠ 2) qb_ξ4 hξ0 hU hP
    have hrow := Ucirc_row hξ0 U
    have hcol := Ucirc_col hξ0 hU
    have hsym := Ucirc_isSymm ξ4 hU
    set V := Ucirc ξ4 U with hV
    have hc' : ∀ j, V 1 j = 0 := fun j => by
      have := congrFun hc j
      simp [contr, Fin.sum_univ_four, ξ4, h0, h1, h2, h3] at this
      rw [hrow] at this; linarith
    have htr' : V 3 3 = - V 2 2 := by
      simp [trb, Fin.sum_univ_four, h0, h1, h2, h3, hrow, hc'] at htr; linarith
    have hVeq : V = V 2 2 • TT₁ + V 2 3 • TT₂ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [TT₁, TT₂, hrow, hcol, hc', htr'] <;>
        first | rw [hsym]; simp [hc'] | (rw [hsym])
    refine ⟨(Vg ξ4 U, V 2 2, V 2 3), ?_⟩
    simp only [kerParam, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_assoc, ← hVeq, hV, add_comm]
    exact (Ucirc_decomp ξ4 U).symm

/-- **The null kernel in `m = 4` is six-dimensional**: `dim (ker P_b(ξ) ∩ Sym²) = 6` at a nonzero
null covector — four gauge directions `ξ ⊙ v` plus the two transverse trace-free polarisations. -/
theorem finrank_nullKernel4 : Module.finrank ℝ nullKernel4 = 6 := by
  rw [← range_kerParam, LinearMap.finrank_range_of_inj kerParam_injective]
  simp [Module.finrank_prod]

end four

end VacuumTransport

end
