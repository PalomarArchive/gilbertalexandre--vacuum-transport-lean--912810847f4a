module

public import VacuumTransport.EinsteinExpansionCubic

/-!
# The first variation about a non-constant background (the coordinate identity behind `(M2)`)

The stress identity (Prop. 3, first identity of `(M2)`) tests the exact Euler–Lagrange equation
`S'_{g+h}[v] = 0` of the first-derivative Einstein–Hilbert density `½C(g)(∂g, ∂g)`. Pointwise, with
`A = g(x)`, `X₀ = ∂g(x)` (the background, now **non-constant**), `H = h(x)`, `Y = ∂h(x)`,
`V = v(x)`, `Z = ∂v(x)`, the first-variation integrand is
`𝔉(A, X; V, Z) = ½d_AC[V](X, X) + C(A)(X, Z)`.

* **Bilinearity** (`Cform_add_left`, …, `dCform_add_left`, …, `dCform_add_dir`,
  `dCform_smul_dir`): `C(A)` and `d_AC[V]` are bilinear in the arrays and `d_AC[V]` is linear
  in `V`.
* **The second metric derivative** (`d2Cform`, `hasDerivAt_dCform_line`): the exact derivative
  `d²_AC[V, H] = d/dt d_{A+tH}C[V]|₀` (Fréchet derivative of the smooth map `A ↦ d_AC[V]`), and the
  first-order remainder `𝔡(A, H, V) = d_{A+H}C[V] − d_AC[V]` (`dRem`) with
  `|𝔡(A, H, V)(X, Y)| ≤ K ‖H‖ |X|₁ |Y|₁` near `H = 0` (`dRem_bound`), plus the second-order
  Taylor bound `|𝔡 − d²_AC[V, H]| ≤ K ‖H‖²` on each pair of arrays (`dRem_taylor`).
* **The exact coordinate identity** (`firstVar_background_expand`):
  `𝔉(A + H, X₀ + Y; V, Z) = 𝔉(A, X₀; V, Z)`
  `+ [d_AC[V](X₀, Y) + C(A)(Y, Z) + d_AC[H](X₀, Z)]` (linear in `h`)
  `+ [½d_AC[V](Y, Y) + d_AC[H](Y, Z)]` (`= ½𝒱_A(h, h, v)`, `firstVar_background_degreeTwo`)
  `+ [½𝔡(A, H, V)(X₀ + Y, X₀ + Y) + 𝔠(A, H)(X₀ + Y, Z)]` (remainder).
* **The remainder estimate** (`firstVar_remainder_bound`): the last bracket is
  `O(|h| (|∂g| + |∂h|)² + |h|² (|∂g| + |∂h|)|∂v|)`, uniformly in the arrays; together with the
  vanishing of the linear term by weak convergence this is the expansion used to derive
  `∫ G^{ab}(g) v_{ab} dV_g = ∫ ξ^a ξ^b v_{ab} dμ`, now with the background derivative terms
  `d_AC[V](X₀, Y)`, `d_AC[H](X₀, Z)` and `𝔡(X₀, X₀)` displayed explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix Filter Topology
open scoped ContDiff

namespace VacuumTransport

variable {m : ℕ}

/-! ### Bilinearity of the coefficient form and of its metric derivative -/

section Bilinear

lemma Cform_add_left (A : Mat m) (X X' Y : Arr m) :
    Cform A (X + X') Y = Cform A X Y + Cform A X' Y := by
  simp only [Cform, Qpol, Q2_eq_Q2tri, Q2tri_add_left, Q2tri_add_right]; ring

lemma Cform_add_right (A : Mat m) (X Y Y' : Arr m) :
    Cform A X (Y + Y') = Cform A X Y + Cform A X Y' := by
  simp only [Cform, Qpol, Q2_eq_Q2tri, Q2tri_add_left, Q2tri_add_right]; ring

lemma dCform_add_left (A H : Mat m) (X X' Y : Arr m) :
    dCform A H (X + X') Y = dCform A H X Y + dCform A H X' Y := by
  simp only [dCform, Q2var, Q2_eq_Q2tri, Q2tri_add_left, Q2tri_add_right]; ring

lemma dCform_add_right (A H : Mat m) (X Y Y' : Arr m) :
    dCform A H X (Y + Y') = dCform A H X Y + dCform A H X Y' := by
  simp only [dCform, Q2var, Q2_eq_Q2tri, Q2tri_add_left, Q2tri_add_right]; ring

lemma dCform_smul_left (A H : Mat m) (r : ℝ) (X Y : Arr m) :
    dCform A H (r • X) Y = r * dCform A H X Y := by
  simp only [dCform, Q2var, Q2_eq_Q2tri, Q2tri_smul_left, Q2tri_smul_right]; ring

lemma dCform_smul_right (A H : Mat m) (r : ℝ) (X Y : Arr m) :
    dCform A H X (r • Y) = r * dCform A H X Y := by
  simp only [dCform, Q2var, Q2_eq_Q2tri, Q2tri_smul_left, Q2tri_smul_right]; ring

/-- `Q2tri` is additive in its first metric slot. -/
lemma Q2tri_add_G0 (G G' G₁ G₂ : Mat m) (X Y : Arr m) :
    Q2tri (G + G') G₁ G₂ X Y = Q2tri G G₁ G₂ X Y + Q2tri G' G₁ G₂ X Y := by
  simp only [Q2tri, Matrix.add_apply, add_mul, sum_add_distrib]

lemma ChrA_add_metric (G G' : Mat m) (X : Arr m) (c a d : Fin m) :
    ChrA (G + G') X c a d = ChrA G X c a d + ChrA G' X c a d := by
  simp only [ChrA, Matrix.add_apply, add_mul, add_div, sum_add_distrib]

lemma ChrA_smul_metric (G : Mat m) (r : ℝ) (X : Arr m) (c a d : Fin m) :
    ChrA (r • G) X c a d = r * ChrA G X c a d := by
  simp only [ChrA, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma Q2tri_add_G1 (G₀ G G' G₂ : Mat m) (X Y : Arr m) :
    Q2tri G₀ (G + G') G₂ X Y = Q2tri G₀ G G₂ X Y + Q2tri G₀ G' G₂ X Y := by
  simp only [Q2tri, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [ChrA_add_metric, add_mul, sum_add_distrib]
  ring

lemma Q2tri_add_G2 (G₀ G₁ G G' : Mat m) (X Y : Arr m) :
    Q2tri G₀ G₁ (G + G') X Y = Q2tri G₀ G₁ G X Y + Q2tri G₀ G₁ G' X Y := by
  simp only [Q2tri, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [ChrA_add_metric, mul_add, sum_add_distrib]
  ring

lemma Q2tri_smul_G0 (G₀ G₁ G₂ : Mat m) (r : ℝ) (X Y : Arr m) :
    Q2tri (r • G₀) G₁ G₂ X Y = r * Q2tri G₀ G₁ G₂ X Y := by
  simp only [Q2tri, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Q2tri_smul_G1 (G₀ G₁ G₂ : Mat m) (r : ℝ) (X Y : Arr m) :
    Q2tri G₀ (r • G₁) G₂ X Y = r * Q2tri G₀ G₁ G₂ X Y := by
  rw [← Q2tri_smul_left]
  simp only [Q2tri, ChrA_smul_metric, ChrA_smul]

lemma Q2tri_smul_G2 (G₀ G₁ G₂ : Mat m) (r : ℝ) (X Y : Arr m) :
    Q2tri G₀ G₁ (r • G₂) X Y = r * Q2tri G₀ G₁ G₂ X Y := by
  rw [← Q2tri_smul_right]
  simp only [Q2tri, ChrA_smul_metric, ChrA_smul]

/-- **`d_AC[V]` is additive in the direction `V`.** -/
lemma dCform_add_dir (A V V' : Mat m) (X Y : Arr m) :
    dCform A (V + V') X Y = dCform A V X Y + dCform A V' X Y := by
  have hW : -(A⁻¹ * (V + V') * A⁻¹) = -(A⁻¹ * V * A⁻¹) + -(A⁻¹ * V' * A⁻¹) := by
    rw [Matrix.mul_add, Matrix.add_mul, neg_add]
  simp only [dCform, Q2var]
  rw [hW]
  simp only [Q2tri_add_G0, Q2tri_add_G1, Q2tri_add_G2, Matrix.mul_add, Matrix.trace_add]
  ring

/-- **`d_AC[V]` is homogeneous in the direction `V`.** -/
lemma dCform_smul_dir (A V : Mat m) (r : ℝ) (X Y : Arr m) :
    dCform A (r • V) X Y = r * dCform A V X Y := by
  have hW : -(A⁻¹ * (r • V) * A⁻¹) = r • -(A⁻¹ * V * A⁻¹) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  simp only [dCform, Q2var]
  rw [hW]
  simp only [Q2tri_smul_G0, Q2tri_smul_G1, Q2tri_smul_G2, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

end Bilinear

/-! ### The second metric derivative and the first-order remainder of `d_AC` -/

section SecondDerivative

/-- `Q2tri` with three metric slots depending smoothly on a parameter is smooth. -/
lemma contDiffAt_Q2tri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {G₀ G₁ G₂ : E → Mat m} {x : E} (h₀ : ∀ a c, ContDiffAt ℝ n (fun y => G₀ y a c) x)
    (h₁ : ∀ a c, ContDiffAt ℝ n (fun y => G₁ y a c) x)
    (h₂ : ∀ a c, ContDiffAt ℝ n (fun y => G₂ y a c) x) (X Y : Arr m) :
    ContDiffAt ℝ n (fun y => Q2tri (G₀ y) (G₁ y) (G₂ y) X Y) x := by
  have hC : ∀ (G : E → Mat m), (∀ a c, ContDiffAt ℝ n (fun y => G y a c) x) →
      ∀ (Z : Arr m) c a d, ContDiffAt ℝ n (fun y => ChrA (G y) Z c a d) x := by
    intro G hG Z c a d
    unfold ChrA
    exact ContDiffAt.sum fun e _ => ((hG c e).mul contDiffAt_const).div_const 2
  unfold Q2tri
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (h₀ a b).mul
    ((ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
        (hC G₁ h₁ X c a d).mul (hC G₂ h₂ Y d b c)).sub
      (ContDiffAt.sum fun c _ => (hC G₁ h₁ X c a b).mul
        (ContDiffAt.sum fun d _ => hC G₂ h₂ Y d c d)))

/-- `A ↦ d_AC[V](X, Y)` is smooth near an invertible `A`. -/
lemma contDiffAt_dCform {A : Mat m} (hA : A.det ≠ 0) (V : Mat m) (X Y : Arr m) :
    ContDiffAt ℝ 2 (fun M : Fin m → Fin m → ℝ => dCform (A + Matrix.of M) V X Y) 0 := by
  have hG := fun a c => contDiffAt_inv_entry hA (n := 2) a c
  have hl : (fun M : Fin m → Fin m → ℝ => (A + Matrix.of M).det)
      = fun M => detArr (toArr A + M) := by funext M; rfl
  have hdet : ContDiffAt ℝ 2 (fun M : Fin m → Fin m → ℝ => (A + Matrix.of M).det) 0 := by
    rw [hl]; exact (contDiff_detArr.comp (contDiff_const.add contDiff_id)).contDiffAt
  have h0 : (A + Matrix.of (0 : Fin m → Fin m → ℝ)).det ≠ 0 := by simpa using hA
  have habs : ContDiffAt ℝ 2 (fun M : Fin m → Fin m → ℝ => |(A + Matrix.of M).det|) 0 :=
    ContDiffAt.comp (g := fun x : ℝ => |x|) (0 : Fin m → Fin m → ℝ) (contDiffAt_abs h0) hdet
  have hj : ContDiffAt ℝ 2 (fun M : Fin m → Fin m → ℝ => Real.sqrt |(A + Matrix.of M).det|) 0 :=
    habs.sqrt (by simpa using (abs_pos.2 h0).ne')
  have hGV : ∀ a c, ContDiffAt ℝ 2
      (fun M : Fin m → Fin m → ℝ => ((A + Matrix.of M)⁻¹ * V) a c) 0 := fun a c => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hG a k).mul contDiffAt_const
  have hW : ∀ a c, ContDiffAt ℝ 2 (fun M : Fin m → Fin m → ℝ =>
      (-((A + Matrix.of M)⁻¹ * V * (A + Matrix.of M)⁻¹)) a c) 0 := fun a c => by
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    exact (ContDiffAt.sum fun k _ => (hGV a k).mul (hG k c)).neg
  have htr : ContDiffAt ℝ 2
      (fun M : Fin m → Fin m → ℝ => ((A + Matrix.of M)⁻¹ * V).trace) 0 := by
    simp only [Matrix.trace, Matrix.diag]
    exact ContDiffAt.sum fun a _ => hGV a a
  unfold dCform Q2var
  simp only [Q2_eq_Q2tri]
  exact ((hj.div_const 2).mul htr |>.mul ((contDiffAt_Q2tri hG hG hG X Y).add
      (contDiffAt_Q2tri hG hG hG Y X))).add
    (hj.mul (((contDiffAt_Q2tri hW hG hG X Y).add (contDiffAt_Q2tri hG hW hG X Y)).add
      (contDiffAt_Q2tri hG hG hW X Y) |>.add (((contDiffAt_Q2tri hW hG hG Y X).add
        (contDiffAt_Q2tri hG hW hG Y X)).add (contDiffAt_Q2tri hG hG hW Y X))))

/-- **The second metric derivative** `d²_AC[V, H](X, Y)`: the Fréchet derivative at `A` of the
smooth map `A ↦ d_AC[V](X, Y)` in the direction `H`. -/
def d2Cform (A V H : Mat m) (X Y : Arr m) : ℝ :=
  fderiv ℝ (fun M : Fin m → Fin m → ℝ => dCform (A + Matrix.of M) V X Y) 0 (toArr H)

/-- **`d2Cform` is the derivative of `t ↦ d_{A+tH}C[V](X, Y)` at `t = 0`.** -/
theorem hasDerivAt_dCform_line {A : Mat m} (hA : A.det ≠ 0) (V H : Mat m) (X Y : Arr m) :
    HasDerivAt (fun t : ℝ => dCform (A + t • H) V X Y) (d2Cform A V H X Y) 0 := by
  have hF := ((contDiffAt_dCform hA V X Y).differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • toArr H) (toArr H) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (toArr H)
  have hF' : HasFDerivAt (fun M : Fin m → Fin m → ℝ => dCform (A + Matrix.of M) V X Y)
      (fderiv ℝ (fun M : Fin m → Fin m → ℝ => dCform (A + Matrix.of M) V X Y) 0)
      ((fun t : ℝ => t • toArr H) 0) := by simpa using hF
  have h := hF'.comp_hasDerivAt (0 : ℝ) hl
  have heq : ((fun M : Fin m → Fin m → ℝ => dCform (A + Matrix.of M) V X Y)
      ∘ fun t : ℝ => t • toArr H) = fun t : ℝ => dCform (A + t • H) V X Y := by
    funext t; rfl
  rw [heq] at h
  exact h

/-- The first-order remainder `𝔡(A, H, V) = d_{A+H}C[V] − d_AC[V]`. -/
def dRem (A H V : Mat m) (X Y : Arr m) : ℝ := dCform (A + H) V X Y - dCform A V X Y

lemma dRem_add_left (A H V : Mat m) (X X' Y : Arr m) :
    dRem A H V (X + X') Y = dRem A H V X Y + dRem A H V X' Y := by
  simp only [dRem, dCform_add_left]; ring

lemma dRem_add_right (A H V : Mat m) (X Y Y' : Arr m) :
    dRem A H V X (Y + Y') = dRem A H V X Y + dRem A H V X Y' := by
  simp only [dRem, dCform_add_right]; ring

lemma dRem_smul_left (A H V : Mat m) (r : ℝ) (X Y : Arr m) :
    dRem A H V (r • X) Y = r * dRem A H V X Y := by
  simp only [dRem, dCform_smul_left]; ring

lemma dRem_smul_right (A H V : Mat m) (r : ℝ) (X Y : Arr m) :
    dRem A H V X (r • Y) = r * dRem A H V X Y := by
  simp only [dRem, dCform_smul_right]; ring

/-- First-order Lipschitz bound for a function differentiable at `0`. -/
lemma exists_lipschitz_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : DifferentiableAt ℝ f 0) : ∃ K, 0 ≤ K ∧ ∀ᶠ y in 𝓝 (0 : E), |f y - f 0| ≤ K * ‖y‖ := by
  obtain ⟨c, hc⟩ := hf.hasFDerivAt.isBigO_sub.bound
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  filter_upwards [hc] with y hy
  rw [sub_zero, Real.norm_eq_abs] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **`|𝔡(A, H, V)(X, Y)| ≤ K ‖H‖ |X|₁ |Y|₁` near `H = 0`**, uniformly in the arrays. -/
theorem dRem_bound {A : Mat m} (hA : A.det ≠ 0) (V : Mat m) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), ∀ X Y : Arr m,
      |dRem A (Matrix.of M) V X Y| ≤ K * ‖M‖ * arrAbs X * arrAbs Y := by
  have hpair : ∀ i k : Fin m × Fin m × Fin m, ∃ K, 0 ≤ K ∧
      ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ),
        |dRem A (Matrix.of M) V (unitArr i.1 i.2.1 i.2.2) (unitArr k.1 k.2.1 k.2.2)|
          ≤ K * ‖M‖ := fun i k => by
    obtain ⟨K, hK0, hK⟩ := exists_lipschitz_at_zero
      ((contDiffAt_dCform hA V (unitArr i.1 i.2.1 i.2.2)
        (unitArr k.1 k.2.1 k.2.2)).differentiableAt (by norm_num))
    refine ⟨K, hK0, ?_⟩
    filter_upwards [hK] with M hM
    have h0 : A + Matrix.of (0 : Fin m → Fin m → ℝ) = A := by simp
    simpa [dRem, h0] using hM
  choose K hK0 hK using hpair
  refine ⟨∑ i, ∑ k, K i k, sum_nonneg fun i _ => sum_nonneg fun k _ => hK0 i k, ?_⟩
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => hK i k]
    with M hM X Y
  have h := abs_bilin_le (dRem A (Matrix.of M) V) (dRem_add_left A _ V) (dRem_smul_left A _ V)
    (dRem_add_right A _ V) (dRem_smul_right A _ V) (K := (∑ i, ∑ k, K i k) * ‖M‖)
    (fun α a c β e d => (hM (α, a, c) (β, e, d)).trans (mul_le_mul_of_nonneg_right
      ((single_le_sum (fun k _ => hK0 (α, a, c) k) (mem_univ (β, e, d))).trans
        (single_le_sum (f := fun i => ∑ k, K i k)
          (fun i _ => sum_nonneg fun k _ => hK0 i k) (mem_univ (α, a, c)))) (norm_nonneg _)))
    X Y
  exact h

/-- **Second-order Taylor bound for `d_AC`**: on each pair of arrays,
`|d_{A+H}C[V](X, Y) − d_AC[V](X, Y) − d²_AC[V, H](X, Y)| ≤ K ‖H‖²` near `H = 0`. -/
theorem dRem_taylor {A : Mat m} (hA : A.det ≠ 0) (V : Mat m) (X Y : Arr m) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ),
      |dRem A (Matrix.of M) V X Y - d2Cform A V (Matrix.of M) X Y| ≤ K * ‖M‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_taylor2_bound (contDiffAt_dCform hA V X Y)
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK] with M hM
  have h0 : A + Matrix.of (0 : Fin m → Fin m → ℝ) = A := by simp
  have hT : toArr (Matrix.of M) = M := rfl
  simp only [dRem, d2Cform, hT]
  simpa [h0] using hM

end SecondDerivative

/-! ### The exact coordinate identity about a non-constant background -/

section Coordinate

/-- **The first-variation integrand** `𝔉(A, X; V, Z) = ½d_AC[V](X, X) + C(A)(X, Z)` of the density
`½C(g)(∂g, ∂g)` in the direction `v` (`A = g`, `X = ∂g`, `V = v`, `Z = ∂v`). -/
def firstVarBg (A : Mat m) (X : Arr m) (V : Mat m) (Z : Arr m) : ℝ :=
  dCform A V X X / 2 + Cform A X Z

/-- **The exact coordinate identity about a non-constant background**: with `A = g(x)`,
`X₀ = ∂g(x)`, `H = h(x)`, `Y = ∂h(x)`, `V = v(x)`, `Z = ∂v(x)`,
`𝔉(A + H, X₀ + Y; V, Z) = 𝔉(A, X₀; V, Z) + [d_AC[V](X₀, Y) + C(A)(Y, Z) + d_AC[H](X₀, Z)]
+ [½d_AC[V](Y, Y) + d_AC[H](Y, Z)] + [½𝔡(A, H, V)(X₀ + Y, X₀ + Y) + 𝔠(A, H)(X₀ + Y, Z)]`. -/
theorem firstVar_background_expand (A H : Mat m) (X₀ Y : Arr m) (V : Mat m) (Z : Arr m) :
    firstVarBg (A + H) (X₀ + Y) V Z
      = firstVarBg A X₀ V Z
        + (dCform A V X₀ Y + Cform A Y Z + dCform A H X₀ Z)
        + (dCform A V Y Y / 2 + dCform A H Y Z)
        + (dRem A H V (X₀ + Y) (X₀ + Y) / 2 + cRem A H (X₀ + Y) Z) := by
  have hC : Cform (A + H) (X₀ + Y) Z
      = Cform A (X₀ + Y) Z + dCform A H (X₀ + Y) Z + cRem A H (X₀ + Y) Z := by
    rw [cRem]; ring
  have hd : dCform (A + H) V (X₀ + Y) (X₀ + Y)
      = dCform A V (X₀ + Y) (X₀ + Y) + dRem A H V (X₀ + Y) (X₀ + Y) := by
    rw [dRem]; ring
  simp only [firstVarBg]
  rw [hC, hd, Cform_add_left, dCform_add_left, dCform_add_left, dCform_add_right,
    dCform_add_right, dCform_comm A V Y X₀]
  ring

/-- **The degree-two part is the cubic vertex**: `½d_AC[V](Y, Y) + d_AC[H](Y, Z) = ½𝒱_A(h, h, v)`
also about a non-constant background (`firstVar_degreeTwo`). -/
theorem firstVar_background_degreeTwo [NeZero m] (A H V : Mat m) (Y Z : Arr m) :
    dCform A V Y Y / 2 + dCform A H Y Z = Vcyc A H H V Y Y Z / 2 :=
  firstVar_degreeTwo A H V Y Z

lemma arrAbs_add_le (X Y : Arr m) : arrAbs (X + Y) ≤ arrAbs X + arrAbs Y := by
  simp only [arrAbs, ← sum_add_distrib]
  refine sum_le_sum fun α _ => sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  simp only [Pi.add_apply, Matrix.add_apply]
  exact abs_add_le _ _

/-- **The remainder of the coordinate identity**: near `H = 0`, uniformly in the arrays,
`|½𝔡(A, H, V)(X₀ + Y, X₀ + Y) + 𝔠(A, H)(X₀ + Y, Z)|
≤ K (‖H‖ (|X₀|₁ + |Y|₁)² + ‖H‖² (|X₀|₁ + |Y|₁) |Z|₁)`: the cubic remainder is
`O(|h| (|∂g| + |∂h|)² + |h|² (|∂g| + |∂h|) |∂v|)`. -/
theorem firstVar_remainder_bound {A : Mat m} (hA : A.det ≠ 0) (V : Mat m) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), ∀ X₀ Y Z : Arr m,
      |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y) / 2 + cRem A (Matrix.of M) (X₀ + Y) Z|
        ≤ K * (‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2
          + ‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := dRem_bound hA V
  obtain ⟨K₂, hK₂0, hK₂⟩ := cRem_bound hA
  refine ⟨K₁ + K₂, by positivity, ?_⟩
  filter_upwards [hK₁, hK₂] with M h1 h2 X₀ Y Z
  have hs := arrAbs_add_le X₀ Y
  have hn := arrAbs_nonneg (X₀ + Y)
  have hZ := arrAbs_nonneg Z
  have hM := norm_nonneg M
  have e1 := h1 (X₀ + Y) (X₀ + Y)
  have e2 := h2 (X₀ + Y) Z
  have hX := arrAbs_nonneg X₀
  have hY := arrAbs_nonneg Y
  have f1 : K₁ * ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y)
      ≤ K₁ * (‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2) := by
    rw [sq]; have := mul_le_mul hs hs hn (by positivity)
    calc K₁ * ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y)
        = K₁ * ‖M‖ * (arrAbs (X₀ + Y) * arrAbs (X₀ + Y)) := by ring
      _ ≤ K₁ * ‖M‖ * ((arrAbs X₀ + arrAbs Y) * (arrAbs X₀ + arrAbs Y)) := by gcongr
      _ = _ := by ring
  have f2 : K₂ * ‖M‖ ^ 2 * arrAbs (X₀ + Y) * arrAbs Z
      ≤ K₂ * (‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z) := by
    calc K₂ * ‖M‖ ^ 2 * arrAbs (X₀ + Y) * arrAbs Z
        ≤ K₂ * ‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z := by gcongr
      _ = _ := by ring
  have hA1 : 0 ≤ ‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2 := by positivity
  have hA2 : 0 ≤ ‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z := by positivity
  calc |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y) / 2 + cRem A (Matrix.of M) (X₀ + Y) Z|
      ≤ |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y)| / 2 + |cRem A (Matrix.of M) (X₀ + Y) Z| := by
        rw [← abs_two, ← abs_div, abs_two]; exact abs_add_le _ _
    _ ≤ K₁ * (‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2) + K₂ * (‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y)
          * arrAbs Z) := by
        have : |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y)| / 2
            ≤ |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y)| := by
          have := abs_nonneg (dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y)); linarith
        linarith
    _ ≤ (K₁ + K₂) * (‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2
          + ‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z) := by nlinarith

end Coordinate

end VacuumTransport

end

