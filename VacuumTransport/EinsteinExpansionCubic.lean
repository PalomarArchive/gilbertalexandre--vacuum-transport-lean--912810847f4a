module

public import VacuumTransport.EinsteinExpansion
public import VacuumTransport.SeparatedSubprincipal

/-!
# The cubic expansion of the Einstein–Hilbert density and the cubic vertex

The first-derivative Einstein–Hilbert density of a metric `A` (at a point) with derivative array
`X = ∂g` is `Qdens A⁻¹ j_A X = ½ C(A)(X, X)`, with the coefficient form
`C(A)(X, Y) = Cform A X Y = j_A (Q(A⁻¹)(X, Y) + Q(A⁻¹)(Y, X))`, `j_A = √|det A|`.

* **Metric derivative** (`dCform`, `hasDerivAt_Cform_line`): the explicit derivative
  `d_AC[H](X, Y) = d/dt C(A + tH)(X, Y)|₀`, obtained from `∂(A⁻¹) = −A⁻¹HA⁻¹` and
  `∂j = ½ j tr(A⁻¹H)` and the trilinear structure `Q2 G = Q2tri G G G` of the `ΓΓ` form.
* **Identification with the symbol calculus** (`dCform_rankOne`): on rank-one arrays
  `X = ξ ⊗ U`, `Y = ζ ⊗ W` at a constant Lorentzian `b`, `d_bC[H](X, Y) = dBformI b⁻¹ j_b H ξ U ζ W`,
  the metric derivative of the two-covector Hessian form used throughout the Fourier analysis.
* **The cubic vertex** (`Vcyc`, `Vcyc_rankOne`, `Vcyc_planeWave`): the physical-space cubic
  `𝒱_b(U₁, U₂, U₃) = Σ_cyc d_bC[U₁](∂U₂, ∂U₃)` of Section 3.3, evaluated on rank-one arrays, is
  `−V̂_b`; on plane waves `U_k e^{iξ_k·x}` (`∂ ↦ iξ`) it is exactly `V̂_b(ξ; U)` times the phase.
* **Third-order expansion with explicit remainder** (`cRem`, `Qdens_add_expand`,
  `cRem_bound`): `½C(A + H)(X, X) = ½C(A)(X, X) + ½d_AC[H](X, X) + ½𝔠(A, H)(X, X)` exactly,
  where `𝔠(A, H) = C(A + H) − C(A) − d_AC[H]` is the paper's remainder, and
  `|𝔠(A, H)(X, Y)| ≤ K ‖H‖² |X|₁ |Y|₁` for `H` near `0` (uniformly in the arrays). At a constant
  background `b` and `X = ∂h` this is the expansion `L(b + h) = ½C_b(∂h, ∂h) + ½d_bC[h](∂h, ∂h) +
  O(|h|²|∂h|²)` with cubic term the vertex above.
* **The degree-two part of the first variation** (`firstVar_degreeTwo`): the term
  `½d_bC[v](∂h, ∂h) + d_bC[h](∂h, ∂v)` of the first-variation integrand
  `½d_{b+h}C[v](∂h, ∂h) + C(b + h)(∂h, ∂v)` equals `½𝒱_b(h, h, v)`, as used in the derivation of
  the stress identity and of `(M8)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix Filter Topology
open scoped ContDiff

namespace VacuumTransport

variable {m : ℕ}

/-! ### The trilinear structure of the `ΓΓ` form -/

section Trilinear

/-- `Q2` with the three inverse-metric slots separated:
`Σ G₀^{ab}(Γ^c_{ad}(G₁, X)Γ^d_{bc}(G₂, Y) − Γ^c_{ab}(G₁, X)Γ^d_{cd}(G₂, Y))`. -/
def Q2tri (G₀ G₁ G₂ : Mat m) (X Y : Arr m) : ℝ :=
  ∑ a, ∑ b, G₀ a b * ((∑ c, ∑ d, ChrA G₁ X c a d * ChrA G₂ Y d b c)
    - ∑ c, ChrA G₁ X c a b * ∑ d, ChrA G₂ Y d c d)

lemma Q2_eq_Q2tri (G : Mat m) (X Y : Arr m) : Q2 G X Y = Q2tri G G G X Y := rfl

/-- The derivative of `G ↦ Q2 G X Y` in the direction `G'`. -/
def Q2var (G G' : Mat m) (X Y : Arr m) : ℝ :=
  Q2tri G' G G X Y + Q2tri G G' G X Y + Q2tri G G G' X Y

lemma hasDerivAt_ChrA_metric {Gp : ℝ → Mat m} {G' : Mat m} (hG : HasMatDeriv Gp G') (X : Arr m)
    (c a d : Fin m) : HasDerivAt (fun t => ChrA (Gp t) X c a d) (ChrA G' X c a d) 0 := by
  unfold ChrA
  exact HasDerivAt.fun_sum fun e _ => ((hG c e).mul_const _).div_const 2

/-- **The derivative of the `ΓΓ` form along a path of inverse metrics.** -/
theorem hasDerivAt_Q2_path {Gp : ℝ → Mat m} {G' : Mat m} (hG : HasMatDeriv Gp G')
    (X Y : Arr m) : HasDerivAt (fun t => Q2 (Gp t) X Y) (Q2var (Gp 0) G' X Y) 0 := by
  have hX := hasDerivAt_ChrA_metric hG X
  have hY := hasDerivAt_ChrA_metric hG Y
  have h := HasDerivAt.fun_sum fun a (_ : a ∈ univ) => HasDerivAt.fun_sum fun b (_ : b ∈ univ) =>
    (hG a b).fun_mul ((HasDerivAt.fun_sum fun c (_ : c ∈ univ) =>
      HasDerivAt.fun_sum fun d (_ : d ∈ univ) => (hX c a d).fun_mul (hY d b c)).fun_sub
      (HasDerivAt.fun_sum fun c (_ : c ∈ univ) =>
        (hX c a b).fun_mul (HasDerivAt.fun_sum fun d (_ : d ∈ univ) => hY d c d)))
  refine h.congr_deriv ?_
  simp only [Q2var, Q2tri, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [sum_add_distrib]
  ring

lemma ChrA_smul (G : Mat m) (r : ℝ) (X : Arr m) (c a d : Fin m) :
    ChrA G (r • X) c a d = r * ChrA G X c a d := by
  simp only [ChrA, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma Q2tri_add_left (G₀ G₁ G₂ : Mat m) (X X' Y : Arr m) :
    Q2tri G₀ G₁ G₂ (X + X') Y = Q2tri G₀ G₁ G₂ X Y + Q2tri G₀ G₁ G₂ X' Y := by
  simp only [Q2tri, ChrA_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [add_mul, sum_add_distrib]
  ring

lemma Q2tri_add_right (G₀ G₁ G₂ : Mat m) (X Y Y' : Arr m) :
    Q2tri G₀ G₁ G₂ X (Y + Y') = Q2tri G₀ G₁ G₂ X Y + Q2tri G₀ G₁ G₂ X Y' := by
  simp only [Q2tri, ChrA_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [mul_add, sum_add_distrib]
  ring

lemma Q2tri_smul_left (G₀ G₁ G₂ : Mat m) (r : ℝ) (X Y : Arr m) :
    Q2tri G₀ G₁ G₂ (r • X) Y = r * Q2tri G₀ G₁ G₂ X Y := by
  simp only [Q2tri, ChrA_smul]
  rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
  have h1 : ∑ c, ∑ d, r * ChrA G₁ X c a d * ChrA G₂ Y d b c
      = r * ∑ c, ∑ d, ChrA G₁ X c a d * ChrA G₂ Y d b c := by
    rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
  have h2 : ∑ c, r * ChrA G₁ X c a b * ∑ d, ChrA G₂ Y d c d
      = r * ∑ c, ChrA G₁ X c a b * ∑ d, ChrA G₂ Y d c d := by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
  rw [h1, h2]; ring

lemma Q2tri_smul_right (G₀ G₁ G₂ : Mat m) (r : ℝ) (X Y : Arr m) :
    Q2tri G₀ G₁ G₂ X (r • Y) = r * Q2tri G₀ G₁ G₂ X Y := by
  simp only [Q2tri, ChrA_smul]
  rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
  have h1 : ∑ c, ∑ d, ChrA G₁ X c a d * (r * ChrA G₂ Y d b c)
      = r * ∑ c, ∑ d, ChrA G₁ X c a d * ChrA G₂ Y d b c := by
    rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
  have h2 : ∑ c, ChrA G₁ X c a b * ∑ d, r * ChrA G₂ Y d c d
      = r * ∑ c, ChrA G₁ X c a b * ∑ d, ChrA G₂ Y d c d := by
    rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum]; ring
  rw [h1, h2]; ring

end Trilinear

/-! ### The coefficient form `C(A)` and its metric derivative -/

section MetricDerivative

/-- The coefficient form `C(A)(X, Y) = C^{αβ}_{AB}(A) X_{αA} Y_{βB}` of the Einstein–Hilbert
density `½ C(A)(∂g, ∂g)`, i.e. the polarization `Qpol` at `G = A⁻¹`, `j = √|det A|`. -/
def Cform (A : Mat m) (X Y : Arr m) : ℝ := Qpol A⁻¹ (Real.sqrt |A.det|) X Y

/-- The density is half the diagonal of the coefficient form. -/
lemma Qdens_eq_half_Cform (A : Mat m) (X : Arr m) :
    Qdens A⁻¹ (Real.sqrt |A.det|) X = Cform A X X / 2 := by
  simp only [Qdens, Cform, Qpol]; ring

lemma Cform_comm (A : Mat m) (X Y : Arr m) : Cform A X Y = Cform A Y X := by
  simp only [Cform, Qpol]; ring

/-- **The metric derivative** `d_AC[H](X, Y)` of the coefficient form. -/
def dCform (A H : Mat m) (X Y : Arr m) : ℝ :=
  Real.sqrt |A.det| / 2 * (A⁻¹ * H).trace * (Q2 A⁻¹ X Y + Q2 A⁻¹ Y X)
    + Real.sqrt |A.det| * (Q2var A⁻¹ (-(A⁻¹ * H * A⁻¹)) X Y + Q2var A⁻¹ (-(A⁻¹ * H * A⁻¹)) Y X)

lemma dCform_comm (A H : Mat m) (X Y : Arr m) : dCform A H X Y = dCform A H Y X := by
  simp only [dCform]; ring

/-- **`dCform` is the derivative of `C(A + tH)` at `t = 0`.** -/
theorem hasDerivAt_Cform_line {A : Mat m} (hA : A.det ≠ 0) (H : Mat m) (X Y : Arr m) :
    HasDerivAt (fun t : ℝ => Cform (A + t • H) X Y) (dCform A H X Y) 0 := by
  have hline := hasMatDeriv_line A H
  have hA0 : (A + (0 : ℝ) • H).det ≠ 0 := by simpa using hA
  have hG := hasMatDeriv_inv_path hline hA0
  have hj := hasDerivAt_sqrt_abs_det_path hline hA0
  have h := hj.fun_mul ((hasDerivAt_Q2_path hG X Y).fun_add (hasDerivAt_Q2_path hG Y X))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, dCform]

end MetricDerivative

/-! ### Identification with `dBformI` and the cubic vertex -/

section Vertex

variable [NeZero m] (b : LorentzMetric m)

lemma symM_inv_of_symm {A : Mat m} (hA : IsSymmM A) : SymM A⁻¹ := by
  have hT : Aᵀ = A := Matrix.ext fun a c => (hA c a)
  intro a c
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv A) c) a
  rw [hT] at h
  simpa [Matrix.transpose_apply] using h

/-- On rank-one arrays the coefficient form is the two-covector Hessian form `BformI`. -/
lemma Qpol_rankOne {G : Mat m} (hG : SymM G) (j : ℝ) (ξ ζ : Cov m) {U W : Mat m} (hU : SymM U)
    (hW : SymM W) : Qpol G j (rankOne ξ U) (rankOne ζ W) = BformI G j ξ U ζ W := by
  have h := Qdens_rankOne_crossI hG j ξ ζ hU hW
  rw [Qdens_add] at h
  linarith

/-- **The metric derivative of `C` on rank-one arrays is `dBformI`**:
`d_bC[H](ξ ⊗ U, ζ ⊗ W) = d_bB[H](ξ, U; ζ, W)` for symmetric `H, U, W`. -/
theorem dCform_rankOne {H : Mat m} (hH : IsSymmM H) (ξ ζ : Cov m) {U W : Mat m}
    (hU : IsSymmM U) (hW : IsSymmM W) :
    dCform b.mat H (rankOne ξ U) (rankOne ζ W) = dBformI b.inv b.jb H ξ U ζ W := by
  have h1 := hasDerivAt_Cform_line b.det_mat_neg.ne H (rankOne ξ U) (rankOne ζ W)
  have h2 := hasDerivAt_metricBform b hH ξ U ζ W
  have heq : (fun t : ℝ => Cform (b.mat + t • H) (rankOne ξ U) (rankOne ζ W))
      = fun t : ℝ => BformI (b.mat + t • H)⁻¹ (Real.sqrt |(b.mat + t • H).det|) ξ U ζ W := by
    funext t
    have hs : IsSymmM (b.mat + t • H) := fun a c => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, b.symm a c, hH a c]
    exact Qpol_rankOne (symM_inv_of_symm hs) _ ξ ζ hU hW
  rw [heq] at h1
  exact h1.unique h2

/-- The physical-space cubic `𝒱_A(U₁, U₂, U₃) = Σ_cyc d_AC[U₁](X₂, X₃)`, with the undifferentiated
values `U_k` and the derivative arrays `X_k = ∂U_k` as separate arguments. -/
def Vcyc (A U₁ U₂ U₃ : Mat m) (X₁ X₂ X₃ : Arr m) : ℝ :=
  dCform A U₁ X₂ X₃ + dCform A U₂ X₃ X₁ + dCform A U₃ X₁ X₂

/-- **The cubic vertex**: on rank-one arrays `X_k = ξ_k ⊗ U_k` at a constant Lorentzian `b`,
`𝒱_b = Σ_cyc d_bB[U₁](ξ₂, U₂; ξ₃, U₃) = −V̂_b(ξ; U)`. -/
theorem Vcyc_rankOne (ξ₁ ξ₂ ξ₃ : Cov m) {U₁ U₂ U₃ : Mat m} (h₁ : IsSymmM U₁) (h₂ : IsSymmM U₂)
    (h₃ : IsSymmM U₃) :
    Vcyc b.mat U₁ U₂ U₃ (rankOne ξ₁ U₁) (rankOne ξ₂ U₂) (rankOne ξ₃ U₃)
      = -Vhat_g b ξ₁ ξ₂ ξ₃ U₁ U₂ U₃ := by
  rw [Vcyc, dCform_rankOne b h₁ ξ₂ ξ₃ h₂ h₃, dCform_rankOne b h₂ ξ₃ ξ₁ h₃ h₁,
    dCform_rankOne b h₃ ξ₁ ξ₂ h₁ h₂, Vhat_g, VhatI, neg_neg]

/-- **Plane waves**: with `h_k = U_k e^{iξ_k·x}`, `∂h_k = iξ_k ⊗ U_k e^{iξ_k·x}`, the cubic
`𝒱_b(h₁, h₂, h₃)` (complex-bilinear in the derivative slots) is
`i² 𝒱_b(ξ ⊗ U) e^{i(ξ₁+ξ₂+ξ₃)·x} = V̂_b(ξ; U) e^{i(ξ₁+ξ₂+ξ₃)·x}`. -/
theorem Vcyc_planeWave (ξ₁ ξ₂ ξ₃ : Cov m) {U₁ U₂ U₃ : Mat m} (h₁ : IsSymmM U₁)
    (h₂ : IsSymmM U₂) (h₃ : IsSymmM U₃) (φ : ℂ) :
    (Complex.I * Complex.I) * ((Vcyc b.mat U₁ U₂ U₃ (rankOne ξ₁ U₁) (rankOne ξ₂ U₂)
        (rankOne ξ₃ U₃) : ℝ) : ℂ) * φ = (Vhat_g b ξ₁ ξ₂ ξ₃ U₁ U₂ U₃ : ℂ) * φ := by
  rw [Vcyc_rankOne b ξ₁ ξ₂ ξ₃ h₁ h₂ h₃, Complex.I_mul_I]
  push_cast; ring

/-- **The degree-two part of the first variation**: `½d_AC[v](X, X) + d_AC[h](X, Y)` with
`X = ∂h`, `Y = ∂v` equals `½𝒱_A(h, h, v)`. -/
theorem firstVar_degreeTwo (A h v : Mat m) (X Y : Arr m) :
    dCform A v X X / 2 + dCform A h X Y = Vcyc A h h v X X Y / 2 := by
  rw [Vcyc, dCform_comm A h Y X]; ring

end Vertex

/-! ### Third-order expansion with explicit remainder -/

section Remainder

/-- The paper's remainder `𝔠 = C(A + H) − C(A) − d_AC[H]`. -/
def cRem (A H : Mat m) (X Y : Arr m) : ℝ := Cform (A + H) X Y - Cform A X Y - dCform A H X Y

/-- **The exact third-order expansion of the density**:
`L(A + H, X) = L(A, X) + ½d_AC[H](X, X) + ½𝔠(A, H)(X, X)`, `L(A, X) = Qdens A⁻¹ j_A X`. -/
theorem Qdens_add_expand (A H : Mat m) (X : Arr m) :
    Qdens (A + H)⁻¹ (Real.sqrt |(A + H).det|) X
      = Qdens A⁻¹ (Real.sqrt |A.det|) X + dCform A H X X / 2 + cRem A H X X / 2 := by
  rw [Qdens_eq_half_Cform, Qdens_eq_half_Cform, cRem]; ring

/-- The `ℓ¹` size of a derivative array. -/
def arrAbs (X : Arr m) : ℝ := ∑ α, ∑ a, ∑ c, |X α a c|

lemma arrAbs_nonneg (X : Arr m) : 0 ≤ arrAbs X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- The unit arrays. -/
def unitArr (α a c : Fin m) : Arr m := Pi.single α (Matrix.single a c 1)

lemma arr_eq_sum (X : Arr m) : X = ∑ α, ∑ a, ∑ c, X α a c • unitArr α a c := by
  funext β; ext i k
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, unitArr,
    smul_eq_mul]
  rw [Finset.sum_eq_single β (fun α _ hα => by simp [Ne.symm hα]) (by simp)]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp),
    Finset.sum_eq_single k (fun c _ hc => by simp [hc]) (by simp)]
  simp

/-- A bilinear functional on arrays is bounded by its values on unit arrays. -/
lemma abs_bilin_le (B : Arr m → Arr m → ℝ) (hal : ∀ X X' Y, B (X + X') Y = B X Y + B X' Y)
    (hsl : ∀ (r : ℝ) X Y, B (r • X) Y = r * B X Y)
    (har : ∀ X Y Y', B X (Y + Y') = B X Y + B X Y') (hsr : ∀ (r : ℝ) X Y, B X (r • Y) = r * B X Y)
    {K : ℝ} (hK : ∀ α a c β e d, |B (unitArr α a c) (unitArr β e d)| ≤ K) (X Y : Arr m) :
    |B X Y| ≤ K * arrAbs X * arrAbs Y := by
  let L : Arr m →ₗ[ℝ] Arr m →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ B hal hsl har hsr
  have hL : B X Y = L X Y := rfl
  have hexp : L X Y = ∑ β, ∑ e, ∑ d, ∑ α, ∑ a, ∑ c,
      Y β e d * (X α a c * L (unitArr α a c) (unitArr β e d)) := by
    conv_lhs => rw [arr_eq_sum X, arr_eq_sum Y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      mul_sum]
  have hR : K * arrAbs X * arrAbs Y = ∑ β, ∑ e, ∑ d, ∑ α, ∑ a, ∑ c,
      |Y β e d| * (|X α a c| * K) := by
    simp only [arrAbs, mul_sum, sum_mul]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hL, hexp, hR]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun β _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK α a c β e d) (abs_nonneg _))
    (abs_nonneg _)

lemma cRem_add_left (A H : Mat m) (X X' Y : Arr m) :
    cRem A H (X + X') Y = cRem A H X Y + cRem A H X' Y := by
  simp only [cRem, Cform, dCform, Qpol, Q2var, Q2_eq_Q2tri, Q2tri_add_left, Q2tri_add_right]
  ring

lemma cRem_add_right (A H : Mat m) (X Y Y' : Arr m) :
    cRem A H X (Y + Y') = cRem A H X Y + cRem A H X Y' := by
  simp only [cRem, Cform, dCform, Qpol, Q2var, Q2_eq_Q2tri, Q2tri_add_left, Q2tri_add_right]
  ring

lemma cRem_smul_left (A H : Mat m) (r : ℝ) (X Y : Arr m) :
    cRem A H (r • X) Y = r * cRem A H X Y := by
  simp only [cRem, Cform, dCform, Qpol, Q2var, Q2_eq_Q2tri, Q2tri_smul_left, Q2tri_smul_right]
  ring

lemma cRem_smul_right (A H : Mat m) (r : ℝ) (X Y : Arr m) :
    cRem A H X (r • Y) = r * cRem A H X Y := by
  simp only [cRem, Cform, dCform, Qpol, Q2var, Q2_eq_Q2tri, Q2tri_smul_left, Q2tri_smul_right]
  ring

/-! #### Smoothness of the coefficients in the metric -/

lemma contDiff_detArr {n : WithTop ℕ∞} : ContDiff ℝ n (detArr (m := m)) := by
  have h : (detArr (m := m)) = fun M => ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M
    simp only [detArr, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [h]; fun_prop

lemma inv_entry_eq (B : Mat m) (a c : Fin m) :
    B⁻¹ a c = (detArr (toArr B))⁻¹
      * detArr (fun k l => if k = c then (Pi.single a (1 : ℝ) : Fin m → ℝ) l else B k l) := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  congr 1
  simp only [detArr]
  congr 1
  ext k l
  simp only [Matrix.updateRow_apply, Matrix.of_apply]

lemma contDiffAt_inv_entry {A : Mat m} (hA : A.det ≠ 0) {n : WithTop ℕ∞} (a c : Fin m) :
    ContDiffAt ℝ n (fun M : Fin m → Fin m → ℝ => (A + Matrix.of M)⁻¹ a c) 0 := by
  simp_rw [inv_entry_eq]
  have hl : (fun M : Fin m → Fin m → ℝ => detArr (toArr (A + Matrix.of M)))
      = fun M => detArr (toArr A + M) := by
    funext M; rfl
  have hd : ContDiff ℝ n fun M : Fin m → Fin m → ℝ => detArr (toArr (A + Matrix.of M)) := by
    rw [hl]; exact contDiff_detArr.comp (contDiff_const.add contDiff_id)
  have hu : ContDiff ℝ n fun M : Fin m → Fin m → ℝ =>
      detArr (fun k l => if k = c then (Pi.single a (1 : ℝ) : Fin m → ℝ) l
        else (A + Matrix.of M) k l) := by
    refine contDiff_detArr.comp (contDiff_pi.2 fun k => contDiff_pi.2 fun l => ?_)
    by_cases hk : k = c
    · simp only [hk, ↓reduceIte]; exact contDiff_const
    · simp only [hk, ↓reduceIte, Matrix.add_apply, Matrix.of_apply]
      fun_prop
  have h0 : detArr (toArr (A + Matrix.of (0 : Fin m → Fin m → ℝ))) ≠ 0 := by
    rw [detArr_toArr]; simpa using hA
  exact (hd.contDiffAt.inv h0).mul hu.contDiffAt

lemma contDiffAt_Q2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {Gf : E → Mat m} {x : E} (hG : ∀ a c, ContDiffAt ℝ n (fun y => Gf y a c) x) (X Y : Arr m) :
    ContDiffAt ℝ n (fun y => Q2 (Gf y) X Y) x := by
  have hC : ∀ (Z : Arr m) c a d, ContDiffAt ℝ n (fun y => ChrA (Gf y) Z c a d) x := by
    intro Z c a d
    unfold ChrA
    exact ContDiffAt.sum fun e _ => ((hG c e).mul contDiffAt_const).div_const 2
  unfold Q2
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hG a b).mul
    ((ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ => (hC X c a d).mul (hC Y d b c)).sub
      (ContDiffAt.sum fun c _ => (hC X c a b).mul (ContDiffAt.sum fun d _ => hC Y d c d)))

lemma contDiffAt_Cform {A : Mat m} (hA : A.det ≠ 0) (X Y : Arr m) :
    ContDiffAt ℝ 2 (fun M : Fin m → Fin m → ℝ => Cform (A + Matrix.of M) X Y) 0 := by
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
  unfold Cform Qpol
  exact hj.mul ((contDiffAt_Q2 hG X Y).add (contDiffAt_Q2 hG Y X))

/-- Second-order Taylor bound for a `C²` function. -/
lemma exists_taylor2_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ y in 𝓝 (0 : E), |f y - f 0 - fderiv ℝ f 0 y| ≤ K * ‖y‖ ^ 2 := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 (0 : E), y ∈ t ∧ DifferentiableAt ℝ f y :=
    (Filter.eventually_of_mem ht fun y hy => hy).and hd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨K, K.2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with y hy
  have hy' : ‖y‖ < r := by simpa using hy
  have hsub : Metric.closedBall (0 : E) ‖y‖ ⊆ Metric.ball 0 r := fun z hz => by
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simpa using hz.trans_lt hy'
  have h0t : (0 : E) ∈ t := (hball 0 (Metric.mem_ball_self hr)).1
  set g : E → ℝ := fun z => f z - fderiv ℝ f 0 z
  have hgd : ∀ z ∈ Metric.closedBall (0 : E) ‖y‖, DifferentiableAt ℝ g z := fun z hz =>
    (hball z (hsub hz)).2.sub (fderiv ℝ f 0).differentiableAt
  have hgb : ∀ z ∈ Metric.closedBall (0 : E) ‖y‖, ‖fderiv ℝ g z‖ ≤ K * ‖y‖ := by
    intro z hz
    have hfz := (hball z (hsub hz)).2
    have : fderiv ℝ g z = fderiv ℝ f z - fderiv ℝ f 0 := by
      simp only [g]
      rw [fderiv_fun_sub hfz (fderiv ℝ f 0).differentiableAt, ContinuousLinearMap.fderiv]
    rw [this, ← dist_eq_norm]
    refine (hK.dist_le_mul z (hball z (hsub hz)).1 0 h0t).trans ?_
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    rw [dist_zero_right]
    exact mul_le_mul_of_nonneg_left hz K.2
  have hmv := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le hgd hgb
    (Metric.mem_closedBall_self (norm_nonneg y)) (by simp : y ∈ Metric.closedBall (0 : E) ‖y‖)
  simp only [g, map_zero, sub_zero, Real.norm_eq_abs] at hmv
  calc |f y - f 0 - fderiv ℝ f 0 y| = |f y - fderiv ℝ f 0 y - f 0| := by ring_nf
    _ ≤ K * ‖y‖ * ‖y‖ := hmv
    _ = K * ‖y‖ ^ 2 := by ring

lemma cRem_taylor {A : Mat m} (hA : A.det ≠ 0) (X Y : Arr m) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), |cRem A (Matrix.of M) X Y| ≤ K * ‖M‖ ^ 2 := by
  have hψ := contDiffAt_Cform hA X Y
  obtain ⟨K, hK0, hK⟩ := exists_taylor2_bound hψ
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK] with M hM
  have hl : HasDerivAt (fun t : ℝ => t • M) M 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const M
  have hF : HasFDerivAt (fun M : Fin m → Fin m → ℝ => Cform (A + Matrix.of M) X Y)
      (fderiv ℝ (fun M : Fin m → Fin m → ℝ => Cform (A + Matrix.of M) X Y) 0)
      ((fun t : ℝ => t • M) 0) := by
    simpa using (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hl
  have h2 := hasDerivAt_Cform_line hA (Matrix.of M) X Y
  have h12 := h1.unique h2
  have h0 : A + Matrix.of (0 : Fin m → Fin m → ℝ) = A := by simp
  rw [h0, h12] at hM
  exact hM

/-- **The quadratic remainder bound**: `|𝔠(A, H)(X, Y)| ≤ K ‖H‖² |X|₁ |Y|₁` for all `H` near `0`,
uniformly in the derivative arrays (`H = Matrix.of M`, `‖M‖` the sup norm of the entries). -/
theorem cRem_bound {A : Mat m} (hA : A.det ≠ 0) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), ∀ X Y : Arr m,
      |cRem A (Matrix.of M) X Y| ≤ K * ‖M‖ ^ 2 * arrAbs X * arrAbs Y := by
  have hpair : ∀ i k : Fin m × Fin m × Fin m, ∃ K, 0 ≤ K ∧
      ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ),
        |cRem A (Matrix.of M) (unitArr i.1 i.2.1 i.2.2) (unitArr k.1 k.2.1 k.2.2)|
          ≤ K * ‖M‖ ^ 2 := fun i k => cRem_taylor hA _ _
  choose K hK0 hK using hpair
  refine ⟨∑ i, ∑ k, K i k, sum_nonneg fun i _ => sum_nonneg fun k _ => hK0 i k, ?_⟩
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => hK i k]
    with M hM X Y
  refine abs_bilin_le (cRem A (Matrix.of M)) (cRem_add_left A _) (cRem_smul_left A _)
    (cRem_add_right A _) (cRem_smul_right A _) (fun α a c β e d => ?_) X Y
  refine (hM (α, a, c) (β, e, d)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (single_le_sum (fun k _ => hK0 (α, a, c) k) (mem_univ (β, e, d))).trans
    (single_le_sum (f := fun i => ∑ k, K i k)
      (fun i _ => sum_nonneg fun k _ => hK0 i k) (mem_univ (α, a, c)))

end Remainder

end VacuumTransport

end
