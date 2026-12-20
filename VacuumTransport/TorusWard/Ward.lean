module

public import VacuumTransport.GeneralLorentzian.MetricDerivative

/-!
# The torus Ward identity (Lemma ward) for every symmetric inverse metric

Over any field of characteristic zero (so that the identity can be applied to complex Fourier
amplitudes), with `G` a symmetric inverse metric and `j` a density factor:

* `BcoreVarI G G'` is the variation of the two-covector form `j⁻¹ B` in the direction `G'` of the
  inverse metric, and `dBformI G j H = ½ j tr_G H · B + j · BcoreVarI G (−GHG)` is the metric
  derivative `d_b C[H]^{αβ} ξ_α ζ_β U W` (`dBformI_diag`: on the diagonal it is `dMetricP_g`);
* `VhatI` is the cubic vertex `V̂_b(ξ; U₁, U₂, U₃) = Σ_cyc d_bC[U₁](iξ₂U₂, iξ₃U₃)`;
* `ellI G ξ₁ v ξ₂ U = b⁻¹(ξ₂, v) U + ξ₁ ⊙ U(v♯, ·)` is the symbol of the Lie derivative `𝓛_X U`
  with `X = b⁻¹v`;
* `torus_ward`: for `ξ₁ + ξ₂ + ξ₃ = 0` and symmetric `U₂, U₃`,
  `V̂(ξ; ξ₁ ⊙ v, U₂, U₃) = −P(ξ₃)(ℓ(ξ₁,v;ξ₂,U₂), U₃) − P(ξ₂)(ℓ(ξ₁,v;ξ₃,U₃), U₂)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

section WardI

variable {R : Type*} [Field R] [CharZero R] {m : ℕ}

/-- The variation of `j⁻¹ B(ξ, U; ζ, W)` in the direction `G'` of the inverse metric. -/
def BcoreVarI (G G' : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  bdotI G' (contrI G U ζ) (contrI G W ξ) + bdotI G (contrI G' U ζ) (contrI G W ξ)
    + bdotI G (contrI G U ζ) (contrI G' W ξ)
    - (bdotI G' ξ ζ * ipbI G U W + bdotI G ξ ζ * (ipb2I G' G U W + ipb2I G G' U W)) / 2
    - ((bdotI G' ζ (contrI G U ξ) + bdotI G ζ (contrI G' U ξ)) * trbI G W
        + bdotI G ζ (contrI G U ξ) * trbI G' W) / 2
    - ((bdotI G' ξ (contrI G W ζ) + bdotI G ξ (contrI G' W ζ)) * trbI G U
        + bdotI G ξ (contrI G W ζ) * trbI G' U) / 2
    + (bdotI G' ξ ζ * trbI G U * trbI G W
        + bdotI G ξ ζ * (trbI G' U * trbI G W + trbI G U * trbI G' W)) / 2

/-- `j⁻¹ d_b B[H](ξ, U; ζ, W)`: density variation plus inverse-metric variation `−GHG`. -/
def dBcoreI (G H : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R) (U : Matrix (Fin m) (Fin m) R)
    (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  (1 / 2) * trbI G H * BcoreI G ξ U ζ W + BcoreVarI G (-(G * H * G)) ξ U ζ W

/-- The metric derivative `d_b C[H]^{αβ}_{AB} ξ_α ζ_β U_A W_B`. -/
def dBformI (G : Matrix (Fin m) (Fin m) R) (j : R) (H : Matrix (Fin m) (Fin m) R) (ξ : Fin m → R)
    (U : Matrix (Fin m) (Fin m) R) (ζ : Fin m → R) (W : Matrix (Fin m) (Fin m) R) : R :=
  j * dBcoreI G H ξ U ζ W

/-- The cubic vertex `V̂_b(ξ; U₁, U₂, U₃) = −Σ_cyc d_bB[U₁](ξ₂, U₂; ξ₃, U₃)`. -/
def VhatI (G : Matrix (Fin m) (Fin m) R) (j : R) (ξ₁ : Fin m → R) (U₁ : Matrix (Fin m) (Fin m) R)
    (ξ₂ : Fin m → R) (U₂ : Matrix (Fin m) (Fin m) R) (ξ₃ : Fin m → R)
    (U₃ : Matrix (Fin m) (Fin m) R) : R :=
  -(dBformI G j U₁ ξ₂ U₂ ξ₃ U₃ + dBformI G j U₂ ξ₃ U₃ ξ₁ U₁ + dBformI G j U₃ ξ₁ U₁ ξ₂ U₂)

/-- The symbol `ℓ(ξ₁, b⁻¹v; ξ₂, U) = b⁻¹(ξ₂, v) U + ξ₁ ⊙ U(v♯, ·)` of the Lie derivative. -/
def ellI (G : Matrix (Fin m) (Fin m) R) (ξ₁ v ξ₂ : Fin m → R) (U : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  bdotI G ξ₂ v • U + symI ξ₁ (contrI G U v)

/-- The cubic contraction `tr(G H G U G W)`. -/
def cubI (G H U W : Matrix (Fin m) (Fin m) R) : R := ipbI G H (U * G * W)

variable {G H U W : Matrix (Fin m) (Fin m) R}

lemma ipb2I_neg_left (G₁ G₂ U W : Matrix (Fin m) (Fin m) R) :
    ipb2I (-G₁) G₂ U W = -ipb2I G₁ G₂ U W := by
  simp only [ipb2I, Matrix.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma ipb2I_neg_right (G₁ G₂ U W : Matrix (Fin m) (Fin m) R) :
    ipb2I G₁ (-G₂) U W = -ipb2I G₁ G₂ U W := by
  simp only [ipb2I, Matrix.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma ipb2I_swap (G₁ G₂ : Matrix (Fin m) (Fin m) R) (hU : SymM U) (hW : SymM W) :
    ipb2I G₁ G₂ U W = ipb2I G₂ G₁ U W := by
  unfold ipb2I
  rw [sum_comm]
  refine sum_congr rfl fun a₂ _ => sum_congr rfl fun a₁ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c₂ _ => sum_congr rfl fun c₁ _ => by rw [hU a₂ a₁, hW c₂ c₁]; ring

lemma ipb2I_eq_frob (G₁ G₂ U W : Matrix (Fin m) (Fin m) R) :
    ipb2I G₁ G₂ U W = frobI G₁ (U * G₂ * Wᵀ) := by
  simp only [ipb2I, frobI, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine sum_congr rfl fun a₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c₁ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `ipb2I (GHG) G U W = tr(G H G U G W)`. -/
lemma ipb2I_mulG (hG : SymM G) (hU : SymM U) (hW : SymM W) :
    ipb2I (G * H * G) G U W = cubI G H U W := by
  rw [ipb2I_eq_frob, cubI, ipbI_eq, frobI_eq_trace, frobI_eq_trace, hW.transpose_eq]
  simp only [transpose_mul, hG.transpose_eq, hU.transpose_eq, hW.transpose_eq, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma ipbI_vecMulVec_left (p q : Fin m → R) (X : Matrix (Fin m) (Fin m) R) :
    ipbI G (vecMulVec p q) X = bdotI G q (contrI G X p) := by
  simp only [ipbI, vecMulVec_apply, bdotI, contrI, mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun a₂ _ => ?_
  conv_lhs => arg 2; ext a₁; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `ipbI G (x y + y x) X` for an arbitrary `X`. -/
lemma ipbI_symI_left' (x y : Fin m → R) (X : Matrix (Fin m) (Fin m) R) :
    ipbI G (symI x y) X = bdotI G y (contrI G X x) + bdotI G x (contrI G X y) := by
  rw [symI_eq_vecMulVec, ipbI_add_left, ipbI_vecMulVec_left, ipbI_vecMulVec_left]

lemma contrI_mul3 (A B : Matrix (Fin m) (Fin m) R) (x : Fin m → R) :
    contrI G (A * G * B) x = contrI G B (contrI G A x) := by
  simp only [contrI_eq, vecMul_vecMul, Matrix.mul_assoc]

lemma cubI_symI_H (x y : Fin m → R) (U W : Matrix (Fin m) (Fin m) R) :
    cubI G (symI x y) U W
      = bdotI G y (contrI G W (contrI G U x)) + bdotI G x (contrI G W (contrI G U y)) := by
  rw [cubI, ipbI_symI_left', contrI_mul3, contrI_mul3]

lemma cubI_symI_U (hG : SymM G) (x y : Fin m → R) (H W : Matrix (Fin m) (Fin m) R) :
    cubI G H (symI x y) W
      = bdotI G (contrI G W y) (contrI G H x) + bdotI G (contrI G W x) (contrI G H y) := by
  have e : symI x y * G * W = vecMulVec x (contrI G W y) + vecMulVec y (contrI G W x) := by
    rw [symI_eq_vecMulVec, Matrix.add_mul, Matrix.add_mul, vecMulVec_mul, vecMulVec_mul,
      vecMulVec_mul, vecMulVec_mul, contrI_eq, contrI_eq]
  rw [cubI, ipbI_comm hG, e, ipbI_add_left, ipbI_vecMulVec_left, ipbI_vecMulVec_left]

lemma cubI_symI_W (hG : SymM G) (hU : SymM U) (x y : Fin m → R) (H : Matrix (Fin m) (Fin m) R) :
    cubI G H U (symI x y)
      = bdotI G y (contrI G H (contrI G U x)) + bdotI G x (contrI G H (contrI G U y)) := by
  have e : U * G * symI x y = vecMulVec (contrI G U x) y + vecMulVec (contrI G U y) x := by
    rw [symI_eq_vecMulVec, Matrix.mul_add, mul_vecMulVec, mul_vecMulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, ← contrI_eq_mulVec x hG hU, ← contrI_eq_mulVec y hG hU]
  rw [cubI, ipbI_comm hG, e, ipbI_add_left, ipbI_vecMulVec_left, ipbI_vecMulVec_left]

lemma ipb2I_mulG_right (hG : SymM G) (hU : SymM U) (hW : SymM W) :
    ipb2I G (G * H * G) U W = cubI G H U W := by
  rw [ipb2I_swap _ _ hU hW, ipb2I_mulG hG hU hW]

/-- **Torus Ward identity, core form** (`j = 1`, `ξ₃ = −ξ₁ − ξ₂`). -/
theorem torus_ward_core (hG : SymM G) {U₂ U₃ : Matrix (Fin m) (Fin m) R} (hU₂ : SymM U₂)
    (hU₃ : SymM U₃) (ξ₁ ξ₂ v : Fin m → R) :
    -(dBcoreI G (symI ξ₁ v) ξ₂ U₂ (-(ξ₁ + ξ₂)) U₃ + dBcoreI G U₂ (-(ξ₁ + ξ₂)) U₃ ξ₁ (symI ξ₁ v)
        + dBcoreI G U₃ ξ₁ (symI ξ₁ v) ξ₂ U₂)
      = -PcoreI G (-(ξ₁ + ξ₂)) (ellI G ξ₁ v ξ₂ U₂) U₃
        - PcoreI G ξ₂ (ellI G ξ₁ v (-(ξ₁ + ξ₂)) U₃) U₂ := by
  have hS : SymM (symI ξ₁ v) := symI_symM ξ₁ v
  -- canonical orientation of the scalar atoms
  have b21 : bdotI G ξ₂ ξ₁ = bdotI G ξ₁ ξ₂ := bdotI_comm _ _ hG
  have bv1 : bdotI G v ξ₁ = bdotI G ξ₁ v := bdotI_comm _ _ hG
  have bv2 : bdotI G v ξ₂ = bdotI G ξ₂ v := bdotI_comm _ _ hG
  have c1 : ∀ (X : Matrix (Fin m) (Fin m) R) y, bdotI G (contrI G X y) ξ₁ = bdotI G ξ₁ (contrI G X y) :=
    fun _ _ => bdotI_comm _ _ hG
  have c2 : ∀ (X : Matrix (Fin m) (Fin m) R) y, bdotI G (contrI G X y) ξ₂ = bdotI G ξ₂ (contrI G X y) :=
    fun _ _ => bdotI_comm _ _ hG
  have cv : ∀ (X : Matrix (Fin m) (Fin m) R) y, bdotI G (contrI G X y) v = bdotI G v (contrI G X y) :=
    fun _ _ => bdotI_comm _ _ hG
  have s21₂ : bdotI G ξ₂ (contrI G U₂ ξ₁) = bdotI G ξ₁ (contrI G U₂ ξ₂) := bdotI_contrI_swap _ _ hU₂
  have sv1₂ : bdotI G v (contrI G U₂ ξ₁) = bdotI G ξ₁ (contrI G U₂ v) := bdotI_contrI_swap _ _ hU₂
  have sv2₂ : bdotI G v (contrI G U₂ ξ₂) = bdotI G ξ₂ (contrI G U₂ v) := bdotI_contrI_swap _ _ hU₂
  have s21₃ : bdotI G ξ₂ (contrI G U₃ ξ₁) = bdotI G ξ₁ (contrI G U₃ ξ₂) := bdotI_contrI_swap _ _ hU₃
  have sv1₃ : bdotI G v (contrI G U₃ ξ₁) = bdotI G ξ₁ (contrI G U₃ v) := bdotI_contrI_swap _ _ hU₃
  have sv2₃ : bdotI G v (contrI G U₃ ξ₂) = bdotI G ξ₂ (contrI G U₃ v) := bdotI_contrI_swap _ _ hU₃
  have μ : ∀ x y, bdotI G (contrI G U₃ y) (contrI G U₂ x) = bdotI G (contrI G U₂ x) (contrI G U₃ y) :=
    fun _ _ => bdotI_comm _ _ hG
  have n1 : ∀ x y, bdotI G x (contrI G U₂ (contrI G U₃ y))
      = bdotI G (contrI G U₂ x) (contrI G U₃ y) := fun x y => by
    rw [bdotI_contrI_swap _ _ hU₂, bdotI_comm _ _ hG]
  have n2 : ∀ x y, bdotI G x (contrI G U₃ (contrI G U₂ y))
      = bdotI G (contrI G U₂ y) (contrI G U₃ x) := fun x y => bdotI_contrI_swap _ _ hU₃
  have i32 : ipbI G U₃ U₂ = ipbI G U₂ U₃ := ipbI_comm hG
  simp only [dBcoreI, BcoreVarI, BcoreI, PcoreI, ellI, qbI, bdotI_negG, contrI_negG, trbI_negG,
    ipb2I_neg_left, ipb2I_neg_right, ipb2I_mulG hG hU₂ hU₃, ipb2I_mulG hG hU₃ hS,
    ipb2I_mulG hG hS hU₂, ipb2I_mulG_right hG hU₂ hU₃, ipb2I_mulG_right hG hU₃ hS,
    ipb2I_mulG_right hG hS hU₂, cubI_symI_H, cubI_symI_U hG, cubI_symI_W hG hU₃,
    bdotI_mulG, contrI_mulG, trbI_mulG _ hG, contrI_symI _ _ _ hG, trbI_symI _ _ hG,
    ipbI_symI_left _ _ hU₂, ipbI_symI_left _ _ hU₃, ipbI_symI_right _ _ hG hU₂,
    ipbI_symI_right _ _ hG hU₃, ipbI_add_left, ipbI_smul_left, contrI_add_left, contrI_smul_left,
    trbI_add, trbI_smul, contrI_add_right, contrI_neg_right, contrI_smul_right, bdotI_add_left,
    bdotI_add_right, bdotI_neg_left, bdotI_neg_right, bdotI_smul_left, bdotI_smul_right,
    b21, bv1, bv2, c1, c2, cv, s21₂, sv1₂, sv2₂, s21₃, sv1₃, sv2₃, μ, n1, n2, i32]
  ring

/-- **Torus Ward identity (Lemma ward)** for every symmetric inverse metric `G`, density `j` and
covectors `ξ₁ + ξ₂ + ξ₃ = 0`:
`V̂(ξ; ξ₁ ⊙ v, U₂, U₃) = −P(ξ₃)(ℓ(ξ₁,v;ξ₂,U₂), U₃) − P(ξ₂)(ℓ(ξ₁,v;ξ₃,U₃), U₂)`. -/
theorem torus_ward (hG : SymM G) (j : R) {ξ₁ ξ₂ ξ₃ : Fin m → R} (hξ : ξ₁ + ξ₂ + ξ₃ = 0)
    (v : Fin m → R) {U₂ U₃ : Matrix (Fin m) (Fin m) R} (hU₂ : SymM U₂) (hU₃ : SymM U₃) :
    VhatI G j ξ₁ (symI ξ₁ v) ξ₂ U₂ ξ₃ U₃
      = -PformI G j ξ₃ (ellI G ξ₁ v ξ₂ U₂) U₃ - PformI G j ξ₂ (ellI G ξ₁ v ξ₃ U₃) U₂ := by
  obtain rfl : ξ₃ = -(ξ₁ + ξ₂) := eq_neg_of_add_eq_zero_right hξ
  have h := torus_ward_core hG hU₂ hU₃ ξ₁ ξ₂ v
  simp only [VhatI, dBformI, PformI]
  linear_combination j * h

end WardI

/-! ### The metric derivative of `B` for a constant Lorentzian metric -/

section real

variable {m : ℕ} [NeZero m]

/-- On the diagonal the derivative of `B` is the derivative of the Hessian symbol. -/
lemma dBformI_diag (b : LorentzMetric m) (H : Mat m) (ξ : Cov m) (U W : Mat m) :
    dBformI b.inv b.jb H ξ U ξ W = dMetricP_g b H ξ U W := by
  simp only [dBformI, dBcoreI, dMetricP_g, PcoreVarI, PcoreD, BcoreVarI, BcoreI, PcoreI, bdotD,
    contrD, trbD, ipbD, qbI, contrI_zero_right, contrI_zero_left, bdotI_zero_left,
    bdotI_zero_right, trbI_zero, ipbI_zero_left, ipbI_zero_right, add_zero]
  ring

/-- **`dBformI` is the derivative of `B` along `t ↦ b + tH`.** -/
theorem hasDerivAt_metricBform (b : LorentzMetric m) {H : Mat m} (hH : IsSymmM H)
    (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m) :
    HasDerivAt (fun t : ℝ => BformI (b.mat + t • H)⁻¹ (Real.sqrt |(b.mat + t • H).det|) ξ U ζ W)
      (dBformI b.inv b.jb H ξ U ζ W) 0 := by
  have hG := hasMatDeriv_inv_line b.det_mat_neg.ne H
  have hξ := hasVecDeriv_const ξ
  have hζ := hasVecDeriv_const ζ
  have hU := hasMatDeriv_const U
  have hW := hasMatDeriv_const W
  have hcUζ := hasVecDeriv_contrI_path hG hU hζ
  have hcWξ := hasVecDeriv_contrI_path hG hW hξ
  have hcUξ := hasVecDeriv_contrI_path hG hU hξ
  have hcWζ := hasVecDeriv_contrI_path hG hW hζ
  have hA := hasDerivAt_bdotI_path hG hcUζ hcWξ
  have hq := hasDerivAt_bdotI_path hG hξ hζ
  have hI := hasDerivAt_ipbI_path hG hU hW
  have hzU := hasDerivAt_bdotI_path hG hζ hcUξ
  have hxW := hasDerivAt_bdotI_path hG hξ hcWζ
  have htU := hasDerivAt_trbI_path hG hU
  have htW := hasDerivAt_trbI_path hG hW
  have hcore := (((hA.fun_sub ((hq.fun_mul hI).div_const 2)).fun_sub
    ((hzU.fun_mul htW).div_const 2)).fun_sub ((hxW.fun_mul htU).div_const 2)).fun_add
    (((hq.fun_mul htU).fun_mul htW).div_const 2)
  refine ((hasDerivAt_jb_line b hH).fun_mul hcore).congr_deriv ?_
  simp only [zero_smul, add_zero, mat_inv_eq, ← b.jb_eq_sqrt]
  simp only [dBformI, dBcoreI, BcoreVarI, BcoreI, bdotD, contrD, trbD, ipbD, contrI_zero_right,
    contrI_zero_left, bdotI_zero_left, bdotI_zero_right, trbI_zero, ipbI_zero_left,
    ipbI_zero_right, add_zero]
  ring

end real

end VacuumTransport

end
