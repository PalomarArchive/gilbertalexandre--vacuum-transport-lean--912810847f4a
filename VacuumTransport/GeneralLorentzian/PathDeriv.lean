module

public import VacuumTransport.GeneralLorentzian.Ideal

/-!
# Entrywise path calculus for the Hessian symbol, and the infinitesimal `gl(m)` identity

`HasMatDeriv A A'` / `HasVecDeriv x x'` say that every entry of a matrix (vector) path has the
given derivative at `t = 0`. The contractions `b⁻¹(x,y)`, `U_x`, `tr_b U`, `⟨U,W⟩_b` are polynomials
in the entries, so the product rule gives their derivatives along simultaneous paths of the inverse
metric `G`, the covector `x` and the tensors `U, W`; `hasDerivAt_PcoreI_path` assembles these into
the derivative `PcoreD` of `j⁻¹ P_b(ξ)(U, W)`.

The congruence identity `PcoreI_congrN`, `P_{N G Nᵀ}(ξ)(U,W) = P_G(Nᵀξ)(NᵀUN, NᵀWN)`, holds for
every matrix `N` (no inverse). Differentiating both sides along `N = 1 + tB` and using uniqueness
of derivatives gives the infinitesimal `gl(m)` identity `gl_identity`:
`δ_G P[BG + GBᵀ] = (Bᵀξ)·∂_ξ P + P(BᵀU + UB, W) + P(U, BᵀW + WB)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

variable {m : ℕ}

/-! ### Path predicates -/

/-- Every entry of the matrix path `A` has derivative `A'` at `0`. -/
def HasMatDeriv (A : ℝ → Mat m) (A' : Mat m) : Prop :=
  ∀ a c, HasDerivAt (fun t => A t a c) (A' a c) 0

/-- Every entry of the vector path `x` has derivative `x'` at `0`. -/
def HasVecDeriv (x : ℝ → Cov m) (x' : Cov m) : Prop :=
  ∀ a, HasDerivAt (fun t => x t a) (x' a) 0

section paths

variable {A C : ℝ → Mat m} {A' C' : Mat m}

lemma hasMatDeriv_const (A₀ : Mat m) : HasMatDeriv (fun _ => A₀) 0 := fun a c => by
  simpa using hasDerivAt_const (0 : ℝ) (A₀ a c)

lemma hasVecDeriv_const (x₀ : Cov m) : HasVecDeriv (fun _ => x₀) 0 := fun a => by
  simpa using hasDerivAt_const (0 : ℝ) (x₀ a)

lemma hasMatDeriv_line (A₀ B : Mat m) : HasMatDeriv (fun t => A₀ + t • B) B := fun a c => by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B a c)).const_add (A₀ a c)

lemma HasMatDeriv.mul (hA : HasMatDeriv A A') (hC : HasMatDeriv C C') :
    HasMatDeriv (fun t => A t * C t) (A' * C 0 + A 0 * C') := by
  intro a c
  have h := HasDerivAt.fun_sum fun d (_ : d ∈ univ) => (hA a d).fun_mul (hC d c)
  simp only [Matrix.mul_apply, Matrix.add_apply]
  exact h.congr_deriv sum_add_distrib

lemma HasMatDeriv.transpose (hA : HasMatDeriv A A') : HasMatDeriv (fun t => (A t)ᵀ) A'ᵀ :=
  fun a c => hA c a

lemma HasMatDeriv.mulVec (hA : HasMatDeriv A A') (x₀ : Cov m) :
    HasVecDeriv (fun t => A t *ᵥ x₀) (A' *ᵥ x₀) := by
  intro a
  have h := HasDerivAt.fun_sum fun d (_ : d ∈ univ) => (hA a d).mul_const (x₀ d)
  exact h

end paths

/-! ### Derivatives of the contractions along paths -/

/-- `δ b⁻¹(x, y)`. -/
def bdotD (G G' : Mat m) (x x' y y' : Cov m) : ℝ :=
  bdotI G' x y + bdotI G x' y + bdotI G x y'
/-- `δ U_x`. -/
def contrD (G G' : Mat m) (x x' : Cov m) (U U' : Mat m) : Cov m :=
  contrI G' U x + contrI G U x' + contrI G U' x
/-- `δ tr_b U`. -/
def trbD (G G' U U' : Mat m) : ℝ := trbI G' U + trbI G U'
/-- `⟨U, W⟩` with two (possibly different) inverse metrics in the two slots. -/
def ipb2I {R : Type*} [Field R] (G₁ G₂ U W : Matrix (Fin m) (Fin m) R) : R :=
  ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂, G₁ a₁ c₁ * G₂ a₂ c₂ * U a₁ a₂ * W c₁ c₂
/-- `δ ⟨U, W⟩_b`. -/
def ipbD (G G' U U' W W' : Mat m) : ℝ :=
  ipb2I G' G U W + ipb2I G G' U W + ipbI G U' W + ipbI G U W'

section pathlemmas

variable {G U W : ℝ → Mat m} {G' U' W' : Mat m} {x y : ℝ → Cov m} {x' y' : Cov m}

lemma hasDerivAt_bdotI_path (hG : HasMatDeriv G G') (hx : HasVecDeriv x x')
    (hy : HasVecDeriv y y') :
    HasDerivAt (fun t => bdotI (G t) (x t) (y t)) (bdotD (G 0) G' (x 0) x' (y 0) y') 0 := by
  have h := HasDerivAt.fun_sum fun a (_ : a ∈ univ) => HasDerivAt.fun_sum fun c (_ : c ∈ univ) =>
    ((hG a c).fun_mul (hx a)).fun_mul (hy c)
  refine h.congr_deriv ?_
  simp only [bdotD, bdotI, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

lemma hasVecDeriv_contrI_path (hG : HasMatDeriv G G') (hU : HasMatDeriv U U')
    (hx : HasVecDeriv x x') :
    HasVecDeriv (fun t => contrI (G t) (U t) (x t)) (contrD (G 0) G' (x 0) x' (U 0) U') := by
  intro c
  have h := HasDerivAt.fun_sum fun a (_ : a ∈ univ) => HasDerivAt.fun_sum fun d (_ : d ∈ univ) =>
    ((hG a d).fun_mul (hx a)).fun_mul (hU d c)
  refine h.congr_deriv ?_
  simp only [contrD, contrI, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring

lemma hasDerivAt_trbI_path (hG : HasMatDeriv G G') (hU : HasMatDeriv U U') :
    HasDerivAt (fun t => trbI (G t) (U t)) (trbD (G 0) G' (U 0) U') 0 := by
  have h := HasDerivAt.fun_sum fun a (_ : a ∈ univ) => HasDerivAt.fun_sum fun c (_ : c ∈ univ) =>
    (hG a c).fun_mul (hU a c)
  refine h.congr_deriv ?_
  simp only [trbD, trbI, ← sum_add_distrib]

lemma hasDerivAt_ipbI_path (hG : HasMatDeriv G G') (hU : HasMatDeriv U U')
    (hW : HasMatDeriv W W') :
    HasDerivAt (fun t => ipbI (G t) (U t) (W t)) (ipbD (G 0) G' (U 0) U' (W 0) W') 0 := by
  have h := HasDerivAt.fun_sum fun a₁ (_ : a₁ ∈ univ) => HasDerivAt.fun_sum fun a₂ (_ : a₂ ∈ univ) =>
    HasDerivAt.fun_sum fun c₁ (_ : c₁ ∈ univ) => HasDerivAt.fun_sum fun c₂ (_ : c₂ ∈ univ) =>
    (((hG a₁ c₁).fun_mul (hG a₂ c₂)).fun_mul (hU a₁ a₂)).fun_mul (hW c₁ c₂)
  refine h.congr_deriv ?_
  simp only [ipbD, ipb2I, ipbI, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

end pathlemmas

/-- The derivative of `j⁻¹ P_b(ξ)(U, W)` along simultaneous paths of `G, ξ, U, W`. -/
def PcoreD (G G' : Mat m) (x x' : Cov m) (U U' W W' : Mat m) : ℝ :=
  bdotD G G' (contrI G U x) (contrD G G' x x' U U') (contrI G W x) (contrD G G' x x' W W')
    - (bdotD G G' x x' x x' * ipbI G U W + bdotI G x x * ipbD G G' U U' W W') / 2
    - (bdotD G G' x x' (contrI G U x) (contrD G G' x x' U U') * trbI G W
        + bdotI G x (contrI G U x) * trbD G G' W W') / 2
    - (bdotD G G' x x' (contrI G W x) (contrD G G' x x' W W') * trbI G U
        + bdotI G x (contrI G W x) * trbD G G' U U') / 2
    + ((bdotD G G' x x' x x' * trbI G U + bdotI G x x * trbD G G' U U') * trbI G W
        + bdotI G x x * trbI G U * trbD G G' W W') / 2

/-- **Product rule for the Hessian symbol along paths.** -/
theorem hasDerivAt_PcoreI_path {G U W : ℝ → Mat m} {G' U' W' : Mat m} {x : ℝ → Cov m}
    {x' : Cov m} (hG : HasMatDeriv G G') (hx : HasVecDeriv x x') (hU : HasMatDeriv U U')
    (hW : HasMatDeriv W W') :
    HasDerivAt (fun t => PcoreI (G t) (x t) (U t) (W t))
      (PcoreD (G 0) G' (x 0) x' (U 0) U' (W 0) W') 0 := by
  have hcU := hasVecDeriv_contrI_path hG hU hx
  have hcW := hasVecDeriv_contrI_path hG hW hx
  have hA := hasDerivAt_bdotI_path hG hcU hcW
  have hq := hasDerivAt_bdotI_path hG hx hx
  have hI := hasDerivAt_ipbI_path hG hU hW
  have hxU := hasDerivAt_bdotI_path hG hx hcU
  have hxW := hasDerivAt_bdotI_path hG hx hcW
  have htU := hasDerivAt_trbI_path hG hU
  have htW := hasDerivAt_trbI_path hG hW
  exact ((((hA.fun_sub ((hq.fun_mul hI).div_const 2)).fun_sub ((hxU.fun_mul htW).div_const 2)).fun_sub
    ((hxW.fun_mul htU).div_const 2)).fun_add (((hq.fun_mul htU).fun_mul htW).div_const 2)).congr_deriv
    (by simp only [PcoreD])

/-- The metric variation of `j⁻¹ P_b(ξ)(U, W)` in the direction `G'` of the inverse metric. -/
def PcoreVarI (G G' : Mat m) (ξ : Cov m) (U W : Mat m) : ℝ := PcoreD G G' ξ 0 U 0 W 0

/-! ### Zero-metric simplifications -/

section zero

variable (G U W : Mat m) (x y : Cov m)

@[simp] lemma bdotI_zeroG : bdotI (0 : Mat m) x y = 0 := by simp [bdotI]
@[simp] lemma contrI_zeroG : contrI (0 : Mat m) U x = 0 := by funext c; simp [contrI]
@[simp] lemma trbI_zeroG : trbI (0 : Mat m) U = 0 := by simp [trbI]
@[simp] lemma ipb2I_zero_left : ipb2I 0 G U W = 0 := by simp [ipb2I]
@[simp] lemma ipb2I_zero_right : ipb2I G 0 U W = 0 := by simp [ipb2I]

end zero

/-- With the inverse metric frozen, the path derivative is the `ξ`-derivative plus the two slot
variations. -/
lemma PcoreD_zeroG {G : Mat m} (hG : SymM G) (x x' : Cov m) (U U' W W' : Mat m) :
    PcoreD G 0 x x' U U' W W' = dPcoreI G x x' U W + PcoreI G x U' W + PcoreI G x U W' := by
  simp only [PcoreD, bdotD, contrD, trbD, ipbD, bdotI_zeroG, contrI_zeroG, trbI_zeroG,
    ipb2I_zero_left, ipb2I_zero_right, zero_add, bdotI_add_left, bdotI_add_right, dPcoreI,
    PcoreI, qbI, bdotI_comm x' x hG]
  ring

/-! ### The congruence identity (no inverse) -/

section congr

variable (N G : Mat m) (x y : Cov m) (U W : Mat m)

lemma bdotI_congrN : bdotI (N * G * Nᵀ) x y = bdotI G (Nᵀ *ᵥ x) (Nᵀ *ᵥ y) := by
  rw [bdotI_eq, bdotI_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose,
    mulVec_transpose]

lemma contrI_congrN : contrI G (Nᵀ * U * N) (Nᵀ *ᵥ x) = Nᵀ *ᵥ contrI (N * G * Nᵀ) U x := by
  simp only [contrI_eq, mulVec_transpose, vecMul_vecMul, Matrix.mul_assoc]

lemma trbI_congrN : trbI (N * G * Nᵀ) U = trbI G (Nᵀ * U * N) := by
  rw [trbI_eq, trbI_eq, frobI_eq_trace, frobI_eq_trace]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma ipbI_congrN : ipbI (N * G * Nᵀ) U W = ipbI G (Nᵀ * U * N) (Nᵀ * W * N) := by
  rw [ipbI_eq, ipbI_eq, frobI_eq_trace, frobI_eq_trace]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  conv_rhs => rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Congruence covariance without inverses**: `P_{NGNᵀ}(ξ)(U,W) = P_G(Nᵀξ)(NᵀUN, NᵀWN)` for every
matrix `N`. -/
theorem PcoreI_congrN (ξ : Cov m) :
    PcoreI (N * G * Nᵀ) ξ U W = PcoreI G (Nᵀ *ᵥ ξ) (Nᵀ * U * N) (Nᵀ * W * N) := by
  simp only [PcoreI, qbI, contrI_congrN, ← bdotI_congrN, ← trbI_congrN, ← ipbI_congrN]

end congr

/-! ### The infinitesimal `gl(m)` identity -/

/-- **Infinitesimal `gl(m)` covariance**, obtained by differentiating `PcoreI_congrN` along
`N = 1 + tB`: `δ_G P[BG + GBᵀ](U,W) = (Bᵀξ)·∂_ξP(U,W) + P(BᵀU + UB, W) + P(U, BᵀW + WB)`. -/
theorem gl_identity {G : Mat m} (hG : SymM G) (B : Mat m) (ξ : Cov m) (U W : Mat m) :
    PcoreVarI G (B * G + G * Bᵀ) ξ U W
      = dPcoreI G ξ (Bᵀ *ᵥ ξ) U W + PcoreI G ξ (Bᵀ * U + U * B) W
        + PcoreI G ξ U (Bᵀ * W + W * B) := by
  have hN := hasMatDeriv_line (1 : Mat m) B
  have hNt := hN.transpose
  have hL := hasDerivAt_PcoreI_path ((hN.mul (hasMatDeriv_const G)).mul hNt)
    (hasVecDeriv_const ξ) (hasMatDeriv_const U) (hasMatDeriv_const W)
  have hR := hasDerivAt_PcoreI_path (hasMatDeriv_const G) (hNt.mulVec ξ)
    ((hNt.mul (hasMatDeriv_const U)).mul hN) ((hNt.mul (hasMatDeriv_const W)).mul hN)
  have hfun : (fun t : ℝ => PcoreI ((1 + t • B) * G * (1 + t • B)ᵀ) ξ U W)
      = fun t => PcoreI G ((1 + t • B)ᵀ *ᵥ ξ) ((1 + t • B)ᵀ * U * (1 + t • B))
          ((1 + t • B)ᵀ * W * (1 + t • B)) := by
    funext t; exact PcoreI_congrN _ _ _ _ _
  rw [hfun] at hL
  have h := hL.unique hR
  simp only [zero_smul, add_zero, transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    one_mulVec] at h
  rw [PcoreVarI, h, PcoreD_zeroG hG]

end VacuumTransport

end
