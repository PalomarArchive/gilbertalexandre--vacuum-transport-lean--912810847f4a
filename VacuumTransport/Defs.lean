module

public import Mathlib

/-!
# Definitions used by the advertised statements

This module contains every definition that `Challenge.lean` mentions, and `Challenge.lean`
restates the body of this file verbatim, in the same order. The order matters: Lean abstracts
proofs embedded in definition bodies (for example the `Nat.AtLeastTwo` instance behind the numeral
`2 : ℝ`) into auxiliary lemmas whose names depend on the definitions that precede them in the same
module. Keeping all these definitions in one module makes the two copies identical kernel terms,
which `lake comparator` requires. The other library modules import this one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

/-! ## Minkowski contractions and the Hessian symbol (library module `ActionHessian`) -/

section ActionHessian

open Finset

/-- Covectors on `ℝ^m`. -/
abbrev Cov (m : ℕ) := Fin m → ℝ
/-- Covariant two-tensors on `ℝ^m`, as real `m × m` matrices (not assumed symmetric). -/
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m : ℕ} [NeZero m]

/-- Symmetry of a two-tensor: `U a c = U c a` for all indices. -/
def IsSymmM (U : Mat m) : Prop := ∀ a c, U a c = U c a

/-- Minkowski signature `(-+⋯+)`: `η 0 = -1` and `η i = 1` for `i ≠ 0`; `b = b⁻¹ = diag η`. -/
def η (i : Fin m) : ℝ := if i = 0 then -1 else 1

/-- The inverse-metric pairing `b⁻¹(x, y) = Σ_a η_a x_a y_a`. -/
def bdot (x y : Cov m) : ℝ := ∑ a, η a * x a * y a
/-- The quadratic form `q_b(ξ) = b⁻¹(ξ, ξ)`; `ξ` is null when `qb ξ = 0`. -/
def qb (x : Cov m) : ℝ := bdot x x
/-- The contraction `U_ξ = U(ξ♯, ·)`, i.e. `(U_ξ)_c = Σ_a η_a ξ_a U_ac`. -/
def contr (U : Mat m) (x : Cov m) : Cov m := fun c => ∑ a, η a * x a * U a c
/-- The metric trace `tr_b U = Σ_a η_a U_aa`. -/
def trb (U : Mat m) : ℝ := ∑ a, η a * U a a
/-- The metric inner product of two-tensors `⟨U, W⟩_b = Σ_{a,c} η_a η_c U_ac W_ac`. -/
def ipb (U W : Mat m) : ℝ := ∑ a, ∑ c, η a * η c * U a c * W a c
/-- The symmetrized product `x ⊙ y = x ⊗ y + y ⊗ x`; gauge tensors are `ξ ⊙ v`. -/
def sym (x y : Cov m) : Mat m := Matrix.of fun a c => x a * y c + y a * x c
/-- The Euclidean (Frobenius) pairing `Σ_{a,c} U_ac W_ac`. -/
def frob (U W : Mat m) : ℝ := ∑ a, ∑ c, U a c * W a c

/-- The polarized Hessian symbol of the Einstein `ΓΓ` action at the Minkowski metric (the paper's
`j_b⁻¹ P_b(ξ)(U, W)`, `j_b = 1`):
`⟨U_ξ, W_ξ⟩_b − ½ q ⟨U, W⟩_b − ½ U_ξξ tr W − ½ W_ξξ tr U + ½ q tr U tr W`. -/
def Pform (ξ : Cov m) (U W : Mat m) : ℝ :=
  bdot (contr U ξ) (contr W ξ) - qb ξ * ipb U W / 2 - bdot ξ (contr U ξ) * trb W / 2
    - bdot ξ (contr W ξ) * trb U / 2 + qb ξ * trb U * trb W / 2

/-- The Hessian operator `P_b(ξ) U`, a contravariant tensor characterized by
`frob W (Pop ξ U) = Pform ξ U W` for symmetric `W` (advertised in `gammaGamma_polarization`). -/
def Pop (ξ : Cov m) (U : Mat m) : Mat m := Matrix.of fun d c =>
  η d * η c * ((ξ d * contr U ξ c + ξ c * contr U ξ d) / 2 - qb ξ * U d c / 2
      - trb U * ξ d * ξ c / 2)
    + (qb ξ * trb U - bdot ξ (contr U ξ)) / 2 * (if d = c then η d else 0)

/-- The directional `ξ`-derivative `(ζ·∂_ξ P_b)(ξ)(U, W)` of the symbol, written explicitly (the
advertised theorem `null_kernel_derivative` proves that it is the derivative of
`t ↦ Pform (ξ + t • ζ)` at `t = 0`). -/
def dP (ξ ζ : Cov m) (U W : Mat m) : ℝ :=
  bdot (contr U ζ) (contr W ξ) + bdot (contr U ξ) (contr W ζ) - bdot ξ ζ * ipb U W
    - (bdot ζ (contr U ξ) + bdot ξ (contr U ζ)) * trb W / 2
    - (bdot ζ (contr W ξ) + bdot ξ (contr W ζ)) * trb U / 2 + bdot ξ ζ * trb U * trb W

/-- Index raising `X ↦ X^♯♯`, `(raise X)_ac = η_a η_c X_ac`. -/
def raise (X : Mat m) : Mat m := Matrix.of fun a c => η a * η c * X a c

/-- The covariant Minkowski metric `b = diag η` as a matrix. -/
def bmat : Mat m := Matrix.of fun a c => if a = c then η a else 0

/-- The linearized Ricci symbol: `2 Ric'_b(ξ)U = q U + tr_b U ξ⊗ξ − ξ⊗U_ξ − U_ξ⊗ξ`. -/
def Ric (ξ : Cov m) (U : Mat m) : Mat m := Matrix.of fun a c =>
  (qb ξ * U a c + trb U * ξ a * ξ c - ξ a * contr U ξ c - contr U ξ a * ξ c) / 2

/-- Trace reversal `X ↦ X − ½ (tr_b X) b`. -/
def trRev (X : Mat m) : Mat m := X - (trb X / 2) • bmat

/-- The inverse of trace reversal, `X ↦ X − (tr_b X)/(m − 2) · b` (valid for `m ≠ 2`). -/
def trRevInv (X : Mat m) : Mat m := X - (trb X / ((m : ℝ) - 2)) • bmat

/-- The gauge vector of the paper's `(M4)` with timelike `T = ∂_0`:
`V = U(T, ·)/ξ(T) − ξ U(T, T)/(2 ξ(T)²)`. -/
def Vg (ξ : Cov m) (U : Mat m) : Cov m := fun c => U 0 c / ξ 0 - ξ c * U 0 0 / (2 * ξ 0 ^ 2)

/-- The transverse part `U° = U − ξ ⊙ V` of `(M4)`; for `ξ 0 ≠ 0` its time row and column vanish. -/
def Ucirc (ξ : Cov m) (U : Mat m) : Mat m := U - sym ξ (Vg ξ U)

/-- The frozen Christoffel symbol `Γ^c_{ad} = ½ b^{ce}(∂_a g_{ed} + ∂_d g_{ea} − ∂_e g_{ad})` after
the substitution `∂_α g_{cd} ↦ ξ_α U_{cd}`. -/
def Chr (ξ : Cov m) (U : Mat m) (c a d : Fin m) : ℝ :=
  η c * (ξ a * U c d + ξ d * U c a - ξ c * U a d) / 2

/-- The first-derivative Einstein density `j_b g^{ab}(Γ^c_{ad} Γ^d_{bc} − Γ^c_{ab} Γ^d_{cd})` at
`g = b` (`j_b = 1`), with frozen Christoffel symbols `Chr ξ U`. -/
def ggDensity (ξ : Cov m) (U : Mat m) : ℝ :=
  ∑ a, η a * ((∑ c, ∑ d, Chr ξ U c a d * Chr ξ U d a c)
    - ∑ c, Chr ξ U c a a * ∑ d, Chr ξ U d c d)

/-- The null covector `ξ = (1, 1, 0, 0)` in dimension `m = 4`. -/
def ξ4 : Cov 4 := ![1, 1, 0, 0]

end ActionHessian

/-! ## Euclidean gauge projection (library module `ProjectedRicci`) -/

section ProjectedRicci

open Finset Filter Topology

variable {m : ℕ} [NeZero m]

/-- The Euclidean dot product `Σ_i x_i y_i`. -/
def edot (x y : Cov m) : ℝ := ∑ i, x i * y i
/-- The Euclidean squared norm `|ξ|²`. -/
def nsq (x : Cov m) : ℝ := edot x x
/-- The Euclidean contraction `(Uξ)_a = Σ_c U_ac ξ_c`. -/
def emv (U : Mat m) (x : Cov m) : Cov m := fun a => ∑ c, U a c * x c

/-- The gauge-vector recovery `v = |ξ|⁻²(Uξ − ½|ξ|⁻²(ξ·Uξ) ξ)` (normal equations). -/
def vRec (ξ : Cov m) (U : Mat m) : Cov m :=
  (nsq ξ)⁻¹ • (emv U ξ - (edot ξ (emv U ξ) / (2 * nsq ξ)) • ξ)

/-- The Euclidean gauge projection `G_ξ U = ξ ⊙ vRec ξ U` onto `𝒢_ξ = {ξ ⊙ v}`. -/
def Gproj (ξ : Cov m) (U : Mat m) : Mat m := sym ξ (vRec ξ U)

/-- The complementary projection `R_ξ = 1 − G_ξ`. -/
def Rproj (ξ : Cov m) (U : Mat m) : Mat m := U - Gproj ξ U

end ProjectedRicci

/-! ## Trilinear forms and the reduced subprincipal form (library module `SubprincipalIdeal`) -/

section SubprincipalIdeal

open Finset

variable {m : ℕ} [NeZero m]

/-- Real-valued functions of three two-tensors (the slots `U₁, U₂, U₃` of the cubic). -/
abbrev Tri (m : ℕ) := Mat m → Mat m → Mat m → ℝ

/-- The infinitesimal Lorentz variation `δ_B U = a ⊙ U_c − c ⊙ U_a` generated by
`Bᵀ = a ⊗ c♯ − c ⊗ a♯`. -/
def lvar (a c : Cov m) (U : Mat m) : Mat m := sym a (contr U c) - sym c (contr U a)

/-- The reduced off-diagonal form of the paper's `(M15)`:
`Ψ(U₁, U₂, U₃) = σ · (−½) (v·∂_ξ P_b)(n)(U₂, U₃)` with `v = U₁(n♯, ·)`. -/
def PsiRed (n : Cov m) (σ : ℝ) : Tri m := fun U₁ U₂ U₃ =>
  σ * (-(1 / 2)) * dP n (contr U₁ n) U₂ U₃

end SubprincipalIdeal

/-! ## The negative controls of Section 6.4 (library module `Counterexamples`) -/

section Counterexamples

open Finset Filter Topology MvPolynomial

namespace Control1

/-- `s = √2 / 2 = 1/√2`. -/
def s : ℝ := Real.sqrt 2 / 2

/-- The long-wave null covector `e = (1, 1, 0, 0)/√2`. -/
def e : Cov 4 := ![s, s, 0, 0]
/-- The short-wave null covector `n = (1, 0, 1, 0)/√2`. -/
def n : Cov 4 := ![s, 0, s, 0]
/-- The long-wave polarization `H = diag(0, 0, 1, −1)`. -/
def H : Mat 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
/-- The short-wave polarization `E = diag(0, 1, 0, −1)`. -/
def E : Mat 4 := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]

end Control1

namespace Control2

variable (t : ℝ)

/-- The spatial covector `a = t dx²`. -/
def a : Cov 4 := ![0, 0, t, 0]
/-- The spatial covector `b₀ = dx¹`. -/
def b₀ : Cov 4 := ![0, 1, 0, 0]
/-- The high frequency `c = a + b₀`. -/
def c : Cov 4 := a t + b₀
/-- The covector `dx²`. -/
def dx2 : Cov 4 := ![0, 0, 1, 0]
/-- The tensor `W = c ⊙ dx²`, pure gauge for `c`. -/
def W : Mat 4 := sym (c t) dx2

end Control2

namespace Control3

/-- The distribution `H₄(∂_z)δ₀ : P ↦ (∂₁⁴ − 6 ∂₁²∂₂² + ∂₂⁴) P (0)` on real polynomials in two
variables `z₁ = X 0`, `z₂ = X 1`. -/
def H4 (P : MvPolynomial (Fin 2) ℝ) : ℝ :=
  eval 0 ((pderiv 0)^[4] P) - 6 * eval 0 ((pderiv 0)^[2] ((pderiv 1)^[2] P))
    + eval 0 ((pderiv 1)^[4] P)

end Control3

end Counterexamples

/-! ## The `ε`–`N` limsup bound (library module `MultiscaleLimits`) -/

section MultiscaleLimits

open Filter Topology

/-- `limsup_{i→∞} x_i ≤ c`, in `ε`–`N` form: for every `ε > 0`, eventually `x i ≤ c + ε`. -/
def LimsupLE (x : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, x i ≤ c + ε

end MultiscaleLimits

/-! ## Mathlib-only formulations of the covariance ideal and the flat-band hypotheses -/

namespace Spec

section Ideal

variable {m : ℕ} [NeZero m]

/-- The relation `𝒥₁`: forms factoring through `P_b(e) U₁` by a trilinear map. -/
def IdealJ₁ (e : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ (Pop e U₁) U₂ U₃

/-- The relation `𝒥₂`: forms factoring through `P_b(n) U₂` by a trilinear map. -/
def IdealJ₂ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ (Pop n U₂) U₃

/-- The relation `𝒥₃`: forms factoring through `P_b(n) U₃` by a trilinear map. -/
def IdealJ₃ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ U₂ (Pop n U₃)

/-- The relation `𝒥₄`: mixed-test forms `X(U₁) · (e·∂_ξ P_b)(n)(U₂, U₃)` with `X` linear. -/
def IdealJ₄ (e n : Cov m) (F : Tri m) : Prop :=
  ∃ X : Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = X U₁ * dP n e U₂ U₃

/-- Membership in the covariance ideal `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`, as forms on symmetric tensors. -/
def InCovarianceIdeal (e n : Cov m) (Ψ : Tri m) : Prop :=
  ∃ F₁ F₂ F₃ F₄ : Tri m, IdealJ₁ e F₁ ∧ IdealJ₂ n F₂ ∧ IdealJ₃ n F₃ ∧ IdealJ₄ e n F₄ ∧
    ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      Ψ U₁ U₂ U₃ = F₁ U₁ U₂ U₃ + F₂ U₁ U₂ U₃ + F₃ U₁ U₂ U₃ + F₄ U₁ U₂ U₃

end Ideal

section Flat

open Filter Topology

/-- The flat-lemma band estimates (conclusions of the paper's propositions for comparable bands,
the separated split `(BA1)`, off-diagonal ideal vanishing, and the diagonal cap bound), for a flat
cubic `I`, comparable part `Comp i K`, off-diagonal part `Off i K δ`, diagonal collar
`Diag i K δ`, and constants `Ccomp K`, `Cdir`, `Cdiag`, in dimension `m` with exponent `q`. -/
def FlatBandEstimates (m : ℕ) (q : ℝ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ)
    (Off Diag : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir Cdiag : ℝ) : Prop :=
  (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |Comp i K|) (Ccomp K * δ ^ (2 - ((m : ℝ) - 1) / (q - 2)))) ∧
  (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |I i - Comp i K - (Off i K δ + Diag i K δ)|) (Cdir * (1 / 2) ^ K)) ∧
  (∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    LimsupLE (fun i => |Off i K δ|) ε) ∧
  (∀ K δ, 0 < δ → δ ≤ 1 → 8 * (1 / 2 : ℝ) ^ K ≤ δ → ∀ i,
    |Diag i K δ| ≤ Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2)))

end Flat

end Spec

end VacuumTransport

end
