module

public import Mathlib

/-!
# Vacuum transport without a prescribed wavelength

Theorem 1 begins with smooth vacuum Lorentz metrics on an open set in dimension
`m ≥ 4`, converging locally uniformly to a smooth Lorentz metric with a uniform
local `Lᵖ` bound on their first derivatives for some `p > 3`. In the sixth theorem,
`VacuumTransportLaw` extracts a subsequence and the physical trace of its quadratic
gradient defect. The same measure gives the Einstein stress and has vanishing
Hamiltonian transport integral. The countable version selects one subsequence
and proves equality on overlaps for degree-two observables under smooth changes
of coordinates.

The first five theorems expose intermediate results from the argument.
1. Both halves of (M5), the screen norm, projected Ricci at symbol and operator
   levels for any constant Lorentz frame, the torus Ward identity, (M21) and
   the smooth ideal of Lemma 31 off the null diagonal.
2. Riesz–Thorin, Calderón–Zygmund, Mikhlin, two-sided Littlewood–Paley, translated squares and the converse estimate.
3. Lemma 18, Proposition 19 (M13) on an explicit cap partition, the anisotropic
   single-box bound and the diagonal vanishing of Theorem 32.
4. Maximal and Sobolev estimates, countable vector convolution for `1 < s < ∞`,
   the commutator (M7) and the band sums (M20) and (M19).
5. Gérard's matrix defect measure, antipodal symmetry, the symmetrized
   constraint, a pure-gauge check and an oscillatory plane wave.

Alongside Theorem 1, the sixth theorem proves Palatini, the polarized Hessian,
the first-variation expansion, the cubic vertex and the symmetrized field equation.
-/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 7
noncomputable section

namespace VacuumTransport.Challenge

open Finset Matrix Filter Topology MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap ENNReal FourierTransform ComplexOrder

/-! ## Constant Lorentzian metrics and the `ΓΓ` Hessian symbol -/

abbrev Cov (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
/-- Euclidean `ℝ^m` (the `L²` and Fourier side). -/ abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ}

/-- Minkowski `η`, and the metric `b = Lᵀ η L` and inverse `b⁻¹ = L⁻¹ η L⁻ᵀ` of a frame `L`. -/
def η (m : ℕ) [NeZero m] : Mat m := Matrix.diagonal fun i => if i = 0 then -1 else 1
def bmet [NeZero m] (L : Mat m) : Mat m := Lᵀ * η m * L
def binv [NeZero m] (L : Mat m) : Mat m := L⁻¹ * η m * Lᵀ⁻¹

/-- `b⁻¹(x, y)`, `q_b`, `U(x♯, ·)`, `tr_b`, `⟨U, W⟩_b` and `x ⊙ y` (`G = b⁻¹`). -/
def bdot (G : Mat m) (x y : Cov m) : ℝ := ∑ a, ∑ c, G a c * x a * y c
def qb (G : Mat m) (x : Cov m) : ℝ := bdot G x x
def contr (G U : Mat m) (x : Cov m) : Cov m := fun c => ∑ a, ∑ d, G a d * x a * U d c
def trb (G U : Mat m) : ℝ := ∑ a, ∑ c, G a c * U a c
def ipb (G U W : Mat m) : ℝ := ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂, G a₁ c₁ * G a₂ c₂ * U a₁ a₂ * W c₁ c₂
def sym (x y : Cov m) : Mat m := Matrix.of fun a c => x a * y c + y a * x c

/-- Two-covector Hessian form `C^{αβ}_{AB} ξ_α ζ_β U_A W_B` (density `j`), the symbol
`P_b(ξ)(U, W)` (its diagonal) and the directional derivative `(ζ·∂_ξ P_b)(ξ)(U, W)`. -/
def Bform (G : Mat m) (j : ℝ) (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m) : ℝ :=
  j * (bdot G (contr G U ζ) (contr G W ξ) - bdot G ξ ζ * ipb G U W / 2
    - bdot G ζ (contr G U ξ) * trb G W / 2 - bdot G ξ (contr G W ζ) * trb G U / 2
    + bdot G ξ ζ * trb G U * trb G W / 2)
def Pform (G : Mat m) (j : ℝ) (ξ : Cov m) (U W : Mat m) : ℝ := Bform G j ξ U ξ W
def dP (G : Mat m) (j : ℝ) (ξ ζ : Cov m) (U W : Mat m) : ℝ :=
  deriv (fun t : ℝ => Pform G j (ξ + t • ζ) U W) 0

/-- The Hessian operator `P_b(ξ)`: `Σ_{ac} W_{ac} (P_b(ξ)U)_{ac} = P_b(ξ)(U, W)` for symmetric `W`. -/
def Pop (G : Mat m) (j : ℝ) (ξ : Cov m) (U : Mat m) : Mat m :=
  j • ((1 / 2 : ℝ) • (vecMulVec (G *ᵥ ξ) (G *ᵥ contr G U ξ)
        + vecMulVec (G *ᵥ contr G U ξ) (G *ᵥ ξ))
      - (bdot G ξ ξ / 2) • (G * U * G) - (trb G U / 2) • vecMulVec (G *ᵥ ξ) (G *ᵥ ξ)
      + ((bdot G ξ ξ * trb G U - bdot G ξ (contr G U ξ)) / 2) • G)

/-- Linearized Ricci symbol `Ric'_b(ξ) U`. -/ def Ric (G : Mat m) (ξ : Cov m) (U : Mat m) : Mat m :=
  (1 / 2 : ℝ) • (qb G ξ • U + trb G U • vecMulVec ξ ξ - vecMulVec ξ (contr G U ξ)
    - vecMulVec (contr G U ξ) ξ)

/-- Screen representative `U°_T = U − ξ ⊙ V_T` of `(M4)` for a transversal `T` (`ξ(T) ≠ 0`). -/
def Vg (T ξ : Cov m) (U : Mat m) : Cov m := (ξ ⬝ᵥ T)⁻¹ • (T ᵥ* U) - ((T ⬝ᵥ (U *ᵥ T)) / (2 * (ξ ⬝ᵥ T) ^ 2)) • ξ
def Ucirc (T ξ : Cov m) (U : Mat m) : Mat m := U - sym ξ (Vg T ξ U)

/-- Lie-derivative symbol `ℓ(ξ₁, b⁻¹v; ξ₂, U) = b⁻¹(ξ₂, v) U + ξ₁ ⊙ U(v♯, ·)`. -/
def ell (G : Mat m) (ξ₁ v ξ₂ : Cov m) (U : Mat m) : Mat m :=
  bdot G ξ₂ v • U + sym ξ₁ (contr G U v)

/-- Metric derivative `d_b B[H]` along `t ↦ b + tH` (inverse `(b + tH)⁻¹`, density
`√|det(b + tH)|`) and the cubic vertex `V̂_b(ξ; U₁, U₂, U₃) = −Σ_cyc d_b B[U₁](ξ₂, U₂; ξ₃, U₃)`. -/
def dB [NeZero m] (L H : Mat m) (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m) : ℝ :=
  deriv (fun t : ℝ => Bform (bmet L + t • H)⁻¹ (Real.sqrt |(bmet L + t • H).det|) ξ U ζ W) 0
def Vhat [NeZero m] (L : Mat m) (ξ₁ : Cov m) (U₁ : Mat m) (ξ₂ : Cov m) (U₂ : Mat m) (ξ₃ : Cov m) (U₃ : Mat m) : ℝ :=
  -(dB L U₁ ξ₂ U₂ ξ₃ U₃ + dB L U₂ ξ₃ U₃ ξ₁ U₁ + dB L U₃ ξ₁ U₁ ξ₂ U₂)

/-- **Covariance ideal with smooth coefficients** on a set `s` of pairs `(e, n)`: there are trilinear `Θ₁, Θ₂, Θ₃` and
linear `X`, each `C^∞` in `(e, n)` on `s` for fixed arrays, with `Ψ(n)(U₁, U₂, U₃) = Θ₁(P_b(e)U₁, U₂, U₃) + Θ₂(U₁,
P_b(n)U₂, U₃) + Θ₃(U₁, U₂, P_b(n)U₃) + X(U₁) (e·∂_ξ P_b)(n)(U₂, U₃)` for `(e, n) ∈ s` and symmetric `U₁, U₂, U₃` (`𝒥₁ +
𝒥₂ + 𝒥₃ + 𝒥₄`). -/
def SmoothIdeal (G : Mat m) (j : ℝ) (s : Set (Cov m × Cov m)) (Ψ : Cov m → Mat m → Mat m → Mat m → ℝ) : Prop :=
  ∃ (Θ₁ Θ₂ Θ₃ : Cov m → Cov m → Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ) (X : Cov m → Cov m → Mat m →ₗ[ℝ] ℝ),
    (∀ A B C : Mat m, ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => Θ₁ p.1 p.2 A B C) s ∧
      ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => Θ₂ p.1 p.2 A B C) s ∧
      ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => Θ₃ p.1 p.2 A B C) s ∧
      ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => X p.1 p.2 A) s) ∧
    ∀ e n : Cov m, (e, n) ∈ s → ∀ U₁ U₂ U₃ : Mat m, U₁.IsSymm → U₂.IsSymm → U₃.IsSymm →
      Ψ n U₁ U₂ U₃ = Θ₁ e n (Pop G j e U₁) U₂ U₃ + Θ₂ e n U₁ (Pop G j n U₂) U₃
        + Θ₃ e n U₁ U₂ (Pop G j n U₃) + X e n U₁ * dP G j n e U₂ U₃

/-- Transverse-traceless Minkowski polarization `E_TT = e₂ ⊗ e₂ − e₃ ⊗ e₃` (`m = 4`). -/
def ETT : Mat 4 := Matrix.diagonal ![0, 0, 1, -1]

/-- Fourier multiplier `σ(D) f = 𝓕⁻¹(σ 𝓕f)` and the `0`-homogeneous extension `σ(ξ/|ξ|)` of a
function on the unit sphere (zero at `ξ = 0`). -/
def symbolOp (σ f : Eu m → ℂ) : Eu m → ℂ := 𝓕⁻ (fun ξ => σ ξ * 𝓕 f ξ)
open Classical in
def homExt (σ : Eu m → ℂ) (ξ : Eu m) : ℂ := if ξ = 0 then 0 else σ (‖ξ‖⁻¹ • ξ)

/-- Euclidean gauge complement `R_w U = U − w ⊙ (Uw − ½(w·Uw) w)` at a Euclidean unit covector `w`,
and the matrix multiplier `(S(D̂)u)_{ab} = Σ_{cd} [S(ξ̂)(E_{cd})]_{ab}(D) u_{cd}` on an `m × m`
array of Schwartz fields (`ξ̂ = ξ/|ξ|` through `homExt`). -/
def Rdir (w : Cov m) (U : Mat m) : Mat m := U - sym w (U *ᵥ w - ((w ⬝ᵥ (U *ᵥ w)) / 2) • w)
def matOp (S : Cov m → Mat m → Mat m) (u : Fin m → Fin m → 𝓢(Eu m, ℂ)) (a b : Fin m) : Eu m → ℂ :=
  fun x => ∑ c, ∑ d, symbolOp (homExt fun w => ((S (fun i => w i) (Matrix.single c d 1)) a b : ℂ)) (u c d) x

/-- **Core gravitational algebra for every constant Lorentzian metric** (Sections 2, 4, 6; `m ≠ 2`, `det L ≠ 0`, `b = Lᵀ η
L`). (i) `dP` and `dB` are genuine derivatives: `t ↦ P_b(ξ + tζ)(U, W)` has derivative `dP` at `0`, and for symmetric `H`,
`t ↦ B_{b+tH}(ξ, U; ζ, W)` has derivative `dB` at `0`. (ii) `(M5)`, both halves, and the screen norm: at nonzero null `ξ`,
timelike `T, T'` and symmetric `U, W ∈ ker P_b(ξ)`, `U°_T` is trace-free and transverse, `(ζ·∂_ξ P_b)(ξ)(U, W) = −½ (2
b⁻¹(ξ, ζ)) j_b ⟨U°_T, W°_T⟩_b`, the derivative along `b + tH` (symmetric `H`) of `t ↦ P_{b+tH}(ξ)(U, W)` is `−½ (−H(ξ♯,
ξ♯)) j_b ⟨U°_T, W°_T⟩_b`, the pairing does not depend on `T`, and `⟨U°_T, U°_T⟩_b ≥ 0` with equality iff `U = ξ ⊙ v`. The
null kernel modulo gauge has dimension m(m − 3)/2. Off the null cone the full kernel is pure gauge. (iii) Projected Ricci:
every linear `R` killing `{ξ ⊙ v}` has `2 R Ric'_b(ξ) U = q_b(ξ) R U`, and `P_b(ξ)U_i → 0` forces `q_b(ξ) R U_i → 0`. For
this same `b`, the Euclidean gauge complement `R_ξ̂` and `1 < s < ∞`, there is `C` with `‖(q_b(D̂) R_D̂ u)_{ab}‖_s ≤ C
Σ_{ef} ‖(P_b(D̂) u)_{ef}‖_s` for every Schwartz array `u`. All the component norms are finite. (iv) Torus Ward identity on
`ξ₁ + ξ₂ + ξ₃ = 0`. (v) `(M21)`: for odd `r₁` the plane-wave coefficient symmetrizes, and for `C²` positively
`1`-homogeneous `r₁`, on `‖λ‖ ≤ ‖ν‖/2` its quotient by `‖λ‖‖ν‖‖ν + λ‖` is `½[(λ̂·∂_ξ P_b)(ν̂) r₁(ν̂) − P_b(ν̂) Dr₁(ν̂)λ̂] +
O(‖λ‖/‖ν‖)` in the Euclidean norm. (vi) Lemma 31: for all `α, β`, `α d_bP_b(n)[U₁](U₂, U₃) + β (U₁(n♯,·)·∂_ξ P_b)(n)(U₂,
U₃)` has smooth ideal coefficients on each of `{b⁻¹(e, n) ≠ 0}`, `{q_b(n) ≠ 0}`, `{q_b(e) ≠ 0}`, and these three sets cover
every Euclidean unit pair outside `Δ₀ = {q_b(n) = 0, e = ±n}`. (vii) Witness: for Minkowski in `m = 4`, `ξ = (1, 1, 0, 0)`
is null, `E_TT ∈ ker P_η(ξ)` and `⟨E_TT°, E_TT°⟩_η = 2` with `T = e₀`. -/
theorem lorentzian_M5_ricci_ward_M21_and_covariance_ideal [NeZero m] (hm : (m : ℝ) ≠ 2) {L : Mat m} (hL : L.det ≠ 0) :
    (∀ ξ : Cov m, qb (binv L) ξ ≠ 0 → ∀ U : Mat m, Pop (binv L) |L.det| ξ U = 0 ↔ ∃ v, U = sym ξ v) ∧
    (∀ ξ : Cov m, qb (binv L) ξ = 0 → ξ ≠ 0 →
      ∃ (S : Submodule ℝ (Mat m)) (K : Submodule ℝ S) (G : Submodule ℝ K), (∀ U, U ∈ S ↔ U.IsSymm) ∧
        (∀ U : S, U ∈ K ↔ Pop (binv L) |L.det| ξ U.val = 0) ∧
        (∀ U : K, U ∈ G ↔ ∃ v, U.val.val = sym ξ v) ∧ Module.finrank ℝ (K ⧸ G) = m * (m - 3) / 2) ∧
    (∀ (ξ ζ : Cov m) (U W : Mat m), HasDerivAt (fun t : ℝ => Pform (binv L) |L.det| (ξ + t • ζ) U W)
      (dP (binv L) |L.det| ξ ζ U W) 0) ∧
    (∀ {H : Mat m}, H.IsSymm → ∀ (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m),
      HasDerivAt (fun t : ℝ => Bform (bmet L + t • H)⁻¹ (Real.sqrt |(bmet L + t • H).det|) ξ U ζ W)
        (dB L H ξ U ζ W) 0) ∧
    (∀ {ξ T T' : Cov m} {U W H : Mat m} (ζ : Cov m), qb (binv L) ξ = 0 → ξ ≠ 0 →
      T ⬝ᵥ (bmet L *ᵥ T) < 0 → T' ⬝ᵥ (bmet L *ᵥ T') < 0 → U.IsSymm → W.IsSymm → H.IsSymm →
      Pop (binv L) |L.det| ξ U = 0 → Pop (binv L) |L.det| ξ W = 0 →
      trb (binv L) (Ucirc T ξ U) = 0 ∧ contr (binv L) (Ucirc T ξ U) ξ = 0 ∧
      dP (binv L) |L.det| ξ ζ U W = -(1 / 2) * (2 * bdot (binv L) ξ ζ)
        * (|L.det| * ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ W)) ∧
      HasDerivAt (fun t : ℝ => Pform (bmet L + t • H)⁻¹ (Real.sqrt |(bmet L + t • H).det|) ξ U W)
        (-(1 / 2) * (-bdot (binv L) (contr (binv L) H ξ) ξ)
          * (|L.det| * ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ W))) 0 ∧
      ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ W) = ipb (binv L) (Ucirc T' ξ U) (Ucirc T' ξ W) ∧
      0 ≤ ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ U) ∧
      (ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ U) = 0 ↔ ∃ v, U = sym ξ v)) ∧
    (∀ (ξ : Cov m) (R : Mat m →ₗ[ℝ] Mat m), (∀ v, R (sym ξ v) = 0) →
      (∀ U, (2 : ℝ) • R (Ric (binv L) ξ U) = qb (binv L) ξ • R U) ∧
      ∀ {ι : Type} (l : Filter ι) (U : ι → Mat m), Tendsto (fun i => Pop (binv L) |L.det| ξ (U i)) l (𝓝 0) →
        Tendsto (fun i => qb (binv L) ξ • R (U i)) l (𝓝 0)) ∧
    (∀ {s : ℝ}, 1 < s → ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → 𝓢(Eu m, ℂ)) (a b : Fin m),
      MemLp (matOp (Pop (binv L) |L.det|) u a b) (ENNReal.ofReal s) volume ∧
      MemLp (matOp (fun w U => qb (binv L) w • Rdir w U) u a b) (ENNReal.ofReal s) volume ∧
      eLpNorm (matOp (fun w U => qb (binv L) w • Rdir w U) u a b) (ENNReal.ofReal s) volume
        ≤ ENNReal.ofReal C
          * ∑ e, ∑ f, eLpNorm (matOp (Pop (binv L) |L.det|) u e f) (ENNReal.ofReal s) volume) ∧
    (∀ {ξ₁ ξ₂ ξ₃ : Cov m} (v : Cov m) {U₂ U₃ : Mat m}, ξ₁ + ξ₂ + ξ₃ = 0 → U₂.IsSymm → U₃.IsSymm →
      Vhat L ξ₁ (sym ξ₁ v) ξ₂ U₂ ξ₃ U₃
        = -Pform (binv L) |L.det| ξ₃ (ell (binv L) ξ₁ v ξ₂ U₂) U₃
          - Pform (binv L) |L.det| ξ₂ (ell (binv L) ξ₁ v ξ₃ U₃) U₂) ∧
    (∀ {r₁ : Eu m → ℝ} (U₂ U₃ : Mat m), ContDiffOn ℝ 2 r₁ {x | x ≠ 0} →
      (∀ (t : ℝ) (x : Eu m), 0 < t → r₁ (t • x) = t * r₁ x) →
      ((∀ x, r₁ (-x) = -r₁ x) → ∀ ν l : Eu m, (1 / 2) * (r₁ (-(ν + l)) * Pform (binv L) |L.det| ν U₃ U₂
          + r₁ ν * Pform (binv L) |L.det| (-(ν + l)) U₂ U₃)
        = (1 / 2) * (Pform (binv L) |L.det| (ν + l) U₂ U₃ * r₁ ν
          - Pform (binv L) |L.det| ν U₂ U₃ * r₁ (ν + l))) ∧
      ∃ C, 0 ≤ C ∧ ∀ l ν : Eu m, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
        |(1 / 2) * (Pform (binv L) |L.det| (ν + l) U₂ U₃ * r₁ ν
            - Pform (binv L) |L.det| ν U₂ U₃ * r₁ (ν + l)) / (‖l‖ * ‖ν‖ * ‖ν + l‖)
          - (1 / 2) * (dP (binv L) |L.det| (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l) U₂ U₃ * r₁ (‖ν‖⁻¹ • ν)
            - Pform (binv L) |L.det| (‖ν‖⁻¹ • ν) U₂ U₃ * fderiv ℝ r₁ (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l))|
          ≤ C * (‖l‖ / ‖ν‖)) ∧
    (∀ α β : ℝ, ∀ s ∈ ({{p | bdot (binv L) p.1 p.2 ≠ 0}, {p | qb (binv L) p.2 ≠ 0},
        {p | qb (binv L) p.1 ≠ 0}} : Set (Set (Cov m × Cov m))),
      SmoothIdeal (binv L) |L.det| s fun n U₁ U₂ U₃ =>
        α * dB L U₁ n U₂ n U₃ + β * dP (binv L) |L.det| n (contr (binv L) U₁ n) U₂ U₃) ∧
    (∀ e n : Cov m, e ⬝ᵥ e = 1 → n ⬝ᵥ n = 1 →
      ((bdot (binv L) e n = 0 ∧ qb (binv L) n = 0 ∧ qb (binv L) e = 0) ↔
        (qb (binv L) n = 0 ∧ (e = n ∨ e = -n)))) ∧
    (qb (binv (1 : Mat 4)) ![1, 1, 0, 0] = 0 ∧ Pop (binv 1) |(1 : Mat 4).det| ![1, 1, 0, 0] ETT = 0 ∧
      ipb (binv 1) (Ucirc (Pi.single 0 1) ![1, 1, 0, 0] ETT) (Ucirc (Pi.single 0 1) ![1, 1, 0, 0] ETT) = 2) := by
  sorry

/-! ## Classical harmonic analysis on `ℝ^m` -/

/-- An a.e.-`ℂ`-linear operator from simple functions on `α` to functions on `β`. -/
def IsAELinear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (T : (SimpleFunc α ℂ) → β → ℂ) (ν : Measure β) : Prop :=
  (∀ f g, T (f + g) =ᵐ[ν] T f + T g) ∧ ∀ (c : ℂ) f, T (c • f) =ᵐ[ν] c • T f

/-- Convolution `(K ∗ h)(x) = ∫ K(x − y) h(y) dy` and the Hörmander condition
`sup_y ∫_{|x| ≥ 2|y|} |K(x − y) − K(x)| dx ≤ B`. -/
def kconv (K h : Eu m → ℂ) : Eu m → ℂ := convolution h K (ContinuousLinearMap.mul ℂ ℂ) volume
def HormanderCondition (K : Eu m → ℂ) (B : ℝ≥0∞) : Prop :=
  ∀ y, ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ B

/-- The Mikhlin class: `0 ≤ A`, `σ` is `C^N` on `ℝ^m ∖ 0` and `‖ξ‖^k ‖D^k σ(ξ)‖ ≤ A` for `ξ ≠ 0`, `k ≤ N`. -/
def MikhlinSymbol (σ : Eu m → ℂ) (N : ℕ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ContDiffOn ℝ N σ {0}ᶜ ∧ ∀ k ≤ N, ∀ ξ : Eu m, ξ ≠ 0 → ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A

/-- Littlewood–Paley: `φ` a smooth bump (`1` on `|ξ| ≤ 1`, `0` on `|ξ| ≥ 2`), `ψ(ξ) = φ(ξ) − φ(2ξ)`,
`Δ_j f = ψ(2^{−j}D) f` and `S f = (Σ_{j ∈ ℤ} |Δ_j f|²)^{1/2}`. -/
def lpBump (m : ℕ) : ContDiffBump (0 : Eu m) := ⟨1, 2, one_pos, one_lt_two⟩
def lpPsi (ξ : Eu m) : ℝ := lpBump m ξ - lpBump m ((2 : ℝ) • ξ)
def lpDelta (j : ℤ) (f : Eu m → ℂ) : Eu m → ℂ := kconv (𝓕⁻ (fun ξ => ((lpPsi ((2 : ℝ) ^ (-j) • ξ) : ℝ) : ℂ))) f
def lpSquare (f : Eu m → ℂ) (x : Eu m) : ℝ≥0∞ := (∑' j : ℤ, ‖lpDelta j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- **Riesz–Thorin, Calderón–Zygmund, Mikhlin, Littlewood–Paley and Lemma `sq`** (Section 2.2). (i) Riesz–Thorin: for an
a.e.-linear `T` on simple functions with a.e.-strongly measurable values on integrable simple `f`, a σ-finite target, `1 ≤
p₀, p₁, q₀, q₁ ≤ ∞`, bounds `‖T f‖_{qᵢ} ≤ Mᵢ ‖f‖_{pᵢ}` on integrable simple `f` give `‖T f‖_q ≤ M₀^{1−θ} M₁^θ ‖f‖_p`. (ii)
Calderón–Zygmund: for `m ≥ 1`, `A > 0`, `B ≥ 0`, `1 < p < ∞` there is `C(m, A, B, p)` with `‖K ∗ f‖_p ≤ C ‖f‖_p` for every
integrable kernel with `L²` bound `A` and Hörmander constant `B`. (iii) Mikhlin: `‖σ(D) f‖_p ≤ C(m, p) A ‖f‖_p` for `σ` in
the Mikhlin class with `N = ⌊m/2⌋ + 1` and Schwartz `f`. (iv) Littlewood–Paley: `∫ (S f)^p ≤ C₁ ∫ |f|^p` and `‖f‖_p ≤ C₂ (∫
(S f)^p)^{1/p}`. (v) For `s > 1` and `L ∈ ℕ`, one `K < ∞` bounds `∫ (Σ_{k ∈ ℤ} |χ(2^{−k}D) f(x + 2^{−k} a)|²)^{s/2} dx` by
`K [B (1 + |a|)^κ]^s ∫ |f|^s` for every translation `a` and `C^κ` function `χ` supported in `2^{−L} ≤ |ξ| ≤ 2^L` with `‖D^b
χ‖ ≤ B` (`b ≤ κ`), where `κ = ⌊m/2⌋ + 1` as in Lemma `sq`. The converse also gives convergence in Lˢ of the countable sum
under a distributional support condition and an integrable square function. (vi) Converse: one `K < ∞` gives `‖Σ_{k ∈ F}
g_k‖_s ≤ K ‖(Σ_{k ∈ F} |g_k|²)^{1/2}‖_s` for every finite `F ⊆ ℤ` and Schwartz `g_k` with Fourier support in `2^{k−3} ≤ |ξ|
≤ 2^{k+3}`. -/
theorem riesz_thorin_calderon_zygmund_mikhlin_littlewood_paley : (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ g : ℤ → Eu n → ℂ, (∀ k, MemLp (g k) (ENNReal.ofReal s) volume) →
      (∀ k, ∀ ψ : 𝓢(Eu n, ℂ), HasCompactSupport (⇑ψ) →
        (∀ ξ, (2:ℝ) ^ (k-3) ≤ ‖ξ‖ → ‖ξ‖ ≤ (2:ℝ) ^ (k+3) → ξ ∉ tsupport (⇑ψ)) → ∫ x, g k x * 𝓕 (⇑ψ) x = 0) →
      (∫⁻ x, (∑' k, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ≠ ⊤ → ∃ f : Eu n → ℂ, MemLp f (ENNReal.ofReal s) volume ∧
        Tendsto (fun F : Finset ℤ => eLpNorm ((∑ k ∈ F, g k) - f) (ENNReal.ofReal s) volume) atTop (𝓝 0) ∧
        eLpNorm f (ENNReal.ofReal s) volume ≤ K * (∫⁻ x, (∑' k, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s)) ∧
    (∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
      [SigmaFinite ν] (T : (SimpleFunc α ℂ) → β → ℂ), IsAELinear T ν →
      (∀ f : SimpleFunc α ℂ, Integrable f μ → AEStronglyMeasurable (T f) ν) →
      ∀ {p₀ p₁ q₀ q₁ : ℝ≥0∞}, 1 ≤ p₀ → 1 ≤ p₁ → 1 ≤ q₀ → 1 ≤ q₁ → ∀ {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ f : SimpleFunc α ℂ, Integrable f μ → eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm f p₀ μ) →
      (∀ f : SimpleFunc α ℂ, Integrable f μ → eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm f p₁ μ) →
      ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ {p q : ℝ≥0∞},
      p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
      q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ → ∀ f : SimpleFunc α ℂ, Integrable f μ →
        eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {A B p : ℝ}, 0 < A → 0 ≤ B → 1 < p → ∃ C : ℝ, ∀ K : Eu n → ℂ, Integrable K volume →
      (∀ h, MemLp h 2 volume → eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume) →
      HormanderCondition K (ENNReal.ofReal B) → ∀ f : Eu n → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (kconv K f) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {p : ℝ}, 1 < p → ∃ C : ℝ, 0 < C ∧ ∀ (σ : Eu n → ℂ) (A : ℝ),
      MikhlinSymbol σ (n / 2 + 1) A → ∀ f : 𝓢(Eu n, ℂ),
        eLpNorm (symbolOp σ f) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (C * A) * eLpNorm (⇑f) (ENNReal.ofReal p) volume) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {p : ℝ}, 1 < p → ∃ C₁ C₂ : ℝ, ∀ f : 𝓢(Eu n, ℂ),
      ∫⁻ x, lpSquare f x ^ p ≤ ENNReal.ofReal C₁ * ∫⁻ x, ‖f x‖ₑ ^ p ∧ eLpNorm (⇑f) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C₂ * (∫⁻ x, lpSquare f x ^ p) ^ (1 / p)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∀ L : ℕ, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ χ : Eu n → ℂ, ContDiff ℝ (↑(n / 2 + 1 : ℕ)) χ →
      (∀ ζ, χ ζ ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ (2 : ℝ) ^ (L : ℤ)) →
      ∀ B : ℝ, (∀ b ≤ n / 2 + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) → ∀ (a : Eu n) (f : 𝓢(Eu n, ℂ)),
        ∫⁻ x, (∑' k : ℤ,
          ‖symbolOp (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ (s / 2)
          ≤ K * ENNReal.ofReal (B * (1 + ‖a‖) ^ (n / 2 + 1)) ^ s * ∫⁻ x, ‖f x‖ₑ ^ s) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : Finset ℤ) (g : ℤ → 𝓢(Eu n, ℂ)),
      (∀ k ∈ F, ∀ ξ, 𝓕 (⇑(g k)) ξ ≠ 0 → (2 : ℝ) ^ (k - 3) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 3)) →
      eLpNorm (fun x => ∑ k ∈ F, g k x) (ENNReal.ofReal s) volume
        ≤ K * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s)) := by
  sorry

/-! ## Homogeneous caps, `(M13)` and the diagonal symbol (inputs of Theorem 32) -/

/-- Gnomonic chart `θ_ν(ξ) = ⟨ξ, ν⟩⁻¹ ξ − ν` (used only where `⟨ξ, ν⟩ > 0`), the homogeneous
degree-zero `δ`-cap symbol `χ(ξ) = ρ(δ⁻¹ θ_ν(ξ))` on `⟨ξ, ν⟩ > 0` (and `0` elsewhere), and cap
profiles: `ρ` smooth, supported in `|u| ≤ 32`, with `‖D^k ρ‖ ≤ B` for `k ≤ m / 2 + 1`. -/
def capChart (ν ξ : Eu m) : Eu m := (inner ℝ ξ ν)⁻¹ • ξ - ν
def capSym (δ : ℝ) (ν : Eu m) (ρ : Eu m → ℂ) (ξ : Eu m) : ℂ := if 0 < inner ℝ ξ ν then ρ (δ⁻¹ • capChart ν ξ) else 0
def CapProfile (ρ : Eu m → ℂ) (B : ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Function.support ρ ⊆ Metric.closedBall 0 32 ∧
    ∀ k ≤ m / 2 + 1, ∀ u, ‖iteratedFDeriv ℝ k ρ u‖ ≤ B

/-- Fourier-side trilinear form `Λ_σ(f₁, f₂, f₃) = ∫∫ σ(ξ₁, ξ₂) 𝓕f₁(ξ₁) 𝓕f₂(ξ₂) 𝓕f₃(−ξ₁ − ξ₂)`
and the joint frequency `(ξ₁, ξ₂) ∈ ℝ^{2m}`. -/
def triForm (σ : Eu m → Eu m → ℂ) (f₁ f₂ f₃ : Eu m → ℂ) : ℂ :=
  ∫ ξ : Eu m × Eu m, σ ξ.1 ξ.2 * 𝓕 f₁ ξ.1 * 𝓕 f₂ ξ.2 * 𝓕 f₃ (-(ξ.1 + ξ.2))
local instance factCubicLp : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
abbrev CubicLp (m : ℕ) := Lp ℂ 3 (volume : Measure (Eu m))
abbrev CubicAction (m : ℕ) := CubicLp m →L[ℂ] CubicLp m →L[ℂ] CubicLp m →L[ℂ] ℂ
def highSymbol (χ d : Eu m → ℂ) (K : ℤ) (Ψ : Eu m → Eu m → ℝ) (ξ η : Eu m) : ℂ :=
  ∑' k : ℤ, χ ((2 : ℝ) ^ (K-k) • ξ) * (if ξ ≠ 0 ∧ η ≠ 0 then (Ψ (‖ξ‖⁻¹ • ξ) (‖η‖⁻¹ • η) : ℂ) else 0) *
    d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ + η)))
def ExtendsCubic (σ : Eu m → Eu m → ℂ) (T : CubicAction m) : Prop :=
  ∀ f g h : 𝓢(Eu m, ℂ), Integrable (fun p : Eu m × Eu m =>
      σ p.1 p.2 * (𝓕 (⇑f) p.1 * 𝓕 (⇑g) p.2 * 𝓕 (⇑h) (-(p.1+p.2)))) ∧
    T (f.toLp 3 volume) (g.toLp 3 volume) (h.toLp 3 volume) = triForm σ f g h
def jn (ξ₁ ξ₂ : Eu m) : Eu (m + m) := WithLp.toLp 2 (Fin.append (fun i => ξ₁ i) (fun i => ξ₂ i))

namespace FourthOrder
abbrev Test := Cov 4 → Cov 4 → Mat 4 → Mat 4 → Mat 4 → ℂ
abbrev Plane := ℝ × ℝ
def sign (a : Bool) (x : Cov 4) := if a then -x else x
def probe (a : Cov 4 → ℝ) : Test := fun e n U V W =>
  ↑((a e - fderiv ℝ a n e) * dB 1 U n V n W)
/-- The algebraic constraints allow a distribution supported on four antipodal pairs. Its current gives a nonzero value on
the metric derivative test and grows like δ⁻⁴ on a single scaled cap, even though the cap uses a fixed smooth profile. -/
def Control : Prop :=
  ∃ (n : Cov 4) (e : Plane → Cov 4) (U : Plane → Mat 4) (a χ ρ : Cov 4 → ℝ) (D : Submodule ℂ Test) (T : D →ₗ[ℂ] ℂ),
    let V := U 0
    let l := fun (Φ : Test) (i j : Bool) (z : Plane) => Φ (sign i (e z)) (sign j n) (U z) V V
    let tr := fun (Φ : Test) z =>
      l Φ false false z + l Φ false true z - l Φ true false z - l Φ true true z
    let vanishes := fun (Φ : Test) => Φ ∈ D ∧ ∀ h : Φ ∈ D, T ⟨Φ,h⟩ = 0
    n = e 0 ∧ (∀ᶠ z in 𝓝 (0:Plane), e z ⬝ᵥ e z = 1 ∧ qb (η 4) (e z) = 0 ∧ (U z).IsSymm ∧
      Pop (η 4) 1 (e z) (U z) = 0) ∧
    ContDiffAt ℝ ∞ e 0 ∧ (∀ i j, ContDiffAt ℝ ∞ (fun z => U z i j) 0) ∧
    (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ a x) ∧ (∀ (x : Cov 4) (t : ℝ), a (t • x) = t * a x) ∧
    (∀ Φ, Φ ∈ D ↔ ContDiffAt ℝ 4 (tr Φ) 0) ∧
    (∀ Φ : D, ‖T Φ‖ ≤ 5/4 * ‖iteratedFDeriv ℝ 4 (tr Φ.val) 0‖) ∧ (∀ Φ : D,
      let g : Test := fun x y A B C => Φ.val x (-y) A C B
      let r : Test := fun x y A B C => star (Φ.val (-x) (-y) A B C)
      (g ∈ D ∧ ∀ h : g ∈ D, T ⟨g,h⟩ = T Φ) ∧ (r ∈ D ∧ ∀ h : r ∈ D, T ⟨r,h⟩ = star (T Φ))) ∧
    (∀ Φ : Test, (∀ x y A B C, qb (η 4) x = 0 → qb (η 4) y = 0 →
      A.IsSymm → B.IsSymm → C.IsSymm → Pop (η 4) 1 x A = 0 → Pop (η 4) 1 y B = 0 →
      Pop (η 4) 1 y C = 0 → Φ x y A B C = 0) → vanishes Φ) ∧
    (∀ Φ : Test, (∀ i j, ContDiffAt ℝ 4 (l Φ i j) 0) →
      vanishes (fun x y A B C => bdot (η 4) x y • Φ x y A B C) ∧
      vanishes (fun x y A B C => dP (η 4) 1 y x B C • Φ x y A B C)) ∧
    (∀ Φ : Test, tr Φ =ᶠ[𝓝 0] tr (probe a) → Φ ∈ D ∧ ∀ h : Φ ∈ D, T ⟨Φ,h⟩ = 48 * Complex.I) ∧
    ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ρ ∧
    (∀ v : Cov 4, 1 ≤ v ⬝ᵥ v → χ v = 0 ∧ ρ v = 0) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let cap : Test := fun x y A B C =>
        ↑(ρ (δ⁻¹ • (x - n)) * χ (y - n) * A 1 1 * B 1 1 * C 1 1)
      cap ∈ D ∧ ∀ h : cap ∈ D, ‖T ⟨cap,h⟩‖ = 24 / δ ^ 4
end FourthOrder

/-- The normalized principal equation and the separated angular identities
for successive angular limits, including the physical trace. -/
def angularTransport : Prop :=
  ∀ (n : ℕ) [NeZero n], 4 ≤ n → ∀ L : Mat n, L.det ≠ 0 →
    ∀ d : Eu n → ℂ, ContDiff ℝ ∞ d → HasCompactSupport d →
    (∀ ξ, d ξ ≠ 0 → 1/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) → ∀ p : ℝ, 3 < p →
    let I := Fin n × Fin n
    let J := Fin n × I
    let U₀ : I → Mat n := fun P => (1 / 2 : ℝ) •
      (Matrix.single P.1 P.2 1 + (Matrix.single P.1 P.2 1)ᵀ)
    let C := fun r s : J => (Bform (binv L) |L.det| (Pi.single r.1 1)
      (U₀ r.2) (Pi.single s.1 1) (U₀ s.2) : ℂ)
    let W := 𝓢(Eu n, ℂ)
    let partialW : Fin n → W → W := fun (α : Fin n) (u : W) => ∂_{EuclideanSpace.single α (1 : ℝ)} u
    let G := fun (u : W) => ∑ α, eLpNorm (⇑(partialW α u)) (ENNReal.ofReal p) volume
    ∀ (B : ℕ → J → J → W) (w : ℕ → I → W) (S : Set (Eu n)) (M : ℝ≥0∞) (U V : ℕ → ℝ≥0∞),
      volume S ≠ ⊤ → (∀ i A, tsupport (⇑(w i A)) ⊆ S) → M ≠ ⊤ → (∀ i, U i ≠ ⊤) →
      Tendsto U atTop (𝓝 0) → Tendsto V atTop (𝓝 0) → (∀ i A x, ‖w i A x‖ₑ ≤ V i) →
      (∀ i r s, B i r s = B i s r) → (∀ i r s x, ‖B i r s x‖ₑ ≤ U i) →
      (∀ i r s, G (B i r s) ≤ M) → (∀ i A, G (w i A) ≤ M) → (∀ i a c, w i (a,c) = w i (c,a)) →
      (∀ i A, eLpNorm (⇑(∑ α : Fin n, partialW α (∑ j : J, (C (α,A) j • partialW j.1 (w i j.2) +
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (B i (α,A) j) (partialW j.1 (w i j.2))))))
        (ENNReal.ofReal (p / 2)) volume ≤ M) →
      let lw := fun i A (ξ : Eu n) => (2 * Real.pi : ℂ) * (‖ξ‖ : ℂ) * 𝓕 (⇑(w i A)) ξ
      let R := fun i (P : I) (ξ : Eu n) => ∑ Q : I,
        (Pop (binv L) |L.det| (‖ξ‖⁻¹ • ξ) (Matrix.single Q.1 Q.2 1) P.1 P.2 : ℂ) * lw i Q ξ
      (∀ P, (∀ i, Integrable (R i P)) ∧ Tendsto (fun i => eLpNorm (𝓕⁻ (R i P)) 3 volume) atTop (𝓝 0)) ∧
      (∀ a : Eu n → ℝ, ContDiffOn ℝ ∞ a {0}ᶜ →
        (∀ t : ℝ, 0 < t → ∀ ξ, a (t • ξ) = t * a ξ) → (∀ ξ, a (-ξ) = -a ξ) →
        let α := fun ξ : Eu n => Real.pi / 2 * lpBump n ξ
        let δ := fun ξ => (↑(Real.sin (α ξ) * Real.cos (α ((2:ℝ) • ξ))) : ℂ)
        let r := fun x : Cov n => a (WithLp.toLp 2 x)
        let test := fun A B C (e u : Eu n) => (r e - fderiv ℝ r u e) *
          dB L (U₀ A) u (U₀ B) u (U₀ C)
        let symbol := fun A B C (ξ η : Eu n) =>
          let ζ := -(ξ+η)
          (↑((a ξ + a η + a ζ) * Vhat L ξ (U₀ A) η (U₀ B) ζ (U₀ C) /
            (‖ξ‖ * ‖η‖ * ‖ζ‖)) : ℂ)
        let sector := fun K A B C => highSymbol (fun ξ => (lpBump n ξ : ℂ)) δ K (test A B C)
        let ψ := fun (σ : I → I → I → Eu n → Eu n → ℂ) i A B C (z : Eu n × Eu n) =>
          σ A B C z.1 z.2 * lw i A z.1 * lw i B z.2 * lw i C (-(z.1+z.2))
        let cubic := fun σ i => ∑ A, ∑ B, ∑ C, ∫ z, ψ σ i A B C z
        (∀ i A B C, Integrable (ψ symbol i A B C) ∧ ∀ K, Integrable (ψ (sector K) i A B C)) ∧
        (∃ R : ℝ, 0 ≤ R ∧ ∀ K : ℤ, 8 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
          ‖Complex.I / 3 * cubic symbol i - Complex.I * cubic (sector K) i‖ ≤ R * (2:ℝ)^(-K) + ε) ∧
        Tendsto (fun i => Complex.I / 3 * cubic symbol i) atTop (𝓝 0)) ∧
      ∀ (F : Ultrafilter ℕ) (H : Ultrafilter ℤ), (F : Filter ℕ) ≤ atTop → (H : Filter ℤ) ≤ atTop →
      let A := Eu n → Eu n → ℝ
      let Z := A →ₗ[ℝ] ℂ
      let Pval := fun P Q (x : Eu n) => Pform (binv L) |L.det| x (U₀ P) (U₀ Q)
      let Δ := fun P Q (x y : Eu n) => dP (binv L) |L.det| y x (U₀ P) (U₀ Q)
      ∃ (T : I → I → I → Z) (τ : I → Z), (∃ R : ℝ, 0 ≤ R ∧ ∀ (a r s : I) (Ψ : A) (B : ℝ),
          ContDiffOn ℝ ∞ (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) → 0 ≤ B →
          (∀ i ≤ n+n+2*(n/2+1)+1, ∀ e u, ‖e‖ = 1 → ‖u‖ = 1 →
            ‖iteratedFDeriv ℝ i (Function.uncurry Ψ) (e,u)‖ ≤ B) →
          ‖T a r s Ψ‖ + ‖τ a Ψ‖ ≤ R * B) ∧
        (∀ a : Cov n → ℝ, ContDiffOn ℝ ∞ a {x | x ≠ 0} →
          (∀ (t : ℝ) (x : Cov n), 0 < t → a (t • x) = t * a x) → (∀ x, a (-x) = -a x) →
          (∑ A, ∑ B, ∑ C, T A B C (fun e u => (a e - fderiv ℝ a u e) * dB L (U₀ A) u (U₀ B) u (U₀ C))) = 0) ∧
        ∀ Ψ : A, ContDiffOn ℝ ∞ (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) → ∀ a r s : I,
        let integrand := fun (K : ℤ) (i : ℕ) (z : Eu n × Eu n) =>
          highSymbol (fun ξ => (lpBump n ξ : ℂ)) d K Ψ z.1 z.2 * lw i a z.1 * lw i r z.2 * lw i s (-(z.1 + z.2))
        (∀ K i, Integrable (integrand K i)) ∧
        (∃ t : ℤ → ℂ, (∀ K, Tendsto (fun i => ∫ z, integrand K i z) F (𝓝 (t K))) ∧
          Tendsto t H (𝓝 (T a r s Ψ))) ∧
        T a r s Ψ = T a s r (fun e u => Ψ e (-u)) ∧
        (∀ P, (∑ Q, T Q r s (fun e u => Ψ e u * Pval P Q e)) = 0 ∧
          (∑ Q, T a Q s (fun e u => Ψ e u * Pval P Q u)) = 0 ∧
          (∑ Q, T a r Q (fun e u => Ψ e u * Pval P Q u)) = 0) ∧
        (∑ P, ∑ Q, T a P Q (fun e u => Ψ e u * Δ P Q e u)) = 0 ∧ (∀ c : Eu n × Eu n → Eu n, ContDiff ℝ ∞ c →
          τ a (fun e u => Ψ e u * bdot (binv L) (c (e,u)) u) =
            -(∑ P, ∑ Q, T a P Q (fun e u => Ψ e u * Δ P Q (c (e,u)) u))) ∧
        τ a (fun e u => Ψ e u * bdot (binv L) e u) = 0

/-- **Angular limits, exchange of high factors, Lemma 18, Proposition 19 `(M13)`, the single-box trilinear bound and
Theorem diag** (Sections 4.2, 6; `m ≥ 1`, `1 < p < ∞`). (i) Lemma 18: one `C₁` gives `‖χ(D) f‖_p ≤ C₁ B ‖f‖_p` for every
homogeneous degree-zero `δ`-cap `χ = capSym δ ν ρ` (all `δ > 0`, unit `ν`, profiles with bound `B`); and one `C₂` gives,
for `δ ≤ 1`, `k ∈ {1, 2}` and smooth `G` whose derivatives of order `< k` vanish at a point `θ₀` with `|θ₀| ≤ 32δ` and
whose derivatives up to order `m / 2 + 1 + k` are bounded by `M`, `‖(G(θ_ν) χ)(D) f‖_p ≤ C₂ M B δ^k ‖f‖_p`. (ii) `(M13)` on
an explicit partition: for `q > 3` there are `C_n, B_p, C` such that for every `δ ∈ (0, ¼]` some `δ`-separated set `s` of
unit vectors with `#s ≤ C_n δ^{−(m−1)}` and profiles bounded by `B_p` give caps `χ_ν` with `Σ_ν χ_ν = 1` off `0`, values in
`[0, 1]`, supports in `|ξ̂ − ν| < 2δ`, at most `5^m` overlapping, `Σ_ν |χ_ν|² ≤ 1`, and `Σ_ν ‖χ_ν(D)u‖₃³ ≤ C
δ^{−(m−1)/(q−2)} ‖u‖₃³` for Schwartz `u` (every term finite). The cubic estimate holds on every separated family with a
common profile bound through order m+2, even without a partition identity or positivity. (iii) Single-box anisotropic
bound: one `C` such that for `Φ̃` smooth on `ℝ^{2m}`, supported in `B(0, 2)`, with `‖D^b Φ̃‖ ≤ B` for `b ≤ 2m + 1`,
self-adjoint automorphisms `L₁, L₂`, centres `c₁, c₂`, a Schwartz `φ = 1` on `B(0, 2)`, a Hölder triple `p₁⁻¹ + p₂⁻¹ + p₃⁻¹
= 1` (`p₁, p₂ ≥ 1`) and Schwartz inputs, the form with symbol `Φ̃(L₁(ξ₁ − c₁), L₂(ξ₂ − c₂))` is at most `C B ‖𝓕⁻¹φ‖₁²
‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}`. (iv) For odd, positively `1`-homogeneous `a₁ ∈ C²(E ∖ 0)`, `σ(e, n) = a₁(e) − Da₁(n)e`
vanishes at `e = ±n` and `|σ(e, n)| ≤ M ‖e ∓ n‖²` for unit `n` and `‖e ∓ n‖ ≤ ½`. -/
theorem caploc_trilinear_M13_cap_sum_and_diagonal_vanishing : FourthOrder.Control ∧ angularTransport ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ χ d : Eu n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ContDiff ℝ ∞ d → HasCompactSupport d →
      (∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2) → (∀ ξ, d ξ ≠ 0 → 1/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : Eu n → Eu n → ℝ) (B : ℝ),
        ContDiffOn ℝ (n+n+2*(n/2+1)+1 : ℕ) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) → 0 ≤ B →
        (∀ i ≤ n+n+2*(n/2+1)+1, ∀ e u, ‖e‖ = 1 → ‖u‖ = 1 →
          ‖iteratedFDeriv ℝ i (Function.uncurry Ψ) (e,u)‖ ≤ B) →
        ∀ K : ℤ, 8 ≤ K → ∃ T U : CubicAction n, ExtendsCubic (highSymbol χ d K Ψ) T ∧
          ExtendsCubic (highSymbol χ d K (fun e u => Ψ e (-u))) U ∧
          ∀ f g h : CubicLp n, ‖T f g h - U f h g‖ ≤ C * B * (2:ℝ)^(-K) * ‖f‖ * ‖g‖ * ‖h‖) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {p : ℝ}, 1 < p → ∃ C₁ C₂ : ℝ, ∀ {δ : ℝ}, 0 < δ → ∀ {ν : Eu n}, ‖ν‖ = 1 →
      ∀ {ρ : Eu n → ℂ} {B : ℝ}, 0 < B → CapProfile ρ B →
      (∀ f : 𝓢(Eu n, ℂ), eLpNorm (symbolOp (capSym δ ν ρ) f) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (C₁ * B) * eLpNorm (⇑f) (ENNReal.ofReal p) volume) ∧
      ∀ {G : Eu n → ℂ} {k : ℕ} {θ₀ : Eu n} {M : ℝ}, δ ≤ 1 → ContDiff ℝ ∞ G → (k = 1 ∨ k = 2) →
        (∀ j < k, iteratedFDeriv ℝ j G θ₀ = 0) → 0 < M →
        (∀ j ≤ n / 2 + 1 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) → ‖θ₀‖ ≤ 32 * δ →
        ∀ f : 𝓢(Eu n, ℂ), eLpNorm (symbolOp (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ) f) (ENNReal.ofReal p) volume
            ≤ ENNReal.ofReal (C₂ * M * B * δ ^ k) * eLpNorm (⇑f) (ENNReal.ofReal p) volume) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {q B : ℝ}, 3 < q → 0 < B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ {s : Finset (Eu n)} {ρ : Eu n → Eu n → ℂ},
      (∀ ν ∈ s, ‖ν‖ = 1) → (∀ ν ∈ s, ∀ ν' ∈ s, ν ≠ ν' → δ ≤ ‖ν - ν'‖) →
      (∀ ν ∈ s, ContDiff ℝ ∞ (ρ ν) ∧ Function.support (ρ ν) ⊆ Metric.closedBall 0 32 ∧
        ∀ j ≤ n + 2, ∀ z, ‖iteratedFDeriv ℝ j (ρ ν) z‖ ≤ B) →
      ∀ u : 𝓢(Eu n, ℂ), (∀ ν ∈ s, eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume ≠ ⊤) ∧
        ∑ ν ∈ s, (eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume).toReal ^ 3
          ≤ C * δ ^ (-((n : ℝ) - 1) / (q - 2)) * (eLpNorm (⇑u) 3 volume).toReal ^ 3) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {q : ℝ}, 3 < q → ∃ Cn Bp C : ℝ, 0 < Cn ∧ 0 < Bp ∧ 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ (s : Finset (Eu n)) (ρ : Eu n → Eu n → ℂ),
        (∀ ν ∈ s, ‖ν‖ = 1 ∧ CapProfile (ρ ν) Bp) ∧ (∀ ν ∈ s, ∀ ν' ∈ s, ν ≠ ν' → δ ≤ ‖ν - ν'‖) ∧
        (∀ x : Eu n, ‖x‖ = 1 → ∃ ν ∈ s, ‖x - ν‖ < δ) ∧ (s.card : ℝ) ≤ Cn * δ ^ (-((n : ℝ) - 1)) ∧
        (∀ ξ : Eu n, ξ ≠ 0 → ∑ ν ∈ s, capSym δ ν (ρ ν) ξ = 1) ∧
        (∀ ν ∈ s, ∀ ξ, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ capSym δ ν (ρ ν) ξ = r) ∧
        (∀ ν ∈ s, ∀ ξ, capSym δ ν (ρ ν) ξ ≠ 0 → ‖‖ξ‖⁻¹ • ξ - ν‖ < 2 * δ) ∧
        (∀ ξ, (s.filter fun ν => capSym δ ν (ρ ν) ξ ≠ 0).card ≤ 5 ^ n) ∧
        (∀ ξ, ∑ ν ∈ s, ‖capSym δ ν (ρ ν) ξ‖ ^ 2 ≤ 1) ∧ ∀ u : 𝓢(Eu n, ℂ), eLpNorm (⇑u) 3 volume ≠ ⊤ ∧
          (∀ ν ∈ s, eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume ≠ ⊤) ∧
          ∑ ν ∈ s, (eLpNorm (symbolOp (capSym δ ν (ρ ν)) u) 3 volume).toReal ^ 3
            ≤ C * δ ^ (-((n : ℝ) - 1) / (q - 2)) * (eLpNorm (⇑u) 3 volume).toReal ^ 3) ∧
    (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φt : Eu (n + n) → ℂ) (B : ℝ), ContDiff ℝ ∞ Φt →
      Function.support Φt ⊆ Metric.closedBall 0 2 →
      (∀ b ≤ n + n + 1, ∀ v, ‖iteratedFDeriv ℝ b Φt v‖ ≤ B) → ∀ L₁ L₂ : Eu n ≃L[ℝ] Eu n,
      (∀ x y, inner ℝ (L₁ x) y = inner ℝ x (L₁ y)) → (∀ x y, inner ℝ (L₂ x) y = inner ℝ x (L₂ y)) →
      ∀ (c₁ c₂ : Eu n) (φ : 𝓢(Eu n, ℂ)), (∀ ξ, ‖ξ‖ ≤ 2 → φ ξ = 1) →
      ∀ {p₁ p₂ p₃ : ℝ≥0∞}, p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1 → 1 ≤ p₁ → 1 ≤ p₂ → ∀ f₁ f₂ f₃ : 𝓢(Eu n, ℂ),
        ‖triForm (fun ξ₁ ξ₂ => Φt (jn (L₁ (ξ₁ - c₁)) (L₂ (ξ₂ - c₂)))) f₁ f₂ f₃‖ₑ
          ≤ ENNReal.ofReal (C * B) * (eLpNorm (𝓕⁻ (⇑φ)) 1 volume ^ 2 * eLpNorm (⇑f₁) p₁ volume
            * eLpNorm (⇑f₂) p₂ volume * eLpNorm (⇑f₃) p₃ volume)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a₁ : E → ℝ},
      ContDiffOn ℝ 2 a₁ {x | x ≠ 0} → (∀ (t : ℝ) (x : E), 0 < t → a₁ (t • x) = t * a₁ x) →
      (∀ x, a₁ (-x) = -a₁ x) →
      (∀ n : E, n ≠ 0 → a₁ n - fderiv ℝ a₁ n n = 0 ∧ a₁ (-n) - fderiv ℝ a₁ n (-n) = 0) ∧
      ∃ M, 0 ≤ M ∧ ∀ n e : E, ‖n‖ = 1 → (‖e - n‖ ≤ 1 / 2 → |a₁ e - fderiv ℝ a₁ n e| ≤ M * ‖e - n‖ ^ 2) ∧
        (‖e + n‖ ≤ 1 / 2 → |a₁ e - fderiv ℝ a₁ n e| ≤ M * ‖e + n‖ ^ 2)) := by
  sorry

/-! ## Maximal majorants, square functions and the Bony commutator `(M7)` -/

/-- Centred Hardy–Littlewood maximal function `M f(x) = sup_{r > 0} |B(x, r)|⁻¹ ∫_{B(x, r)} ‖f‖`. -/
def hlMax {F : Type*} [NormedAddCommGroup F] (f : Eu m → F) (x : Eu m) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ
/-- Majorant convolution `(κ ∗ a)(x) = ∫ κ(x − y) a(y) dy` of nonnegative functions. -/
def convMaj (κ a : Eu m → ℝ≥0∞) (x : Eu m) : ℝ≥0∞ := ∫⁻ y, κ (x - y) * a y

/-- `𝒜₁ f = i a₁(D) f`, the commutator `[𝒜₁, c] v = 𝒜₁(cv) − c 𝒜₁v` of complex functions,
`Re 𝒜₁` on real functions and `[𝒜, c] v = 𝒜(cv) − c 𝒜v` for an operator on real functions. -/
def opA (a₁ : Eu m → ℝ) (f : Eu m → ℂ) : Eu m → ℂ := symbolOp (fun ξ => Complex.I * (a₁ ξ : ℂ)) f
def bcomm (a₁ : Eu m → ℝ) (c v : Eu m → ℂ) : Eu m → ℂ := fun x => opA a₁ (fun y => c y * v y) x - c x * opA a₁ v x
def realA (a₁ : Eu m → ℝ) (f : Eu m → ℝ) (x : Eu m) : ℝ := (opA a₁ (fun y => (f y : ℂ)) x).re
def commut (A : (Eu m → ℝ) → Eu m → ℝ) (c v : Eu m → ℝ) : Eu m → ℝ :=
  fun x => A (fun y => c y * v y) x - c x * A v x

/-- The kernel of the dyadic band with profile `d`. -/
def mixedKernel {d : Eu m → ℂ} (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d) (k : ℤ) : 𝓢(Eu m, ℂ) :=
  𝓕⁻ ((hc.comp_smul (zpow_ne_zero (-k) (two_ne_zero : (2 : ℝ) ≠ 0))).toSchwartzMap
    (hd.comp (contDiff_const_smul _)))

/-- All-band square-function commutator (M20) and the mixed test (M19) for
a finite system, with the flux and the low wave formed from the inputs. -/
def mixedEstimates : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (d : Eu n → ℂ) (hd : ContDiff ℝ ∞ d) (hc : HasCompactSupport d), (∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) →
    let κ := mixedKernel hd hc
    (∀ p : ℝ, 2 < p → ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ b v : Eu n → ℂ, ContDiff ℝ ∞ b →
      MemLp (fderiv ℝ b) (ENNReal.ofReal p) volume → MemLp v (ENNReal.ofReal p) volume →
      (∀ k x, (Integrable fun y => κ k (x-y) * (b y * v y)) ∧ (Integrable fun y => κ k (x-y) * v y)) ∧
      (∫⁻ x, (∑' k : ℤ, ‖(((2 : ℝ) ^ k : ℝ) : ℂ) *
        (kconv (κ k) (b * v) x - b x * kconv (κ k) v x)‖ₑ ^ 2) ^ (p / 2 / 2)) ^ (1 / (p / 2)) ≤
        L * eLpNorm (fderiv ℝ b) (ENNReal.ofReal p) volume * eLpNorm v (ENNReal.ofReal p) volume) ∧
    ∀ (a : Eu n → ℝ) (f : Eu n → ℂ), ContDiffOn ℝ ∞ a {0}ᶜ →
      (∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ) → (∀ ξ, a (-ξ) = -a ξ) →
      ContDiffOn ℝ ∞ f {0}ᶜ → (∀ c : ℝ, 0 < c → ∀ ξ, ξ ≠ 0 → f (c • ξ) = f ξ) →
      ∀ p : ℝ, 3 < p → ∀ (ι : Type) [Fintype ι],
      let J := Fin n × ι
      let W := 𝓢(Eu n, ℂ)
      let partialW : Fin n → W → W := fun (α : Fin n) (u : W) => ∂_{EuclideanSpace.single α (1 : ℝ)} u
      let G := fun (u : W) => ∑ α, eLpNorm (⇑(partialW α u)) (ENNReal.ofReal p) volume
      let D := fun (k : ℤ) (u : W) => SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) u (κ k)
      ∀ (C : J → J → ℂ) (B : ℕ → J → J → W) (w : ℕ → ι → W)
        (S : Set (Eu n)) (M : ℝ≥0∞) (U V : ℕ → ℝ≥0∞),
        volume S ≠ ⊤ → (∀ i A, tsupport (⇑(w i A)) ⊆ S) → M ≠ ⊤ → (∀ i, U i ≠ ⊤) →
        Tendsto U atTop (𝓝 0) → Tendsto V atTop (𝓝 0) → (∀ i A x, ‖w i A x‖ₑ ≤ V i) →
        (∀ i r s, B i r s = B i s r) → (∀ i r s x, ‖B i r s x‖ₑ ≤ U i) →
        (∀ i r s, G (B i r s) ≤ M) → (∀ i A, G (w i A) ≤ M) →
        (∀ i A, eLpNorm (⇑(∑ α : Fin n, partialW α (∑ j : J, (C (α,A) j • partialW j.1 (w i j.2) +
          SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (B i (α,A) j) (partialW j.1 (w i j.2))))))
          (ENNReal.ofReal (p / 2)) volume ≤ M) → ∀ A : ι,
        let test := fun (i : ℕ) (K k : ℤ) (r : J) (x : Eu n) =>
          symbolOp (fun ξ => (lpBump n ((2 : ℝ) ^ (-(k-K)) • ξ) : ℂ) * f ξ) (w i A) x * opA a (D k (w i r.2)) x
        let F := fun i K k x => ∑ r : J, ∑ s : J, C r s *
          (partialW s.1 (D k (w i s.2)) x * lineDeriv ℝ (test i K k r) x (EuclideanSpace.single r.1 1))
        (∀ i K k, Integrable (F i K k)) ∧ (∀ i K, 8 ≤ K → Summable (fun k => ‖∫ x, F i K k x‖)) ∧
        TendstoUniformlyOn (fun i K => ∑' k : ℤ, ∫ x, F i K k x) (fun _ => 0) atTop (Set.Ici 8)

/-- **Majorants, Hajłasz, `vec` and the Bony commutator `(M7)`** (Section 2.2, `m ≥ 1` where stated). (i) Lemma `maj`(1):
for `ψ₀ ≥ 0` nonincreasing on `[0, ∞)`, `∫ ψ₀(|x − y|) ‖f(y)‖ dy ≤ (∫ ψ₀(|z|) dz) M f(x)`. (ii) Hajłasz: `‖c(x) − c(y)‖ ≤
C(m) |x − y| (M‖Dc‖(x) + M‖Dc‖(y))` for `C¹` Banach-valued `c`. (iii) Lemma `vec` for radial nonincreasing `Ψ_k = ψ_k(|·|)
≥ 0` with `∫ Ψ_k ≤ B`: for countably many `k` and `s = 2q > 2`, `∫ (Σ_k (Ψ_k ∗ a_k)²)^q ≤ (B² C(m, q))^q ∫ (Σ_k a_k²)^q`;
and for every `1 < s < ∞`, `∫ (Σ_k (Ψ_k ∗ a_k)²)^{s/2} ≤ K(m, s, B) ∫ (Σ_k a_k²)^{s/2}` for every countable family. (iv)
`(M7)`: for `a₁` smooth off `0` and positively homogeneous of degree one, and `1 < p₁, p₂, p₃` with `1/p₃ = 1/p₁ + 1/p₂`,
one `C` gives `‖[𝒜₁, c] v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}` for all Schwartz `c, v`, `‖[Re 𝒜₁, c] v‖_{p₃} ≤ C
‖|∂c|‖_{p₁} ‖v‖_{p₂}` for all real `c, v ∈ C_c^∞`, and the localized form `‖[χ (Re 𝒜₁) χ, c] v‖_{p₃} ≤ B² C ‖|∂c|‖_{p₁}
‖v‖_{p₂}` for real `χ ∈ C_c^∞` with `|χ| ≤ B`. (v) The commutator square function (M20) is bounded for every `p > 2`. For
systems with `p > 3` satisfying (M9), the tested bands in (M19) are integrable, the series is absolutely summable, and the
sum tends to zero uniformly in `K ≥ 8`. (vi) Witness: in every dimension `≥ 2` the odd, nonlinear degree-one symbol `a₁(ξ)
= ξ₀³/|ξ|²` (for `ξ ≠ 0`) satisfies the hypotheses of (iv) and has Schwartz `c, v` with `‖[𝒜₁, c] v‖_p > 0` for every `p ≠
0`. -/
theorem maximal_majorant_hajlasz_vector_square_and_bony_M7 :
    (∀ n : ℕ, 1 ≤ n → ∀ {F : Type} [NormedAddCommGroup F] {ψ₀ : ℝ → ℝ}, AntitoneOn ψ₀ (Set.Ici 0) →
      (∀ s, 0 ≤ s → 0 ≤ ψ₀ s) → ∀ f : Eu n → F, AEStronglyMeasurable f volume → ∀ x : Eu n,
        ∫⁻ y, ENNReal.ofReal (ψ₀ ‖x - y‖) * ‖f y‖ₑ
          ≤ (∫⁻ z : Eu n, ENNReal.ofReal (ψ₀ ‖z‖)) * hlMax f x) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (c : Eu n → F), ContDiff ℝ 1 c → ∀ x y, ‖c x - c y‖ₑ
          ≤ ENNReal.ofReal C * ‖x - y‖ₑ * (hlMax (fderiv ℝ c) x + hlMax (fderiv ℝ c) y)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {q : ℝ}, 1 < q → ∃ C : ℝ, ∀ {ι : Type} [Countable ι] (ψ : ι → ℝ → ℝ)
      (a : ι → Eu n → ℝ≥0∞) (B : ℝ≥0∞), (∀ k, AntitoneOn (ψ k) (Set.Ici 0)) →
      (∀ k r, 0 ≤ r → 0 ≤ ψ k r) → (∀ k, Measurable (ψ k)) →
      (∀ k, ∫⁻ z : Eu n, ENNReal.ofReal (ψ k ‖z‖) ≤ B) → (∀ k, Measurable (a k)) →
      ∫⁻ x, (∑' k, convMaj (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ q
        ≤ (B ^ 2 * ENNReal.ofReal C) ^ q * ∫⁻ x, (∑' k, a k x ^ 2) ^ q) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ {ι : Type} [Countable ι] (ψ : ι → ℝ → ℝ) (a : ι → Eu n → ℝ≥0∞),
      (∀ k, AntitoneOn (ψ k) (Set.Ici 0)) → (∀ k r, 0 ≤ r → 0 ≤ ψ k r) → (∀ k, Measurable (ψ k)) →
      (∀ k, ∫⁻ z : Eu n, ENNReal.ofReal (ψ k ‖z‖) ≤ B) → (∀ k, Measurable (a k)) →
      ∫⁻ x, (∑' k, convMaj (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ (s / 2)
        ≤ K * ∫⁻ x, (∑' k, a k x ^ 2) ^ (s / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a₁ : Eu n → ℝ, ContDiffOn ℝ ∞ a₁ {0}ᶜ →
      (∀ c : ℝ, 0 < c → ∀ ξ, a₁ (c • ξ) = c * a₁ ξ) → ∀ {p₁ p₂ p₃ : ℝ}, 1 < p₁ → 1 < p₂ → 1 < p₃ →
      1 / p₃ = 1 / p₁ + 1 / p₂ → ∃ C : ℝ, 0 ≤ C ∧
        (∀ c v : 𝓢(Eu n, ℂ), eLpNorm (bcomm a₁ c v) (ENNReal.ofReal p₃) volume
          ≤ ENNReal.ofReal C * (∑ α, eLpNorm (fun x => fderiv ℝ (⇑c) x (EuclideanSpace.single α 1))
            (ENNReal.ofReal p₁) volume) * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) ∧
        ∀ {c v : Eu n → ℝ}, ContDiff ℝ ∞ c → HasCompactSupport c → ContDiff ℝ ∞ v → HasCompactSupport v →
          eLpNorm (commut (realA a₁) c v) (ENNReal.ofReal p₃) volume ≤ ENNReal.ofReal C
            * eLpNorm (fun x => ‖fderiv ℝ c x‖) (ENNReal.ofReal p₁) volume
            * eLpNorm v (ENNReal.ofReal p₂) volume ∧
          ∀ {χ : Eu n → ℝ} {B : ℝ}, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ x, |χ x| ≤ B) →
            eLpNorm (commut (fun f x => χ x * realA a₁ (fun y => χ y * f y) x) c v)
              (ENNReal.ofReal p₃) volume ≤ ENNReal.ofReal (B ^ 2 * C)
                * eLpNorm (fun x => ‖fderiv ℝ c x‖) (ENNReal.ofReal p₁) volume
                * eLpNorm v (ENNReal.ofReal p₂) volume) ∧
    mixedEstimates ∧
    ∀ n : ℕ, ∃ (a₁ : Eu (n + 2) → ℝ) (c v : 𝓢(Eu (n + 2), ℂ)), (∀ ξ, ξ ≠ 0 → a₁ ξ = ξ 0 ^ 3 / ‖ξ‖ ^ 2) ∧ ContDiffOn ℝ ∞ a₁ {0}ᶜ ∧
      (∀ t : ℝ, 0 < t → ∀ ξ, a₁ (t • ξ) = t * a₁ ξ) ∧ (∀ ξ, a₁ (-ξ) = -a₁ ξ) ∧
      (¬ ∃ w : Eu (n + 2), ∀ ξ, a₁ ξ = inner ℝ w ξ) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → 0 < eLpNorm (bcomm a₁ c v) p volume := by
  sorry

/-! ## Microlocal defect measures -/

/-- `L²(ℝ^m; ℂ)`, multiplication by `g` (zero unless `g ∈ L^∞`) and the pairing `⟨x, ψ σ(D) y⟩`
(`σ(D) = 𝓕⁻¹ σ(ξ/|ξ|) 𝓕` with the `L²` Fourier transform). -/
abbrev L2 (m : ℕ) := ↥(Lp ℂ 2 (volume : Measure (Eu m)))
open Classical in
def mulL (g : Eu m → ℂ) (f : L2 m) : L2 m := if hg : MemLp g ⊤ volume then (hg.toLp g : Lp ℂ ⊤ (volume : Measure (Eu m))) • f else 0
def sf (x y : L2 m) (ψ σ : Eu m → ℂ) : ℂ :=
  inner ℂ x (mulL ψ ((Lp.fourierTransformₗᵢ (Eu m) ℂ).symm
    (mulL (homExt σ) (Lp.fourierTransformₗᵢ (Eu m) ℂ y))))
/-- Bounded and weakly convergent to `0` in `L²`. -/ def WeaklyNull (u : ℕ → L2 m) : Prop :=
  (∃ C, ∀ k, ‖u k‖ ≤ C) ∧ ∀ v : L2 m, Tendsto (fun k => inner ℂ v (u k)) atTop (𝓝 0)


def spatialBounds (q : Eu m → Eu m → ℂ) (k : ℕ) (w : Eu m → ℝ) : Prop :=
  Continuous (Function.uncurry q) ∧ ∃ R B : ℝ, 0 < R ∧ ∀ ξ, ContDiff ℝ k (fun x => q x ξ) ∧
    Function.support (fun x => q x ξ) ⊆ Metric.closedBall 0 R ∧
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => q y ξ) x‖ ≤ B * w ξ

def principalPart (a s : Eu m → Eu m → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ ξ : Eu m, L ≤ ‖ξ‖ → ∀ x, ‖a x ξ - s x (‖ξ‖⁻¹ • ξ)‖ ≤ ε

def realizesSymbol (a : Eu m → Eu m → ℂ) (A : L2 m →L[ℂ] L2 m) : Prop :=
  ∀ f : 𝓢(Eu m,ℂ), ∀ᵐ x : Eu m,
    let F := fun ξ => (Real.fourierChar (inner ℝ ξ x) : ℂ) * (a x ξ * 𝓕 (⇑f) ξ)
    Integrable F ∧ A (f.toLp 2 volume) x = ∫ ξ, F ξ

/-- Classical Kohn–Nirenberg tests on the same subsequence, including
products, adjoints and order-two tests on the unnormalized waves. -/
def classicalTests {ι : Type} [Fintype ι] (u : ι → ℕ → L2 m) (φ : ℕ → ℕ) (τ : Measure (Eu m × Metric.sphere (0 : Eu m) 1))
    (D : Eu m × Metric.sphere (0 : Eu m) 1 → Matrix ι ι ℂ) : Prop :=
  let H := Eu m → Eu m → ℂ
  let S₀ := fun a : H => spatialBounds a (m+1) (fun _ => 1)
  let test := fun (A : L2 m →L[ℂ] L2 m) (s : H) => ∀ α β,
    Tendsto (fun k => inner ℂ (u α (φ k)) (A (u β (φ k)))) atTop
      (𝓝 (∫ z, s z.1 z.2 * D z α β ∂τ))
  (∀ a s b t : H, S₀ a → S₀ s → S₀ b → S₀ t → principalPart a s → principalPart b t →
    ∃ A B : L2 m →L[ℂ] L2 m, realizesSymbol a A ∧ realizesSymbol b B ∧
      test A s ∧ test B t ∧ test (A ∘L B) (fun x ξ => s x ξ * t x ξ) ∧
      test (ContinuousLinearMap.adjoint A) (fun x ξ => starRingEnd ℂ (s x ξ))) ∧
  (∀ a s : ι → ι → H, (∀ P Q, S₀ (a P Q)) → (∀ P Q, S₀ (s P Q)) →
    (∀ P Q, principalPart (a P Q) (s P Q)) → ∃ A : ι → ι → L2 m →L[ℂ] L2 m, (∀ P Q, realizesSymbol (a P Q) (A P Q)) ∧
      Tendsto (fun k => ∑ P, inner ℂ (u P (φ k)) (∑ Q, A P Q (u Q (φ k)))) atTop
        (𝓝 (∫ z, (Matrix.of (fun P Q => s P Q z.1 z.2) * (D z)ᵀ).trace ∂τ))) ∧
  let w := fun ξ : Eu m => 1 + (2 * Real.pi * ‖ξ‖)^2
  ∀ f : ι → ℕ → 𝓢(Eu m,ℂ), (∀ P, Tendsto (fun k => ‖(f P k).toLp 2 volume‖) atTop (𝓝 0)) →
    (∀ P k, ∀ᵐ ξ : Eu m, Lp.fourierTransformₗᵢ (Eu m) ℂ (u P k) ξ = (2 * Real.pi : ℂ) * (‖ξ‖ : ℂ) * 𝓕 (⇑(f P k)) ξ) →
    ∀ q s : H, S₀ s → ContDiff ℝ (m+2:ℕ) (Function.uncurry q) →
      spatialBounds q (m+2) w → principalPart (fun x ξ => (w ξ : ℂ)⁻¹ * q x ξ) s → ∀ P Q : ι,
      let I := fun i (z : Eu m × Eu m) => starRingEnd ℂ (f P i z.1) *
        ((Real.fourierChar (inner ℝ z.2 z.1) : ℂ) * (q z.1 z.2 * 𝓕 (⇑(f Q i)) z.2))
      (∀ i, Integrable (I i)) ∧ Tendsto (fun k => ∫ z, I (φ k) z) atTop
        (𝓝 (∫ z, s z.1 z.2 * D z P Q ∂τ))

/-- Complex matrix `β(E_P, E_Q)` of a bilinear form on arrays, its symmetrized version `β(Π E_P, Π E_Q)` with `Π U = ½(U +
Uᵀ)` (the matrix of `β` on symmetric arrays), and the transverse screen pairing `⟨U°_T, W°_T⟩_b`. -/
def coefMat (β : Mat m → Mat m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  Matrix.of fun P Q => (β (Matrix.single P.1 P.2 1) (Matrix.single Q.1 Q.2 1) : ℂ)
def symCoefMat (β : Mat m → Mat m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  coefMat fun U W => β ((1 / 2 : ℝ) • (U + Uᵀ)) ((1 / 2 : ℝ) • (W + Wᵀ))
def screen [NeZero m] (L : Mat m) (T ξ : Cov m) (U W : Mat m) : ℝ :=
  ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ W)

/-- The pure-gauge Minkowski density `D = vec(U) vec(U)^*` with `U = e₁ ⊙ e₂` (`m = 4`). -/
def gaugeVec : Fin 4 × Fin 4 → ℂ := fun P => (sym (Pi.single 1 1 : Cov 4) (Pi.single 2 1) P.1 P.2 : ℂ)
def gaugeD : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := vecMulVec gaugeVec (star gaugeVec)

/-- The null covector `ξ₀ = e₀ + e₁` of Minkowski `ℝ⁴` and its direction `ω₀ = ξ₀/|ξ₀|`. -/
def ξ₀ : Eu 4 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
def ω₀ : Eu 4 := ‖ξ₀‖⁻¹ • ξ₀

/-- **Gérard's theorem, gauge-free traces and an oscillatory plane-wave defect** (Section 2). (i) Gérard: every finite
family of weakly null sequences in `L²(ℝ^m)` has a subsequence `φ`, a finite measure `τ` on `ℝ^m × 𝕊^{m−1}` and a
measurable integrable density `D`, positive semidefinite `τ`-a.e., with `⟨u_α, ψ σ(D) u_β⟩ → ∫ ψ σ D_{αβ} dτ` along `φ` for
continuous compactly supported `ψ` and continuous `σ`; if the sequences are real-valued, then `∫ ψ σ(−ω) D_{αβ} dτ = ∫ ψ
σ(ω) D̄_{αβ} dτ`. The same subsequence works for classical matrix symbols, products,
adjoints and order-two tests of the underlying waves as specified in `classicalTests`. (ii) Traces (`m ≠ 2`, `ξ ≠ 0`, timelike `T`, symmetric `H`), for Hermitian `D` on array indices with
symmetric range: `symCoefMat(P_b(ξ)) D = 0` (`P_b(ξ)` on the symmetrized units `ΠE_P`) holds iff the real and imaginary
arrays of every column of `D` lie in `ker P_b(ξ)`; under it `tr((ζ·∂_ξP_b) D) = −½ (2 b⁻¹(ξ, ζ)) j_b tr(S_T D)` and
`tr(d_bP_b[H] D) = −½ (−H(ξ♯, ξ♯)) j_b tr(S_T D)` if `q_b(ξ) = 0`, both `0` otherwise, and `tr(S_T D) ≥ 0` for `D ⪰ 0` on
the cone (all traces in symmetrized units). (iii) Regression: at Minkowski in `m = 4`, the pure-gauge `D = vec(e₁ ⊙ e₂)
vec(e₁ ⊙ e₂)^*` at `ξ = e₁` satisfies the symmetrized condition with zero physical trace `tr((ηξ·∂_ξP_η) D)`, while the
ordered-unit condition `coefMat(P_η(ξ)) D = 0` fails. (iv) Oscillatory plane-wave sequence on Minkowski `ℝ⁴`: for every
Schwartz envelope `χ` (not necessarily compactly supported; `h_k` has compact support only when `χ` does), the localized
oscillatory carriers `h_k^P = (k + 1)⁻¹ (E_TT)_P cos((k + 1)(x⁰ + x¹)) χ` with transverse-traceless null polarization
`E_TT` exist as Schwartz functions, `h_k → 0` in `L²`, `∂_α h_k ⇀ 0`, and the defect limit is `⟨∂_β h_k^P, ψ σ(D) ∂_α
h_k^Q⟩ → (E_TT)_P (E_TT)_Q ξ₀_α ξ₀_β/4 (σ(ω₀) + σ(−ω₀)) ∫ ψ |χ|²`; no field equation is asserted for `h_k`. -/
theorem gerard_defect_measure_gauge_free_traces_and_plane_wave [NeZero m] :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → ℕ → L2 m), (∀ α, WeaklyNull (u α)) →
      ∃ (φ : ℕ → ℕ) (τ : Measure (Eu m × Metric.sphere (0 : Eu m) 1)) (D : Eu m × Metric.sphere (0 : Eu m) 1 → Matrix ι ι ℂ),
        StrictMono φ ∧ IsFiniteMeasure τ ∧ (∀ α β, Measurable fun z => D z α β) ∧
        (∀ α β, Integrable (fun z => D z α β) τ) ∧ (∀ᵐ z ∂τ, (D z).PosSemidef) ∧
        (∀ (α β : ι) (ψ σ : Eu m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
          Tendsto (fun k => sf (u α (φ k)) (u β (φ k)) ψ σ) atTop
            (𝓝 (∫ z, ψ z.1 * σ z.2 * D z α β ∂τ))) ∧
        classicalTests u φ τ D ∧ ((∀ α k, ∀ᵐ x ∂(volume : Measure (Eu m)), ((u α k : Eu m → ℂ) x).im = 0) →
          ∀ (α β : ι) (ψ σ : Eu m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
            ∫ z, ψ z.1 * σ (-(z.2 : Eu m)) * D z α β ∂τ
              = ∫ z, ψ z.1 * σ z.2 * starRingEnd ℂ (D z α β) ∂τ)) ∧
    ((m : ℝ) ≠ 2 → ∀ {L : Mat m}, L.det ≠ 0 → ∀ {ξ T : Cov m} (ζ : Cov m) {H : Mat m}, ξ ≠ 0 →
      T ⬝ᵥ (bmet L *ᵥ T) < 0 → H.IsSymm → ∀ D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ,
      D.IsHermitian → (∀ y a c, (D *ᵥ y) (a, c) = (D *ᵥ y) (c, a)) →
      (symCoefMat (Pform (binv L) |L.det| ξ) * D = 0 ↔ ∀ j, Pop (binv L) |L.det| ξ (Matrix.of fun a c => (D (a, c) j).re) = 0 ∧
        Pop (binv L) |L.det| ξ (Matrix.of fun a c => (D (a, c) j).im) = 0) ∧
      (symCoefMat (Pform (binv L) |L.det| ξ) * D = 0 →
        (symCoefMat (dP (binv L) |L.det| ξ ζ) * D).trace = (if qb (binv L) ξ = 0 then
          ((-(1 / 2) * (2 * bdot (binv L) ξ ζ) * |L.det| : ℝ) : ℂ)
            * (symCoefMat (screen L T ξ) * D).trace else 0) ∧
        (symCoefMat (fun U W => dB L H ξ U ξ W) * D).trace = (if qb (binv L) ξ = 0 then
          ((-(1 / 2) * (-bdot (binv L) (contr (binv L) H ξ) ξ) * |L.det| : ℝ) : ℂ)
            * (symCoefMat (screen L T ξ) * D).trace else 0) ∧
        (D.PosSemidef → qb (binv L) ξ = 0 → ∃ r : ℝ, 0 ≤ r ∧ (symCoefMat (screen L T ξ) * D).trace = r))) ∧
    (gaugeD.PosSemidef ∧ (∀ y a c, (gaugeD *ᵥ y) (a, c) = (gaugeD *ᵥ y) (c, a)) ∧
      Pop (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1) (sym (Pi.single 1 1) (Pi.single 2 1)) = 0 ∧
      symCoefMat (Pform (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)) * gaugeD = 0 ∧
      (symCoefMat (dP (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)
        (bmet (1 : Mat 4) *ᵥ Pi.single 1 1)) * gaugeD).trace = 0 ∧
      coefMat (Pform (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)) * gaugeD ≠ 0) ∧
    ∀ χ : 𝓢(Eu 4, ℂ), (∃ h : ℕ → Fin 4 × Fin 4 → 𝓢(Eu 4, ℂ), ∀ k P x,
        h k P x = ((((k : ℝ) + 1)⁻¹ * ETT P.1 P.2 * Real.cos (((k : ℝ) + 1) * (x 0 + x 1)) : ℝ) : ℂ)
          * χ x) ∧
      ∀ h : ℕ → Fin 4 × Fin 4 → 𝓢(Eu 4, ℂ), (∀ k P x,
        h k P x = ((((k : ℝ) + 1)⁻¹ * ETT P.1 P.2 * Real.cos (((k : ℝ) + 1) * (x 0 + x 1)) : ℝ) : ℂ)
          * χ x) →
      (∀ P, Tendsto (fun k => ‖(h k P).toLp 2 volume‖) atTop (𝓝 0)) ∧
      (∀ P (α : Fin 4), WeaklyNull fun k => (∂_{EuclideanSpace.single α (1 : ℝ)} (h k P)).toLp 2 volume) ∧
      ∀ (P Q : Fin 4 × Fin 4) (α β : Fin 4) (ψ σ : Eu 4 → ℂ), Continuous ψ → HasCompactSupport ψ →
        Continuous σ → Tendsto (fun k =>
          sf ((∂_{EuclideanSpace.single β (1 : ℝ)} (h k P)).toLp 2 volume)
            ((∂_{EuclideanSpace.single α (1 : ℝ)} (h k Q)).toLp 2 volume) ψ σ) atTop
          (𝓝 (((ETT P.1 P.2 * ETT Q.1 Q.2 * (ξ₀ α * ξ₀ β) / 4 : ℝ) : ℂ) * (σ ω₀ + σ (-ω₀))
            * ∫ x, ψ x * ((‖χ x‖ ^ 2 : ℝ) : ℂ))) := by
  sorry

/-! ## The Einstein–Hilbert density -/

/-- Derivative arrays `X_α = ∂_α g`, Christoffel symbols of an array, the bilinear `ΓΓ` form, the
density `Q(X) = j G^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd})` and rank-one arrays `X_α = ξ_α U`. -/
abbrev Arr (m : ℕ) := Fin m → Mat m
def ChrA (G : Mat m) (X : Arr m) (c a d : Fin m) : ℝ := ∑ e, G c e * (X a e d + X d e a - X e a d) / 2
def Q2 (G : Mat m) (X Y : Arr m) : ℝ :=
  ∑ a, ∑ b, G a b * ((∑ c, ∑ d, ChrA G X c a d * ChrA G Y d b c)
    - ∑ c, ChrA G X c a b * ∑ d, ChrA G Y d c d)
def Qdens (G : Mat m) (j : ℝ) (X : Arr m) : ℝ := j * Q2 G X X
def rankOne (ξ : Cov m) (U : Mat m) : Arr m := fun α => ξ α • U

/-- Coordinate calculus for a metric field `g`: `∂_i F`, `∂g`, Christoffel symbols, the Ricci tensor
`R_{bc} = ∂_aΓ^a_{bc} − ∂_cΓ^a_{ab} + Γ^a_{ad}Γ^d_{bc} − Γ^a_{cd}Γ^d_{ab}`, the density
`√|det g| g^{bc}R_{bc}`, and `∂_a(√|det g| W^a)` with `W^a = g^{bc}Γ^a_{bc} − g^{ab}Γ^c_{bc}`. -/
def pdv (i : Fin m) (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ := deriv (fun t : ℝ => F (x + t • Pi.single i 1)) 0
def dgF (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) : Arr m := fun c => Matrix.of fun a b => pdv c (fun y => g y a b) x
def ChrF (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) (a b c : Fin m) : ℝ := ChrA (g x)⁻¹ (dgF g x) a b c
def RicF (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) (b c : Fin m) : ℝ :=
  ∑ a, pdv a (fun y => ChrF g y a b c) x - ∑ a, pdv c (fun y => ChrF g y a a b) x
    + ∑ a, ∑ d, ChrF g x a a d * ChrF g x d b c - ∑ a, ∑ d, ChrF g x a c d * ChrF g x d a b
def scalDens (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) : ℝ := Real.sqrt |(g x).det| * ∑ b, ∑ c, (g x)⁻¹ b c * RicF g x b c
def divW (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) : ℝ :=
  ∑ a, pdv a (fun y => Real.sqrt |(g y).det| * (∑ b, ∑ c, (g y)⁻¹ b c * ChrA (g y)⁻¹ (dgF g y) a b c
    - ∑ b, (g y)⁻¹ a b * ∑ c, ChrA (g y)⁻¹ (dgF g y) c b c)) x

/-- Coefficient form `C(A)(X, Y)` of the density `½ C(g)(∂g, ∂g)` (`G = A⁻¹`, `j = √|det A|`), its
metric derivative `d_A C[H] = d/dt C(A + tH)|₀`, the first-variation integrand
`𝔉(A, X; V, Z) = ½ d_A C[V](X, X) + C(A)(X, Z)` and the `ℓ¹` size of an array. -/
def Cform (A : Mat m) (X Y : Arr m) : ℝ := Real.sqrt |A.det| * (Q2 A⁻¹ X Y + Q2 A⁻¹ Y X)
def dC (A H : Mat m) (X Y : Arr m) : ℝ := deriv (fun t : ℝ => Cform (A + t • H) X Y) 0
def firstVar (A : Mat m) (X : Arr m) (V : Mat m) (Z : Arr m) : ℝ := dC A V X X / 2 + Cform A X Z
def arrAbs (X : Arr m) : ℝ := ∑ α, ∑ a, ∑ c, |X α a c|

/-- The coordinate Euler–Lagrange expression of `½ C(g)(∂g, ∂g)` in the component `g_{cd}`, `½ d_gC[E_{cd}](∂g, ∂g) − ∂_α
C(g)(E^α_{cd}, ∂g)`, and the contravariant Einstein tensor `G^{ab} = g^{ac}(R_{cd} − ½ g^{ef}R_{ef} g_{cd}) g^{db}`. -/
def coordEL (g : (Fin m → ℝ) → Mat m) (c d : Fin m) (x : Fin m → ℝ) : ℝ :=
  dC (g x) (Matrix.single c d 1) (dgF g x) (dgF g x) / 2
    - ∑ α, pdv α (fun y => Cform (g y) (Pi.single α (Matrix.single c d 1)) (dgF g y)) x
def einUp (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) (a b : Fin m) : ℝ :=
  ∑ c, ∑ d, (g x)⁻¹ a c
    * (RicF g x c d - (∑ e, ∑ f, (g x)⁻¹ e f * RicF g x e f) * g x c d / 2) * (g x)⁻¹ d b

/-! ## The vacuum sequence and the Einstein–massless Vlasov system -/

/-- Each frame is only a witness for Lorentzian signature at one point.
All regularity and convergence conditions below concern the metric itself. -/
abbrev Frames (m : ℕ) := Eu m → {L : Mat m // L.det ≠ 0}
abbrev Phase (m : ℕ) := Eu m × ↥(Metric.sphere (0 : Eu m) 1)
abbrev components (m : ℕ) := EuclideanSpace.equiv (Fin m) ℝ

def opposite (z : Phase m) : Phase m :=
  (z.1, ⟨-(z.2 : Eu m), mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp z.2.property))⟩)

section Chart
variable [NeZero m]

def metric (L : Frames m) (y : Cov m) : Mat m := bmet (L ((components m).symm y)).val

/-- Hypotheses of Theorem 1 in an arbitrary open coordinate domain. The
gradient bound is (M1) for the original metrics on each compact set. -/
def VacuumConvergence (p : ℝ) (U : Set (Eu m)) (L : Frames m) (F : ℕ → Frames m) : Prop :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => bmet (L x).val i j) U) ∧
  (∀ k i j, ContDiffOn ℝ ∞ (fun x => bmet (F k x).val i j) U) ∧
  (∀ k x, x ∈ U → ∀ i j, RicF (metric (F k)) (components m x) i j = 0) ∧
  (∀ i j (K : Set (Eu m)), IsCompact K → K ⊆ U →
    TendstoUniformlyOn (fun k x => bmet (F k x).val i j) (fun x => bmet (L x).val i j) atTop K) ∧
  ∀ K : Set (Eu m), IsCompact K → K ⊆ U → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ k,
    (∫⁻ x in K, ENNReal.ofReal (arrAbs (dgF (metric (F k)) (components m x))) ^ p) ≤ B

/-- Local quadratic pairing, summed over the first derivatives. -/ def gradPair (u v : 𝓢(Eu m, ℂ)) (ψ σ : Eu m → ℂ) : ℂ :=
  ∑ a : Fin m, sf ((lineDerivOp (EuclideanSpace.single a (1:ℝ)) u).toLp 2)
    ((lineDerivOp (EuclideanSpace.single a (1:ℝ)) v).toLp 2) ψ σ

/-- The physical density is the contraction of the actual matrix defect
with the angular derivative of the principal symbol. -/
def traceDensity (L : Frames m) (D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) (z : Phase m) : ℝ :=
  let A := (L z.1).val
  let ξ := components m (z.2 : Eu m)
  (-(1 / 4 : ℝ)) * ∑ P : Fin m × Fin m, ∑ Q : Fin m × Fin m,
    dP (binv A) (abs A.det) ξ (bmet A *ᵥ ξ) (Matrix.single P.1 P.2 1) (Matrix.single Q.1 Q.2 1) * Complex.re (D Q P)

/-- The measure sees the positive screen trace on the null cone and vanishes
off it. The same value works for every timelike transversal. -/
def ScreenTrace (L : Mat m) (ξ : Cov m) (D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) (ρ : ℝ) : Prop :=
  (∀ y a c, (D *ᵥ y) (a,c) = (D *ᵥ y) (c,a)) ∧ (qb (binv L) ξ ≠ 0 → ρ = 0) ∧
  (qb (binv L) ξ = 0 → ∀ T, T ⬝ᵥ (bmet L *ᵥ T) < 0 →
    ∃ r : ℝ, 0 ≤ r ∧ (symCoefMat (screen L T ξ) * D).trace = r ∧
      ρ = 1 / 4 * |L.det| * r)

/-- Each point has an open neighborhood where the Schwartz representatives are the original metric differences along the
stated subsequence. The local measure is the physical trace of their positive matrix defect. -/
def PhysicalTrace (U : Set (Eu m)) (L : Frames m) (F : ℕ → Frames m) (r : ℕ → ℕ) (μ : Measure (Phase m)) : Prop :=
  ∀ x ∈ U, ∃ (V : Set (Eu m)) (h : ℕ → Fin m × Fin m → 𝓢(Eu m, ℂ))
      (τ : Measure (Phase m)) (D : Phase m → Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
      (ρ : Phase m → ℝ),
    x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
    (∀ k P y, y ∈ V → h k P y = ((bmet (F (r k) y).val P.1 P.2 - bmet (L y).val P.1 P.2 : ℝ) : ℂ)) ∧
    (∀ P (a : Fin m), WeaklyNull fun k =>
      (lineDerivOp (EuclideanSpace.single a (1:ℝ)) (h k P)).toLp 2) ∧
    IsFiniteMeasure τ ∧ (∀ P Q, Measurable (fun z => D z P Q) ∧ Integrable (fun z => D z P Q) τ) ∧
    (∀ P Q (ψ σ : Eu m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
      Integrable (fun z => ψ z.1 * σ z.2 * D z P Q) τ ∧
      Tendsto (fun k => gradPair (h k P) (h k Q) ψ σ) atTop
        (𝓝 (∫ z, ψ z.1 * σ z.2 * D z P Q ∂τ))) ∧
    Measurable ρ ∧ (∀ᵐ z ∂τ, (D z).PosSemidef ∧ 0 ≤ ρ z ∧ (z.1 ∈ V → ρ z = traceDensity L (D z) z ∧
        ScreenTrace (L z.1).val (components m z.2) (D z) (ρ z) ∧
        symCoefMat (Pform (binv (L z.1).val) |(L z.1).val.det|
          (components m (z.2 : Eu m))) * D z = 0)) ∧
    μ.restrict (Prod.fst ⁻¹' V) = (τ.withDensity fun z => ENNReal.ofReal (ρ z)).restrict (Prod.fst ⁻¹' V)

/-- The stress integrands, including the coordinate volume density on the Einstein side. -/
def einsteinTest (L : Frames m) (v : Eu m → Mat m) (y : Cov m) : ℝ :=
  (∑ a, ∑ b, einUp (metric L) y a b * v ((components m).symm y) a b) * Real.sqrt |(metric L y).det|

def radiationTest (L : Frames m) (v : Eu m → Mat m) (z : Phase m) : ℝ :=
  let G := binv (L z.1).val
  let ξ := components m (z.2 : Eu m)
  bdot G (contr G (v z.1) ξ) ξ

/-- Hamiltonian vector of the null quadratic form, with the spatial derivatives evaluated on the limit metric. -/
def nullFlow (L : Frames m) (z : Phase m) : Eu m × Eu m :=
  let G := binv (L z.1).val
  let ξ := components m (z.2 : Eu m)
  let X := fun k => Matrix.of fun i j =>
    fderiv ℝ (fun x => bmet (L x).val i j) z.1 (EuclideanSpace.single k 1)
  (∑ i, ∑ j, (2 * G i j * ξ i) • ((EuclideanSpace.single j (1:ℝ),0) : Eu m × Eu m)) -
    ∑ k, (-bdot G (contr G (X k) ξ) ξ) • ((0,EuclideanSpace.single k (1:ℝ)) : Eu m × Eu m)

def poissonTest (L : Frames m) (a : Eu m × Eu m → ℝ) (z : Phase m) : ℝ :=
  fderiv ℝ a (z.1, (z.2 : Eu m)) (nullFlow L z)

/-- The same nonnegative null measure satisfies both identities in (M2).
Spatial supports are compact subsets of the open coordinate domain. -/
def VlasovLaw (U : Set (Eu m)) (L : Frames m) (F : ℕ → Frames m) (r : ℕ → ℕ) (μ : Measure (Phase m)) : Prop :=
  (∀ x ∈ U, let y := components m x
     ∑ a, ∑ b, (metric L y)⁻¹ a b * RicF (metric L) y a b = 0) ∧
  PhysicalTrace U L F r μ ∧ (∀ K : Set (Eu m), IsCompact K → K ⊆ U → μ (Prod.fst ⁻¹' K) < ⊤) ∧
  μ.map opposite = μ ∧ (∀ᵐ z ∂μ, z.1 ∈ U ∧ qb (binv (L z.1).val) (components m z.2) = 0) ∧
  (∀ v : Eu m → Mat m, Continuous v → HasCompactSupport v → (∀ x, (v x).IsSymm) →
    tsupport v ⊆ U → Integrable (einsteinTest L v) ∧ Integrable (radiationTest L v) μ ∧
      (∫ y, einsteinTest L v y) = ∫ z, radiationTest L v z ∂μ) ∧
  ∀ a : Eu m × Eu m → ℝ, ContDiffOn ℝ ∞ a {z | z.2 ≠ 0} →
    (∀ x ξ (t : ℝ), 0 < t → a (x,t • ξ) = t * a (x,ξ)) →
    (∃ K : Set (Eu m), IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0) →
    Integrable (poissonTest L a) μ ∧ (∫ z, poissonTest L a z ∂μ) = 0

/-- Coordinate consistency on an overlap. If the selected metrics are related by a smooth change of coordinates, the two
physical measures agree on every degree-two observable after cotangent pullback. Both integrals must be finite. -/
def OverlapLaw (U V : Set (Eu m)) (F G : ℕ → Frames m) (r : ℕ → ℕ) (μ ν : Measure (Phase m)) : Prop :=
  ∀ e : OpenPartialHomeomorph (Eu m) (Eu m), ContDiffOn ℝ ∞ e e.source →
    ContDiffOn ℝ ∞ e.symm e.target → e.target ⊆ U → e.source ⊆ V →
    let J := fun y => Matrix.of fun i j => (fderiv ℝ e y (EuclideanSpace.single j 1)) i
    (∀ᶠ k in atTop, ∀ y ∈ e.source, bmet (G (r k) y).val = (J y)ᵀ * bmet (F (r k) (e y)).val * J y) →
    ∀ (K : Set (Eu m)) (f : Eu m → Eu m → ℝ), IsCompact K → K ⊆ e.source →
      ContinuousOn (Function.uncurry f) (e.source ×ˢ ({0} : Set (Eu m))ᶜ) →
      (∀ y ∈ e.source, y ∉ K → ∀ w : Eu m, ‖w‖ = 1 → f y w = 0) →
      (∀ y ∈ e.source, ∀ w : Eu m, w ≠ 0 → ∀ t : ℝ, 0 < t → f y (t • w) = t^2 * f y w) →
      let pull := fun z : Phase m =>
        f (e.symm z.1) ((components m).symm ((J (e.symm z.1))ᵀ *ᵥ components m z.2))
      IntegrableOn (fun z : Phase m => f z.1 z.2) (Prod.fst ⁻¹' e.source) ν ∧
      IntegrableOn pull (Prod.fst ⁻¹' e.target) μ ∧
      (∫ z : Phase m in Prod.fst ⁻¹' e.source, f z.1 z.2 ∂ν) = ∫ z in Prod.fst ⁻¹' e.target, pull z ∂μ

end Chart

/-- Theorem 1 in a single chart and on a countable atlas. Each chart may
have its own exponent in (M1). There is no condition on the coordinate
gauge or the ratio of frequencies. -/
def VacuumTransportLaw (m : ℕ) [NeZero m] : Prop :=
  4 ≤ m → (∀ p : ℝ, 3 < p → ∀ (U : Set (Eu m)) (L : Frames m) (F : ℕ → Frames m),
      VacuumConvergence p U L F →
      ∃ (r : ℕ → ℕ) (μ : Measure (Phase m)), StrictMono r ∧ VlasovLaw U L F r μ ∧
        OverlapLaw U U F F r μ μ) ∧
    (∀ P : ℕ → ℝ, (∀ i, 3 < P i) → ∀ (U : ℕ → Set (Eu m)) (L : ℕ → Frames m) (F : ℕ → ℕ → Frames m),
      (∀ i, VacuumConvergence (P i) (U i) (L i) (F i)) →
      ∃ (r : ℕ → ℕ) (μ : ℕ → Measure (Phase m)), StrictMono r ∧
        (∀ i, VlasovLaw (U i) (L i) (F i) r (μ i)) ∧
        ∀ i j, OverlapLaw (U i) (U j) (F i) (F j) r (μ i) (μ j))

/-- A four-dimensional exact vacuum sequence on all of Euclidean space. The finite physical defect charges every nonempty
open position set. The normalization fixes the limit Ricci component at the origin. -/
def Backreaction : Prop :=
  ∀ p : ℝ, 3 < p → ∃ (L : Frames 4) (F : ℕ → Frames 4) (r : ℕ → ℕ) (μ : Measure (Phase 4)),
    VacuumConvergence p Set.univ L F ∧ StrictMono r ∧ VlasovLaw Set.univ L F r μ ∧
      0 < μ Set.univ ∧ μ Set.univ < ⊤ ∧
      (∀ U : Set (Eu 4), IsOpen U → U.Nonempty → 0 < μ (Prod.fst ⁻¹' U)) ∧ RicF (metric L) 0 0 0 = 2

/-- Critical exponent. A flat vacuum sequence has zero physical defect and uniformly integrable cubic derivative densities,
while its low-wave maximal function has divergent essential supremum. -/
def CriticalEndpoint (m : ℕ) [NeZero m] : Prop :=
  ∀ a : Fin m, 4 ≤ m → a ≠ 0 →
  ∃ (L : Frames m) (F : ℕ → Frames m) (r : ℕ → ℕ) (w : ℕ → 𝓢(Eu m,ℂ)) (ε : ℕ → ℝ) (c : ℝ),
    (∀ x, (L x).val = 1) ∧ VacuumConvergence 3 Set.univ L F ∧ StrictMono r ∧
    VlasovLaw Set.univ L F r 0 ∧ (∀ k x i j b c,
      let g := metric (F k)
      let y := components m x
      pdv j (fun z => ChrF g z i b c) y + (∑ d, ChrF g y i j d * ChrF g y d b c) =
      pdv c (fun z => ChrF g z i j b) y + (∑ d, ChrF g y i c d * ChrF g y d j b)) ∧
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (arrAbs
      (dgF (metric (F k)) (components m x))) ^ (3:ℝ)) atTop (𝓝 0) ∧
    UniformIntegrable
      (fun k x => arrAbs (dgF (metric (F k)) (components m x)) ^ 3) 1 volume ∧
    (∀ k x, w k x = ((bmet (F k x).val a a - bmet (L x).val a a : ℝ) : ℂ)) ∧
    Tendsto (fun k => eLpNorm (⇑(w k)) ⊤ volume) atTop (𝓝 0) ∧
    0 < c ∧ (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    let f := fun ξ : Eu m => ((ξ a / ‖ξ‖ : ℝ) : ℂ)
    let M := fun k x => ⨆ j : ℤ, ‖symbolOp
      (fun ξ => (lpBump m ((2:ℝ)^(-j) • ξ) : ℂ) * f ξ) (w k) x‖ₑ
    (∀ k, ENNReal.ofReal ((c / 2) * ((ε k)^2)⁻¹) ≤ eLpNorm (M k) ⊤ volume) ∧
    Tendsto (fun k => eLpNorm (M k) ⊤ volume) atTop (𝓝 ⊤)


/-- **Vacuum transport and the Einstein–Hilbert density.** The first conclusion, `VacuumTransportLaw`, is Theorem 1 in
every open chart of dimension at least four. It gives a common subsequence, the pointwise scalar flatness, the physical
defect and both parts of (M2) from the vacuum hypothesis, smooth local uniform limit and (M1). The countable version
includes compatibility on all chart overlaps. Backreaction supplies a vacuum sequence with nonzero defect. CriticalEndpoint
constructs a flat family at p = 3 with divergent maximal function in L∞. The remaining conclusions are Palatini, Lemma 2,
the expansion, cubic vertex and coordinate Euler–Lagrange identity. (i) Palatini: for a metric field with `C²` symmetric
entries, at every `x` with `det g(x) ≠ 0`, `√|det g| g^{bc} R_{bc} = Q(∂g) + ∂_a(√|det g| W^a)`. (ii) Lemma 2 (`det L ≠ 0`,
symmetric `U, W`): `Q_b(ξ ⊗ U) = ½ P_b(ξ)(U, U)` and `Q_b(ξ ⊗ U + ζ ⊗ W) − Q_b(ξ ⊗ U) − Q_b(ζ ⊗ W) = B_b(ξ, U; ζ, W)`.
(iii) `dC` is a genuine derivative: for `det A ≠ 0`, `t ↦ C(A + tH)(X, Y)` has derivative `d_AC[H](X, Y)` at `0`. (iv)
Non-constant background (`det A ≠ 0`): there is `K` with, for `H` near `0`, every direction `V` and all arrays `X₀, Y, Z`,
the third-order remainder `|𝔉(A + H, X₀ + Y; V, Z) − 𝔉(A, X₀; V, Z) − [d_AC[V](X₀, Y) + C(A)(Y, Z) + d_AC[H](X₀, Z)] − ½
𝒱_A|` at most `K(|V|₁ ‖H‖(|X₀| + |Y|)² + ‖H‖²(|X₀| + |Y|)|Z|)`, where `𝒱_A = d_AC[H](Y, Z) + d_AC[H](Z, Y) + d_AC[V](Y,
Y)` is the cubic vertex. (v) On rank-one arrays at `b`, `Σ_cyc d_bC[U₁](ξ₂ ⊗ U₂, ξ₃ ⊗ U₃) = −V̂_b(ξ; U)` for symmetric `U₁,
U₂, U₃`. (vi) Coordinate vacuum Euler–Lagrange identity (symmetrized; the ordered component alone is not `−√|det g| G^{cd}`
off the diagonal): for a `C²` field of symmetric matrices with `det g(x) ≠ 0`, `EL_{cd} + EL_{dc} = −√|det g| (G^{cd} +
G^{dc})` at `x`. -/
theorem einstein_hilbert_palatini_expansion_and_cubic_vertex [NeZero m] :
    VacuumTransportLaw m ∧ Backreaction ∧ CriticalEndpoint m ∧
    (∀ g : (Fin m → ℝ) → Mat m, (∀ a b, ContDiff ℝ 2 fun y => g y a b) → (∀ y, (g y).IsSymm) →
      ∀ x, (g x).det ≠ 0 → scalDens g x = Qdens (g x)⁻¹ (Real.sqrt |(g x).det|) (dgF g x) + divW g x) ∧
    (∀ {L : Mat m}, L.det ≠ 0 → ∀ (ξ ζ : Cov m) {U W : Mat m}, U.IsSymm → W.IsSymm →
      Qdens (binv L) |L.det| (rankOne ξ U) = Pform (binv L) |L.det| ξ U U / 2 ∧
      Qdens (binv L) |L.det| (rankOne ξ U + rankOne ζ W) - Qdens (binv L) |L.det| (rankOne ξ U)
        - Qdens (binv L) |L.det| (rankOne ζ W) = Bform (binv L) |L.det| ξ U ζ W) ∧
    (∀ {A : Mat m}, A.det ≠ 0 → ∀ (H : Mat m) (X Y : Arr m), HasDerivAt (fun t : ℝ => Cform (A + t • H) X Y) (dC A H X Y) 0) ∧
    (∀ {A : Mat m}, A.det ≠ 0 → ∃ K, 0 ≤ K ∧
      ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), ∀ (V : Mat m) (X₀ Y Z : Arr m),
        |firstVar (A + Matrix.of M) (X₀ + Y) V Z - firstVar A X₀ V Z
          - (dC A V X₀ Y + Cform A Y Z + dC A (Matrix.of M) X₀ Z)
          - (dC A (Matrix.of M) Y Z + dC A (Matrix.of M) Z Y + dC A V Y Y) / 2|
        ≤ K * ((∑ a, ∑ c, |V a c|) * ‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2
          + ‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z)) ∧
    (∀ {L : Mat m}, L.det ≠ 0 → ∀ (ξ₁ ξ₂ ξ₃ : Cov m) {U₁ U₂ U₃ : Mat m}, U₁.IsSymm → U₂.IsSymm →
      U₃.IsSymm → dC (bmet L) U₁ (rankOne ξ₂ U₂) (rankOne ξ₃ U₃)
        + dC (bmet L) U₂ (rankOne ξ₃ U₃) (rankOne ξ₁ U₁)
        + dC (bmet L) U₃ (rankOne ξ₁ U₁) (rankOne ξ₂ U₂)
        = -Vhat L ξ₁ U₁ ξ₂ U₂ ξ₃ U₃) ∧
    ∀ g : (Fin m → ℝ) → Mat m, (∀ a b, ContDiff ℝ 2 fun y => g y a b) → (∀ y, (g y).IsSymm) →
      ∀ x, (g x).det ≠ 0 → ∀ c d : Fin m, coordEL g c d x + coordEL g d c x
          = -(Real.sqrt |(g x).det| * (einUp g x c d + einUp g x d c)) := by
  sorry

end VacuumTransport.Challenge
end
