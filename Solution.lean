module

public import Mathlib
public import VacuumTransport

/-!
# Vacuum transport without a prescribed wavelength: proofs of the flagship statements

This module repeats every definition of `Challenge.lean` verbatim and proves each flagship theorem
from the library `VacuumTransport`. Bridge lemmas identify the Mathlib-only Challenge vocabulary
with the library's: `binv L`, `bmet L` and `|det L|` are the inverse, metric and density of
`LorentzMetric.ofFrame L`; the derivative-defined `dP`, `dB` and `dC` are the library's explicit
`dP_g`, `dBformI` and `dCform`; `Pop (η m) 1`, `qb (η m)` and `Rdir` are the Minkowski `Pop`, `qb`
and `Rproj` on unit covectors; the multipliers and commutators are those of
`VacuumTransport.HarmonicAnalysis`; the operators on `L²` and the symmetrized coefficient matrices
are those of `VacuumTransport.Microlocal`. `lake comparator` checks the statements against
`Challenge.lean` and the axioms against `propext`, `Quot.sound` and `Classical.choice`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport.Challenge

open Finset Matrix Filter Topology MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap ENNReal FourierTransform ComplexOrder

/-! ## Constant Lorentzian metrics and the `ΓΓ` Hessian symbol -/

abbrev Cov (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
/-- Euclidean `ℝ^m` (the `L²` and Fourier side). -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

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

/-- The Hessian operator `P_b(ξ)`: `Σ_{ac} W_{ac} (P_b(ξ)U)_{ac} = P_b(ξ)(U, W)` for symmetric
`W`. -/
def Pop (G : Mat m) (j : ℝ) (ξ : Cov m) (U : Mat m) : Mat m :=
  j • ((1 / 2 : ℝ) • (vecMulVec (G *ᵥ ξ) (G *ᵥ contr G U ξ)
        + vecMulVec (G *ᵥ contr G U ξ) (G *ᵥ ξ))
      - (bdot G ξ ξ / 2) • (G * U * G) - (trb G U / 2) • vecMulVec (G *ᵥ ξ) (G *ᵥ ξ)
      + ((bdot G ξ ξ * trb G U - bdot G ξ (contr G U ξ)) / 2) • G)

/-- Linearized Ricci symbol `Ric'_b(ξ) U`. -/
def Ric (G : Mat m) (ξ : Cov m) (U : Mat m) : Mat m :=
  (1 / 2 : ℝ) • (qb G ξ • U + trb G U • vecMulVec ξ ξ - vecMulVec ξ (contr G U ξ)
    - vecMulVec (contr G U ξ) ξ)

/-- Screen representative `U°_T = U − ξ ⊙ V_T` of `(M4)` for a transversal `T` (`ξ(T) ≠ 0`). -/
def Vg (T ξ : Cov m) (U : Mat m) : Cov m :=
  (ξ ⬝ᵥ T)⁻¹ • (T ᵥ* U) - ((T ⬝ᵥ (U *ᵥ T)) / (2 * (ξ ⬝ᵥ T) ^ 2)) • ξ
def Ucirc (T ξ : Cov m) (U : Mat m) : Mat m := U - sym ξ (Vg T ξ U)

/-- Lie-derivative symbol `ℓ(ξ₁, b⁻¹v; ξ₂, U) = b⁻¹(ξ₂, v) U + ξ₁ ⊙ U(v♯, ·)`. -/
def ell (G : Mat m) (ξ₁ v ξ₂ : Cov m) (U : Mat m) : Mat m :=
  bdot G ξ₂ v • U + sym ξ₁ (contr G U v)

/-- Metric derivative `d_b B[H]` along `t ↦ b + tH` (inverse `(b + tH)⁻¹`, density
`√|det(b + tH)|`) and the cubic vertex `V̂_b(ξ; U₁, U₂, U₃) = −Σ_cyc d_b B[U₁](ξ₂, U₂; ξ₃, U₃)`. -/
def dB [NeZero m] (L H : Mat m) (ξ : Cov m) (U : Mat m) (ζ : Cov m) (W : Mat m) : ℝ :=
  deriv (fun t : ℝ => Bform (bmet L + t • H)⁻¹ (Real.sqrt |(bmet L + t • H).det|) ξ U ζ W) 0
def Vhat [NeZero m] (L : Mat m) (ξ₁ : Cov m) (U₁ : Mat m) (ξ₂ : Cov m) (U₂ : Mat m) (ξ₃ : Cov m)
    (U₃ : Mat m) : ℝ :=
  -(dB L U₁ ξ₂ U₂ ξ₃ U₃ + dB L U₂ ξ₃ U₃ ξ₁ U₁ + dB L U₃ ξ₁ U₁ ξ₂ U₂)

/-- **Covariance ideal with smooth coefficients** on a set `s` of pairs `(e, n)`: there are
trilinear `Θ₁, Θ₂, Θ₃` and linear `X`, each `C^∞` in `(e, n)` on `s` for fixed arrays, with
`Ψ(n)(U₁, U₂, U₃) = Θ₁(P_b(e)U₁, U₂, U₃) + Θ₂(U₁, P_b(n)U₂, U₃) + Θ₃(U₁, U₂, P_b(n)U₃)
+ X(U₁) (e·∂_ξ P_b)(n)(U₂, U₃)` for `(e, n) ∈ s` and symmetric `U₁, U₂, U₃`
(`𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`). -/
def SmoothIdeal (G : Mat m) (j : ℝ) (s : Set (Cov m × Cov m))
    (Ψ : Cov m → Mat m → Mat m → Mat m → ℝ) : Prop :=
  ∃ (Θ₁ Θ₂ Θ₃ : Cov m → Cov m → Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ)
    (X : Cov m → Cov m → Mat m →ₗ[ℝ] ℝ),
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
def matOp (S : Cov m → Mat m → Mat m) (u : Fin m → Fin m → 𝓢(Eu m, ℂ)) (a b : Fin m) :
    Eu m → ℂ :=
  fun x => ∑ c, ∑ d, symbolOp (homExt fun w => ((S (fun i => w i) (Matrix.single c d 1)) a b : ℂ))
    (u c d) x

/-! ### Bridges for the Lorentzian algebra -/

section Bridge

lemma isSymmM_of {U : Mat m} (h : U.IsSymm) : IsSymmM U := fun a c => (h.apply a c).symm

lemma isSymm_of {U : Mat m} (h : IsSymmM U) : U.IsSymm := Matrix.IsSymm.ext fun a c => h c a

/-- A form satisfying the library predicate `IsTrilinear`, as a Mathlib trilinear map. -/
def triLin {F : Mat m → Mat m → Mat m → ℝ} (h : IsTrilinear F) :
    Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ where
  toFun U :=
    { toFun := fun V =>
        { toFun := fun W => F U V W
          map_add' := fun W W' => h.add₃ U V W W'
          map_smul' := fun r W => h.smul₃ r U V W }
      map_add' := fun V V' => LinearMap.ext fun W => h.add₂ U V V' W
      map_smul' := fun r V => LinearMap.ext fun W => h.smul₂ r U V W }
  map_add' U U' := LinearMap.ext fun V => LinearMap.ext fun W => h.add₁ U U' V W
  map_smul' r U := LinearMap.ext fun V => LinearMap.ext fun W => h.smul₁ r U V W

/-- A linear form from the library's additivity/homogeneity record. -/
def linOf {X : Mat m → ℝ}
    (h : ∀ (U U' : Mat m) (r : ℝ), X (U + U') = X U + X U' ∧ X (r • U) = r * X U) :
    Mat m →ₗ[ℝ] ℝ where
  toFun := X
  map_add' U U' := (h U U' 0).1
  map_smul' r U := (h U U r).2

variable [NeZero m]

/-- `dP_g b ξ ζ` is the derivative of `t ↦ P_b(ξ + tζ)` at `t = 0`. -/
lemma hasDerivAt_Pform_dir (b : LorentzMetric m) (ξ ζ : Cov m) (U W : Mat m) :
    HasDerivAt (fun t : ℝ => Pform_g b (ξ + t • ζ) U W) (dP_g b ξ ζ U W) 0 := by
  have h : (fun t : ℝ => Pform_g b (ξ + t • ζ) U W) = fun t => b.jb * PcoreI b.inv ξ U W
      + t * (b.jb * dPcoreI b.inv ξ ζ U W) + t ^ 2 * (b.jb * PcoreI b.inv ζ U W) := by
    funext t; rw [Pform_g, PformI, PcoreI_line ξ ζ b.inv_symM t U W]; ring
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => t * (b.jb * dPcoreI b.inv ξ ζ U W))
      (b.jb * dPcoreI b.inv ξ ζ U W) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b.jb * dPcoreI b.inv ξ ζ U W)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (b.jb * PcoreI b.inv ζ U W)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (b.jb * PcoreI b.inv ζ U W)
  have h3 := ((hasDerivAt_const (0 : ℝ) (b.jb * PcoreI b.inv ξ U W)).add h1).add h2
  convert h3 using 1
  simp only [dP_g, dPformI]
  ring

lemma dP_eq {L : Mat m} (hL : L.det ≠ 0) (ξ ζ : Cov m) (U W : Mat m) :
    dP (binv L) |L.det| ξ ζ U W = dP_g (LorentzMetric.ofFrame L hL) ξ ζ U W :=
  (hasDerivAt_Pform_dir (LorentzMetric.ofFrame L hL) ξ ζ U W).deriv

lemma dB_eq {L H : Mat m} (hL : L.det ≠ 0) (hH : H.IsSymm) (ξ : Cov m) (U : Mat m) (ζ : Cov m)
    (W : Mat m) :
    dB L H ξ U ζ W
      = dBformI (LorentzMetric.ofFrame L hL).inv (LorentzMetric.ofFrame L hL).jb H ξ U ζ W :=
  (hasDerivAt_metricBform (LorentzMetric.ofFrame L hL) (isSymmM_of hH) ξ U ζ W).deriv

lemma dB_diag {L H : Mat m} (hL : L.det ≠ 0) (hH : H.IsSymm) (ξ : Cov m) (U W : Mat m) :
    dB L H ξ U ξ W = dMetricP_g (LorentzMetric.ofFrame L hL) H ξ U W :=
  (dB_eq hL hH ξ U ξ W).trans (dBformI_diag _ H ξ U W)

lemma binv_one : binv (1 : Mat 4) = η 4 := by simp [binv]

/-- The Challenge symbol at `(η, 1)` is the library's Minkowski `P(ξ)`. -/
lemma Pop_eta (w : Cov m) (U : Mat m) : Pop (η m) 1 w U = _root_.VacuumTransport.Pop w U := by
  have h := Pop_g_minkowski (m := m) w U
  rw [Pop_g, jb_minkowski] at h
  exact h

lemma qb_eta (w : Cov m) : qb (η m) w = _root_.VacuumTransport.qb w := qb_g_minkowski w

omit [NeZero m] in
/-- On Euclidean unit covectors `Rdir` is the library's gauge complement `Rproj`. -/
lemma Rdir_eq {w : Cov m} (hw : nsq w = 1) (U : Mat m) : Rdir w U = Rproj w U := by
  simp only [Rdir, Rproj, Gproj, vRec, hw, inv_one, one_smul, mul_one]
  rfl

omit [NeZero m] in
lemma dirCov_zero : dirCov (0 : Eu m) = 0 := by
  funext i; simp [dirCov, toCov]

lemma matOp_Pop (u : Fin m → Fin m → 𝓢(Eu m, ℂ)) (a b : Fin m) :
    matOp (Pop (η m) 1) u a b = matSymbolOp PopL u a b := by
  funext x
  simp only [matOp, matSymbolOp]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hs : (homExt fun w => ((Pop (η m) 1 (fun i => w i) (Matrix.single c d 1)) a b : ℂ))
      = matEntry PopL a b c d := by
    funext ξ
    simp only [homExt, matEntry, PopL, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · subst h
      rw [dirCov_zero]
      simp [_root_.VacuumTransport.Pop, _root_.VacuumTransport.contr, _root_.VacuumTransport.qb,
        _root_.VacuumTransport.bdot]
    · rw [Pop_eta]; rfl
  rw [hs]; rfl

lemma matOp_qR (u : Fin m → Fin m → 𝓢(Eu m, ℂ)) (a b : Fin m) :
    matOp (fun w U => qb (η m) w • Rdir w U) u a b = matSymbolOp qRL u a b := by
  funext x
  simp only [matOp, matSymbolOp]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hs : (homExt fun w => ((qb (η m) (fun i => w i) • Rdir (fun i => w i) (Matrix.single c d 1))
      a b : ℂ)) = matEntry qRL a b c d := by
    funext ξ
    simp only [homExt, matEntry, qRL, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · subst h
      rw [dirCov_zero]
      simp [_root_.VacuumTransport.qb, _root_.VacuumTransport.bdot]
    · change ((qb (η m) (dirCov ξ) • Rdir (dirCov ξ) (Matrix.single c d 1)) a b : ℂ) = _
      rw [qb_eta, Rdir_eq (nsq_dirCov h)]
  rw [hs]; rfl

end Bridge

/-- **Core gravitational algebra for every constant Lorentzian metric** (Sections 2, 4, 6; `m ≠ 2`,
`det L ≠ 0`, `b = Lᵀ η L`). (i) `dP` and `dB` are genuine derivatives: `t ↦ P_b(ξ + tζ)(U, W)` has
derivative `dP` at `0`, and for symmetric `H`, `t ↦ B_{b+tH}(ξ, U; ζ, W)` has derivative `dB` at
`0`. (ii) `(M5)`, both halves, and the screen norm: at nonzero null `ξ`, timelike `T, T'` and
symmetric `U, W ∈ ker P_b(ξ)`, `U°_T` is trace-free and transverse,
`(ζ·∂_ξ P_b)(ξ)(U, W) = −½ (2 b⁻¹(ξ, ζ)) j_b ⟨U°_T, W°_T⟩_b`, the derivative along `b + tH`
(symmetric `H`) of `t ↦ P_{b+tH}(ξ)(U, W)` is `−½ (−H(ξ♯, ξ♯)) j_b ⟨U°_T, W°_T⟩_b`, the pairing does
not depend on `T`, and `⟨U°_T, U°_T⟩_b ≥ 0` with equality iff `U = ξ ⊙ v`. (iii) Projected Ricci:
every linear `R` killing `{ξ ⊙ v}` has `2 R Ric'_b(ξ) U = q_b(ξ) R U`, and `P_b(ξ)U_i → 0` forces
`q_b(ξ) R U_i → 0`; at the operator level (Minkowski `η`, Euclidean gauge complement `R_ξ̂`), for
`1 < s < ∞` there is `C` with `‖(q_η(D̂) R_D̂ u)_{ab}‖_s ≤ C Σ_{ef} ‖(P_η(D̂) u)_{ef}‖_s` for every
array `u` of Schwartz fields. (iv) Torus Ward identity on `ξ₁ + ξ₂ + ξ₃ = 0`. (v) `(M21)`: for odd
`r₁` the plane-wave coefficient symmetrizes, and for `C²` positively `1`-homogeneous `r₁`, on
`‖λ‖ ≤ ‖ν‖/2` its quotient by `‖λ‖‖ν‖‖ν + λ‖` is
`½[(λ̂·∂_ξ P_b)(ν̂) r₁(ν̂) − P_b(ν̂) Dr₁(ν̂)λ̂] + O(‖λ‖/‖ν‖)` (Mathlib's sup norm on `Fin m → ℝ`,
equivalent to the Euclidean norm). (vi) Lemma 31: for all `α, β`,
`α d_bP_b(n)[U₁](U₂, U₃) + β (U₁(n♯,·)·∂_ξ P_b)(n)(U₂, U₃)` has smooth ideal coefficients on each of
`{b⁻¹(e, n) ≠ 0}`, `{q_b(n) ≠ 0}`, `{q_b(e) ≠ 0}`, and these three sets cover every Euclidean unit
pair outside `Δ₀ = {q_b(n) = 0, e = ±n}`. (vii) Witness: for Minkowski in `m = 4`,
`ξ = (1, 1, 0, 0)` is null, `E_TT ∈ ker P_η(ξ)` and `⟨E_TT°, E_TT°⟩_η = 2` with `T = e₀`. -/
theorem lorentzian_M5_ricci_ward_M21_and_covariance_ideal [NeZero m] (hm : (m : ℝ) ≠ 2)
    {L : Mat m} (hL : L.det ≠ 0) :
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
      ∀ {ι : Type} (l : Filter ι) (U : ι → Mat m),
        Tendsto (fun i => Pop (binv L) |L.det| ξ (U i)) l (𝓝 0) →
        Tendsto (fun i => qb (binv L) ξ • R (U i)) l (𝓝 0)) ∧
    (∀ {s : ℝ}, 1 < s → ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → 𝓢(Eu m, ℂ)) (a b : Fin m),
      eLpNorm (matOp (fun w U => qb (η m) w • Rdir w U) u a b) (ENNReal.ofReal s) volume
        ≤ ENNReal.ofReal C
          * ∑ e, ∑ f, eLpNorm (matOp (Pop (η m) 1) u e f) (ENNReal.ofReal s) volume) ∧
    (∀ {ξ₁ ξ₂ ξ₃ : Cov m} (v : Cov m) {U₂ U₃ : Mat m}, ξ₁ + ξ₂ + ξ₃ = 0 → U₂.IsSymm → U₃.IsSymm →
      Vhat L ξ₁ (sym ξ₁ v) ξ₂ U₂ ξ₃ U₃
        = -Pform (binv L) |L.det| ξ₃ (ell (binv L) ξ₁ v ξ₂ U₂) U₃
          - Pform (binv L) |L.det| ξ₂ (ell (binv L) ξ₁ v ξ₃ U₃) U₂) ∧
    (∀ {r₁ : Cov m → ℝ} (U₂ U₃ : Mat m), ContDiffOn ℝ 2 r₁ {x | x ≠ 0} →
      (∀ (t : ℝ) (x : Cov m), 0 < t → r₁ (t • x) = t * r₁ x) →
      ((∀ x, r₁ (-x) = -r₁ x) → ∀ ν l : Cov m,
        (1 / 2) * (r₁ (-(ν + l)) * Pform (binv L) |L.det| ν U₃ U₂
          + r₁ ν * Pform (binv L) |L.det| (-(ν + l)) U₂ U₃)
        = (1 / 2) * (Pform (binv L) |L.det| (ν + l) U₂ U₃ * r₁ ν
          - Pform (binv L) |L.det| ν U₂ U₃ * r₁ (ν + l))) ∧
      ∃ C, 0 ≤ C ∧ ∀ l ν : Cov m, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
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
    (qb (binv (1 : Mat 4)) ![1, 1, 0, 0] = 0 ∧
      Pop (binv 1) |(1 : Mat 4).det| ![1, 1, 0, 0] ETT = 0 ∧
      ipb (binv 1) (Ucirc (Pi.single 0 1) ![1, 1, 0, 0] ETT)
        (Ucirc (Pi.single 0 1) ![1, 1, 0, 0] ETT) = 2) := by
  set b := LorentzMetric.ofFrame L hL
  refine ⟨fun ξ ζ U W => (hasDerivAt_Pform_dir b ξ ζ U W).differentiableAt.hasDerivAt,
    fun hH ξ U ζ W =>
      (hasDerivAt_metricBform b (isSymmM_of hH) ξ U ζ W).differentiableAt.hasDerivAt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ T T' U W H ζ hq hξ hT hT' hU hW hH hPU hPW
    have hTξ : ξ ⬝ᵥ T ≠ 0 := pairing_ne_zero_of_null_timelike b hq hξ hT
    obtain ⟨htr, hcon⟩ := Ucirc_g_transverse b hm hTξ (isSymmM_of hU) hPU
    refine ⟨htr, hcon, ?_, ?_,
      screen_ip_indep_timelike b hm hq hξ hT hT' (isSymmM_of hU) (isSymmM_of hW) hPU hPW,
      screen_norm_nonneg b hm hq hξ hTξ (isSymmM_of hU) hPU,
      screen_norm_eq_zero_iff b hm hq hξ hTξ (isSymmM_of hU) hPU⟩
    · rw [dP_eq hL]
      exact dP_g_null_kernel b hm hTξ (isSymmM_of hU) (isSymmM_of hW) hPU hPW ζ
    · exact (hasDerivAt_metricPform b (isSymmM_of hH) ξ U W).congr_deriv
        (dMetricP_g_null_kernel b hm hTξ (isSymmM_of hH) (isSymmM_of hU) (isSymmM_of hW) hPU hPW)
  · intro ξ R hR
    exact ⟨fun U => projected_ricci_g b R hR U,
      fun l U hP => tendsto_q_R_of_tendsto_Pop_g b hm R hR hP⟩
  · intro s hs
    obtain ⟨C, hC0, hC⟩ := projected_ricci_operator_Lp (m := m) hm hs
    refine ⟨C, hC0, fun u a c => ?_⟩
    rw [matOp_qR]
    simp only [matOp_Pop]
    exact hC u a c
  · intro ξ₁ ξ₂ ξ₃ v U₂ U₃ hξ hU₂ hU₃
    have hS : (sym ξ₁ v).IsSymm := isSymm_of fun a c => symI_symM ξ₁ v a c
    simp only [Vhat, dB_eq hL hS, dB_eq hL hU₂, dB_eq hL hU₃]
    exact _root_.VacuumTransport.torus_ward b.inv_symM b.jb hξ v (isSymmM_of hU₂) (isSymmM_of hU₃)
  · intro r₁ U₂ U₃ hC2 hhom
    refine ⟨fun hodd ν l => M21_symmetrization b hodd ν l U₂ U₃, ?_⟩
    simp only [dP_eq hL]
    exact _root_.VacuumTransport.M21_expansion b hC2 hhom U₂ U₃
  · intro α β s hs
    obtain ⟨-, -, -, ⟨c₁⟩, ⟨c₂⟩, ⟨c₃⟩, -⟩ := offdiag_smooth_covariance_ideal b hm α β
    have key : ∀ (s' : Set (Cov m × Cov m)) (c : SmoothIdealCoeffs b α β s'),
        SmoothIdeal (binv L) |L.det| s' fun n U₁ U₂ U₃ =>
          α * dB L U₁ n U₂ n U₃ + β * dP (binv L) |L.det| n (contr (binv L) U₁ n) U₂ U₃ := by
      intro s' c
      refine ⟨fun e n => triLin (c.trilinear₁ e n), fun e n => triLin (c.trilinear₂ e n),
        fun e n => triLin (c.trilinear₃ e n), fun e n => linOf (c.linear_X e n),
        fun A B C => ⟨c.smooth₁ A B C, c.smooth₂ A B C, c.smooth₃ A B C, c.smooth_X A⟩, ?_⟩
      intro e n hen U₁ U₂ U₃ h₁ h₂ h₃
      have h := c.factor e n hen U₁ U₂ U₃ (isSymmM_of h₁) (isSymmM_of h₂) (isSymmM_of h₃)
      simp only [PsiUnred] at h
      simp only [dB_diag hL h₁, dP_eq hL]
      exact h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact key _ c₁
    · exact key _ c₂
    · exact key _ c₃
  · intro e n he hn
    exact unit_pair_mem_Δ₀_iff b he hn
  · rw [binv_one]
    simp only [det_one, abs_one]
    refine ⟨?_, ?_, ?_⟩
    · simp [qb, bdot, η, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pop, ETT, η, contr, bdot, trb, vecMulVec, mulVec, dotProduct, Fin.sum_univ_four]
    · simp [ipb, Ucirc, Vg, ETT, η, sym, mulVec, dotProduct, Fin.sum_univ_four]
      norm_num

/-! ## Classical harmonic analysis on `ℝ^m` -/

/-- An a.e.-`ℂ`-linear operator from simple functions on `α` to functions on `β`. -/
def IsAELinear {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (T : (SimpleFunc α ℂ) → β → ℂ)
    (ν : Measure β) : Prop :=
  (∀ f g, T (f + g) =ᵐ[ν] T f + T g) ∧ ∀ (c : ℂ) f, T (c • f) =ᵐ[ν] c • T f

/-- Convolution `(K ∗ h)(x) = ∫ K(x − y) h(y) dy` and the Hörmander condition
`sup_y ∫_{|x| ≥ 2|y|} |K(x − y) − K(x)| dx ≤ B`. -/
def kconv (K h : Eu m → ℂ) : Eu m → ℂ := convolution h K (ContinuousLinearMap.mul ℂ ℂ) volume
def HormanderCondition (K : Eu m → ℂ) (B : ℝ≥0∞) : Prop :=
  ∀ y, ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ B

/-- The Mikhlin class: `0 ≤ A`, `σ` is `C^∞` on `ℝ^m ∖ 0` and `‖ξ‖^k ‖D^k σ(ξ)‖ ≤ A` for `ξ ≠ 0`,
`k ≤ N`. -/
def MikhlinSymbol (σ : Eu m → ℂ) (N : ℕ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ContDiffOn ℝ ∞ σ {0}ᶜ ∧
    ∀ k ≤ N, ∀ ξ : Eu m, ξ ≠ 0 → ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A

/-- Littlewood–Paley: `φ` a smooth bump (`1` on `|ξ| ≤ 1`, `0` on `|ξ| ≥ 2`), `ψ(ξ) = φ(ξ) − φ(2ξ)`,
`Δ_j f = ψ(2^{−j}D) f` and `S f = (Σ_{j ∈ ℤ} |Δ_j f|²)^{1/2}`. -/
def lpBump (m : ℕ) : ContDiffBump (0 : Eu m) := ⟨1, 2, one_pos, one_lt_two⟩
def lpPsi (ξ : Eu m) : ℝ := lpBump m ξ - lpBump m ((2 : ℝ) • ξ)
def lpDelta (j : ℤ) (f : Eu m → ℂ) : Eu m → ℂ :=
  kconv (𝓕⁻ (fun ξ => ((lpPsi ((2 : ℝ) ^ (-j) • ξ) : ℝ) : ℂ))) f
def lpSquare (f : Eu m → ℂ) (x : Eu m) : ℝ≥0∞ := (∑' j : ℤ, ‖lpDelta j f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-! ### Bridges for the harmonic-analysis engines -/

section BridgeHA

lemma lpDelta_eq (j : ℤ) (f : Eu m → ℂ) : lpDelta j f = _root_.VacuumTransport.lpDelta j f := by
  have h : (fun ξ : Eu m => ((lpPsi ((2 : ℝ) ^ (-j) • ξ) : ℝ) : ℂ))
      = dySymbol (fun _ : Eu m => (1 : ℂ)) j := by
    funext ξ
    simp only [dySymbol, lpPsiC, mul_one]
    rfl
  simp only [lpDelta, _root_.VacuumTransport.lpDelta, lpKer, dyKernel, h]
  rfl

lemma lpSquare_eq (f : Eu m → ℂ) (x : Eu m) :
    lpSquare f x = _root_.VacuumTransport.lpSquare f x := by
  simp only [lpSquare, _root_.VacuumTransport.lpSquare, lpDelta_eq]

end BridgeHA

/-- **Riesz–Thorin, Calderón–Zygmund, Mikhlin, Littlewood–Paley and Lemma `sq`** (Section 2.2).
(i) Riesz–Thorin: for an a.e.-linear `T` on simple functions with a.e.-strongly measurable values
on integrable simple `f`, a σ-finite target, `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, bounds
`‖T f‖_{qᵢ} ≤ Mᵢ ‖f‖_{pᵢ}` on integrable simple `f` give `‖T f‖_q ≤ M₀^{1−θ} M₁^θ ‖f‖_p`.
(ii) Calderón–Zygmund: for `m ≥ 1`, `A > 0`, `B ≥ 0`, `1 < p < ∞` there is `C(m, A, B, p)` with
`‖K ∗ f‖_p ≤ C ‖f‖_p` for every integrable kernel with `L²` bound `A` and Hörmander constant `B`.
(iii) Mikhlin: `‖σ(D) f‖_p ≤ C(m, p) A ‖f‖_p` for `σ` in the Mikhlin class with `N = m + 2` and
Schwartz `f`. (iv) Littlewood–Paley: `∫ (S f)^p ≤ C₁ ∫ |f|^p` and
`‖f‖_p ≤ C₂ (∫ (S f)^p)^{1/p}`. (v) Lemma `sq`, translated: for `s > 1`, `L ∈ ℕ`, `B` and a
translation `a`, one `K < ∞` bounds `∫ (Σ_{k ∈ ℤ} |χ(2^{−k}D) f(x + 2^{−k} a)|²)^{s/2} dx` by
`K ∫ |f|^s` for every smooth `χ` supported in `2^{−L} ≤ |ξ| ≤ 2^L` with `‖D^b χ‖ ≤ B` (`b ≤ m + 1`).
(vi) Converse: one `K < ∞` gives `‖Σ_{k ∈ F} g_k‖_s ≤ K ‖(Σ_{k ∈ F} |g_k|²)^{1/2}‖_s` for every
finite `F ⊆ ℤ` and Schwartz `g_k` with Fourier support in `2^{k−3} ≤ |ξ| ≤ 2^{k+3}`. -/
theorem riesz_thorin_calderon_zygmund_mikhlin_littlewood_paley :
    (∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
      [SigmaFinite ν] (T : (SimpleFunc α ℂ) → β → ℂ), IsAELinear T ν →
      (∀ f : SimpleFunc α ℂ, Integrable f μ → AEStronglyMeasurable (T f) ν) →
      ∀ {p₀ p₁ q₀ q₁ : ℝ≥0∞}, 1 ≤ p₀ → 1 ≤ p₁ → 1 ≤ q₀ → 1 ≤ q₁ → ∀ {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ f : SimpleFunc α ℂ, Integrable f μ →
        eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm f p₀ μ) →
      (∀ f : SimpleFunc α ℂ, Integrable f μ →
        eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm f p₁ μ) →
      ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ {p q : ℝ≥0∞},
      p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
      q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
      ∀ f : SimpleFunc α ℂ, Integrable f μ →
        eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {A B p : ℝ}, 0 < A → 0 ≤ B → 1 < p → ∃ C : ℝ, ∀ K : Eu n → ℂ,
      Integrable K volume →
      (∀ h, MemLp h 2 volume →
        eLpNorm (kconv K h) 2 volume ≤ ENNReal.ofReal A * eLpNorm h 2 volume) →
      HormanderCondition K (ENNReal.ofReal B) → ∀ f : Eu n → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (kconv K f) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {p : ℝ}, 1 < p → ∃ C : ℝ, ∀ (σ : Eu n → ℂ) (A : ℝ), 0 < A →
      MikhlinSymbol σ (n + 2) A → ∀ f : 𝓢(Eu n, ℂ),
        eLpNorm (symbolOp σ f) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (C * A) * eLpNorm (⇑f) (ENNReal.ofReal p) volume) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {p : ℝ}, 1 < p → ∃ C₁ C₂ : ℝ, ∀ f : 𝓢(Eu n, ℂ),
      ∫⁻ x, lpSquare f x ^ p ≤ ENNReal.ofReal C₁ * ∫⁻ x, ‖f x‖ₑ ^ p ∧
      eLpNorm (⇑f) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C₂ * (∫⁻ x, lpSquare f x ^ p) ^ (1 / p)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∀ (L : ℕ) (B : ℝ) (a : Eu n), ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ χ : Eu n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ ζ, χ ζ ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ (2 : ℝ) ^ (L : ℤ)) →
      (∀ b ≤ n + 1, ∀ v, ‖iteratedFDeriv ℝ b χ v‖ ≤ B) → ∀ f : 𝓢(Eu n, ℂ),
        ∫⁻ x, (∑' k : ℤ,
          ‖symbolOp (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) f (x + (2 : ℝ) ^ (-k) • a)‖ₑ ^ 2) ^ (s / 2)
          ≤ K * ∫⁻ x, ‖f x‖ₑ ^ s) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ (F : Finset ℤ) (g : ℤ → 𝓢(Eu n, ℂ)),
      (∀ k ∈ F, ∀ ξ, 𝓕 (⇑(g k)) ξ ≠ 0 → (2 : ℝ) ^ (k - 3) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 3)) →
      eLpNorm (fun x => ∑ k ∈ F, g k x) (ENNReal.ofReal s) volume
        ≤ K * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s / 2)) ^ (1 / s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β _ _ μ ν _ T hT _ p₀ p₁ q₀ q₁ hp₀ hp₁ hq₀ hq₁ M₀ M₁ hM₀ hM₁ h₀ h₁ θ hθ p q hp hq f
      hf
    exact riesz_thorin_interpolation (μ := μ) ⟨hT.1, hT.2⟩ hp₀ hp₁ hq₀ hq₁ hM₀ hM₁ h₀ h₁ hθ hp hq
      f hf
  · intro n hn A B p hA hB hp
    exact ⟨czLpConst n A B p, fun K hK hL2 hH f hf =>
      calderon_zygmund_Lp_bound hn hK hA hB hL2 hH hp hf⟩
  · intro n hn p hp
    exact ⟨mikhlinConst n p, fun σ A hA hσ f =>
      mikhlin_multiplier_Lp hn hA ⟨hσ.1, hσ.2.1, hσ.2.2⟩ hp f⟩
  · intro n hn p hp
    have hfin : lpLowerConst n p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    refine ⟨lpSquareConst n 2 (mikhlinSmoothConst n) p, (lpLowerConst n p).toReal, fun f => ?_⟩
    have h := littlewood_paley_square_equiv hn hp f
    simp only [← lpSquare_eq] at h
    rw [ENNReal.ofReal_toReal hfin]
    exact h
  · intro n hn s hs L B a
    refine ⟨sqConst n s L (maj2Const n (n + 1) * ((2 : ℝ) ^ (L : ℤ)) ^ n * B * (1 + ‖a‖) ^ (n + 1)),
      sqConst_ne_top hs L _, fun χ hχs hχc hχL hB f => ?_⟩
    have hχ : IsCS χ := ⟨hχs, hχc⟩
    have h := translated_square_function_Lp hn hχ hχL hB a hs f
    have e : ∀ k : ℤ,
        ⇑(smult (hχ.dil k).toS f) = symbolOp (fun ξ => χ ((2 : ℝ) ^ (-k) • ξ)) ⇑f :=
      fun k => smult_eq_symbolOp _ _
    simp only [e] at h
    exact h
  · intro n hn s hs
    obtain ⟨K, hK, hconv⟩ := converse_square_function_Lp hn hs
    refine ⟨K, hK, fun F g hg => ?_⟩
    have e : ⇑(∑ k ∈ F, g k) = fun x => ∑ k ∈ F, g k x := by
      funext x; simp
    have h := hconv F g hg
    rw [e] at h
    exact h

/-! ## Homogeneous caps, `(M13)` and the diagonal symbol (inputs of Theorem 32) -/

/-- Gnomonic chart `θ_ν(ξ) = ⟨ξ, ν⟩⁻¹ ξ − ν` (used only where `⟨ξ, ν⟩ > 0`), the homogeneous
degree-zero `δ`-cap symbol `χ(ξ) = ρ(δ⁻¹ θ_ν(ξ))` on `⟨ξ, ν⟩ > 0` (and `0` elsewhere), and cap
profiles: `ρ` smooth, supported in `|u| ≤ 32`, with `‖D^k ρ‖ ≤ B` for `k ≤ m + 2`. -/
def capChart (ν ξ : Eu m) : Eu m := (inner ℝ ξ ν)⁻¹ • ξ - ν
def capSym (δ : ℝ) (ν : Eu m) (ρ : Eu m → ℂ) (ξ : Eu m) : ℂ :=
  if 0 < inner ℝ ξ ν then ρ (δ⁻¹ • capChart ν ξ) else 0
def CapProfile (ρ : Eu m → ℂ) (B : ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ Function.support ρ ⊆ Metric.closedBall 0 32 ∧
    ∀ k ≤ m + 2, ∀ u, ‖iteratedFDeriv ℝ k ρ u‖ ≤ B

/-- Fourier-side trilinear form `Λ_σ(f₁, f₂, f₃) = ∫∫ σ(ξ₁, ξ₂) 𝓕f₁(ξ₁) 𝓕f₂(ξ₂) 𝓕f₃(−ξ₁ − ξ₂)`
and the joint frequency `(ξ₁, ξ₂) ∈ ℝ^{2m}`. -/
def triForm (σ : Eu m → Eu m → ℂ) (f₁ f₂ f₃ : Eu m → ℂ) : ℂ :=
  ∫ ξ : Eu m × Eu m, σ ξ.1 ξ.2 * 𝓕 f₁ ξ.1 * 𝓕 f₂ ξ.2 * 𝓕 f₃ (-(ξ.1 + ξ.2))
def jn (ξ₁ ξ₂ : Eu m) : Eu (m + m) := WithLp.toLp 2 (Fin.append (fun i => ξ₁ i) (fun i => ξ₂ i))

/-- **Lemma 18, Proposition 19 `(M13)`, the single-box trilinear bound and Theorem diag**
(Sections 4.2, 6; `m ≥ 1`, `1 < p < ∞`). (i) Lemma 18: one `C₁` gives
`‖χ(D) f‖_p ≤ C₁ B ‖f‖_p` for every homogeneous degree-zero `δ`-cap `χ = capSym δ ν ρ` (all `δ > 0`,
unit `ν`, profiles with bound `B`); and one `C₂` gives, for `δ ≤ 1`, `k ∈ {1, 2}` and smooth `G`
whose derivatives of order `< k` vanish at a point `θ₀` with `|θ₀| ≤ 32δ` and whose derivatives up
to order `m + 2 + k` are bounded by `M`, `‖(G(θ_ν) χ)(D) f‖_p ≤ C₂ M B δ^k ‖f‖_p`. (ii) `(M13)` on
an explicit partition: for `q ≥ 3` there are `C_n, B_p, C` such that for every `δ ∈ (0, ¼]` some
`δ`-separated set `s` of unit vectors with `#s ≤ C_n δ^{−(m−1)}` and profiles bounded by `B_p` give
caps `χ_ν` with `Σ_ν χ_ν = 1` off `0`, values in `[0, 1]`, supports in `|ξ̂ − ν| < 2δ`, at most
`5^m` overlapping, `Σ_ν |χ_ν|² ≤ 1`, and `Σ_ν ‖χ_ν(D)u‖₃³ ≤ C δ^{−(m−1)/(q−2)} ‖u‖₃³` for Schwartz
`u` (every term finite). (iii) Single-box anisotropic bound: one `C` such that for `Φ̃` smooth on
`ℝ^{2m}`, supported in `B(0, 2)`, with `‖D^b Φ̃‖ ≤ B` for `b ≤ 2m + 1`, self-adjoint automorphisms
`L₁, L₂`, centres `c₁, c₂`, a Schwartz `φ = 1` on `B(0, 2)`, a Hölder triple
`p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1` (`p₁, p₂ ≥ 1`) and Schwartz inputs, the form with symbol
`Φ̃(L₁(ξ₁ − c₁), L₂(ξ₂ − c₂))` is at most `C B ‖𝓕⁻¹φ‖₁² ‖f₁‖_{p₁} ‖f₂‖_{p₂} ‖f₃‖_{p₃}`. (iv) For
odd, positively `1`-homogeneous `a₁ ∈ C²(E ∖ 0)`, `σ(e, n) = a₁(e) − Da₁(n)e` vanishes at `e = ±n`
and `|σ(e, n)| ≤ M ‖e ∓ n‖²` for unit `n` and `‖e ∓ n‖ ≤ ½`. -/
theorem caploc_trilinear_M13_cap_sum_and_diagonal_vanishing :
    (∀ n : ℕ, 1 ≤ n → ∀ {p : ℝ}, 1 < p → ∃ C₁ C₂ : ℝ, ∀ {δ : ℝ}, 0 < δ → ∀ {ν : Eu n}, ‖ν‖ = 1 →
      ∀ {ρ : Eu n → ℂ} {B : ℝ}, 0 < B → CapProfile ρ B →
      (∀ f : 𝓢(Eu n, ℂ), eLpNorm (symbolOp (capSym δ ν ρ) f) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (C₁ * B) * eLpNorm (⇑f) (ENNReal.ofReal p) volume) ∧
      ∀ {G : Eu n → ℂ} {k : ℕ} {θ₀ : Eu n} {M : ℝ}, δ ≤ 1 → ContDiff ℝ ∞ G → (k = 1 ∨ k = 2) →
        (∀ j < k, iteratedFDeriv ℝ j G θ₀ = 0) → 0 < M →
        (∀ j ≤ n + 2 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) → ‖θ₀‖ ≤ 32 * δ →
        ∀ f : 𝓢(Eu n, ℂ),
          eLpNorm (symbolOp (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ) f)
              (ENNReal.ofReal p) volume
            ≤ ENNReal.ofReal (C₂ * M * B * δ ^ k) * eLpNorm (⇑f) (ENNReal.ofReal p) volume) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {q : ℝ}, 3 ≤ q → ∃ Cn Bp C : ℝ, 0 < Cn ∧ 0 < Bp ∧ 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ (s : Finset (Eu n)) (ρ : Eu n → Eu n → ℂ),
        (∀ ν ∈ s, ‖ν‖ = 1 ∧ CapProfile (ρ ν) Bp) ∧ (∀ ν ∈ s, ∀ ν' ∈ s, ν ≠ ν' → δ ≤ ‖ν - ν'‖) ∧
        (s.card : ℝ) ≤ Cn * δ ^ (-((n : ℝ) - 1)) ∧
        (∀ ξ : Eu n, ξ ≠ 0 → ∑ ν ∈ s, capSym δ ν (ρ ν) ξ = 1) ∧
        (∀ ν ∈ s, ∀ ξ, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ capSym δ ν (ρ ν) ξ = r) ∧
        (∀ ν ∈ s, ∀ ξ, capSym δ ν (ρ ν) ξ ≠ 0 → ‖‖ξ‖⁻¹ • ξ - ν‖ < 2 * δ) ∧
        (∀ ξ, (s.filter fun ν => capSym δ ν (ρ ν) ξ ≠ 0).card ≤ 5 ^ n) ∧
        (∀ ξ, ∑ ν ∈ s, ‖capSym δ ν (ρ ν) ξ‖ ^ 2 ≤ 1) ∧
        ∀ u : 𝓢(Eu n, ℂ), eLpNorm (⇑u) 3 volume ≠ ⊤ ∧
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
      ∃ M, 0 ≤ M ∧ ∀ n e : E, ‖n‖ = 1 →
        (‖e - n‖ ≤ 1 / 2 → |a₁ e - fderiv ℝ a₁ n e| ≤ M * ‖e - n‖ ^ 2) ∧
        (‖e + n‖ ≤ 1 / 2 → |a₁ e - fderiv ℝ a₁ n e| ≤ M * ‖e + n‖ ^ 2)) := by
  refine ⟨?_, ?_, fun n => ⟨capConst n, capConst_nonneg, ?_⟩, ?_⟩
  · intro n hn p hp
    refine ⟨lemma18Const hn p, lemma18Const hn p * vanConst n,
      fun {δ} hδ {ν} hν {ρ} {B} hB hρ => ?_⟩
    have hρ' : _root_.VacuumTransport.CapProfile ρ B := ⟨hρ.1, hρ.2.1, hρ.2.2⟩
    refine ⟨fun f => lemma18_uniform_cap_multiplier hn hδ hν hB hρ' hp f,
      fun {G} {k} {θ₀} {M} hδ1 hG hk hvan hM hMb hθ f => ?_⟩
    have h := lemma18_vanishing_cap_gain hn hδ hδ1 hν hB hρ' hG hk hvan hM hMb hθ hp f
    rwa [show lemma18Const hn p * (vanConst n * M * B) * δ ^ k
      = lemma18Const hn p * vanConst n * M * B * δ ^ k by ring] at h
  · intro n hn q hq
    obtain ⟨Cn, Bp, hCn, hBp, hpart⟩ := exists_delta_cap_partition hn
    have hCq : 0 ≤ capLqConst hn q * Bp := by
      have := capMikhlin_pos hn; have := truncA_pos (m := n)
      have := mikhlinConst_pos (m := n) (show 1 < q by linarith)
      unfold capLqConst; positivity
    refine ⟨Cn, Bp, Real.sqrt 1 ^ (3 * (1 - capTheta q)) * (capLqConst hn q * Bp) ^ (3 * capTheta q)
      * Cn ^ (1 / (q - 2)), hCn, hBp, by positivity, fun δ hδ0 hδ1 => ?_⟩
    obtain ⟨s, hunit, hsep, hcard, hprof, hsum, hval, hsupp, hover, hsq⟩ := hpart δ hδ0 hδ1
    refine ⟨s, capProf δ s, fun ν hν => ⟨hunit ν hν, ?_⟩, hsep, hcard, hsum, hval, hsupp, hover,
      hsq, fun u => ⟨(SchwartzMap.memLp u 3 volume).eLpNorm_ne_top, ?_⟩⟩
    · have h := hprof ν (hunit ν hν)
      exact ⟨h.smooth, h.support, h.bound⟩
    · have h := prop19_homogeneous_M13 hn s.attach hδ0 (fun γ => (γ : Eu n)) (fun γ => hunit γ γ.2)
        (fun γ => capProf δ s γ) hBp (fun γ => hprof γ (hunit γ γ.2)) hq one_pos
        (fun ξ => by
          rw [Finset.sum_attach s
            (fun ν => ‖_root_.VacuumTransport.capSym δ ν (capProf δ s ν) ξ‖ ^ 2)]
          exact hsq ξ) hCn.le (by rw [Finset.card_attach]; exact hcard) u
      refine ⟨fun ν hν => h.1 ⟨ν, hν⟩, ?_⟩
      have h2 := h.2
      rw [Finset.sum_attach s (fun ν => (eLpNorm (_root_.VacuumTransport.symbolOp
        (_root_.VacuumTransport.capSym δ ν (capProf δ s ν)) u) 3 volume).toReal ^ 3)] at h2
      exact h2.trans_eq (by ring)
  · intro Φt B hΦ hsupp hB L₁ L₂ hL₁ hL₂ c₁ c₂ φ hφ p₁ p₂ p₃ hp h1 h2 f₁ f₂ f₃
    exact caploc_trilinear_bound hΦ hsupp hB hL₁ hL₂ c₁ c₂ φ hφ hp h1 h2 f₁ f₂ f₃
  · intro E _ _ _ a₁ hC2 hhom hodd
    refine ⟨fun n hn => ?_, sigma_collar_quadratic hC2 hhom hodd⟩
    have hd : DifferentiableAt ℝ a₁ n :=
      (hC2.differentiableOn (by norm_num) n hn).differentiableAt (isOpen_ne.mem_nhds hn)
    exact ⟨sigma_diag_eq_zero hd fun t ht => hhom t n ht,
      sigma_antidiag_eq_zero hd (fun t ht => hhom t n ht) hodd⟩

/-! ## Maximal majorants, square functions and the Bony commutator `(M7)` -/

/-- Centred Hardy–Littlewood maximal function `M f(x) = sup_{r > 0} |B(x, r)|⁻¹ ∫_{B(x, r)} ‖f‖`. -/
def hlMax {F : Type*} [NormedAddCommGroup F] (f : Eu m → F) (x : Eu m) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (volume (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ
/-- Majorant convolution `(κ ∗ a)(x) = ∫ κ(x − y) a(y) dy` of nonnegative functions. -/
def convMaj (κ a : Eu m → ℝ≥0∞) (x : Eu m) : ℝ≥0∞ := ∫⁻ y, κ (x - y) * a y

/-- `𝒜₁ f = i a₁(D) f`, the commutator `[𝒜₁, c] v = 𝒜₁(cv) − c 𝒜₁v` of complex functions,
`Re 𝒜₁` on real functions and `[𝒜, c] v = 𝒜(cv) − c 𝒜v` for an operator on real functions. -/
def opA (a₁ : Eu m → ℝ) (f : Eu m → ℂ) : Eu m → ℂ := symbolOp (fun ξ => Complex.I * (a₁ ξ : ℂ)) f
def bcomm (a₁ : Eu m → ℝ) (c v : Eu m → ℂ) : Eu m → ℂ :=
  fun x => opA a₁ (fun y => c y * v y) x - c x * opA a₁ v x
def realA (a₁ : Eu m → ℝ) (f : Eu m → ℝ) (x : Eu m) : ℝ := (opA a₁ (fun y => (f y : ℂ)) x).re
def commut (A : (Eu m → ℝ) → Eu m → ℝ) (c v : Eu m → ℝ) : Eu m → ℝ :=
  fun x => A (fun y => c y * v y) x - c x * A v x

/-! ### Bridges for the commutator -/

section BridgeM7

lemma bcomm_eq {n : ℕ} (a₁ : Eu n → ℝ) (c v : 𝓢(Eu n, ℂ)) : bcomm a₁ ⇑c ⇑v = bc a₁ c v := by
  have h : ⇑(smul2 c v) = fun y => c y * v y := funext (smul2_apply c v)
  funext x
  simp only [bcomm, bc]
  conv_rhs => rw [h]
  rfl

lemma le_ofReal_max_of_ne_top {C : ℝ≥0∞} (hC : C ≠ ⊤) {r : ℝ} (h : C.toReal ≤ r) :
    C ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_toReal hC]; exact ENNReal.ofReal_le_ofReal h

end BridgeM7

/-- **Majorants, Hajłasz, `vec` and the Bony commutator `(M7)`** (Section 2.2, `m ≥ 1` where
stated). (i) Lemma `maj`(1): for `ψ₀ ≥ 0` nonincreasing on `[0, ∞)`,
`∫ ψ₀(|x − y|) ‖f(y)‖ dy ≤ (∫ ψ₀(|z|) dz) M f(x)`. (ii) Hajłasz:
`‖c(x) − c(y)‖ ≤ C(m) |x − y| (M‖Dc‖(x) + M‖Dc‖(y))` for `C¹` Banach-valued `c`. (iii) Lemma `vec`
for radial nonincreasing `Ψ_k = ψ_k(|·|) ≥ 0` with `∫ Ψ_k ≤ B`: for countably many `k` and
`s = 2q > 2`, `∫ (Σ_k (Ψ_k ∗ a_k)²)^q ≤ (B² C(m, q))^q ∫ (Σ_k a_k²)^q`; and for every `1 < s < ∞`,
`∫ (Σ_k (Ψ_k ∗ a_k)²)^{s/2} ≤ K(m, s, B) ∫ (Σ_k a_k²)^{s/2}` uniformly over finite families.
(iv) `(M7)`: for `a₁` smooth off `0` and positively homogeneous of degree one, and `1 < p₁, p₂, p₃`
with `1/p₃ = 1/p₁ + 1/p₂`, one `C` gives `‖[𝒜₁, c] v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}` for all
Schwartz `c, v`, `‖[Re 𝒜₁, c] v‖_{p₃} ≤ C ‖|∂c|‖_{p₁} ‖v‖_{p₂}` for all real `c, v ∈ C_c^∞`, and the
localized form `‖[χ (Re 𝒜₁) χ, c] v‖_{p₃} ≤ B² C ‖|∂c|‖_{p₁} ‖v‖_{p₂}` for real `χ ∈ C_c^∞` with
`|χ| ≤ B`. (v) Witness: in every dimension `≥ 2` the odd, nonlinear degree-one symbol
`a₁(ξ) = ξ₀³/|ξ|²` (for `ξ ≠ 0`) satisfies the hypotheses of (iv) and has Schwartz `c, v` with
`‖[𝒜₁, c] v‖_p > 0` for every `p ≠ 0`. -/
theorem maximal_majorant_hajlasz_vector_square_and_bony_M7 :
    (∀ n : ℕ, 1 ≤ n → ∀ {F : Type} [NormedAddCommGroup F] {ψ₀ : ℝ → ℝ}, AntitoneOn ψ₀ (Set.Ici 0) →
      (∀ s, 0 ≤ s → 0 ≤ ψ₀ s) → ∀ f : Eu n → F, AEStronglyMeasurable f volume → ∀ x : Eu n,
        ∫⁻ y, ENNReal.ofReal (ψ₀ ‖x - y‖) * ‖f y‖ₑ
          ≤ (∫⁻ z : Eu n, ENNReal.ofReal (ψ₀ ‖z‖)) * hlMax f x) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (c : Eu n → F), ContDiff ℝ 1 c → ∀ x y,
        ‖c x - c y‖ₑ
          ≤ ENNReal.ofReal C * ‖x - y‖ₑ * (hlMax (fderiv ℝ c) x + hlMax (fderiv ℝ c) y)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {q : ℝ}, 1 < q → ∃ C : ℝ, ∀ {ι : Type} [Countable ι] (ψ : ι → ℝ → ℝ)
      (a : ι → Eu n → ℝ≥0∞) (B : ℝ≥0∞), (∀ k, AntitoneOn (ψ k) (Set.Ici 0)) →
      (∀ k r, 0 ≤ r → 0 ≤ ψ k r) → (∀ k, Measurable (ψ k)) →
      (∀ k, ∫⁻ z : Eu n, ENNReal.ofReal (ψ k ‖z‖) ≤ B) → (∀ k, Measurable (a k)) →
      ∫⁻ x, (∑' k, convMaj (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ q
        ≤ (B ^ 2 * ENNReal.ofReal C) ^ q * ∫⁻ x, (∑' k, a k x ^ 2) ^ q) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ {s : ℝ}, 1 < s → ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ {ι : Type} [Fintype ι] (ψ : ι → ℝ → ℝ) (a : ι → Eu n → ℝ≥0∞),
      (∀ k, AntitoneOn (ψ k) (Set.Ici 0)) → (∀ k r, 0 ≤ r → 0 ≤ ψ k r) → (∀ k, Measurable (ψ k)) →
      (∀ k, ∫⁻ z : Eu n, ENNReal.ofReal (ψ k ‖z‖) ≤ B) → (∀ k, Measurable (a k)) →
      ∫⁻ x, (∑ k, convMaj (fun z => ENNReal.ofReal (ψ k ‖z‖)) (a k) x ^ 2) ^ (s / 2)
        ≤ K * ∫⁻ x, (∑ k, a k x ^ 2) ^ (s / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a₁ : Eu n → ℝ, ContDiffOn ℝ ∞ a₁ {0}ᶜ →
      (∀ c : ℝ, 0 < c → ∀ ξ, a₁ (c • ξ) = c * a₁ ξ) → ∀ {p₁ p₂ p₃ : ℝ}, 1 < p₁ → 1 < p₂ → 1 < p₃ →
      1 / p₃ = 1 / p₁ + 1 / p₂ → ∃ C : ℝ, 0 ≤ C ∧
        (∀ c v : 𝓢(Eu n, ℂ), eLpNorm (bcomm a₁ c v) (ENNReal.ofReal p₃) volume
          ≤ ENNReal.ofReal C * (∑ α, eLpNorm (fun x => fderiv ℝ (⇑c) x (EuclideanSpace.single α 1))
            (ENNReal.ofReal p₁) volume) * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) ∧
        ∀ {c v : Eu n → ℝ}, ContDiff ℝ ∞ c → HasCompactSupport c → ContDiff ℝ ∞ v →
          HasCompactSupport v →
          eLpNorm (commut (realA a₁) c v) (ENNReal.ofReal p₃) volume ≤ ENNReal.ofReal C
            * eLpNorm (fun x => ‖fderiv ℝ c x‖) (ENNReal.ofReal p₁) volume
            * eLpNorm v (ENNReal.ofReal p₂) volume ∧
          ∀ {χ : Eu n → ℝ} {B : ℝ}, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ x, |χ x| ≤ B) →
            eLpNorm (commut (fun f x => χ x * realA a₁ (fun y => χ y * f y) x) c v)
              (ENNReal.ofReal p₃) volume ≤ ENNReal.ofReal (B ^ 2 * C)
                * eLpNorm (fun x => ‖fderiv ℝ c x‖) (ENNReal.ofReal p₁) volume
                * eLpNorm v (ENNReal.ofReal p₂) volume) ∧
    ∀ n : ℕ, ∃ (a₁ : Eu (n + 2) → ℝ) (c v : 𝓢(Eu (n + 2), ℂ)),
      (∀ ξ, ξ ≠ 0 → a₁ ξ = ξ 0 ^ 3 / ‖ξ‖ ^ 2) ∧ ContDiffOn ℝ ∞ a₁ {0}ᶜ ∧
      (∀ t : ℝ, 0 < t → ∀ ξ, a₁ (t • ξ) = t * a₁ ξ) ∧ (∀ ξ, a₁ (-ξ) = -a₁ ξ) ∧
      (¬ ∃ w : Eu (n + 2), ∀ ξ, a₁ ξ = inner ℝ w ξ) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → 0 < eLpNorm (bcomm a₁ c v) p volume := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun n => ?_⟩
  · intro n hn F _ ψ₀ hψ hnn f hf x
    have : NeZero n := ⟨by omega⟩
    exact lintegral_radial_mul_le_hlMaximal volume hψ hnn hf x
  · intro n
    refine ⟨2 + 3 * (3 / 2) ^ n, fun {F} _ _ _ c hc x y => ?_⟩
    have h := hajlasz_pointwise volume hc x y
    have e : hajlaszConst (Module.finrank ℝ (Eu n)) = ENNReal.ofReal (2 + 3 * (3 / 2) ^ n) := by
      rw [finrank_euclideanSpace_fin, hajlaszConst,
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  · intro n hn q hq
    have : NeZero n := ⟨by omega⟩
    set C := hlMaximalConst (Module.finrank ℝ (Eu n)) (ENNReal.ofReal q.conjExponent)
    have hfin : C ≠ ⊤ := by
      simp only [C, hlMaximalConst, ENNReal.ofReal_ne_top, ite_false]
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    refine ⟨C.toReal, fun {ι} _ ψ a B hψ hnn hψm hB ha => ?_⟩
    rw [ENNReal.ofReal_toReal hfin]
    exact lintegral_sqFun_radial_le volume hψ hnn hψm hB ha hq
  · intro n hn s hs B hB
    have : NeZero n := ⟨by omega⟩
    refine ⟨vecConst (Module.finrank ℝ (Eu n)) s B, vecConst_ne_top hs hB,
      fun {ι} _ ψ a hψ hnn hψm hBk ha => ?_⟩
    exact vector_convolution_all_s volume hψ hnn hψm hB hBk ha hs
  · intro n hn a₁ ha hhom p₁ p₂ p₃ h1 h2 h3 hp
    obtain ⟨C₁, hC₁, hS⟩ := bony_commutator_M7_schwartz hn ha hhom h1 h2 h3 hp
    obtain ⟨C₂, hC₂, hcc⟩ := bony_commutator_M7_cc hn ha hhom h1 h2 h3 hp
    obtain ⟨C₃, hC₃, hloc⟩ := bony_commutator_M7_localized hn ha hhom h1 h2 h3 hp
    set C := max (max C₁.toReal C₂.toReal) C₃.toReal with hC
    have hC0 : 0 ≤ C := le_max_of_le_right ENNReal.toReal_nonneg
    have k1 : C₁ ≤ ENNReal.ofReal C :=
      le_ofReal_max_of_ne_top hC₁ (le_max_of_le_left (le_max_left _ _))
    have k2 : C₂ ≤ ENNReal.ofReal C :=
      le_ofReal_max_of_ne_top hC₂ (le_max_of_le_left (le_max_right _ _))
    have k3 : C₃ ≤ ENNReal.ofReal C := le_ofReal_max_of_ne_top hC₃ (le_max_right _ _)
    refine ⟨C, hC0, fun c v => ?_, fun {c v} hc hcs hv hvs => ⟨?_, fun {χ B} hχ hχs hB => ?_⟩⟩
    · rw [bcomm_eq]
      have h : eLpNorm (bc a₁ c v) (ENNReal.ofReal p₃) volume ≤ C₁
          * (∑ α, eLpNorm (fun x => fderiv ℝ (⇑c) x (EuclideanSpace.single α 1))
            (ENNReal.ofReal p₁) volume) * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := hS c v
      exact h.trans (by gcongr)
    · have h : eLpNorm (commut (realA a₁) c v) (ENNReal.ofReal p₃) volume ≤ C₂
          * eLpNorm (fun x => ‖fderiv ℝ c x‖) (ENNReal.ofReal p₁) volume
          * eLpNorm v (ENNReal.ofReal p₂) volume := hcc c ⟨hc, hcs⟩ v ⟨hv, hvs⟩
      exact h.trans (by gcongr)
    · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      set B' : NNReal := ⟨B, hB0⟩ with hB'
      have hχB : ∀ x, ‖χ x‖₊ ≤ B' := fun x =>
        NNReal.coe_le_coe.1 (by rw [coe_nnNorm, Real.norm_eq_abs]; exact hB x)
      have h : eLpNorm (commut (fun f x => χ x * realA a₁ (fun y => χ y * f y) x) c v)
          (ENNReal.ofReal p₃) volume ≤ (B' : ℝ≥0∞) * (B' : ℝ≥0∞) * C₃
            * eLpNorm (fun x => ‖fderiv ℝ c x‖) (ENNReal.ofReal p₁) volume
            * eLpNorm v (ENNReal.ofReal p₂) volume :=
        hloc ⟨hχ, hχs⟩ hχB c ⟨hc, hcs⟩ v ⟨hv, hvs⟩
      refine h.trans ?_
      have hBB : ENNReal.ofReal (B ^ 2 * C) = (B' : ℝ≥0∞) * (B' : ℝ≥0∞) * ENNReal.ofReal C := by
        rw [ENNReal.ofReal_mul (sq_nonneg B), sq, ENNReal.ofReal_mul hB0,
          ENNReal.ofReal_eq_coe_nnreal hB0]
        rfl
      rw [hBB]
      gcongr
  · have hm : 1 ≤ n + 2 := by omega
    obtain ⟨a₁, c, v, hform, hsm, hhom, hodd, hpos⟩ :=
      bony_m7_nonlinear_odd_witness (m := n + 2) hm
    have h0 : (⟨0, hm⟩ : Fin (n + 2)) = 0 := rfl
    refine ⟨a₁, c, v, fun ξ _ => by rw [hform ξ, h0], hsm, hhom, hodd, ?_, fun p hp => ?_⟩
    · rintro ⟨w, hw⟩
      exact cubicSym_not_linear (m := n + 2) (by omega) ⟨w, fun ξ => by
        rw [← hw ξ, hform ξ]; rfl⟩
    · rw [bcomm_eq]; exact hpos p hp

/-! ## Microlocal defect measures -/

/-- `L²(ℝ^m; ℂ)`, multiplication by `g` (zero unless `g ∈ L^∞`) and the pairing `⟨x, ψ σ(D) y⟩`
(`σ(D) = 𝓕⁻¹ σ(ξ/|ξ|) 𝓕` with the `L²` Fourier transform). -/
abbrev L2 (m : ℕ) := ↥(Lp ℂ 2 (volume : Measure (Eu m)))
open Classical in
def mulL (g : Eu m → ℂ) (f : L2 m) : L2 m :=
  if hg : MemLp g ⊤ volume then (hg.toLp g : Lp ℂ ⊤ (volume : Measure (Eu m))) • f else 0
def sf (x y : L2 m) (ψ σ : Eu m → ℂ) : ℂ :=
  inner ℂ x (mulL ψ ((Lp.fourierTransformₗᵢ (Eu m) ℂ).symm
    (mulL (homExt σ) (Lp.fourierTransformₗᵢ (Eu m) ℂ y))))
/-- Bounded and weakly convergent to `0` in `L²`. -/
def WeaklyNull (u : ℕ → L2 m) : Prop :=
  (∃ C, ∀ k, ‖u k‖ ≤ C) ∧ ∀ v : L2 m, Tendsto (fun k => inner ℂ v (u k)) atTop (𝓝 0)

/-- Complex matrix `β(E_P, E_Q)` of a bilinear form on arrays, its symmetrized version
`β(Π E_P, Π E_Q)` with `Π U = ½(U + Uᵀ)` (the matrix of `β` on symmetric arrays), and the transverse
screen pairing `⟨U°_T, W°_T⟩_b`. -/
def coefMat (β : Mat m → Mat m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  Matrix.of fun P Q => (β (Matrix.single P.1 P.2 1) (Matrix.single Q.1 Q.2 1) : ℂ)
def symCoefMat (β : Mat m → Mat m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  coefMat fun U W => β ((1 / 2 : ℝ) • (U + Uᵀ)) ((1 / 2 : ℝ) • (W + Wᵀ))
def screen [NeZero m] (L : Mat m) (T ξ : Cov m) (U W : Mat m) : ℝ :=
  ipb (binv L) (Ucirc T ξ U) (Ucirc T ξ W)

/-- The pure-gauge Minkowski density `D = vec(U) vec(U)^*` with `U = e₁ ⊙ e₂` (`m = 4`). -/
def gaugeVec : Fin 4 × Fin 4 → ℂ :=
  fun P => (sym (Pi.single 1 1 : Cov 4) (Pi.single 2 1) P.1 P.2 : ℂ)
def gaugeD : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := vecMulVec gaugeVec (star gaugeVec)

/-- The null covector `ξ₀ = e₀ + e₁` of Minkowski `ℝ⁴` and its direction `ω₀ = ξ₀/|ξ₀|`. -/
def ξ₀ : Eu 4 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
def ω₀ : Eu 4 := ‖ξ₀‖⁻¹ • ξ₀

/-! ### Bridges for the microlocal statements -/

section BridgeMicro

lemma mulL_eq (g : Eu m → ℂ) (f : L2 m) : mulL g f = Microlocal.mulOp g f := by
  unfold mulL Microlocal.mulOp
  split_ifs <;> rfl

lemma sf_eq (x y : L2 m) (ψ σ : Eu m → ℂ) : sf x y ψ σ = Microlocal.sf x y ψ σ := by
  simp only [sf, Microlocal.sf, Microlocal.fmult_apply, mulL_eq]
  rfl

lemma ETT_apply (P : Fin 4 × Fin 4) : ETT P.1 P.2 = Microlocal.ettE P := by
  obtain ⟨a, c⟩ := P
  fin_cases a <;> fin_cases c <;> simp [ETT, Microlocal.ettE]

lemma inner_ξ₀ (x : Eu 4) : inner ℝ x Microlocal.xi0 = x 0 + x 1 := by
  simp [Microlocal.xi0, inner_add_right, EuclideanSpace.inner_single_right]

lemma bdd_of_compact {ψ : Eu m → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Microlocal.Bdd ψ :=
  ⟨hψ.aestronglyMeasurable, hψ.bounded_above_of_compact_support hψc⟩

/-- The frame `L = 1` gives the library's Minkowski metric. -/
lemma ofFrame_one : LorentzMetric.ofFrame (1 : Mat 4) (by simp) = minkowskiMetric := by
  unfold LorentzMetric.ofFrame minkowskiMetric
  congr 1 <;> simp

lemma bmet_one : bmet (1 : Mat 4) = (minkowskiMetric : LorentzMetric 4).mat := by
  simp only [bmet, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

end BridgeMicro

/-- **Gérard's theorem, gauge-free traces and an oscillatory plane-wave defect** (Section 2).
(i) Gérard: every finite family of weakly null sequences in `L²(ℝ^m)` has a subsequence `φ`, a
finite measure `τ` on `ℝ^m × 𝕊^{m−1}` and a measurable integrable density `D`, positive semidefinite
`τ`-a.e., with `⟨u_α, ψ σ(D) u_β⟩ → ∫ ψ σ D_{αβ} dτ` along `φ` for continuous compactly supported
`ψ` and continuous `σ`; if the sequences are real-valued, then
`∫ ψ σ(−ω) D_{αβ} dτ = ∫ ψ σ(ω) D̄_{αβ} dτ`.
(ii) Traces (`m ≠ 2`, `ξ ≠ 0`, timelike `T`, symmetric `H`), for Hermitian `D` on array indices with
symmetric range: `symCoefMat(P_b(ξ)) D = 0` (`P_b(ξ)` on the symmetrized units `ΠE_P`) holds iff
the real and imaginary arrays of every column of `D` lie in `ker P_b(ξ)`; under it
`tr((ζ·∂_ξP_b) D) = −½ (2 b⁻¹(ξ, ζ)) j_b tr(S_T D)`
and `tr(d_bP_b[H] D) = −½ (−H(ξ♯, ξ♯)) j_b tr(S_T D)` if `q_b(ξ) = 0`, both `0` otherwise, and
`tr(S_T D) ≥ 0` for `D ⪰ 0` on the cone (all traces in symmetrized units). (iii) Regression: at
Minkowski in `m = 4`, the pure-gauge `D = vec(e₁ ⊙ e₂) vec(e₁ ⊙ e₂)^*` at `ξ = e₁` satisfies the
symmetrized condition with zero physical trace `tr((ηξ·∂_ξP_η) D)`, while the ordered-unit
condition `coefMat(P_η(ξ)) D = 0` fails. (iv) Oscillatory plane-wave sequence on Minkowski `ℝ⁴`:
for every Schwartz envelope `χ` (not necessarily compactly supported; `h_k` has compact support
only when `χ` does), the localized oscillatory carriers
`h_k^P = (k + 1)⁻¹ (E_TT)_P cos((k + 1)(x⁰ + x¹)) χ` with transverse-traceless null polarization
`E_TT` exist as Schwartz functions, `h_k → 0` in `L²`, `∂_α h_k ⇀ 0`, and the defect limit is
`⟨∂_β h_k^P, ψ σ(D) ∂_α h_k^Q⟩ → (E_TT)_P (E_TT)_Q ξ₀_α ξ₀_β/4 (σ(ω₀) + σ(−ω₀)) ∫ ψ |χ|²`; no field
equation is asserted for `h_k`. -/
theorem gerard_defect_measure_gauge_free_traces_and_plane_wave [NeZero m] :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → ℕ → L2 m), (∀ α, WeaklyNull (u α)) →
      ∃ (φ : ℕ → ℕ) (τ : Measure (Eu m × Metric.sphere (0 : Eu m) 1))
        (D : Eu m × Metric.sphere (0 : Eu m) 1 → Matrix ι ι ℂ),
        StrictMono φ ∧ IsFiniteMeasure τ ∧ (∀ α β, Measurable fun z => D z α β) ∧
        (∀ α β, Integrable (fun z => D z α β) τ) ∧ (∀ᵐ z ∂τ, (D z).PosSemidef) ∧
        (∀ (α β : ι) (ψ σ : Eu m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
          Tendsto (fun k => sf (u α (φ k)) (u β (φ k)) ψ σ) atTop
            (𝓝 (∫ z, ψ z.1 * σ z.2 * D z α β ∂τ))) ∧
        ((∀ α k, ∀ᵐ x ∂(volume : Measure (Eu m)), ((u α k : Eu m → ℂ) x).im = 0) →
          ∀ (α β : ι) (ψ σ : Eu m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
            ∫ z, ψ z.1 * σ (-(z.2 : Eu m)) * D z α β ∂τ
              = ∫ z, ψ z.1 * σ z.2 * starRingEnd ℂ (D z α β) ∂τ)) ∧
    ((m : ℝ) ≠ 2 → ∀ {L : Mat m}, L.det ≠ 0 → ∀ {ξ T : Cov m} (ζ : Cov m) {H : Mat m}, ξ ≠ 0 →
      T ⬝ᵥ (bmet L *ᵥ T) < 0 → H.IsSymm → ∀ D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ,
      D.IsHermitian → (∀ y a c, (D *ᵥ y) (a, c) = (D *ᵥ y) (c, a)) →
      (symCoefMat (Pform (binv L) |L.det| ξ) * D = 0 ↔ ∀ j,
        Pop (binv L) |L.det| ξ (Matrix.of fun a c => (D (a, c) j).re) = 0 ∧
        Pop (binv L) |L.det| ξ (Matrix.of fun a c => (D (a, c) j).im) = 0) ∧
      (symCoefMat (Pform (binv L) |L.det| ξ) * D = 0 →
        (symCoefMat (dP (binv L) |L.det| ξ ζ) * D).trace = (if qb (binv L) ξ = 0 then
          ((-(1 / 2) * (2 * bdot (binv L) ξ ζ) * |L.det| : ℝ) : ℂ)
            * (symCoefMat (screen L T ξ) * D).trace else 0) ∧
        (symCoefMat (fun U W => dB L H ξ U ξ W) * D).trace = (if qb (binv L) ξ = 0 then
          ((-(1 / 2) * (-bdot (binv L) (contr (binv L) H ξ) ξ) * |L.det| : ℝ) : ℂ)
            * (symCoefMat (screen L T ξ) * D).trace else 0) ∧
        (D.PosSemidef → qb (binv L) ξ = 0 →
          ∃ r : ℝ, 0 ≤ r ∧ (symCoefMat (screen L T ξ) * D).trace = r))) ∧
    (gaugeD.PosSemidef ∧ (∀ y a c, (gaugeD *ᵥ y) (a, c) = (gaugeD *ᵥ y) (c, a)) ∧
      Pop (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)
        (sym (Pi.single 1 1) (Pi.single 2 1)) = 0 ∧
      symCoefMat (Pform (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)) * gaugeD = 0 ∧
      (symCoefMat (dP (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)
        (bmet (1 : Mat 4) *ᵥ Pi.single 1 1)) * gaugeD).trace = 0 ∧
      coefMat (Pform (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)) * gaugeD ≠ 0) ∧
    ∀ χ : 𝓢(Eu 4, ℂ),
      (∃ h : ℕ → Fin 4 × Fin 4 → 𝓢(Eu 4, ℂ), ∀ k P x,
        h k P x = ((((k : ℝ) + 1)⁻¹ * ETT P.1 P.2 * Real.cos (((k : ℝ) + 1) * (x 0 + x 1)) : ℝ) : ℂ)
          * χ x) ∧
      ∀ h : ℕ → Fin 4 × Fin 4 → 𝓢(Eu 4, ℂ), (∀ k P x,
        h k P x = ((((k : ℝ) + 1)⁻¹ * ETT P.1 P.2 * Real.cos (((k : ℝ) + 1) * (x 0 + x 1)) : ℝ) : ℂ)
          * χ x) →
      (∀ P, Tendsto (fun k => ‖(h k P).toLp 2 volume‖) atTop (𝓝 0)) ∧
      (∀ P (α : Fin 4),
        WeaklyNull fun k => (∂_{EuclideanSpace.single α (1 : ℝ)} (h k P)).toLp 2 volume) ∧
      ∀ (P Q : Fin 4 × Fin 4) (α β : Fin 4) (ψ σ : Eu 4 → ℂ), Continuous ψ → HasCompactSupport ψ →
        Continuous σ → Tendsto (fun k =>
          sf ((∂_{EuclideanSpace.single β (1 : ℝ)} (h k P)).toLp 2 volume)
            ((∂_{EuclideanSpace.single α (1 : ℝ)} (h k Q)).toLp 2 volume) ψ σ) atTop
          (𝓝 (((ETT P.1 P.2 * ETT Q.1 Q.2 * (ξ₀ α * ξ₀ β) / 4 : ℝ) : ℂ) * (σ ω₀ + σ (-ω₀))
            * ∫ x, ψ x * ((‖χ x‖ ^ 2 : ℝ) : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ _ u hu
    obtain ⟨D⟩ := Microlocal.exists_matrixDefect (m := m) (u := u) hu
    refine ⟨D.φ, D.τ, D.D, D.mono, D.finite, D.meas, D.integrable, D.psd,
      fun α β ψ σ hψ hψc hσ => ?_, fun hreal α β ψ σ hψ hψc hσ =>
        Microlocal.matrixDefect_antipodal_conj D hreal α β hψ hψc hσ⟩
    simp only [sf_eq]
    exact D.lim α β ψ σ hψ hψc hσ
  · intro hm L hL ξ T ζ H hξ hT hH D hD hsym
    set b := LorentzMetric.ofFrame L hL
    refine ⟨Microlocal.symCoefMat_Pform_mul_eq_zero_iff b ξ
      (Microlocal.isSymVec_col_of_range hsym), fun hP => ?_⟩
    have eP : dP (binv L) |L.det| ξ ζ = dP_g b ξ ζ :=
      funext fun U => funext fun W => dP_eq hL ξ ζ U W
    have eB : (fun U W => dB L H ξ U ξ W) = dMetricP_g b H ξ :=
      funext fun U => funext fun W => dB_diag hL hH ξ U W
    rw [eP, eB]
    exact ⟨Microlocal.trace_dP_sym b hm hξ ζ hT hD hsym hP,
      Microlocal.trace_dMetricP_sym b hm (isSymmM_of hH) hξ hT hD hsym hP,
      fun hDp hq => Microlocal.screen_trace_nonneg_sym b hm hξ hq hT hDp hsym hP⟩
  · have h1 : (1 : Mat 4).det ≠ 0 := by simp
    obtain ⟨-, hPSD, hsymr, hPop, hPsym, -, -, htr, -, hne⟩ :=
      Microlocal.pure_gauge_regression_Minkowski
    have eF : Pform (binv (1 : Mat 4)) |(1 : Mat 4).det|
        = Pform_g (minkowskiMetric : LorentzMetric 4) := by
      rw [← ofFrame_one]; rfl
    have eO : Pop (binv (1 : Mat 4)) |(1 : Mat 4).det|
        = Pop_g (minkowskiMetric : LorentzMetric 4) := by
      rw [← ofFrame_one]; rfl
    have eD : dP (binv (1 : Mat 4)) |(1 : Mat 4).det| (Pi.single 1 1)
        (bmet (1 : Mat 4) *ᵥ Pi.single 1 1) = dP_g (minkowskiMetric : LorentzMetric 4)
          Microlocal.rgXi ((minkowskiMetric : LorentzMetric 4).mat *ᵥ Microlocal.rgXi) := by
      funext U W
      rw [dP_eq h1, ofFrame_one, bmet_one]
      rfl
    refine ⟨hPSD, hsymr, ?_, ?_, ?_, ?_⟩
    · rw [eO]; exact hPop
    · rw [eF]; exact hPsym
    · rw [eD]; exact htr
    · rw [eF]; exact hne
  · intro χ
    have hval : ∀ k P x, Microlocal.pwH χ k P x
        = ((((k : ℝ) + 1)⁻¹ * ETT P.1 P.2 * Real.cos (((k : ℝ) + 1) * (x 0 + x 1)) : ℝ) : ℂ)
          * χ x := fun k P x => by
      rw [Microlocal.pwH, Microlocal.planeWave_apply, inner_ξ₀, ETT_apply]
    refine ⟨⟨Microlocal.pwH χ, hval⟩, fun h hh => ?_⟩
    have e : h = Microlocal.pwH χ := by
      funext k P; ext x; rw [hh, hval]
    subst e
    refine ⟨fun P => (Microlocal.planeWaveData χ).h_L2 P, fun P α =>
      ⟨(Microlocal.planeWaveData χ).dh_bdd P α, fun v => Microlocal.tendsto_inner_dS_pwH χ v P α⟩,
      fun P Q α β ψ σ hψ hψc hσ => ?_⟩
    simp only [sf_eq, ETT_apply]
    exact Microlocal.tendsto_sf_dS_planeWave hσ (bdd_of_compact hψ hψc) χ Microlocal.xi0_ne_zero
      Microlocal.ettE P Q α β

/-! ## The Einstein–Hilbert density -/

/-- Derivative arrays `X_α = ∂_α g`, Christoffel symbols of an array, the bilinear `ΓΓ` form, the
density `Q(X) = j G^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd})` and rank-one arrays `X_α = ξ_α U`. -/
abbrev Arr (m : ℕ) := Fin m → Mat m
def ChrA (G : Mat m) (X : Arr m) (c a d : Fin m) : ℝ :=
  ∑ e, G c e * (X a e d + X d e a - X e a d) / 2
def Q2 (G : Mat m) (X Y : Arr m) : ℝ :=
  ∑ a, ∑ b, G a b * ((∑ c, ∑ d, ChrA G X c a d * ChrA G Y d b c)
    - ∑ c, ChrA G X c a b * ∑ d, ChrA G Y d c d)
def Qdens (G : Mat m) (j : ℝ) (X : Arr m) : ℝ := j * Q2 G X X
def rankOne (ξ : Cov m) (U : Mat m) : Arr m := fun α => ξ α • U

/-- Coordinate calculus for a metric field `g`: `∂_i F`, `∂g`, Christoffel symbols, the Ricci tensor
`R_{bc} = ∂_aΓ^a_{bc} − ∂_cΓ^a_{ab} + Γ^a_{ad}Γ^d_{bc} − Γ^a_{cd}Γ^d_{ab}`, the density
`√|det g| g^{bc}R_{bc}`, and `∂_a(√|det g| W^a)` with `W^a = g^{bc}Γ^a_{bc} − g^{ab}Γ^c_{bc}`. -/
def pdv (i : Fin m) (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (x + t • Pi.single i 1)) 0
def dgF (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) : Arr m :=
  fun c => Matrix.of fun a b => pdv c (fun y => g y a b) x
def ChrF (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) (a b c : Fin m) : ℝ :=
  ChrA (g x)⁻¹ (dgF g x) a b c
def RicF (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) (b c : Fin m) : ℝ :=
  ∑ a, pdv a (fun y => ChrF g y a b c) x - ∑ a, pdv c (fun y => ChrF g y a a b) x
    + ∑ a, ∑ d, ChrF g x a a d * ChrF g x d b c - ∑ a, ∑ d, ChrF g x a c d * ChrF g x d a b
def scalDens (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) : ℝ :=
  Real.sqrt |(g x).det| * ∑ b, ∑ c, (g x)⁻¹ b c * RicF g x b c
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

/-- The coordinate Euler–Lagrange expression of `½ C(g)(∂g, ∂g)` in the component `g_{cd}`,
`½ d_gC[E_{cd}](∂g, ∂g) − ∂_α C(g)(E^α_{cd}, ∂g)`, and the contravariant Einstein tensor
`G^{ab} = g^{ac}(R_{cd} − ½ g^{ef}R_{ef} g_{cd}) g^{db}`. -/
def coordEL (g : (Fin m → ℝ) → Mat m) (c d : Fin m) (x : Fin m → ℝ) : ℝ :=
  dC (g x) (Matrix.single c d 1) (dgF g x) (dgF g x) / 2
    - ∑ α, pdv α (fun y => Cform (g y) (Pi.single α (Matrix.single c d 1)) (dgF g y)) x
def einUp (g : (Fin m → ℝ) → Mat m) (x : Fin m → ℝ) (a b : Fin m) : ℝ :=
  ∑ c, ∑ d, (g x)⁻¹ a c
    * (RicF g x c d - (∑ e, ∑ f, (g x)⁻¹ e f * RicF g x e f) * g x c d / 2) * (g x)⁻¹ d b

/-- **The Einstein–Hilbert density: Palatini, Lemma 2, expansion, cubic vertex and the coordinate
Euler–Lagrange identity** (Section 2). (i) Palatini: for a metric field with `C²` symmetric entries,
at every `x` with `det g(x) ≠ 0`, `√|det g| g^{bc} R_{bc} = Q(∂g) + ∂_a(√|det g| W^a)`. (ii) Lemma 2
(`det L ≠ 0`, symmetric `U, W`): `Q_b(ξ ⊗ U) = ½ P_b(ξ)(U, U)` and
`Q_b(ξ ⊗ U + ζ ⊗ W) − Q_b(ξ ⊗ U) − Q_b(ζ ⊗ W) = B_b(ξ, U; ζ, W)`. (iii) `dC` is a genuine
derivative: for `det A ≠ 0`, `t ↦ C(A + tH)(X, Y)` has derivative `d_AC[H](X, Y)` at `0`.
(iv) Non-constant background (`det A ≠ 0`): there is `K` with, for `H` near `0`, every direction
`V` and all arrays `X₀, Y, Z`, the third-order remainder
`|𝔉(A + H, X₀ + Y; V, Z) − 𝔉(A, X₀; V, Z) − [d_AC[V](X₀, Y) + C(A)(Y, Z) + d_AC[H](X₀, Z)] − ½ 𝒱_A|`
at most `K(|V|₁ ‖H‖(|X₀| + |Y|)² + ‖H‖²(|X₀| + |Y|)|Z|)`, where
`𝒱_A = d_AC[H](Y, Z) + d_AC[H](Z, Y) + d_AC[V](Y, Y)` is the cubic vertex. (v) On rank-one
arrays at `b`, `Σ_cyc d_bC[U₁](ξ₂ ⊗ U₂, ξ₃ ⊗ U₃) = −V̂_b(ξ; U)` for symmetric `U₁, U₂, U₃`.
(vi) Coordinate vacuum Euler–Lagrange identity (symmetrized; the ordered component alone is not
`−√|det g| G^{cd}` off the diagonal): for a `C²` field of symmetric matrices with `det g(x) ≠ 0`,
`EL_{cd} + EL_{dc} = −√|det g| (G^{cd} + G^{dc})` at `x`. -/
theorem einstein_hilbert_palatini_expansion_and_cubic_vertex [NeZero m] :
    (∀ g : (Fin m → ℝ) → Mat m, (∀ a b, ContDiff ℝ 2 fun y => g y a b) → (∀ y, (g y).IsSymm) →
      ∀ x, (g x).det ≠ 0 →
        scalDens g x = Qdens (g x)⁻¹ (Real.sqrt |(g x).det|) (dgF g x) + divW g x) ∧
    (∀ {L : Mat m}, L.det ≠ 0 → ∀ (ξ ζ : Cov m) {U W : Mat m}, U.IsSymm → W.IsSymm →
      Qdens (binv L) |L.det| (rankOne ξ U) = Pform (binv L) |L.det| ξ U U / 2 ∧
      Qdens (binv L) |L.det| (rankOne ξ U + rankOne ζ W) - Qdens (binv L) |L.det| (rankOne ξ U)
        - Qdens (binv L) |L.det| (rankOne ζ W) = Bform (binv L) |L.det| ξ U ζ W) ∧
    (∀ {A : Mat m}, A.det ≠ 0 → ∀ (H : Mat m) (X Y : Arr m),
      HasDerivAt (fun t : ℝ => Cform (A + t • H) X Y) (dC A H X Y) 0) ∧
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
      ∀ x, (g x).det ≠ 0 → ∀ c d : Fin m,
        coordEL g c d x + coordEL g d c x
          = -(Real.sqrt |(g x).det| * (einUp g x c d + einUp g x d c)) := by
  refine ⟨?_, ?_,
    fun hA H X Y => (hasDerivAt_Cform_line hA H X Y).differentiableAt.hasDerivAt, ?_, ?_, ?_⟩
  · intro g hC2 hsym x hx
    exact einsteinHilbert_palatini (g := g) hC2 (fun y => isSymmM_of (hsym y)) hx
  · intro L hL ξ ζ U W hU hW
    set b := LorentzMetric.ofFrame L hL
    refine ⟨?_, Qdens_rankOne_crossI b.inv_symM b.jb ξ ζ (isSymmM_of hU) (isSymmM_of hW)⟩
    have e : Qdens (binv L) |L.det| (rankOne ξ U)
        = _root_.VacuumTransport.Qdens b.inv b.jb (_root_.VacuumTransport.rankOne ξ U) := rfl
    rw [e, Qdens_rankOne]
    exact (gammaGamma_polarization_g b ξ).1 U (isSymmM_of hU)
  · intro A hA
    obtain ⟨K, hK0, hK⟩ := Microlocal.firstVar_remainder_uniform_V hA
    refine ⟨K, hK0, ?_⟩
    have hcont : Continuous fun M : Fin m → Fin m → ℝ => (A + Matrix.of M).det := by
      have : (fun M : Fin m → Fin m → ℝ => (A + Matrix.of M).det)
          = fun M => detArr (fun a c => A a c + M a c) := rfl
      rw [this]
      exact differentiable_detArr.continuous.comp (by fun_prop)
    have hdet : ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), (A + Matrix.of M).det ≠ 0 := by
      have h0 : (A + Matrix.of (0 : Fin m → Fin m → ℝ)).det ≠ 0 := by simpa using hA
      exact hcont.continuousAt.eventually_ne h0
    filter_upwards [hK, hdet] with M h1 h2 V X₀ Y Z
    have e1 : ∀ H X Y, dC A H X Y = dCform A H X Y := fun H X Y =>
      (hasDerivAt_Cform_line hA H X Y).deriv
    have e2 : ∀ X Y, dC (A + Matrix.of M) V X Y = dCform (A + Matrix.of M) V X Y := fun X Y =>
      (hasDerivAt_Cform_line h2 V X Y).deriv
    have hexp := firstVar_background_expand A (Matrix.of M) X₀ Y V Z
    simp only [firstVarBg] at hexp
    have key : firstVar (A + Matrix.of M) (X₀ + Y) V Z - firstVar A X₀ V Z
        - (dC A V X₀ Y + Cform A Y Z + dC A (Matrix.of M) X₀ Z)
        - (dC A (Matrix.of M) Y Z + dC A (Matrix.of M) Z Y + dC A V Y Y) / 2
        = dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y) / 2 + cRem A (Matrix.of M) (X₀ + Y) Z := by
      have e3 : ∀ (B : Mat m) (X Y : Arr m), Cform B X Y = _root_.VacuumTransport.Cform B X Y :=
        fun _ _ _ => rfl
      simp only [firstVar, e1, e2, e3]
      rw [hexp, dCform_comm A (Matrix.of M) Z Y]
      ring
    rw [key]
    exact h1 V X₀ Y Z
  · intro L hL ξ₁ ξ₂ ξ₃ U₁ U₂ U₃ h₁ h₂ h₃
    set b := LorentzMetric.ofFrame L hL
    have hdet : (bmet L).det ≠ 0 := b.det_mat_neg.ne
    have e : ∀ H X Y, dC (bmet L) H X Y = dCform (bmet L) H X Y := fun H X Y =>
      (hasDerivAt_Cform_line hdet H X Y).deriv
    simp only [e, Vhat, dB_eq hL h₁, dB_eq hL h₂, dB_eq hL h₃]
    have h := Vcyc_rankOne b ξ₁ ξ₂ ξ₃ (isSymmM_of h₁) (isSymmM_of h₂) (isSymmM_of h₃)
    simp only [Vcyc, Vhat_g, VhatI] at h
    exact h
  · intro g hC2 hsym x hx c d
    have h := Microlocal.coordEL_symm_eq_neg_einstein (g := g) hC2 (fun y => isSymmM_of (hsym y))
      hx c d
    have eC : ∀ (H : Mat m) (X Y : Arr m), dC (g x) H X Y = dCform (g x) H X Y := fun H X Y =>
      (hasDerivAt_Cform_line hx H X Y).deriv
    have e : ∀ c d, coordEL g c d x = Microlocal.coordEL g (c, d) x := fun c d => by
      rw [coordEL, eC]; rfl
    rw [e, e]
    exact h

end VacuumTransport.Challenge
end
