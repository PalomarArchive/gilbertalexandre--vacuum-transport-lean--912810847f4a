module

public import Mathlib

/-!
# VacuumTransport: advertised statements

Trusted statement surface of `VacuumTransport`, formalizing the finite-dimensional symbol/ideal
algebra and four-parameter limit order of *Vacuum transport without a prescribed wavelength*
(<https://doi.org/10.5281/zenodo.25190471>). Imports only Mathlib.

Everything is stated for the flat Minkowski metric `b = b⁻¹ = diag(-1, +1, …, +1)` (`j_b = 1`) on
`ℝ^m`, with covectors `Fin m → ℝ` and two-tensors `Matrix (Fin m) (Fin m) ℝ`. Every definition
repeats `VacuumTransport.Defs` verbatim (plus Mathlib-only `Spec` helpers for the covariance ideal
and flat-band estimates) and is checked against `Solution.lean` by `lake comparator`. Harmonic
analysis, Gérard's defect-measure theorem, and H-measure transport remain in the paper; the final
limit theorems take the paper's band bounds as explicit hypotheses and prove `Cubic_i → 0`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport

/-! ## Minkowski contractions and the Hessian symbol (`ActionHessian`) -/
section ActionHessian
open Finset

/-- Covectors and (not necessarily symmetric) covariant two-tensors on `ℝ^m`. -/
abbrev Cov (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m : ℕ} [NeZero m]

/-- Symmetry, Minkowski signature `(-+⋯+)`, metric pairings, trace, and Frobenius inner product. -/
def IsSymmM (U : Mat m) : Prop := ∀ a c, U a c = U c a
def η (i : Fin m) : ℝ := if i = 0 then -1 else 1
def bdot (x y : Cov m) : ℝ := ∑ a, η a * x a * y a
def qb (x : Cov m) : ℝ := bdot x x
def contr (U : Mat m) (x : Cov m) : Cov m := fun c => ∑ a, η a * x a * U a c
def trb (U : Mat m) : ℝ := ∑ a, η a * U a a
def ipb (U W : Mat m) : ℝ := ∑ a, ∑ c, η a * η c * U a c * W a c
def sym (x y : Cov m) : Mat m := Matrix.of fun a c => x a * y c + y a * x c
def frob (U W : Mat m) : ℝ := ∑ a, ∑ c, U a c * W a c

/-- Polarized Hessian symbol `P_b(ξ)(U, W)` of the Einstein `ΓΓ` action at `b` (`j_b = 1`). -/
def Pform (ξ : Cov m) (U W : Mat m) : ℝ :=
  bdot (contr U ξ) (contr W ξ) - qb ξ * ipb U W / 2 - bdot ξ (contr U ξ) * trb W / 2
    - bdot ξ (contr W ξ) * trb U / 2 + qb ξ * trb U * trb W / 2

/-- Hessian operator `P_b(ξ) U` (`frob W (Pop ξ U) = Pform ξ U W` for symmetric `W`). -/
def Pop (ξ : Cov m) (U : Mat m) : Mat m := Matrix.of fun d c =>
  η d * η c * ((ξ d * contr U ξ c + ξ c * contr U ξ d) / 2 - qb ξ * U d c / 2
      - trb U * ξ d * ξ c / 2)
    + (qb ξ * trb U - bdot ξ (contr U ξ)) / 2 * (if d = c then η d else 0)

/-- Directional `ξ`-derivative `(ζ·∂_ξ P_b)(ξ)(U, W)` of `Pform`. -/
def dP (ξ ζ : Cov m) (U W : Mat m) : ℝ :=
  bdot (contr U ζ) (contr W ξ) + bdot (contr U ξ) (contr W ζ) - bdot ξ ζ * ipb U W
    - (bdot ζ (contr U ξ) + bdot ξ (contr U ζ)) * trb W / 2
    - (bdot ζ (contr W ξ) + bdot ξ (contr W ζ)) * trb U / 2 + bdot ξ ζ * trb U * trb W

/-- Index raising, Minkowski matrix `b`, linearized Ricci symbol, and trace reversal / inverse. -/
def raise (X : Mat m) : Mat m := Matrix.of fun a c => η a * η c * X a c
def bmat : Mat m := Matrix.of fun a c => if a = c then η a else 0
def Ric (ξ : Cov m) (U : Mat m) : Mat m := Matrix.of fun a c =>
  (qb ξ * U a c + trb U * ξ a * ξ c - ξ a * contr U ξ c - contr U ξ a * ξ c) / 2
def trRev (X : Mat m) : Mat m := X - (trb X / 2) • bmat
def trRevInv (X : Mat m) : Mat m := X - (trb X / ((m : ℝ) - 2)) • bmat

/-- Gauge vector `V` and transverse representative `U° = U − ξ ⊙ V` of `(M4)` (`T = ∂_0`). -/
def Vg (ξ : Cov m) (U : Mat m) : Cov m := fun c => U 0 c / ξ 0 - ξ c * U 0 0 / (2 * ξ 0 ^ 2)
def Ucirc (ξ : Cov m) (U : Mat m) : Mat m := U - sym ξ (Vg ξ U)

/-- Frozen Christoffel symbol `∂_α g_{cd} ↦ ξ_α U_{cd}` and first-derivative Einstein `ΓΓ` density. -/
def Chr (ξ : Cov m) (U : Mat m) (c a d : Fin m) : ℝ :=
  η c * (ξ a * U c d + ξ d * U c a - ξ c * U a d) / 2
def ggDensity (ξ : Cov m) (U : Mat m) : ℝ :=
  ∑ a, η a * ((∑ c, ∑ d, Chr ξ U c a d * Chr ξ U d a c) - ∑ c, Chr ξ U c a a * ∑ d, Chr ξ U d c d)
def ξ4 : Cov 4 := ![1, 1, 0, 0]

end ActionHessian

/-! ## Euclidean gauge projection, subprincipal form, negative controls, and limsup -/
section ProjectedRicci
open Finset Filter Topology
variable {m : ℕ} [NeZero m]

/-- Euclidean pairing/norm/contraction, normal-equation gauge vector, and projections `G_ξ`, `R_ξ`. -/
def edot (x y : Cov m) : ℝ := ∑ i, x i * y i
def nsq (x : Cov m) : ℝ := edot x x
def emv (U : Mat m) (x : Cov m) : Cov m := fun a => ∑ c, U a c * x c
def vRec (ξ : Cov m) (U : Mat m) : Cov m :=
  (nsq ξ)⁻¹ • (emv U ξ - (edot ξ (emv U ξ) / (2 * nsq ξ)) • ξ)
def Gproj (ξ : Cov m) (U : Mat m) : Mat m := sym ξ (vRec ξ U)
def Rproj (ξ : Cov m) (U : Mat m) : Mat m := U - Gproj ξ U
end ProjectedRicci

section SubprincipalIdeal
open Finset
variable {m : ℕ} [NeZero m]

/-- Trilinear forms, infinitesimal Lorentz variation `δ_B U`, and reduced off-diagonal `(M15)` form. -/
abbrev Tri (m : ℕ) := Mat m → Mat m → Mat m → ℝ
def lvar (a c : Cov m) (U : Mat m) : Mat m := sym a (contr U c) - sym c (contr U a)
def PsiRed (n : Cov m) (σ : ℝ) : Tri m := fun U₁ U₂ U₃ =>
  σ * (-(1 / 2)) * dP n (contr U₁ n) U₂ U₃
end SubprincipalIdeal

section Counterexamples
open Finset Filter Topology MvPolynomial
namespace Control1
def s : ℝ := Real.sqrt 2 / 2
def e : Cov 4 := ![s, s, 0, 0]
def n : Cov 4 := ![s, 0, s, 0]
def H : Mat 4 := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
def E : Mat 4 := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]
end Control1
namespace Control2
variable (t : ℝ)
def a : Cov 4 := ![0, 0, t, 0]
def b₀ : Cov 4 := ![0, 1, 0, 0]
def c : Cov 4 := a t + b₀
def dx2 : Cov 4 := ![0, 0, 1, 0]
def W : Mat 4 := sym (c t) dx2
end Control2
namespace Control3
/-- Fourth-order point distribution `H₄(∂_z)δ₀ = (∂₁⁴ − 6 ∂₁²∂₂² + ∂₂⁴)(0)` on `ℝ[z₁, z₂]`. -/
def H4 (P : MvPolynomial (Fin 2) ℝ) : ℝ :=
  eval 0 ((pderiv 0)^[4] P) - 6 * eval 0 ((pderiv 0)^[2] ((pderiv 1)^[2] P))
    + eval 0 ((pderiv 1)^[4] P)
end Control3
end Counterexamples

section MultiscaleLimits
open Filter Topology
/-- `limsup_{i→∞} x_i ≤ c` in `ε`–`N` filter form. -/
def LimsupLE (x : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, x i ≤ c + ε
end MultiscaleLimits

namespace Spec
section Ideal
variable {m : ℕ} [NeZero m]

/-- The four covariance-ideal generators `𝒥₁..𝒥₄` and their sum on symmetric tensors. -/
def IdealJ₁ (e : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ (Pop e U₁) U₂ U₃
def IdealJ₂ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ (Pop n U₂) U₃
def IdealJ₃ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ U₂ (Pop n U₃)
def IdealJ₄ (e n : Cov m) (F : Tri m) : Prop :=
  ∃ X : Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = X U₁ * dP n e U₂ U₃
def InCovarianceIdeal (e n : Cov m) (Ψ : Tri m) : Prop :=
  ∃ F₁ F₂ F₃ F₄ : Tri m, IdealJ₁ e F₁ ∧ IdealJ₂ n F₂ ∧ IdealJ₃ n F₃ ∧ IdealJ₄ e n F₄ ∧
    ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      Ψ U₁ U₂ U₃ = F₁ U₁ U₂ U₃ + F₂ U₁ U₂ U₃ + F₃ U₁ U₂ U₃ + F₄ U₁ U₂ U₃
end Ideal

section Flat
open Filter Topology
/-- Flat-lemma band hypotheses (comparable bands, `(BA1)` split, off-diagonal ideal, diagonal cap). -/
def FlatBandEstimates (m : ℕ) (q : ℝ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ)
    (Off Diag : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir Cdiag : ℝ) : Prop :=
  (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |Comp i K|) (Ccomp K * δ ^ (2 - ((m : ℝ) - 1) / (q - 2)))) ∧
  (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |I i - Comp i K - (Off i K δ + Diag i K δ)|) (Cdir * (1 / 2) ^ K)) ∧
  (∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, LimsupLE (fun i => |Off i K δ|) ε) ∧
  (∀ K δ, 0 < δ → δ ≤ 1 → 8 * (1 / 2 : ℝ) ^ K ≤ δ → ∀ i,
    |Diag i K δ| ≤ Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2)))
end Flat
end Spec

/-! ## Advertised theorems -/
namespace Main
section Algebra
open Finset Filter Topology Asymptotics
variable {m : ℕ} [NeZero m]

/-- **Lemma 2 / `(M3)`:** `ΓΓ` polarization `½ P_b(ξ)(U, U)`, symmetry, `Pop` pairing, gauge kernel. -/
theorem gammaGamma_polarization (ξ : Cov m) :
    (∀ U : Mat m, IsSymmM U → ggDensity ξ U = Pform ξ U U / 2) ∧ (∀ U W : Mat m, Pform ξ U W = Pform ξ W U) ∧
    (∀ U W : Mat m, IsSymmM W → frob W (Pop ξ U) = Pform ξ U W) ∧ (∀ v : Cov m, Pop ξ (sym ξ v) = 0) := by sorry
/-- **Hessian = trace-reversed linearized Ricci** (and linear recovery for `m ≠ 2`). -/
theorem hessian_eq_neg_raise_trRev_ricci (ξ : Cov m) (U : Mat m) :
    Pop ξ U = -raise (trRev (Ric ξ U)) ∧ ((m : ℝ) ≠ 2 → Ric ξ U = -trRevInv (raise (Pop ξ U))) := by sorry
/-- **Off-cone kernel (`m ≠ 2`, `q_b(ξ) ≠ 0`):** `ker P_b(ξ)` is exactly `{ξ ⊙ v}`. -/
theorem kernel_offcone_iff (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ ≠ 0) (U : Mat m) :
    Pop ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v := by sorry
/-- **Null kernel derivative `(M5)`:** at nonzero null `ξ` (`m ≠ 2`), `U°` is transverse-traceless and
`(ζ·∂_ξ P_b)(ξ)(U, W) = −½ (2 b⁻¹(ξ, ζ)) ⟨U°, W°⟩_b` on `ker P_b(ξ)`. -/
theorem null_kernel_derivative (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ = 0) (hξ : ξ ≠ 0)
    {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop ξ U = 0) (hPW : Pop ξ W = 0) (ζ : Cov m) :
    HasDerivAt (fun t : ℝ => Pform (ξ + t • ζ) U W) (dP ξ ζ U W) 0 ∧ trb (Ucirc ξ U) = 0 ∧
    contr (Ucirc ξ U) ξ = 0 ∧ dP ξ ζ U W = -(1 / 2) * (2 * bdot ξ ζ) * ipb (Ucirc ξ U) (Ucirc ξ W) := by sorry
/-- **Positive transverse screen norm** (`⟨U°, U°⟩_b ≥ 0`, vanishing iff `U = ξ ⊙ v`). -/
theorem transverse_norm_nonneg_eq_zero_iff {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m} (hU : IsSymmM U) :
    0 ≤ ipb (Ucirc ξ U) (Ucirc ξ U) ∧ (ipb (Ucirc ξ U) (Ucirc ξ U) = 0 ↔ ∃ v : Cov m, U = sym ξ v) := by sorry
/-- **Projected Ricci identity (Prop. 22, Step 2):** `2 R_ξ Ric'_b(ξ) U = q_b(ξ) R_ξ U` and gauge kernel. -/
theorem projected_ricci_identity {ξ : Cov m} (hξ : ξ ≠ 0) (U : Mat m) :
    (2 : ℝ) • Rproj ξ (Ric ξ U) = qb ξ • Rproj ξ U ∧ (Rproj ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v) ∧
    (IsSymmM U → ∀ w : Cov m, frob (Rproj ξ U) (sym ξ w) = 0) := by sorry
/-- **No-division transfer:** `P_b(ξ) U_i → 0` implies `q_b(ξ) R_ξ U_i → 0` (`m ≠ 2`, `ξ ≠ 0`). -/
theorem tendsto_q_Rproj_of_tendsto_Pop (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    {ι : Type*} {l : Filter ι} {U : ι → Mat m} (hP : Tendsto (fun i => Pop ξ (U i)) l (𝓝 0)) :
    Tendsto (fun i => qb ξ • Rproj ξ (U i)) l (𝓝 0) := by sorry
/-- **Collinearity of null triangles (Prop. 22, Step 4):** `ξ₁ + ξ₂ + ξ₃ = 0` null forces collinearity. -/
theorem null_triangle_collinear {ξ₁ ξ₂ ξ₃ : Cov m} (h₁ : qb ξ₁ = 0) (h₂ : qb ξ₂ = 0)
    (h₃ : qb ξ₃ = 0) (hs : ξ₁ + ξ₂ + ξ₃ = 0) :
    ∃ l : Cov m, qb l = 0 ∧ ∃ c₁ c₂ c₃ : ℝ, ξ₁ = c₁ • l ∧ ξ₂ = c₂ • l ∧ ξ₃ = c₃ • l := by sorry
/-- **Antipodal second-order cancellation** `O(‖ξ ∓ l‖²)` for odd `1`-homogeneous `C²` symbols. -/
theorem antipodal_second_order {a₁ : Cov m → ℝ} {l : Cov m}
    (hodd : ∀ x, a₁ (-x) = -a₁ x) (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x)
    (hc : ContDiffAt ℝ 2 a₁ l) :
    (fun x => a₁ x - fderiv ℝ a₁ l x) =O[𝓝 l] (fun x => ‖x - l‖ ^ 2) ∧
    (fun x => a₁ x - fderiv ℝ a₁ l x) =O[𝓝 (-l)] (fun x => ‖x + l‖ ^ 2) := by sorry
/-- **Infinitesimal Lorentz identity** expressing `(b⁻¹(c,n) a − b⁻¹(a,n) c)·∂_ξ P_b(n)` in `𝒥₂ + 𝒥₃`. -/
theorem lorentz_identity (a c n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    bdot c n * dP n a U W - bdot a n * dP n c U W = -frob (lvar a c U) (Pop n W) - frob (lvar a c W) (Pop n U) := by sorry
/-- **Lemma 31 (covariance ideal):** `Ψ ∈ 𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄` on `b⁻¹(e,n) ≠ 0 ∨ q_b(n) ≠ 0 ∨ q_b(e) ≠ 0`. -/
theorem psi_mem_covariance_ideal (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ)
    (hreg : bdot e n ≠ 0 ∨ qb n ≠ 0 ∨ qb e ≠ 0) : Spec.InCovarianceIdeal e n (PsiRed n σ) := by sorry

end Algebra

section Four
open Filter Topology MvPolynomial

/-- **Null kernel dimension in `m = 4`:** symmetric part of `ker P_b(ξ4)` has dimension `6` (`4 + 2`). -/
theorem null_kernel_finrank_six :
    qb ξ4 = 0 ∧ ∃ S : Submodule ℝ (Mat 4),
      (S : Set (Mat 4)) = {U | IsSymmM U ∧ Pop ξ4 U = 0} ∧ Module.finrank ℝ S = 6 := by sorry

/-- **Control 1 (nonparallel three-wave beat, Section 6.4):** algebraic beat pairing `σ / 2`. -/
theorem control1_beat :
    qb Control1.e = 0 ∧ qb Control1.n = 0 ∧ bdot Control1.e Control1.n = -(1 / 2) ∧
    Pop Control1.e Control1.H = 0 ∧ Pop Control1.n Control1.E = 0 ∧
    dP Control1.n Control1.e Control1.E Control1.E = 1 ∧
    ∀ σ : ℝ, PsiRed Control1.n σ Control1.H Control1.E Control1.E = σ / 2 := by sorry

/-- **Control 1 asymptotics:** normalized symbol `→ 0` while `|P_b(N_k n + L_k e) E_{12}| / N_k → ∞`. -/
theorem control1_limits {N L : ℕ → ℝ} (hNpos : ∀ k, 0 < N k) (hLpos : ∀ k, 0 ≤ L k)
    (hLN : ∀ k, L k ≤ N k) (hL : Tendsto L atTop atTop)
    (hratio : Tendsto (fun k => L k / N k) atTop (𝓝 0)) :
    (∀ i j, Tendsto (fun k => |Pop (N k • Control1.n + L k • Control1.e) Control1.E i j| /
      nsq (N k • Control1.n + L k • Control1.e)) atTop (𝓝 0)) ∧
    Tendsto (fun k => |Pop (N k • Control1.n + L k • Control1.e) Control1.E 1 2| / N k)
      atTop atTop := by sorry

/-- **Control 2 (fixed-gap kernel transfer failure):** `W = c ⊙ dx² ∈ ker P_b(c)` has `P_b(b₀) W ≠ 0`. -/
theorem control2_gap (t : ℝ) :
    Pop (Control2.c t) (Control2.W t) = 0 ∧
    Pop Control2.b₀ (Control2.W t) = t • Pop Control2.b₀ (sym Control2.dx2 Control2.dx2) ∧
    (t ≠ 0 → Pop Control2.b₀ (Control2.W t) ≠ 0) := by sorry

/-- **Control 3 (`H₄(∂_z)δ₀`):** kills `(z₁² + z₂²) ℝ[z₁, z₂]` yet `H₄((z₁² − z₂²)²) = 96 ≠ 0`. -/
theorem control3_H4 :
    (∀ Q : MvPolynomial (Fin 2) ℝ, Control3.H4 ((X 0 ^ 2 + X 1 ^ 2) * Q) = 0) ∧
    Control3.H4 ((X 0 ^ 2 - X 1 ^ 2) ^ 2) = 96 := by sorry

end Four

section Limits
open Filter Topology

/-- **Flat-band limit:** taking `i → ∞`, then `K → ∞`, then `δ ↓ 0` forces `I_i → 0` (`q > m + 1`). -/
theorem flat_band_limit {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : (m : ℝ) + 1 < q)
    (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off Diag : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir Cdiag : ℝ)
    (h : Spec.FlatBandEstimates m q I Comp Off Diag Ccomp Cdir Cdiag) :
    Tendsto I atTop (𝓝 0) := by sorry

/-- **Four-parameter limit order (`m ≥ 4`, `p > 3`, `q > m + 1`):** `i → ∞`, `K → ∞`, `δ ↓ 0`, `D → ∞`
forces `Cubic_i → 0`. -/
theorem cubic_tendsto_zero {m : ℕ} {p q : ℝ} (hm : 4 ≤ m) (hp : 3 < p) (hq : (m : ℝ) + 1 < q)
    (Cubic : ℕ → ℝ) (GB : ℝ → ℝ → ℕ → ℝ) (Cbad : ℝ) (Cfreeze : ℝ → ℝ)
    (ball_split : ∀ D > 0, ∀ ρ > 0,
      LimsupLE (fun i => |Cubic i| - |GB D ρ i|) (Cbad * D ^ (3 / p - 1) + Cfreeze D * ρ))
    (good_ball_flat : ∀ D > 0, ∃ Nthr : ℝ → ℕ, ∀ (ρ : ℕ → ℝ) (i : ℕ → ℕ), (∀ k, 0 < ρ k) →
      Tendsto ρ atTop (𝓝 0) → (∀ k, Nthr (ρ k) ≤ i k) → Tendsto i atTop atTop →
      ∃ (φ : ℕ → ℕ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off Diag : ℕ → ℕ → ℝ → ℝ)
        (Ccomp : ℕ → ℝ) (Cdir Cdiag C : ℝ),
        Spec.FlatBandEstimates m q I Comp Off Diag Ccomp Cdir Cdiag ∧ StrictMono φ ∧
        ∀ k, |GB D (ρ (φ k)) (i (φ k))| ≤ C * |I k|) :
    Tendsto Cubic atTop (𝓝 0) := by sorry

end Limits
end Main
end VacuumTransport
end
