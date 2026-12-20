module

public import VacuumTransport.Microlocal.PlaneWaveWitness
public import VacuumTransport.EinsteinM2
public import VacuumTransport.CotangentAndMain

/-!
# Symmetrized defect symbols, the coordinate Einstein functional and genuine transport symbols

This file repairs the statement-fidelity findings `[C1]`, `[C2]`, `[C5]`, `[M2]`, `[M4]` and
Palomar finding 3 of the blind reviews of the gauge-free route, without editing any existing file.

## `[C1]` / Palomar 3: the symmetric-tensor kernel of `P_b(ξ)`

`GaugeFreeStress.coefMat β` tests a bilinear form against **all ordered** matrix units `E_{ac}`.
For `β = P_b(ξ)` this is strictly stronger than the manuscript's condition `P_b(ξ) M = 0` on
symmetric tensors: the pure-gauge polarization `U = e₁ ⊙ e₂` at `ξ = e₁` of Minkowski space has
`P_η(e₁) U = 0` but `P_η(e₁)(E₁₂, U) = ½`. Here:

* `symCoefMat β = (β(Π_sym E_P, Π_sym E_Q))_{P,Q}` and **`symCoefMat_Pform_mul_eq_zero_iff`**: for
  `D` with symmetric columns, `symCoefMat(P_b(ξ)) D = 0 ⟺` every column has real and imaginary
  arrays in `ker P_b(ξ)`; the ordered condition implies it and both have the same trace against
  Hermitian `D` with symmetric range;
* the `(M5)` trace identities `trace_dP_sym`, `trace_dMetricP_sym`, `screen_trace_nonneg_sym`,
  `trace_bracket_sym` under the symmetric-kernel hypothesis;
* **`pure_gauge_regression_Minkowski`**: the rank-one pure-gauge density
  `D = vec(e₁ ⊙ e₂) vec(e₁ ⊙ e₂)^*` lies in the symmetric kernel with vanishing `(M5)` traces and
  vanishing physical trace, while `coefMat (P_η(e₁)) D ≠ 0`;
* `SymGaugeFreeData`: the gauge-free pipeline with the symmetric-tensor `(M6)` field;
  `defectStress_identity` (`∫ G v = ∫ ξ^a ξ^b v_ab dμ_phys`), `GaugeFreeData.toSym` (every ordered
  package is a symmetric one, with the same defect measure and the same `μ_phys`).

## `[C2]` / `[M4]`: the coordinate Einstein functional and the coordinate `(M6)`

* `coordEinsteinFunc g v = ∫ G^{ab}(g) v_ab j_g dx` from `RicF`, and
  `coordEinsteinFunc_minkowski_eq_zero`; **`gaugeFree_stress_from_einstein`**: when the abstract
  degree-two limit is identified with this functional, the stress identity holds with the
  coordinate Einstein tensor; `planeWave_defectStress_ne_coordEinstein`: for the Minkowski plane
  wave the identification is false (`½∫|χ|² > 0 = ∫ G(η) v`), so it is a genuine hypothesis
  (it is the content of the exact vacuum equation of the sequence);
* **`firstVar_remainder_uniform_V`**: the coordinate first-variation remainder with a constant and a
  neighbourhood of `H = 0` independent of the test direction `V`, linear in `|V|₁`;
* **`coord_vacuum_divergence_form_M6`**: for `g_i = g + h` of class `C²`, the coordinate vacuum
  Euler–Lagrange equation `coordEL g_i = 0` gives `∂_α(C^{αβ}(g_i) ∂_β h) = F_i` with
  `F_i = ½ dC_{g_i}[E](∂g_i, ∂g_i) − ∂_α(C^{αβ}(g_i) ∂_β g)`, and
  `|F_i| ≤ K(m, R, δ)(1 + |∂h|²)` uniformly whenever `‖g_i‖_∞ ≤ R`, `|det g_i| ≥ δ`,
  `|∂g|, |∂²g| ≤ R` (chain rule `coordDiv_eq`, compactness of `{‖A‖ ≤ R, |det A| ≥ δ}`).

## `[C5]` / `[M2]`: exact transport with a genuine principal symbol

* `GaugeFreeTransportExact`: a `SymGaugeFreeData` package together with a genuine transport symbol
  `a` (smooth off the zero section, `1`-homogeneous, odd, compactly supported in `x`), an `(M8)`
  expansion and the principal-symbol limit; the bracket `{q_g, a}` is **computed** from `a` and the
  metric derivatives (`exactBracket`), its integrability is **proved** (`integrable_exactBracket`),
  and **`GaugeFreeTransportExact.vacuum_transport`** gives `∫ {q_g, a} dμ_phys = 0` from the
  vanishing cubic;
* **`planeWave_null_transport_witness`**: on the symmetrized Minkowski plane wave
  `χ = θ + θ ∘ swap`, the nonzero symbol `a = φ(x)(ξ₀ + ξ₁)` has `{q_η, a}(x₀, ±ω₀) = 8 ≠ 0` on
  `supp μ_phys` and `∫ {q_η, a} dμ_phys = 0` (swap-oddness);
* **`planeWave_bad_symbol_transport_fails`** (Codex's contrast): for `a = ρ(x) x⁰ ξ₀`,
  `∫ {q_η, a} dμ_phys = −½∫|χ|² ≠ 0`, so no exact-transport package with this symbol and vanishing
  cubic exists for the (non-vacuum) plane wave.

## Not repaired here

`[M5]` (measure-level evenness `dM(x, −ξ) = conj dM(x, ξ)` from reality of `h`) needs the
conjugation symmetry of the `L²` Fourier extension `FTL` and the parity of the Riesz symbols on the
defect-measure side; it is not proved in this file (see `AntipodalAndEL`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric
open scoped ENNReal ComplexConjugate ComplexOrder Matrix

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### `[C1]`: the symmetrized coefficient matrix -/

section SymCoef

/-- The symmetric projection `Π_sym U = ½(U + Uᵀ)` on arrays. -/
def symPart (U : Mat m) : Mat m := (1 / 2 : ℝ) • (U + Uᵀ)

lemma symPart_apply (U : Mat m) (a c : Fin m) : symPart U a c = (U a c + U c a) / 2 := by
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

lemma symPart_isSymm (U : Mat m) : IsSymmM (symPart U) := fun a c => by
  rw [symPart_apply, symPart_apply]; ring

lemma symPart_of_isSymm {U : Mat m} (hU : IsSymmM U) : symPart U = U := by
  ext a c; rw [symPart_apply, hU c a]; ring

lemma symPart_add (U W : Mat m) : symPart (U + W) = symPart U + symPart W := by
  ext a c; simp only [symPart_apply, Matrix.add_apply]; ring

lemma symPart_smul (r : ℝ) (U : Mat m) : symPart (r • U) = r • symPart U := by
  ext a c; simp only [symPart_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The symmetrization `β_sym(U, W) = β(Π_sym U, Π_sym W)` of a form on arrays. -/
def symForm (β : Mat m → Mat m → ℝ) (U W : Mat m) : ℝ := β (symPart U) (symPart W)

lemma IsBilinArr.symForm {β : Mat m → Mat m → ℝ} (hβ : IsBilinArr β) :
    IsBilinArr (symForm β) :=
  ⟨fun _ _ _ => by simp only [Microlocal.symForm, symPart_add, hβ.add_left],
    fun _ _ _ => by simp only [Microlocal.symForm, symPart_smul, hβ.smul_left],
    fun _ _ _ => by simp only [Microlocal.symForm, symPart_add, hβ.add_right],
    fun _ _ _ => by simp only [Microlocal.symForm, symPart_smul, hβ.smul_right]⟩

lemma symForm_of_isSymm (β : Mat m → Mat m → ℝ) {U W : Mat m} (hU : IsSymmM U)
    (hW : IsSymmM W) : symForm β U W = β U W := by
  rw [symForm, symPart_of_isSymm hU, symPart_of_isSymm hW]

/-- **The symmetrized coefficient matrix** `β(Π_sym E_P, Π_sym E_Q)`: the matrix of `β` in the
manuscript's basis of *symmetric* arrays (`E_{ac} ↦ ½(E_{ac} + E_{ca})`). -/
def symCoefMat (β : Mat m → Mat m → ℝ) : Matrix (FI m) (FI m) ℂ := coefMat (symForm β)

lemma symCoefMat_apply (β : Mat m → Mat m → ℝ) (P Q : FI m) :
    symCoefMat β P Q = (β (symPart (Eu P)) (symPart (Eu Q)) : ℂ) := rfl

/-- The column `j` of a field matrix. -/
def col (D : Matrix (FI m) (FI m) ℂ) (j : FI m) : FI m → ℂ := fun P => D P j

lemma col_eq_mulVec (D : Matrix (FI m) (FI m) ℂ) (j : FI m) :
    col D j = D *ᵥ Pi.single j 1 := by
  funext P; simp [col, Matrix.mulVec_single]

lemma isSymVec_col_of_range {D : Matrix (FI m) (FI m) ℂ} (hsym : ∀ y, IsSymVec (D *ᵥ y))
    (j : FI m) : IsSymVec (col D j) := by
  rw [col_eq_mulVec]; exact hsym _

lemma isSymVec_mulVec_of_col {D : Matrix (FI m) (FI m) ℂ} (hcol : ∀ j, IsSymVec (col D j))
    (y : FI m → ℂ) : IsSymVec (D *ᵥ y) := fun a c => by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hcol j a c
  simp only [col] at h
  rw [h]

/-- Expansion of a symmetric field vector in the symmetrized units: the `P`-th entry of
`symCoefMat β x` is `β(Π E_P, Re x) + i β(Π E_P, Im x)`. -/
theorem symCoefMat_mulVec_apply {β : Mat m → Mat m → ℝ} (hβ : IsBilinArr β) {x : FI m → ℂ}
    (hx : IsSymVec x) (P : FI m) :
    (symCoefMat β *ᵥ x) P = ((β (symPart (Eu P)) (reArr x) : ℝ) : ℂ)
      + Complex.I * ((β (symPart (Eu P)) (imArr x) : ℝ) : ℂ) := by
  have hs := hβ.symForm
  have hre : β (symPart (Eu P)) (reArr x) = ∑ Q : FI m, reArr x Q.1 Q.2 *
      symForm β (Eu P) (Eu Q) := by
    rw [← hs.expand_right, symForm, symPart_of_isSymm hx.re]
  have him : β (symPart (Eu P)) (imArr x) = ∑ Q : FI m, imArr x Q.1 Q.2 *
      symForm β (Eu P) (Eu Q) := by
    rw [← hs.expand_right, symForm, symPart_of_isSymm hx.im]
  rw [hre, him]
  simp only [Matrix.mulVec, dotProduct, symCoefMat, coefMat, Matrix.of_apply, reArr, imArr,
    Prod.mk.eta]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  conv_lhs => rw [← Complex.re_add_im (x Q)]
  ring

variable [NeZero m]

/-- `P_b(ξ)(Π_sym E_P, U) = (P_b(ξ) U)_P` for symmetric `U`. -/
lemma Pform_g_symPart_Eu (b : LorentzMetric m) (ξ : Cov m) {U : Mat m} (hU : IsSymmM U)
    (P : FI m) : Pform_g b ξ (symPart (Eu P)) U = Pop_g b ξ U P.1 P.2 := by
  have hS := Pop_g_isSymm b ξ hU
  rw [Pform_g, PformI_symm b.jb ξ b.inv_symM, ← Pform_g,
    Pform_g_eq_frob b ξ U (symPart_isSymm _)]
  simp only [frob, symPart_apply, Matrix.single_apply]
  have h : ∀ a c, ((if P.1 = a ∧ P.2 = c then (1 : ℝ) else 0) +
      (if P.1 = c ∧ P.2 = a then (1 : ℝ) else 0)) / 2 * Pop_g b ξ U a c =
      (if P.1 = a ∧ P.2 = c then Pop_g b ξ U a c / 2 else 0) +
        (if P.1 = c ∧ P.2 = a then Pop_g b ξ U a c / 2 else 0) := fun a c => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hS P.2 P.1]
  ring

/-- **The entries of `symCoefMat (P_b(ξ)) x`** for a symmetric field vector `x`:
`(P_b(ξ) Re x)_P + i (P_b(ξ) Im x)_P`. -/
theorem symCoefMat_Pform_mulVec (b : LorentzMetric m) (ξ : Cov m) {x : FI m → ℂ}
    (hx : IsSymVec x) (P : FI m) :
    (symCoefMat (Pform_g b ξ) *ᵥ x) P = ((Pop_g b ξ (reArr x) P.1 P.2 : ℝ) : ℂ)
      + Complex.I * ((Pop_g b ξ (imArr x) P.1 P.2 : ℝ) : ℂ) := by
  rw [symCoefMat_mulVec_apply (isBilinArr_Pform b ξ) hx, Pform_g_symPart_Eu b ξ hx.re,
    Pform_g_symPart_Eu b ξ hx.im]

/-- `symCoefMat (P_b(ξ)) x = 0` iff the real and imaginary arrays of the symmetric field vector
`x` lie in `ker P_b(ξ)`. -/
theorem symCoefMat_Pform_mulVec_eq_zero_iff (b : LorentzMetric m) (ξ : Cov m) {x : FI m → ℂ}
    (hx : IsSymVec x) :
    symCoefMat (Pform_g b ξ) *ᵥ x = 0 ↔
      Pop_g b ξ (reArr x) = 0 ∧ Pop_g b ξ (imArr x) = 0 := by
  constructor
  · intro h
    have hP := fun P => congrFun h P
    simp only [symCoefMat_Pform_mulVec b ξ hx, Pi.zero_apply] at hP
    refine ⟨?_, ?_⟩ <;> ext a c
    · have := congrArg Complex.re (hP (a, c))
      simpa using this
    · have := congrArg Complex.im (hP (a, c))
      simpa using this
  · rintro ⟨h1, h2⟩
    funext P
    rw [symCoefMat_Pform_mulVec b ξ hx, h1, h2]
    simp

/-- **`[C1]` / Palomar 3: the exact equivalence.** For a field matrix `D` whose columns are
symmetric arrays, `symCoefMat (P_b(ξ)) D = 0` holds exactly when every column of `D` has real and
imaginary parts in the symmetric-tensor kernel of `P_b(ξ)`, i.e. `P_b(ξ) unvec(D · j) = 0`. -/
theorem symCoefMat_Pform_mul_eq_zero_iff (b : LorentzMetric m) (ξ : Cov m)
    {D : Matrix (FI m) (FI m) ℂ} (hcol : ∀ j, IsSymVec (col D j)) :
    symCoefMat (Pform_g b ξ) * D = 0 ↔
      ∀ j, Pop_g b ξ (reArr (col D j)) = 0 ∧ Pop_g b ξ (imArr (col D j)) = 0 := by
  have e : ∀ j, (fun P => (symCoefMat (Pform_g b ξ) * D) P j) =
      symCoefMat (Pform_g b ξ) *ᵥ col D j := fun j => by
    funext P; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col]
  constructor
  · intro h j
    refine (symCoefMat_Pform_mulVec_eq_zero_iff b ξ (hcol j)).1 ?_
    rw [← e j, h]; rfl
  · intro h
    ext P j
    have := (symCoefMat_Pform_mulVec_eq_zero_iff b ξ (hcol j)).2 (h j)
    have h2 := congrFun (e j) P
    rw [this] at h2
    simpa using h2

/-- The symmetric-kernel condition for a vector in the range of `D`. -/
lemma kernel_of_symCoefMat (b : LorentzMetric m) (ξ : Cov m) {D : Matrix (FI m) (FI m) ℂ}
    (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : symCoefMat (Pform_g b ξ) * D = 0) (y : FI m → ℂ) :
    Pop_g b ξ (reArr (D *ᵥ y)) = 0 ∧ Pop_g b ξ (imArr (D *ᵥ y)) = 0 :=
  (symCoefMat_Pform_mulVec_eq_zero_iff b ξ (hsym y)).1 (by
    rw [Matrix.mulVec_mulVec, hP, Matrix.zero_mulVec])

/-- **The ordered condition is stronger**: `coefMat (P_b(ξ)) D = 0` implies
`symCoefMat (P_b(ξ)) D = 0` for `D` with symmetric range (the converse fails,
`pure_gauge_regression_Minkowski`). -/
theorem coefMat_Pform_mul_eq_zero_imp_sym (b : LorentzMetric m) (ξ : Cov m)
    {D : Matrix (FI m) (FI m) ℂ} (hsym : ∀ y, IsSymVec (D *ᵥ y))
    (hP : coefMat (Pform_g b ξ) * D = 0) : symCoefMat (Pform_g b ξ) * D = 0 := by
  refine (symCoefMat_Pform_mul_eq_zero_iff b ξ (isSymVec_col_of_range hsym)).2 fun j => ?_
  rw [col_eq_mulVec]
  exact Pop_g_eq_zero_of_coefMat b ξ (hsym _) (by
    rw [Matrix.mulVec_mulVec, hP, Matrix.zero_mulVec])

/-- On Hermitian `D` with symmetric range, ordered and symmetrized coefficient matrices have the
same trace against `D`. -/
theorem trace_coefMat_eq_trace_symCoefMat {D : Matrix (FI m) (FI m) ℂ} (hD : D.IsHermitian)
    (hsym : ∀ y, IsSymVec (D *ᵥ y)) {β : Mat m → Mat m → ℝ} (hβ : IsBilinArr β) :
    (coefMat β * D).trace = (symCoefMat β * D).trace := by
  have h0 := trace_mul_eq_zero_of_range (F := coefMat β - symCoefMat β) hD
    (LinearMap.range (Matrix.mulVecLin D)) (fun y => ⟨y, rfl⟩) ?_
  · rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] at h0
    exact h0
  rintro _ ⟨y, rfl⟩
  have hs := hsym y
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.sub_mulVec, dotProduct_sub, hβ.star_coefMat_mulVec, symCoefMat,
    hβ.symForm.star_coefMat_mulVec, symForm_of_isSymm β hs.re hs.re,
    symForm_of_isSymm β hs.im hs.im, symForm_of_isSymm β hs.re hs.im,
    symForm_of_isSymm β hs.im hs.re, sub_self]

/-- **Trace of a kernel-proportional form under the symmetric-kernel hypothesis**: if
`symCoefMat (P_b(ξ)) D = 0` for Hermitian `D` with symmetric range and `β = c S` on symmetric
arrays of `ker P_b(ξ)`, then `tr(symCoefMat β D) = c tr(symCoefMat S D)`. -/
theorem trace_symCoefMat_eq (b : LorentzMetric m) (ξ : Cov m) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hsym : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0)
    {β S : Mat m → Mat m → ℝ} (hβ : IsBilinArr β) (hS : IsBilinArr S) (c : ℝ)
    (hker : ∀ U W, IsSymmM U → IsSymmM W → Pop_g b ξ U = 0 → Pop_g b ξ W = 0 →
      β U W = c * S U W) :
    (symCoefMat β * D).trace = c * (symCoefMat S * D).trace := by
  have h0 := trace_mul_eq_zero_of_range (F := symCoefMat β - (c : ℂ) • symCoefMat S) hD
    (LinearMap.range (Matrix.mulVecLin D)) (fun y => ⟨y, rfl⟩) ?_
  · rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      sub_eq_zero] at h0
    exact h0
  rintro _ ⟨y, rfl⟩
  have hs := hsym y
  have hk := kernel_of_symCoefMat b ξ hsym hP y
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    symCoefMat, symCoefMat, hβ.symForm.star_coefMat_mulVec, hS.symForm.star_coefMat_mulVec]
  simp only [symForm_of_isSymm _ hs.re hs.re, symForm_of_isSymm _ hs.im hs.im,
    symForm_of_isSymm _ hs.re hs.im, symForm_of_isSymm _ hs.im hs.re]
  rw [hker _ _ hs.re hs.re hk.1 hk.1, hker _ _ hs.im hs.im hk.2 hk.2,
    hker _ _ hs.re hs.im hk.1 hk.2, hker _ _ hs.im hs.re hk.2 hk.1]
  push_cast
  ring

/-- **`(M5)`, metric half, under the symmetric-kernel hypothesis.** -/
theorem trace_dMetricP_sym (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {H : Mat m}
    (hH : IsSymmM H) {ξ : Cov m} (hξ : ξ ≠ 0) {T : Cov m} (hT : IsTimelike b T)
    {D : Matrix (FI m) (FI m) ℂ} (hD : D.IsHermitian) (hsym : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    (symCoefMat (dMetricP_g b H ξ) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * dqMetric_g b H ξ * b.jb : ℝ) : ℂ) * (symCoefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    exact trace_symCoefMat_eq b ξ hD hsym hP (isBilinArr_dMetricP b hH ξ)
      (isBilinArr_screen b T ξ) _ fun U W hU hW hPU hPW => by
        rw [dMetricP_g_null_kernel b hm hTξ hH hU hW hPU hPW, screen]; ring
  · have := trace_symCoefMat_eq b ξ hD hsym hP (isBilinArr_dMetricP b hH ξ)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        rw [dMetricP_g_gauge b hH ξ v hW hPW, zero_mul]
    rw [this, Complex.ofReal_zero, zero_mul]

/-- **`(M5)`, `ξ`-half, under the symmetric-kernel hypothesis.** -/
theorem trace_dP_sym (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (ζ : Cov m) {T : Cov m} (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ}
    (hD : D.IsHermitian) (hsym : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    (symCoefMat (dP_g b ξ ζ) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * (2 * bdot_g b ξ ζ) * b.jb : ℝ) : ℂ) * (symCoefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    exact trace_symCoefMat_eq b ξ hD hsym hP (isBilinArr_dP b ξ ζ) (isBilinArr_screen b T ξ)
      _ fun U W hU hW hPU hPW => by
        rw [dP_g_null_kernel b hm hTξ hU hW hPU hPW ζ, screen]; ring
  · have := trace_symCoefMat_eq b ξ hD hsym hP (isBilinArr_dP b ξ ζ)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        rw [dP_g_gauge b ξ ζ v hW hPW, zero_mul]
    rw [this, Complex.ofReal_zero, zero_mul]

/-- **Nonnegativity of the physical trace** under the symmetric-kernel hypothesis. -/
theorem screen_trace_nonneg_sym (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m}
    (hξ : ξ ≠ 0) (hq : qb_g b ξ = 0) {T : Cov m} (hT : IsTimelike b T)
    {D : Matrix (FI m) (FI m) ℂ} (hD : D.PosSemidef) (hsym : ∀ y, IsSymVec (D *ᵥ y))
    (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (symCoefMat (screen b T ξ) * D).trace = r := by
  have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
  refine trace_mul_nonneg_of_range hD (LinearMap.range (Matrix.mulVecLin D))
    (fun y => ⟨y, rfl⟩) ?_
  rintro _ ⟨y, rfl⟩
  have hs := hsym y
  have hk := kernel_of_symCoefMat b ξ hsym hP y
  simp only [Matrix.mulVecLin_apply]
  refine ⟨screen b T ξ (reArr (D *ᵥ y)) (reArr (D *ᵥ y)) +
    screen b T ξ (imArr (D *ᵥ y)) (imArr (D *ᵥ y)),
    add_nonneg (screen_norm_nonneg b hm hq hξ hTξ hs.re hk.1)
      (screen_norm_nonneg b hm hq hξ hTξ hs.im hk.2), ?_⟩
  have hsymm : screen b T ξ (reArr (D *ᵥ y)) (imArr (D *ᵥ y)) =
      screen b T ξ (imArr (D *ᵥ y)) (reArr (D *ᵥ y)) := by
    simp only [screen, ipb_g]; exact ipbI_comm b.inv_symM
  rw [symCoefMat, (isBilinArr_screen b T ξ).symForm.star_coefMat_mulVec,
    symForm_of_isSymm _ hs.re hs.re, symForm_of_isSymm _ hs.im hs.im,
    symForm_of_isSymm _ hs.re hs.im, symForm_of_isSymm _ hs.im hs.re, hsymm, sub_self,
    Complex.ofReal_zero, mul_zero, add_zero]

/-- **The bracket trace under the symmetric-kernel hypothesis**:
`tr({𝐏, a}_sym D) = −½ {q, a} j_b tr(S_T D)` on the cone, `0` off it. -/
theorem trace_bracket_sym (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (ax aξ : Cov m) {gx : Fin m → Mat m} (hgx : ∀ k, IsSymmM (gx k)) {T : Cov m}
    (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ} (hD : D.IsHermitian)
    (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : symCoefMat (Pform_g b ξ) * D = 0) :
    (symCoefMat (bracketForm b ξ ax aξ gx) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * bracketQ b ξ ax aξ gx * b.jb : ℝ) : ℂ) * (symCoefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    refine trace_symCoefMat_eq b ξ hD hsym hP (isBilinArr_bracket b ξ ax aξ hgx)
      (isBilinArr_screen b T ξ) _ fun U W hU hW hPU hPW => ?_
    have e : ∑ k, aξ k * dMetricP_g b (gx k) ξ U W =
        (-(1 / 2) * (b.jb * ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W))) *
          ∑ k, aξ k * dqMetric_g b (gx k) ξ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dMetricP_g_null_kernel b hm hTξ (hgx k) hU hW hPU hPW]
      ring
    rw [bracketForm, e, dP_g_null_kernel b hm hTξ hU hW hPU hPW ax, bracketQ, screen]
    ring
  · have := trace_symCoefMat_eq b ξ hD hsym hP (isBilinArr_bracket b ξ ax aξ hgx)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        simp [bracketForm, dP_g_gauge b ξ ax v hW hPW, dMetricP_g_gauge b (hgx _) ξ v hW hPW]
    rw [this, Complex.ofReal_zero, zero_mul]

end SymCoef

/-! ### `[C1]` regression: the pure-gauge oscillation at a spacelike covector -/

section Regression

/-- The spacelike covector `ξ = e₁` of `ℝ⁴`. -/
def rgXi : Cov 4 := Pi.single 1 1

/-- The covector `e₂` of `ℝ⁴`. -/
def rgV : Cov 4 := Pi.single 2 1

/-- The pure-gauge polarization `U = e₁ ⊙ e₂ = e₁ ⊗ e₂ + e₂ ⊗ e₁`. -/
def rgU : Mat 4 := sym rgXi rgV

/-- `vec(U)` as a field vector. -/
def rgVec : FI 4 → ℂ := fun P => (rgU P.1 P.2 : ℂ)

/-- The rank-one pure-gauge density `D = vec(U) vec(U)^*`. -/
def rgD : Matrix (FI 4) (FI 4) ℂ := Matrix.vecMulVec rgVec (star rgVec)

lemma rgU_isSymm : IsSymmM rgU := sym_isSymm rgXi rgV

lemma isSymVec_rgVec : IsSymVec rgVec := fun a c => by simp only [rgVec, rgU_isSymm a c]

lemma rgD_mulVec (y : FI 4 → ℂ) : rgD *ᵥ y = (star rgVec ⬝ᵥ y) • rgVec := by
  ext P
  simp [rgD, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
    mul_left_comm]

lemma rgD_isSymVec (y : FI 4 → ℂ) : IsSymVec (rgD *ᵥ y) := fun a c => by
  rw [rgD_mulVec]; simp only [Pi.smul_apply, isSymVec_rgVec a c]

lemma rgD_posSemidef : rgD.PosSemidef := Matrix.posSemidef_vecMulVec_self_star rgVec

/-- `r • (ξ ⊙ v) = ξ ⊙ (r • v)`. -/
lemma smul_sym (r : ℝ) (ξ v : Cov 4) : r • sym ξ v = sym ξ (r • v) := by
  ext a c; simp only [sym, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma reArr_col_rgD (j : FI 4) : reArr (col rgD j) = sym rgXi (rgU j.1 j.2 • rgV) := by
  rw [← smul_sym]
  ext a c
  simp [reArr, col, rgD, Matrix.vecMulVec_apply, rgVec, mul_comm, rgU]

lemma imArr_col_rgD (j : FI 4) : imArr (col rgD j) = sym rgXi 0 := by
  ext a c
  simp [imArr, col, rgD, Matrix.vecMulVec_apply, rgVec, sym]

lemma Pop_g_gauge (b : LorentzMetric 4) (ξ v : Cov 4) : Pop_g b ξ (sym ξ v) = 0 := by
  rw [Pop_g, ← symI_eq_sym]; exact PopI_gauge b.jb ξ v b.inv_symM

lemma rgXi_ne_zero : rgXi ≠ 0 := fun h => by
  have := congrFun h 1; simp [rgXi] at this

lemma qb_rgXi : qb_g (minkowskiMetric : LorentzMetric 4) rgXi = 1 := by
  rw [qb_g_minkowski]; simp [qb, bdot, η, Pi.single_apply, rgXi]

lemma Pform_E12_rgU :
    Pform_g (minkowskiMetric : LorentzMetric 4) rgXi (Matrix.single 1 2 1) rgU = 1 / 2 := by
  rw [Pform_g_minkowski]
  simp [Pform, bdot, contr, qb, ipb, trb, sym, η, Fin.sum_univ_four, Matrix.single_apply,
    Pi.single_apply, rgU, rgXi, rgV]
  norm_num

/-- **`[C1]` / Palomar 3 regression theorem.** At `b = η` in `m = 4`, `ξ = e₁`,
`U = e₁ ⊙ e₂` (pure gauge) and `D = vec(U) vec(U)^*`:

* `D` is Hermitian, positive semidefinite and has symmetric range, and `P_η(e₁) U = 0`;
* `D` satisfies the symmetric-kernel condition `symCoefMat (P_η(e₁)) D = 0`;
* both `(M5)` traces vanish (for every direction `ζ` and every symmetric metric variation `H`),
  and so does the trace `tr((ηξ)·∂_ξP_η(ξ) D)` whose `−¼` multiple is the physical density;
* yet the old ordered-unit condition fails: `coefMat (P_η(e₁)) D ≠ 0`, its `((1,2),(1,2))` entry
  being `½`.

So the symmetrized condition admits this legitimate pure-gauge vacuum oscillation, which the
ordered condition (`GaugeFreeData.m6`, `ae_P_mul_D`) excluded. -/
theorem pure_gauge_regression_Minkowski :
    rgD.IsHermitian ∧ rgD.PosSemidef ∧ (∀ y, IsSymVec (rgD *ᵥ y)) ∧
      Pop_g (minkowskiMetric : LorentzMetric 4) rgXi rgU = 0 ∧
      symCoefMat (Pform_g (minkowskiMetric : LorentzMetric 4) rgXi) * rgD = 0 ∧
      (∀ ζ, (symCoefMat (dP_g (minkowskiMetric : LorentzMetric 4) rgXi ζ) * rgD).trace = 0) ∧
      (∀ H, IsSymmM H →
        (symCoefMat (dMetricP_g (minkowskiMetric : LorentzMetric 4) H rgXi) * rgD).trace = 0) ∧
      (symCoefMat (dP_g (minkowskiMetric : LorentzMetric 4) rgXi
        ((minkowskiMetric : LorentzMetric 4).mat *ᵥ rgXi)) * rgD).trace = 0 ∧
      (coefMat (Pform_g (minkowskiMetric : LorentzMetric 4) rgXi) * rgD) (1, 2) (1, 2) = 1 / 2 ∧
      coefMat (Pform_g (minkowskiMetric : LorentzMetric 4) rgXi) * rgD ≠ 0 := by
  have hPsym : symCoefMat (Pform_g (minkowskiMetric : LorentzMetric 4) rgXi) * rgD = 0 :=
    (symCoefMat_Pform_mul_eq_zero_iff _ _ (isSymVec_col_of_range rgD_isSymVec)).2 fun j => by
      rw [reArr_col_rgD, imArr_col_rgD]; exact ⟨Pop_g_gauge _ _ _, Pop_g_gauge _ _ _⟩
  have hm : ((4 : ℕ) : ℝ) ≠ 2 := by norm_num
  have hq : qb_g (minkowskiMetric : LorentzMetric 4) rgXi ≠ 0 := by rw [qb_rgXi]; norm_num
  have hT := isTimelike_frameTime (minkowskiMetric : LorentzMetric 4)
  have hentry : (coefMat (Pform_g (minkowskiMetric : LorentzMetric 4) rgXi) * rgD) (1, 2) (1, 2)
      = 1 / 2 := by
    have hβ := isBilinArr_Pform (minkowskiMetric : LorentzMetric 4) rgXi
    have h1 : rgVec (1, 2) = 1 := by simp [rgVec, rgU, sym, rgXi, rgV, Pi.single_apply]
    simp only [Matrix.mul_apply, coefMat, Matrix.of_apply, rgD, Matrix.vecMulVec_apply,
      Pi.star_apply, h1, star_one, mul_one]
    have e := hβ.expand_right (Matrix.single 1 2 1) rgU
    rw [Pform_E12_rgU] at e
    have e' : ((1 / 2 : ℝ) : ℂ) = ∑ Q : FI 4, ((Pform_g (minkowskiMetric : LorentzMetric 4) rgXi
        (Matrix.single 1 2 1) (Eu Q) : ℝ) : ℂ) * rgVec Q := by
      rw [e]; push_cast
      exact Finset.sum_congr rfl fun Q _ => by simp only [rgVec]; ring
    rw [← e']; push_cast; ring
  refine ⟨rgD_posSemidef.1, rgD_posSemidef, rgD_isSymVec, Pop_g_gauge _ _ _, hPsym,
    fun ζ => ?_, fun H hH => ?_, ?_, hentry, fun h => ?_⟩
  · rw [trace_dP_sym _ hm rgXi_ne_zero ζ hT rgD_posSemidef.1 rgD_isSymVec hPsym]
    simp [hq]
  · rw [trace_dMetricP_sym _ hm hH rgXi_ne_zero hT rgD_posSemidef.1 rgD_isSymVec hPsym]
    simp [hq]
  · rw [trace_dP_sym _ hm rgXi_ne_zero _ hT rgD_posSemidef.1 rgD_isSymVec hPsym]
    simp [hq]
  · rw [h] at hentry; norm_num at hentry

end Regression

/-! ### `[C2]`: the literal coordinate Einstein functional -/

section CoordEinstein

variable (g : (Fin m → ℝ) → Mat m)

/-- The coordinate scalar curvature `R = g^{bc} Ric_{bc}`. -/
def scalF (x : Fin m → ℝ) : ℝ := ∑ b, ∑ c, GF g x b c * RicF g x b c

/-- The covariant coordinate Einstein tensor `G_{bc} = Ric_{bc} − ½ R g_{bc}`. -/
def EinF (x : Fin m → ℝ) (b c : Fin m) : ℝ := RicF g x b c - scalF g x * g x b c / 2

/-- The contravariant Einstein tensor `G^{ab} = g^{ac} G_{cd} g^{db}`. -/
def EinUpF (x : Fin m → ℝ) (a b : Fin m) : ℝ :=
  ∑ c, ∑ d, GF g x a c * EinF g x c d * GF g x d b

/-- **The literal coordinate Einstein functional**
`v ↦ ∫ G^{ab}(g(x)) v_{ab}(x) √|det g(x)| dx`, built from the coordinate Ricci tensor `RicF` of
`EinsteinExpansion` (Christoffel symbols and their coordinate derivatives of the actual metric
field `g`). -/
def coordEinsteinFunc (v : (Fin m → ℝ) → Mat m) : ℝ :=
  ∫ x, (∑ a, ∑ b, EinUpF g x a b * v x a b) * jF g x

variable {g}

lemma pdv_const (i : Fin m) (c : ℝ) (x : Fin m → ℝ) : pdv i (fun _ => c) x = 0 := by
  simp [pdv]

/-- For a constant metric field all coordinate derivatives of `g` vanish. -/
lemma dgF_const (A : Mat m) (x : Fin m → ℝ) : dgF (fun _ => A) x = 0 := by
  funext c; ext a b; simp [dgF, pdv_const]

lemma ChrF_const (A : Mat m) (x : Fin m → ℝ) (a b c : Fin m) :
    ChrF (fun _ => A) x a b c = 0 := by
  simp [ChrF, ChrA, dgF_const]

lemma RicF_const (A : Mat m) (x : Fin m → ℝ) (b c : Fin m) : RicF (fun _ => A) x b c = 0 := by
  simp [RicF, pdv_const, ChrF_const]

/-- **The Einstein tensor of a constant metric vanishes**: `G^{ab}(A) = 0`. -/
theorem EinUpF_const (A : Mat m) (x : Fin m → ℝ) (a b : Fin m) :
    EinUpF (fun _ => A) x a b = 0 := by
  simp [EinUpF, EinF, scalF, RicF_const]

/-- **`coordEinsteinFunc_minkowski_eq_zero`**: for `g ≡ η`, `G^{ab}(η) = 0` pointwise and
`∫ G^{ab}(η) v_{ab} dV_η = 0` for **every** `v`. In particular a nonzero defect stress on an exactly
Minkowskian limit (the plane wave, `planeWave_defectStress_ne_coordEinstein`) is *not* an Einstein
tensor of the limit metric. -/
theorem coordEinsteinFunc_minkowski_eq_zero [NeZero m] (v : (Fin m → ℝ) → Mat m) :
    (∀ x a b, EinUpF (fun _ => (bmat : Mat m)) x a b = 0) ∧
      coordEinsteinFunc (fun _ => (bmat : Mat m)) v = 0 := by
  refine ⟨fun x a b => EinUpF_const _ x a b, ?_⟩
  simp [coordEinsteinFunc, EinUpF_const]

end CoordEinstein

/-! ### The symmetrized gauge-free data -/

section SymGaugeFree

open scoped SchwartzMap

variable [NeZero m]

/-- The symmetrized coefficients `C_b^{αβ}(Π_sym E_P, Π_sym E_Q)`. -/
def symCoefB (b : LorentzMetric m) (α β : Fin m) (P Q : FI m) : ℝ :=
  BformI b.inv b.jb (Pi.single α 1) (symPart (Eu P)) (Pi.single β 1) (symPart (Eu Q))

/-- `P_b(ξ)(U, W) = Σ_{α,β} ξ_α ξ_β C^{αβ}(U, W)` for all arrays. -/
lemma Pform_g_eq_sum_BformI (b : LorentzMetric m) (ξ : Cov m) (U W : Mat m) :
    Pform_g b ξ U W = ∑ α, ∑ β, ξ α * ξ β *
      BformI b.inv b.jb (Pi.single α 1) U (Pi.single β 1) W := by
  have hB : IsBilinCov fun x y => BformI b.inv b.jb x U y W :=
    ⟨fun x x' y => BformI_add_ξ b.inv b.jb x x' y _ _,
      fun r x y => BformI_smul_ξ b.inv b.jb r x y _ _,
      fun x y y' => BformI_add_ζ b.inv b.jb x y y' _ _,
      fun r x y => BformI_smul_ζ b.inv b.jb r x y _ _⟩
  rw [Pform_g, ← BformI_diag, hB.expand]

/-- The symmetrized coefficient expansion `P_b(ξ)(ΠE_P, ΠE_Q) = C^{αβ}_{sym, PQ} ξ_α ξ_β`. -/
lemma Pform_g_symPart_eq (b : LorentzMetric m) (ξ : Cov m) (P Q : FI m) :
    Pform_g b ξ (symPart (Eu P)) (symPart (Eu Q)) =
      ∑ α, ∑ β, ξ α * ξ β * symCoefB b α β P Q :=
  Pform_g_eq_sum_BformI b ξ _ _

/-- **The gauge-free data of Section 2 with the symmetric-tensor `(M6)`.** As `GaugeFreeData`,
except that

* the coefficients `Ck` approximate the **symmetrized** coefficients `symCoefB`
  (`C^{αβ}(Π_sym E_P, Π_sym E_Q)`), so that the paired `(M6)` field `m6` tests the equation only
  against symmetric arrays (the manuscript's basis), and
* the limit of the degree-two first variation is the abstract **defect stress** `defectStress`;
  its identification with the coordinate Einstein functional `coordEinsteinFunc` is a separate
  hypothesis (`gaugeFree_stress_from_einstein`), not built into the data. -/
structure SymGaugeFreeData (m : ℕ) [NeZero m] where
  g : Rm m → LorentzMetric m
  inv_cont : Continuous fun x => (g x).inv
  mat_cont : Continuous fun x => (g x).mat
  jb_cont : Continuous fun x => (g x).jb
  dim : (m : ℝ) ≠ 2
  h : ℕ → FI m → 𝓢(Rm m, ℂ)
  h_symm : ∀ k a c, h k (a, c) = h k (c, a)
  h_L2 : ∀ P, Tendsto (fun k => ‖((h k P).toLp 2 : L2 m)‖) atTop (𝓝 0)
  dh_bdd : ∀ P α, ∃ C, ∀ k, ‖((dS (h k P) α).toLp 2 : L2 m)‖ ≤ C
  Ck : ℕ → Rm m → Fin m → Fin m → FI m → FI m → ℝ
  Ck_cont : ∀ k α β P Q, Continuous fun x => Ck k x α β P Q
  Ck_unif : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ k x α β P Q, |Ck k x α β P Q - symCoefB (g x) α β P Q| ≤ δ k
  m6 : ∀ χ σ : Rm m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → HasCompactSupport χ →
    Continuous σ → (∀ x, 0 ≤ σ x ∧ σ x ≤ 1) → ∀ P Q',
      Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf ((dS (h k Q) β).toLp 2) ((dS (h k Q') α).toLp 2)
        (fun x => ((χ x * Ck k x α β P Q : ℝ) : ℂ)) (fun ω => (σ ω : ℂ))) atTop (𝓝 0)
  defectStress : (Rm m → Mat m) → ℝ
  first_var : ∀ v : Rm m → Mat m, Continuous v → HasCompactSupport v → (∀ x, IsSymmM (v x)) →
    Tendsto (fun k => (1 / 2 : ℂ) * ∑ P, ∑ Q, ∑ α, ∑ β,
      sf ((dS (h k Q) β).toLp 2) ((dS (h k P) α).toLp 2)
        (fun x => ((dBformI (g x).inv (g x).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1)
          (Eu Q) : ℝ) : ℂ)) 1) atTop (𝓝 (defectStress v))

namespace SymGaugeFreeData

variable (H : SymGaugeFreeData m)

/-- The fields `Λ h_P`. -/
def w : FI m → ℕ → L2 m := fun P k => lam (H.h k P)

lemma weaklyNull_w (P : FI m) : WeaklyNull (H.w P) := weaklyNull_lam (H.h_L2 P) (H.dh_bdd P)

/-- **Gérard's matrix defect density** of `Λ h` (the same construction as `GaugeFreeData.MD`). -/
def MD : MatrixDefect H.w := (exists_matrixDefect H.weaklyNull_w).some

instance : IsFiniteMeasure H.MD.τ := H.MD.finite

lemma continuous_symCoefB (α β : Fin m) (P Q : FI m) :
    Continuous fun x => symCoefB (H.g x) α β P Q := by
  have hG := H.inv_cont
  have hj := H.jb_cont
  simp only [symCoefB, BformI, BcoreI, bdotI, contrI, ipbI, trbI]
  fun_prop

lemma continuous_dBformI {v : Rm m → Mat m} (hv : Continuous v) (α β : Fin m) (P Q : FI m) :
    Continuous fun x => dBformI (H.g x).inv (H.g x).jb (v x) (Pi.single α 1) (Eu P)
      (Pi.single β 1) (Eu Q) := by
  have hG := H.inv_cont
  have hj := H.jb_cont
  simp only [dBformI, dBcoreI, BcoreI, BcoreVarI, ipb2I, bdotI, contrI, ipbI, trbI]
  fun_prop

lemma continuous_Psym_entry (P Q : FI m) :
    Continuous fun z : Xs m =>
      Pform_g (H.g z.1) (cv (z.2 : Rm m)) (symPart (Eu P)) (symPart (Eu Q)) := by
  simp only [Pform_g_symPart_eq]
  refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ =>
    ((GaugeFreeData.continuous_coord α).mul (GaugeFreeData.continuous_coord β)).mul
      ((H.continuous_symCoefB α β P Q).comp continuous_fst)

lemma integrable_mul_D {f : Xs m → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (Q Q' : FI m) : Integrable (fun z => f z * H.MD.D z Q Q') H.MD.τ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfs
  exact (H.MD.integrable Q Q').bdd_mul (c := C) hf.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- Gérard's limit for `⟨∂_β h_Q, ψ σ(D) ∂_α h_{Q'}⟩` along the defect subsequence. -/
theorem tendsto_sf_dS (Q Q' : FI m) (α β : Fin m) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => sf ((dS (H.h (H.MD.φ k) Q) β).toLp 2)
        ((dS (H.h (H.MD.φ k) Q') α).toLp 2) ψ σ) atTop
      (𝓝 (∫ z, ψ z.1 * (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σ z.2) *
        H.MD.D z Q Q' ∂H.MD.τ)) := by
  have h := H.MD.tendsto_sf_fmult H.weaklyNull_w (κ := Fin m × FI m) (fun p => rzS p.1)
    (fun p => continuous_rzS p.1) (fun p => p.2) (β, Q) (α, Q') hψ hψs hσ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e2 : ∀ z : Xs m, ψ z.1 * (conj (rzS β z.2) * σ z.2 * rzS α z.2) * H.MD.D z Q Q' =
      ψ z.1 * (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σ z.2) * H.MD.D z Q Q' :=
    fun z => by
      simp only [rzS, cv, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      linear_combination (-(ψ z.1 * ((z.2 : Rm m) β : ℂ) * ((z.2 : Rm m) α : ℂ) * σ z.2 *
        H.MD.D z Q Q')) * hI
  rw [integral_congr_ae (Eventually.of_forall e2)] at h
  refine h.congr fun k => ?_
  simp only [w, dS_eq_rz_lam]

lemma w_symm (a c : Fin m) : H.w (a, c) = H.w (c, a) := by
  funext k; simp only [w, H.h_symm k a c]

/-- **Symmetry of the density in the field index** (`h` is a symmetric array). -/
theorem ae_D_symm : ∀ᵐ z ∂H.MD.τ, ∀ y, IsSymVec (H.MD.D z *ᵥ y) := by
  have hent : ∀ (a c : Fin m) (Q : FI m), ∀ᵐ z ∂H.MD.τ,
      H.MD.D z (a, c) Q = H.MD.D z (c, a) Q := by
    intro a c Q
    have h0 := ae_eq_zero_of_boxTest (τ := H.MD.τ)
      (G := fun z => H.MD.D z (a, c) Q - H.MD.D z (c, a) Q)
      ((H.MD.meas _ _).sub (H.MD.meas _ _)) ((H.MD.integrable _ _).sub (H.MD.integrable _ _))
      fun ψ σ hψσ => by
        have hψ := continuous_ofReal_comp hψσ.1
        have hψs := hasCompactSupport_ofReal_comp hψσ.2.1
        have hσ := continuous_ofReal_comp hψσ.2.2.1
        have l1 := H.MD.lim (a, c) Q _ _ hψ hψs hσ
        have l2 := H.MD.lim (c, a) Q _ _ hψ hψs hσ
        rw [H.w_symm a c] at l1
        have heq := tendsto_nhds_unique l1 l2
        have hi : ∀ P, Integrable (fun z : Xs m => (ψ z.1 : ℂ) * (σ z.2 : ℂ) * H.MD.D z P Q)
            H.MD.τ := fun P =>
          H.integrable_mul_D (continuous_prod_sph hψ hσ)
            (hasCompactSupport_prod (σ := fun x => (σ x : ℂ)) hψs) P Q
        rw [← sub_eq_zero, ← integral_sub (hi _) (hi _)] at heq
        rw [← heq]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        push_cast; ring
    filter_upwards [h0] with z hz
    exact sub_eq_zero.mp hz
  have hall : ∀ᵐ z ∂H.MD.τ, ∀ p : Fin m × Fin m × FI m,
      H.MD.D z (p.1, p.2.1) p.2.2 = H.MD.D z (p.2.1, p.1) p.2.2 :=
    ae_all_iff.mpr fun p => hent p.1 p.2.1 p.2.2
  filter_upwards [hall] with z hz y a c
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun Q _ => by rw [hz (a, c, Q)]

/-- The symmetrized symbol matrix `𝐏_sym(x, ω) = symCoefMat (P_{g(x)}(ω))`. -/
def Psym (z : Xs m) : Matrix (FI m) (FI m) ℂ :=
  symCoefMat (Pform_g (H.g z.1) (cv (z.2 : Rm m)))

/-- **`P_g M = 0` on symmetric tensors** (gauge-free, Proposition `prop:stress`, first step,
`[C1]`-repaired): from the symmetric-tensor `(M6)` tested against `Q h`, the replacement
`C_sym(g_k) → C_sym(g)` and Gérard's theorem, `symCoefMat (P_g) D = 0` `τ`-almost everywhere. -/
theorem ae_Psym_mul_D : ∀ᵐ z ∂H.MD.τ, H.Psym z * H.MD.D z = 0 := by
  have hent : ∀ P Q', ∀ᵐ z ∂H.MD.τ, (H.Psym z * H.MD.D z) P Q' = 0 := by
    intro P Q'
    have hG : ∀ z, (H.Psym z * H.MD.D z) P Q' = ∑ Q,
        (Pform_g (H.g z.1) (cv (z.2 : Rm m)) (symPart (Eu P)) (symPart (Eu Q)) : ℂ) *
          H.MD.D z Q Q' := fun z => by
      simp only [Psym, Matrix.mul_apply, symCoefMat, coefMat, symForm, Matrix.of_apply]
    refine ae_eq_zero_of_smoothTest_loc ?_ ?_ ?_
    · simp only [hG]
      exact Finset.measurable_sum _ fun Q _ =>
        (Complex.measurable_ofReal.comp (H.continuous_Psym_entry P Q).measurable).mul
          (H.MD.meas Q Q')
    · intro χ hχ hχs
      simp only [hG, Finset.mul_sum]
      refine integrable_finsetSum _ fun Q _ => ?_
      have := H.integrable_mul_D (f := fun z : Xs m => (χ z.1 : ℂ) *
          (Pform_g (H.g z.1) (cv (z.2 : Rm m)) (symPart (Eu P)) (symPart (Eu Q)) : ℂ))
        (((continuous_ofReal_comp hχ).comp continuous_fst).mul
          (Complex.continuous_ofReal.comp (H.continuous_Psym_entry P Q)))
        (hasCompactSupport_fst (hasCompactSupport_ofReal_comp hχs) _) Q Q'
      simpa only [mul_assoc] using this
    intro χ σ hχ hχs hσ hσ01
    set σc : Rm m → ℂ := fun ω => (σ ω : ℂ)
    have hσc : Continuous σc := continuous_ofReal_comp hσ
    set ψC : Fin m → Fin m → FI m → Rm m → ℂ := fun α β Q x =>
      ((χ x * symCoefB (H.g x) α β P Q : ℝ) : ℂ)
    have hψC : ∀ α β Q, Continuous (ψC α β Q) := fun α β Q =>
      continuous_ofReal_comp (hχ.continuous.mul (H.continuous_symCoefB α β P Q))
    have hψCs : ∀ α β Q, HasCompactSupport (ψC α β Q) := fun α β Q =>
      hasCompactSupport_ofReal_comp hχs.mul_right
    set u : FI m → Fin m → ℕ → L2 m := fun Q β k => (dS (H.h (H.MD.φ k) Q) β).toLp 2
    set L : ℂ := ∑ Q, ∑ α, ∑ β, ∫ z, ψC α β Q z.1 *
      (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2) * H.MD.D z Q Q' ∂H.MD.τ
    have hlim : Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k) (ψC α β Q) σc) atTop
        (𝓝 L) :=
      tendsto_finsetSum _ fun Q _ => tendsto_finsetSum _ fun α _ => tendsto_finsetSum _
        fun β _ => H.tendsto_sf_dS Q Q' α β (hψC α β Q) (hψCs α β Q) hσc
    have hm6 := (H.m6 χ σ hχ hχs hσ hσ01 P Q').comp H.MD.mono.tendsto_atTop
    obtain ⟨δ, hδ, hδle⟩ := H.Ck_unif
    obtain ⟨Mχ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hχs
    have hrep : Tendsto (fun k => ∑ Q, ∑ α, ∑ β,
        (sf (u Q β k) (u Q' α k) (fun x => ((χ x * H.Ck (H.MD.φ k) x α β P Q : ℝ) : ℂ)) σc -
          sf (u Q β k) (u Q' α k) (ψC α β Q) σc)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (s := Finset.univ) fun Q _ =>
        tendsto_finsetSum (s := Finset.univ) fun α _ => tendsto_finsetSum (s := Finset.univ)
          fun β _ => GaugeFreeData.tendsto_sf_replace (x := u Q β) (y := u Q' α)
            (by obtain ⟨C, hC⟩ := H.dh_bdd Q β; exact ⟨C, fun k => hC _⟩)
            (by obtain ⟨C, hC⟩ := H.dh_bdd Q' α; exact ⟨C, fun k => hC _⟩)
            (ψ := fun k x => ((χ x * H.Ck (H.MD.φ k) x α β P Q : ℝ) : ℂ)) (ψ₀ := ψC α β Q)
            (fun k => bdd_of_compactSupport (continuous_ofReal_comp
              (hχ.continuous.mul (H.Ck_cont _ α β P Q))) (hasCompactSupport_ofReal_comp
                hχs.mul_right))
            (bdd_of_compactSupport (hψC α β Q) (hψCs α β Q))
            (ε := fun k => Mχ * δ (H.MD.φ k))
            (by simpa using (hδ.comp H.MD.mono.tendsto_atTop).const_mul Mχ)
            (fun k x => by
              simp only [ψC]
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
              exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMχ x) (hδle _ x α β P Q)
                (abs_nonneg _) ((norm_nonneg _).trans (hMχ x))) hσc
      simpa using this
    have hzero : Tendsto (fun k => ∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k) (ψC α β Q) σc) atTop
        (𝓝 0) := by
      have := hm6.sub hrep
      rw [sub_zero] at this
      refine this.congr fun k => ?_
      simp only [Function.comp_apply, Finset.sum_sub_distrib, u]
      ring
    have hL : L = 0 := tendsto_nhds_unique hlim hzero
    rw [← hL]
    have hint : ∀ α β Q, Integrable (fun z : Xs m => ψC α β Q z.1 *
        (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2) * H.MD.D z Q Q') H.MD.τ :=
      fun α β Q => H.integrable_mul_D (f := fun z : Xs m => ψC α β Q z.1 *
        (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2))
        (((hψC α β Q).comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp ((GaugeFreeData.continuous_coord β).mul
          (GaugeFreeData.continuous_coord α))).mul
          (hσc.comp (continuous_subtype_val.comp continuous_snd))))
        (hasCompactSupport_fst (hψCs α β Q) _) Q Q'
    have e : L = ∫ z, ∑ Q, ∑ α, ∑ β, ψC α β Q z.1 *
        (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * σc z.2) * H.MD.D z Q Q' ∂H.MD.τ := by
      rw [integral_finsetSum _ fun Q _ => integrable_finsetSum _ fun α _ =>
        integrable_finsetSum _ fun β _ => hint α β Q]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β Q]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => hint α β Q]
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hG z, Pform_g_symPart_eq, ψC, σc]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => ?_
    ring
  filter_upwards [ae_all_iff.mpr fun P => ae_all_iff.mpr (hent P)] with z hz
  ext P Q'
  exact hz P Q'

/-! #### The physical measure -/

/-- The null cone `{q_g = 0}`. -/
def cone : Set (Xs m) := {z | qb_g (H.g z.1) (cv (z.2 : Rm m)) = 0}

lemma measurableSet_cone : MeasurableSet H.cone := by
  have hG : Continuous fun z : Xs m => (H.g z.1).inv := H.inv_cont.comp continuous_fst
  have hc := GaugeFreeData.continuous_cv (m := m)
  have : Continuous fun z : Xs m => qb_g (H.g z.1) (cv (z.2 : Rm m)) := by
    simp only [qb_g, qbI, bdotI]
    fun_prop
  exact measurableSet_eq_fun this.measurable measurable_const

/-- The matrix of `(gξ)·∂_ξP_g(ξ)` (ordered units, as in `GaugeFreeData.physMat`; its trace
against the density equals that of the symmetrized matrix, `trace_coefMat_eq_trace_symCoefMat`). -/
def physMat (z : Xs m) : Matrix (FI m) (FI m) ℂ :=
  coefMat (dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)))

lemma continuous_physMat (P Q : FI m) : Continuous fun z : Xs m =>
    dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) (Eu P) (Eu Q) := by
  have hG : Continuous fun z : Xs m => (H.g z.1).inv := H.inv_cont.comp continuous_fst
  have hM : Continuous fun z : Xs m => (H.g z.1).mat := H.mat_cont.comp continuous_fst
  have hj : Continuous fun z : Xs m => (H.g z.1).jb := H.jb_cont.comp continuous_fst
  have hc := GaugeFreeData.continuous_cv (m := m)
  simp only [dP_g, dPformI, dPcoreI, bdotI, contrI, ipbI, trbI, Matrix.mulVec, dotProduct]
  fun_prop

lemma trace_physMat (z : Xs m) : (H.physMat z * H.MD.D z).trace = ∑ P, ∑ Q,
    (dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) (Eu P) (Eu Q) : ℂ) *
      H.MD.D z Q P := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, physMat, coefMat, Matrix.of_apply]

/-- **The physical density** `ρ = ¼ j_g tr_phys(D)` on `{q_g = 0}`, `0` elsewhere. -/
def physDensity : Xs m → ℝ :=
  H.cone.indicator fun z => -(1 / 4) * (H.physMat z * H.MD.D z).trace.re

/-- **The exact physical measure** `dμ_phys = ¼ j_g tr_phys dM` on the null cone. -/
def muPhys : Measure (Xs m) := H.MD.τ.withDensity fun z => ENNReal.ofReal (H.physDensity z)

lemma measurable_physDensity : Measurable H.physDensity := by
  refine (Measurable.const_mul ?_ _).indicator H.measurableSet_cone
  simp only [trace_physMat]
  exact Complex.measurable_re.comp (Finset.measurable_sum _ fun P _ =>
    Finset.measurable_sum _ fun Q _ =>
      (Complex.measurable_ofReal.comp (H.continuous_physMat P Q).measurable).mul (H.MD.meas Q P))

/-- The density is PSD, has symmetric range and lies in the symmetric kernel, `τ`-a.e. -/
theorem ae_good : ∀ᵐ z ∂H.MD.τ, (H.MD.D z).PosSemidef ∧ (∀ y, IsSymVec (H.MD.D z *ᵥ y)) ∧
    H.Psym z * H.MD.D z = 0 := by
  filter_upwards [H.MD.psd, H.ae_D_symm, H.ae_Psym_mul_D] with z h1 h2 h3 using ⟨h1, h2, h3⟩

/-- **`ρ = ¼ j_g tr_phys(D)`** on the cone, for every timelike transversal `T`. -/
theorem physDensity_eq {z : Xs m} (hD : (H.MD.D z).PosSemidef)
    (hs : ∀ y, IsSymVec (H.MD.D z *ᵥ y)) (hP : H.Psym z * H.MD.D z = 0) (hq : z ∈ H.cone)
    {T : Cov m} (hT : IsTimelike (H.g z.1) T) :
    ∃ r : ℝ, 0 ≤ r ∧ (symCoefMat (screen (H.g z.1) T (cv (z.2 : Rm m))) * H.MD.D z).trace = r ∧
      H.physDensity z = 1 / 4 * (H.g z.1).jb * r := by
  obtain ⟨r, hr, hre⟩ := screen_trace_nonneg_sym (H.g z.1) H.dim (cv_ne_zero z) hq hT hD hs hP
  refine ⟨r, hr, hre, ?_⟩
  have h := trace_dP_sym (H.g z.1) H.dim (cv_ne_zero z) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) hT
    hD.1 hs hP
  have hq' : qb_g (H.g z.1) (cv (z.2 : Rm m)) = 0 := hq
  simp only [hq', ↓reduceIte] at h
  rw [bdot_g_mat_mulVec, sum_sq_cv, hre, ← Complex.ofReal_mul] at h
  rw [physDensity, Set.indicator_of_mem hq, physMat,
    trace_coefMat_eq_trace_symCoefMat hD.1 hs (isBilinArr_dP _ _ _), h, Complex.ofReal_re]
  ring

lemma ae_physDensity_nonneg : ∀ᵐ z ∂H.MD.τ, 0 ≤ H.physDensity z := by
  filter_upwards [H.ae_good] with z ⟨hD, hs, hP⟩
  by_cases hq : z ∈ H.cone
  · obtain ⟨r, hr, -, he⟩ := H.physDensity_eq hD hs hP hq (isTimelike_frameTime (H.g z.1))
    rw [he]
    exact mul_nonneg (mul_nonneg (by norm_num) (H.g z.1).jb_pos.le) hr
  · rw [physDensity, Set.indicator_of_notMem hq]

/-- `μ_phys` is carried by the null cone. -/
theorem muPhys_compl_cone : H.muPhys H.coneᶜ = 0 := by
  rw [muPhys, withDensity_apply _ H.measurableSet_cone.compl]
  rw [setLIntegral_congr_fun H.measurableSet_cone.compl (g := fun _ => 0) fun z hz => by
    simp only [physDensity, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]]
  exact lintegral_zero

/-- `μ_phys` is locally finite. -/
theorem muPhys_lt_top (R : ℝ) : H.muPhys {z | ‖z.1‖ ≤ R} < ⊤ := by
  let θ : ContDiffBump (0 : Rm m) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hθ1 : ∀ z : Xs m, ‖z.1‖ ≤ R → θ z.1 = 1 := fun z hz =>
    θ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; show ‖z.1‖ ≤ max R 0 + 1
      linarith [le_max_left R 0])
  have hS : MeasurableSet {z : Xs m | ‖z.1‖ ≤ R} :=
    measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const
  have hf : Integrable (fun z => (θ z.1 : ℂ) * (H.physMat z * H.MD.D z).trace) H.MD.τ := by
    simp only [trace_physMat, Finset.mul_sum]
    refine integrable_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => ?_
    have := H.integrable_mul_D (f := fun z : Xs m => (θ z.1 : ℂ) *
        (dP_g (H.g z.1) (cv (z.2 : Rm m)) ((H.g z.1).mat *ᵥ cv (z.2 : Rm m)) (Eu P) (Eu Q) : ℂ))
      (((continuous_ofReal_comp θ.continuous).comp continuous_fst).mul
        (Complex.continuous_ofReal.comp (H.continuous_physMat P Q)))
      (hasCompactSupport_fst (hasCompactSupport_ofReal_comp θ.hasCompactSupport) _) Q P
    simpa only [mul_assoc] using this
  have hint : Integrable (fun z => θ z.1 * H.physDensity z) H.MD.τ := by
    refine ((hf.re.const_mul (-(1 / 4))).indicator H.measurableSet_cone).congr
      (Eventually.of_forall fun z => ?_)
    by_cases hq : z ∈ H.cone
    · have hre : ∀ (a : ℝ) (t : ℂ), RCLike.re ((a : ℂ) * t) = a * t.re := fun a t =>
        Complex.re_ofReal_mul a t
      simp only [physDensity, Set.indicator_of_mem hq, hre]; ring
    · simp only [physDensity, Set.indicator_of_notMem hq, mul_zero]
  calc H.muPhys {z | ‖z.1‖ ≤ R}
      = ∫⁻ z in {z | ‖z.1‖ ≤ R}, ENNReal.ofReal (H.physDensity z) ∂H.MD.τ :=
        withDensity_apply _ hS
    _ = ∫⁻ z in {z | ‖z.1‖ ≤ R}, ENNReal.ofReal (θ z.1 * H.physDensity z) ∂H.MD.τ :=
        setLIntegral_congr_fun hS fun z hz => by rw [hθ1 z hz, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (θ z.1 * H.physDensity z) ∂H.MD.τ := setLIntegral_le_lintegral _ _
    _ < ⊤ := hint.lintegral_lt_top

/-! #### The stress identity for the defect stress -/

/-- **The stress identity for the defect stress** (`[C1]`/`[C2]`-repaired Proposition 5):
`defectStress v = ∫ ξ^a ξ^b v_{ab} dμ_phys` (`ξ^aξ^b v_{ab} = −d_gq_g[v]`), with the exact factor
`¼ j_g`, for every continuous compactly supported symmetric `v`, under the symmetric-tensor
kernel. The identification with `∫ G^{ab}(g) v_{ab} dV_g` is `gaugeFree_stress_from_einstein`. -/
theorem defectStress_identity {v : Rm m → Mat m} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvsym : ∀ x, IsSymmM (v x)) :
    H.defectStress v = ∫ z, -dqMetric_g (H.g z.1) (v z.1) (cv (z.2 : Rm m)) ∂H.muPhys := by
  set dC : Fin m → Fin m → FI m → FI m → Rm m → ℂ := fun α β P Q x =>
    ((dBformI (H.g x).inv (H.g x).jb (v x) (Pi.single α 1) (Eu P) (Pi.single β 1) (Eu Q) : ℝ) : ℂ)
  have hdC : ∀ α β P Q, Continuous (dC α β P Q) := fun α β P Q =>
    Complex.continuous_ofReal.comp (H.continuous_dBformI hv α β P Q)
  have hdCs : ∀ α β P Q, HasCompactSupport (dC α β P Q) := fun α β P Q =>
    HasCompactSupport.intro hvs fun x hx => by
      simp only [dC, image_eq_zero_of_notMem_tsupport hx, GaugeFreeData.dBformI_zero_H,
        Complex.ofReal_zero]
  set ω2 : Fin m → Fin m → Xs m → ℂ := fun α β z =>
    (((cv (z.2 : Rm m) β * cv (z.2 : Rm m) α : ℝ) : ℂ) * (1 : Rm m → ℂ) z.2)
  have hint : ∀ α β P Q, Integrable (fun z : Xs m => dC α β P Q z.1 * ω2 α β z *
      H.MD.D z Q P) H.MD.τ := fun α β P Q =>
    H.integrable_mul_D (f := fun z => dC α β P Q z.1 * ω2 α β z)
      (((hdC α β P Q).comp continuous_fst).mul ((Complex.continuous_ofReal.comp
        ((GaugeFreeData.continuous_coord β).mul (GaugeFreeData.continuous_coord α))).mul
          continuous_const))
      (hasCompactSupport_fst (hdCs α β P Q) _) Q P
  have hlim := (tendsto_finsetSum (s := Finset.univ) fun P _ =>
    tendsto_finsetSum (s := Finset.univ) fun Q _ => tendsto_finsetSum (s := Finset.univ)
      fun α _ => tendsto_finsetSum (s := Finset.univ) fun β _ =>
        H.tendsto_sf_dS Q P α β (σ := (1 : Rm m → ℂ)) (hdC α β P Q) (hdCs α β P Q)
          continuous_one).const_mul
    (1 / 2 : ℂ)
  have hfv := (H.first_var v hv hvs hvsym).comp H.MD.mono.tendsto_atTop
  have hE := tendsto_nhds_unique hfv hlim
  have e1 : ∑ P, ∑ Q, ∑ α, ∑ β, ∫ z, dC α β P Q z.1 * ω2 α β z * H.MD.D z Q P ∂H.MD.τ =
      ∫ z, (coefMat (dMetricP_g (H.g z.1) (v z.1) (cv (z.2 : Rm m))) * H.MD.D z).trace
        ∂H.MD.τ := by
    have e : ∑ P, ∑ Q, ∑ α, ∑ β, ∫ z, dC α β P Q z.1 * ω2 α β z * H.MD.D z Q P ∂H.MD.τ =
        ∫ z, ∑ P, ∑ Q, ∑ α, ∑ β, dC α β P Q z.1 * ω2 α β z * H.MD.D z Q P ∂H.MD.τ := by
      rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ =>
        integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β P Q]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [integral_finsetSum _ fun Q _ => integrable_finsetSum _ fun α _ =>
        integrable_finsetSum _ fun β _ => hint α β P Q]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hint α β P Q]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => hint α β P Q]
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coefMat, Matrix.of_apply,
      dMetricP_g_Eu, dC, ω2, Pi.one_apply]
    push_cast
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  have hpt : ∀ᵐ z ∂H.MD.τ, (1 / 2 : ℂ) *
      (coefMat (dMetricP_g (H.g z.1) (v z.1) (cv (z.2 : Rm m))) * H.MD.D z).trace =
      ((H.physDensity z * -dqMetric_g (H.g z.1) (v z.1) (cv (z.2 : Rm m)) : ℝ) : ℂ) := by
    filter_upwards [H.ae_good] with z ⟨hD, hs, hP⟩
    rw [trace_coefMat_eq_trace_symCoefMat hD.1 hs (isBilinArr_dMetricP _ (hvsym z.1) _),
      trace_dMetricP_sym (H.g z.1) H.dim (hvsym z.1) (cv_ne_zero z)
      (isTimelike_frameTime (H.g z.1)) hD.1 hs hP]
    split_ifs with hq
    · obtain ⟨r, -, hre, he⟩ := H.physDensity_eq hD hs hP hq (isTimelike_frameTime (H.g z.1))
      rw [hre, he]
      push_cast
      ring
    · rw [physDensity, Set.indicator_of_notMem hq]
      simp
  rw [e1, integral_congr_ae (Eventually.of_forall fun z => rfl), ← integral_const_mul,
    integral_congr_ae hpt, integral_complex_ofReal] at hE
  rw [Complex.ofReal_injective hE, muPhys, integral_withDensity_eq_integral_toReal_smul
    H.measurable_physDensity.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [H.ae_physDensity_nonneg] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]

/-! #### From the ordered data: `GaudeFreeData → SymGaugeFreeData` -/

lemma symPart_Eu (P : FI m) : symPart (Eu P) = (1 / 2 : ℝ) • (Eu P + Eu P.swap) := by
  ext a c
  simp only [symPart_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Eu,
    Matrix.single_apply, Prod.fst_swap, Prod.snd_swap, and_comm]
  ring

/-- `C^{αβ}_{sym}` is the average of the four ordered coefficients. -/
lemma symCoefB_eq (b : LorentzMetric m) (α β : Fin m) (P Q : FI m) :
    symCoefB b α β P Q = (1 / 4) * (coefB b.inv b.jb α β P Q + coefB b.inv b.jb α β P Q.swap
      + coefB b.inv b.jb α β P.swap Q + coefB b.inv b.jb α β P.swap Q.swap) := by
  simp only [symCoefB, coefB, symPart_Eu, BformI_smul_U, BformI_smul_W, BformI_add_U,
    BformI_add_W, Eu, Prod.fst_swap, Prod.snd_swap]
  ring

/-- `sf` is linear in a combination of four bounded multipliers. -/
lemma sf_comb4 (x y : L2 m) (σ : Rm m → ℂ) {f₁ f₂ f₃ f₄ : Rm m → ℂ} (h₁ : Bdd f₁)
    (h₂ : Bdd f₂) (h₃ : Bdd f₃) (h₄ : Bdd f₄) (c : ℂ) :
    sf x y (fun z => c * (f₁ z + f₂ z + f₃ z + f₄ z)) σ
      = c * (sf x y f₁ σ + sf x y f₂ σ + sf x y f₃ σ + sf x y f₄ σ) := by
  have h12 : Bdd fun z => f₁ z + f₂ z := h₁.add h₂
  have h123 : Bdd fun z => f₁ z + f₂ z + f₃ z := h12.add h₃
  simp only [sf]
  rw [mulOp_smul (h123.add h₄), mulOp_add h123 h₄, mulOp_add h12 h₃, mulOp_add h₁ h₂]
  simp only [smul_apply, add_apply, inner_smul_right, inner_add_right]

/-- **The ordered `(M6)` implies the symmetric-tensor `(M6)`**: every `GaugeFreeData` (ordered
matrix units) gives a `SymGaugeFreeData` with the same fields `h`, the averaged coefficients and
the same first-variation limit; its defect density `MD` is the same object. -/
def _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym (H : GaugeFreeData m) :
    SymGaugeFreeData m where
  g := H.g
  inv_cont := H.inv_cont
  mat_cont := H.mat_cont
  jb_cont := H.jb_cont
  dim := H.dim
  h := H.h
  h_symm := H.h_symm
  h_L2 := H.h_L2
  dh_bdd := H.dh_bdd
  Ck k x α β P Q := (1 / 4) * (H.Ck k x α β P Q + H.Ck k x α β P Q.swap
    + H.Ck k x α β P.swap Q + H.Ck k x α β P.swap Q.swap)
  Ck_cont k α β P Q := continuous_const.mul ((((H.Ck_cont k α β P Q).add
    (H.Ck_cont k α β P Q.swap)).add (H.Ck_cont k α β P.swap Q)).add
      (H.Ck_cont k α β P.swap Q.swap))
  Ck_unif := by
    obtain ⟨δ, hδ, hle⟩ := H.Ck_unif
    refine ⟨δ, hδ, fun k x α β P Q => ?_⟩
    rw [symCoefB_eq]
    have h1 := hle k x α β P Q
    have h2 := hle k x α β P Q.swap
    have h3 := hle k x α β P.swap Q
    have h4 := hle k x α β P.swap Q.swap
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  m6 χ σ hχ hχs hσ hσ01 P Q' := by
    set u : FI m → Fin m → ℕ → L2 m := fun Q β k => (dS (H.h k Q) β).toLp 2
    set S : FI m → ℕ → ℂ := fun P k => ∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k)
      (fun x => ((χ x * H.Ck k x α β P Q : ℝ) : ℂ)) (fun ω => (σ ω : ℂ))
    have hS : ∀ P, Tendsto (S P) atTop (𝓝 0) := fun P => H.m6 χ σ hχ hχs hσ hσ01 P Q'
    have hu : ∀ Q β k, u Q.swap β k = u Q β k := fun Q β k => by
      simp only [u]; rw [show Q.swap = (Q.2, Q.1) from rfl, H.h_symm k Q.2 Q.1]
    have hB : ∀ k α β P Q, Bdd fun x => ((χ x * H.Ck k x α β P Q : ℝ) : ℂ) := fun k α β P Q =>
      bdd_of_compactSupport (continuous_ofReal_comp (hχ.continuous.mul (H.Ck_cont k α β P Q)))
        (hasCompactSupport_ofReal_comp hχs.mul_right)
    have hswap : ∀ P k, ∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k)
        (fun x => ((χ x * H.Ck k x α β P Q.swap : ℝ) : ℂ)) (fun ω => (σ ω : ℂ)) = S P k :=
      fun P k => by
        have := Equiv.sum_comp (Equiv.prodComm (Fin m) (Fin m)) (fun Q => ∑ α, ∑ β,
          sf (u Q.swap β k) (u Q' α k) (fun x => ((χ x * H.Ck k x α β P Q : ℝ) : ℂ))
            (fun ω => (σ ω : ℂ)))
        simp only [Equiv.prodComm_apply, Prod.swap_swap] at this
        simp only [S]
        rw [this]
        refine Finset.sum_congr rfl fun Q _ => ?_
        simp only [hu]
    have e : ∀ k, (∑ Q, ∑ α, ∑ β, sf (u Q β k) (u Q' α k) (fun x =>
        ((χ x * ((1 / 4) * (H.Ck k x α β P Q + H.Ck k x α β P Q.swap + H.Ck k x α β P.swap Q
          + H.Ck k x α β P.swap Q.swap)) : ℝ) : ℂ)) (fun ω => (σ ω : ℂ)))
        = (1 / 2 : ℂ) * (S P k + S P.swap k) := fun k => by
      have hf : ∀ α β Q, (fun x => ((χ x * ((1 / 4) * (H.Ck k x α β P Q + H.Ck k x α β P Q.swap
          + H.Ck k x α β P.swap Q + H.Ck k x α β P.swap Q.swap)) : ℝ) : ℂ)) =
          fun x => (1 / 4 : ℂ) * (((χ x * H.Ck k x α β P Q : ℝ) : ℂ)
            + ((χ x * H.Ck k x α β P Q.swap : ℝ) : ℂ) + ((χ x * H.Ck k x α β P.swap Q : ℝ) : ℂ)
            + ((χ x * H.Ck k x α β P.swap Q.swap : ℝ) : ℂ)) := fun α β Q => by
        funext x; push_cast; ring
      simp only [hf]
      simp only [sf_comb4 _ _ _ (hB k _ _ _ _) (hB k _ _ _ _) (hB k _ _ _ _) (hB k _ _ _ _)]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hswap P k, hswap P.swap k]
      simp only [S]
      ring
    have hlim := ((hS P).add (hS P.swap)).const_mul (1 / 2 : ℂ)
    rw [add_zero, mul_zero] at hlim
    exact hlim.congr fun k => (e k).symm
  defectStress := H.einstein
  first_var := H.first_var

@[simp] lemma _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym_g (H : GaugeFreeData m) :
    H.toSym.g = H.g := rfl

/-- The defect density of `H.toSym` is that of `H` (the same `Classical.choice` term). -/
lemma _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym_MD (H : GaugeFreeData m) :
    H.toSym.MD = H.MD := rfl

/-- The physical measure of `H.toSym` is that of `H`. -/
lemma _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym_muPhys (H : GaugeFreeData m) :
    H.toSym.muPhys = H.muPhys := rfl

end SymGaugeFreeData

/-! #### `[C2]`/`[M4]`: the bridge to the coordinate Einstein functional -/

/-- **`gaugeFree_stress_from_einstein`** (Proposition 5, `[C2]`/`[M4]`-repaired). Let `H` be
symmetric-tensor gauge-free data and `gm` a coordinate metric field. If the defect stress of `H`
(the limit of the degree-two first variation) equals the **literal** coordinate Einstein
functional `∫ G^{ab}(gm) v_{ab} dV_{gm}` on the test `v` — the identity supplied, in the
manuscript, by the vacuum equation `S'_{g+h}[v] = 0` together with the first-variation formula
`S'_g[v] = −∫ G^{ab}v_{ab} dV_g` — then the Einstein functional is the null-dust integral
`∫ G^{ab} v_{ab} dV = ∫ ξ^aξ^b v_{ab} dμ_phys` with the exact `μ_phys = ¼ j_g tr_phys M`.

The hypothesis `hEin` is genuinely restrictive: for the exactly Minkowskian plane wave the defect
stress is positive while `G(η) = 0` (`planeWave_defectStress_ne_coordEinstein`), so that witness
exhibits defect extraction and `defectStress`, not a nonzero Einstein tensor. -/
theorem gaugeFree_stress_from_einstein (H : SymGaugeFreeData m) (gm : (Fin m → ℝ) → Mat m)
    {v : Rm m → Mat m} (hv : Continuous v) (hvs : HasCompactSupport v)
    (hvsym : ∀ x, IsSymmM (v x))
    (hEin : H.defectStress v = coordEinsteinFunc gm (fun x => v (WithLp.toLp 2 x))) :
    coordEinsteinFunc gm (fun x => v (WithLp.toLp 2 x)) =
      ∫ z, -dqMetric_g (H.g z.1) (v z.1) (cv (z.2 : Rm m)) ∂H.muPhys := by
  rw [← hEin]; exact H.defectStress_identity hv hvs hvsym

/-- `−d_bq_b(ξ)[v] = v(ξ♯, ξ♯) = ξ^a ξ^b v_{ab}`: the integrand of the stress identity is the
null-dust contraction. -/
lemma neg_dqMetric_eq (b : LorentzMetric m) (V : Mat m) (ξ : Cov m) :
    -dqMetric_g b V ξ = bdot_g b (contr_g b V ξ) ξ := by
  rw [dqMetric_g, neg_neg]

end SymGaugeFree

/-! #### The plane wave: a nonzero defect stress on an exactly Minkowskian limit -/

section PlaneWaveStress

/-- A cutoff equal to one on `B(0, 2) ⊇ supp χ` for the bump profile. -/
def pwCut : ContDiffBump (0 : Rm 4) := ⟨2, 3, two_pos, by norm_num⟩

lemma pwCut_mul_normSq (x : Rm 4) : pwCut x * ‖pwBump x‖ ^ 2 = ‖pwBump x‖ ^ 2 := by
  by_cases hx : pwBump x = 0
  · simp [hx]
  · have hmem : x ∈ Function.support pwTheta := by
      intro h; apply hx; rw [pwBump_apply, pwBumpFun, h]; simp
    rw [pwTheta.support_eq] at hmem
    rw [pwCut.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.1 hmem).le.trans (by norm_num [pwTheta, pwCut])), one_mul]

/-- **`planeWave_defectStress_ne_coordEinstein`** (`[C2]`): for the exactly Minkowskian plane
wave (`χ = pwBump`) and the trace test `v = θ · 1` (`θ = 1` on `supp χ`), the defect stress is
`½ ∫ |χ|² > 0`, while the coordinate Einstein functional of the limit metric `η` vanishes. So the
plane wave is a witness for defect extraction and the defect stress, and **not** for a nonzero
Einstein tensor; it does not satisfy the hypothesis of `gaugeFree_stress_from_einstein`. -/
theorem planeWave_defectStress_ne_coordEinstein :
    (planeWaveData pwBump).toSym.defectStress (fun x => pwCut x • (1 : Mat 4))
        = 1 / 2 * ∫ x, ‖pwBump x‖ ^ 2 ∧
      0 < (planeWaveData pwBump).toSym.defectStress (fun x => pwCut x • (1 : Mat 4)) ∧
      coordEinsteinFunc (fun _ => (bmat : Mat 4))
        (fun x => pwCut (WithLp.toLp 2 x) • (1 : Mat 4)) = 0 ∧
      (planeWaveData pwBump).toSym.defectStress (fun x => pwCut x • (1 : Mat 4)) ≠
        coordEinsteinFunc (fun _ => (bmat : Mat 4))
          (fun x => pwCut (WithLp.toLp 2 x) • (1 : Mat 4)) := by
  have h := planeWave_stress pwBump (fun x => pwCut x) pwCut.continuous pwCut.hasCompactSupport
  have hval : (planeWaveData pwBump).toSym.defectStress (fun x => pwCut x • (1 : Mat 4))
      = 1 / 2 * ∫ x, ‖pwBump x‖ ^ 2 := by
    show (planeWaveData pwBump).einstein _ = _
    rw [h.1, h.2]
    simp only [pwCut_mul_normSq]
  have hpos : 0 < (planeWaveData pwBump).toSym.defectStress (fun x => pwCut x • (1 : Mat 4)) := by
    rw [hval]; exact mul_pos (by norm_num) (integral_normSq_pos pwBump pwBump_ne_zero)
  have hz := (coordEinsteinFunc_minkowski_eq_zero (m := 4)
    (fun x => pwCut (WithLp.toLp 2 x) • (1 : Mat 4))).2
  exact ⟨hval, hpos, hz, by rw [hz]; exact hpos.ne'⟩

end PlaneWaveStress

/-! ### `[C5]` / `[M2]`: transport with a genuine smooth symbol -/

section ExactTransport

variable [NeZero m]

/-- **Genuine transport symbols** on `T*ℝ^m = ℝ^m × ℝ^m`: smooth off `ξ = 0`, positively
homogeneous of degree one and odd in `ξ`, and compactly supported in `x`. -/
structure IsExactTransportSymbol (a : Rm m × Rm m → ℝ) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a {z | z.2 ≠ 0}
  homog : ∀ x ξ (t : ℝ), 0 < t → a (x, t • ξ) = t * a (x, ξ)
  odd : ∀ x ξ, a (x, -ξ) = -a (x, ξ)
  compact_x : ∃ R, ∀ x ξ, R < ‖x‖ → a (x, ξ) = 0

/-- `∂_{x_α} a` at `(x, ω)`, **derived from `a`** by `fderiv`. -/
def symAx (a : Rm m × Rm m → ℝ) (z : Xs m) : Cov m :=
  fun α => fderiv ℝ a (z.1, (z.2 : Rm m)) (EuclideanSpace.single α 1, 0)

/-- `∂_{ξ_α} a` at `(x, ω)`, **derived from `a`** by `fderiv`. -/
def symAξ (a : Rm m × Rm m → ℝ) (z : Xs m) : Cov m :=
  fun α => fderiv ℝ a (z.1, (z.2 : Rm m)) (0, EuclideanSpace.single α 1)

/-- The coordinate derivative `∂_k g` of a metric field, **derived from `g`** by `fderiv`. -/
def metricDeriv (g : Rm m → LorentzMetric m) (x : Rm m) (k : Fin m) : Mat m :=
  Matrix.of fun a c => fderiv ℝ (fun y => (g y).mat a c) x (EuclideanSpace.single k 1)

lemma metricDeriv_isSymm (g : Rm m → LorentzMetric m) (x : Rm m) (k : Fin m) :
    IsSymmM (metricDeriv g x k) := fun a c => by
  have : (fun y => (g y).mat a c) = fun y => (g y).mat c a := funext fun y => (g y).symm a c
  simp only [metricDeriv, Matrix.of_apply, this]

/-- The bracket `{q_g, a}(x, ω) = ∂_ξq_g·∂_x a − ∂_xq_g·∂_ξ a` with all derivatives taken from
the actual metric field and symbol. -/
def exactBracket (g : Rm m → LorentzMetric m) (a : Rm m × Rm m → ℝ) (z : Xs m) : ℝ :=
  bracketQ (g z.1) (cv (z.2 : Rm m)) (symAx a z) (symAξ a z) (metricDeriv g z.1)

lemma cotPt_mem (z : Xs m) : (z.1, (z.2 : Rm m)) ∈ {p : Rm m × Rm m | p.2 ≠ 0} := by
  show (z.2 : Rm m) ≠ 0
  intro h
  have := mem_sphere_zero_iff_norm.1 z.2.2
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma continuous_cotPt : Continuous fun z : Xs m => (z.1, (z.2 : Rm m)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

lemma isOpen_cot : IsOpen {p : Rm m × Rm m | p.2 ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

lemma continuous_fderiv_sym {a : Rm m × Rm m → ℝ} (ha : IsExactTransportSymbol a) :
    Continuous fun z : Xs m => fderiv ℝ a (z.1, (z.2 : Rm m)) :=
  (ha.smooth.continuousOn_fderiv_of_isOpen isOpen_cot (by simp)).comp_continuous
    continuous_cotPt cotPt_mem

lemma continuous_symAx {a : Rm m × Rm m → ℝ} (ha : IsExactTransportSymbol a) :
    Continuous (symAx a) :=
  continuous_pi fun _ => (continuous_fderiv_sym ha).clm_apply continuous_const

lemma continuous_symAξ {a : Rm m × Rm m → ℝ} (ha : IsExactTransportSymbol a) :
    Continuous (symAξ a) :=
  continuous_pi fun _ => (continuous_fderiv_sym ha).clm_apply continuous_const

lemma continuous_metricDeriv {g : Rm m → LorentzMetric m}
    (hg : ∀ a c, ContDiff ℝ 1 fun y => (g y).mat a c) (k : Fin m) :
    Continuous fun x => metricDeriv g x k :=
  continuous_pi fun a => continuous_pi fun c =>
    ((hg a c).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The symbol derivatives vanish where `a` vanishes identically. -/
lemma fderiv_sym_eq_zero {a : Rm m × Rm m → ℝ} {R : ℝ} (hR : ∀ x ξ, R < ‖x‖ → a (x, ξ) = 0)
    {p : Rm m × Rm m} (hp : R < ‖p.1‖) : fderiv ℝ a p = 0 := by
  have hev : a =ᶠ[𝓝 p] fun _ => 0 := by
    have hopen : IsOpen {q : Rm m × Rm m | R < ‖q.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact hR q.1 q.2 hq
  rw [hev.fderiv_eq]; simp

lemma continuous_exactBracket {g : Rm m → LorentzMetric m} (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ a c, ContDiff ℝ 1 fun y => (g y).mat a c) {a : Rm m × Rm m → ℝ}
    (ha : IsExactTransportSymbol a) : Continuous (exactBracket g a) := by
  have hG : Continuous fun z : Xs m => (g z.1).inv := hinv.comp continuous_fst
  have hc := GaugeFreeData.continuous_cv (m := m)
  have h1 := continuous_symAx ha
  have h2 := continuous_symAξ ha
  have h3 : ∀ k, Continuous fun z : Xs m => metricDeriv g z.1 k := fun k =>
    (continuous_metricDeriv hg k).comp continuous_fst
  unfold exactBracket bracketQ
  simp only [bdot_g, bdotI, dqMetric_g, contr_g, contrI]
  fun_prop

lemma exactBracket_eq_zero {g : Rm m → LorentzMetric m} {a : Rm m × Rm m → ℝ} {R : ℝ}
    (hR : ∀ x ξ, R < ‖x‖ → a (x, ξ) = 0) {z : Xs m} (hz : R < ‖z.1‖) :
    exactBracket g a z = 0 := by
  have h0 := fderiv_sym_eq_zero hR (p := (z.1, (z.2 : Rm m))) hz
  have hx : symAx a z = 0 := funext fun α => by simp [symAx, h0]
  have hξ : symAξ a z = 0 := funext fun α => by simp [symAξ, h0]
  simp [exactBracket, bracketQ, hx, hξ, bdot_g, bdotI]

/-- **The bracket of a genuine symbol is integrable against `μ_phys`**: it is continuous, vanishes
outside `{|x| ≤ R}`, and `μ_phys` is locally finite. This blocks the undefined-integral
degeneracy of a free singular `∂_x a` (`[C5]`). -/
theorem integrable_exactBracket (H : SymGaugeFreeData m)
    (hg : ∀ a c, ContDiff ℝ 1 fun y => (H.g y).mat a c) {a : Rm m × Rm m → ℝ}
    (ha : IsExactTransportSymbol a) : Integrable (exactBracket H.g a) H.muPhys := by
  obtain ⟨R, hR⟩ := ha.compact_x
  have hcont := continuous_exactBracket H.inv_cont hg ha
  set S : Set (Xs m) := {z | ‖z.1‖ ≤ R}
  have hS : IsCompact S := by
    have : S = Metric.closedBall (0 : Rm m) R ×ˢ (Set.univ : Set (Sph m)) := by
      ext z; simp [S]
    rw [this]; exact (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hcont.continuousOn
  have hon : IntegrableOn (exactBracket H.g a) S H.muPhys :=
    IntegrableOn.of_bound (H.muPhys_lt_top R) hcont.aestronglyMeasurable C
      ((ae_restrict_iff' (measurableSet_le (continuous_norm.comp continuous_fst).measurable
        measurable_const)).2 (Eventually.of_forall fun z hz => hC z hz))
  exact hon.integrable_of_forall_notMem_eq_zero fun z hz =>
    exactBracket_eq_zero hR (lt_of_not_ge hz)

/-- **The `τ`-trace identity** for arbitrary bracket data: under the symmetric-tensor kernel,
`½ ∫ Re tr({𝐏_sym, a} D) dτ = −∫ {q_g, a} dμ_phys`. -/
theorem integral_trace_bracket_sym (H : SymGaugeFreeData m) (ax aξ : Xs m → Cov m)
    (gx : Rm m → Fin m → Mat m) (hgx : ∀ x k, IsSymmM (gx x k)) :
    (∫ z, (symCoefMat (bracketForm (H.g z.1) (cv (z.2 : Rm m)) (ax z) (aξ z) (gx z.1)) *
      H.MD.D z).trace.re ∂H.MD.τ) / 2 =
      -∫ z, bracketQ (H.g z.1) (cv (z.2 : Rm m)) (ax z) (aξ z) (gx z.1) ∂H.muPhys := by
  have hpt : ∀ᵐ z ∂H.MD.τ, (symCoefMat (bracketForm (H.g z.1) (cv (z.2 : Rm m)) (ax z)
      (aξ z) (gx z.1)) * H.MD.D z).trace.re / 2 =
      H.physDensity z * -bracketQ (H.g z.1) (cv (z.2 : Rm m)) (ax z) (aξ z) (gx z.1) := by
    filter_upwards [H.ae_good] with z ⟨hD, hs, hP⟩
    rw [trace_bracket_sym (H.g z.1) H.dim (cv_ne_zero z) (ax z) (aξ z) (hgx z.1)
      (isTimelike_frameTime (H.g z.1)) hD.1 hs hP]
    split_ifs with hq
    · obtain ⟨r, -, hre, he⟩ := H.physDensity_eq hD hs hP hq
        (isTimelike_frameTime (H.g z.1))
      rw [hre, he, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · simp only [SymGaugeFreeData.physDensity,
        Set.indicator_of_notMem (show z ∉ H.cone from hq), Complex.zero_re, zero_div, zero_mul]
  rw [← integral_div, integral_congr_ae hpt, ← integral_neg, SymGaugeFreeData.muPhys,
    integral_withDensity_eq_integral_toReal_smul H.measurable_physDensity.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [H.ae_physDensity_nonneg] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_neg]

/-- **Gauge-free vacuum transport with a genuine symbol** (`[C5]`, `[M2]`): symmetric-tensor
gauge-free data whose limit metric is `C¹` (so `∂_k g` is the actual derivative), a genuine
transport symbol `a` (all derivatives derived from `a`), the `(M8)` expansion, and the
principal-symbol limit `⟨[L_g, 𝒜] h, h⟩ → ∫ Re tr({𝐏_sym, a} D) dτ`. -/
structure GaugeFreeTransportExact (m : ℕ) [NeZero m] where
  data : SymGaugeFreeData m
  mat_C1 : ∀ a c, ContDiff ℝ 1 fun y => (data.g y).mat a c
  a : Rm m × Rm m → ℝ
  ha : IsExactTransportSymbol a
  N : ℕ
  exp : M8Expansion (volume : Measure (Rm m)) (Fin N)
  comm_limit : Tendsto (fun k => exp.comm (data.MD.φ k)) atTop
    (𝓝 (∫ z, (symCoefMat (bracketForm (data.g z.1) (cv (z.2 : Rm m)) (symAx a z) (symAξ a z)
      (metricDeriv data.g z.1)) * data.MD.D z).trace.re ∂data.MD.τ))

namespace GaugeFreeTransportExact

variable (V : GaugeFreeTransportExact m)

/-- The bracket `{q_g, a}` is integrable against `μ_phys` (proved, not assumed). -/
theorem integrable_bracket : Integrable (exactBracket V.data.g V.a) V.data.muPhys :=
  integrable_exactBracket V.data V.mat_C1 V.ha

/-- **The defect limit**: `½⟨[L_g, 𝒜] h, h⟩ → −∫ {q_g, a} dμ_phys`. -/
theorem transport_limit : Tendsto (fun k => V.exp.comm (V.data.MD.φ k) / 2) atTop
    (𝓝 (-∫ z, exactBracket V.data.g V.a z ∂V.data.muPhys)) := by
  have h := integral_trace_bracket_sym V.data (symAx V.a) (symAξ V.a) (metricDeriv V.data.g)
    (metricDeriv_isSymm V.data.g)
  simp only [exactBracket]
  rw [← h]
  exact V.comm_limit.div_const 2

/-- **Both identities of `(M2)`** for the symmetric-tensor data and a genuine symbol, once the
cubic of `(M8)` vanishes: `defectStress v = ∫ ξ^aξ^b v_{ab} dμ_phys` and
`∫ {q_g, a} dμ_phys = 0`, where the bracket is integrable, so the vanishing is a genuine
Lebesgue integral identity. -/
theorem vacuum_transport (hcubic : Tendsto V.exp.cubic atTop (𝓝 0)) :
    (∀ v : Rm m → Mat m, Continuous v → HasCompactSupport v → (∀ x, IsSymmM (v x)) →
      V.data.defectStress v = ∫ z, -dqMetric_g (V.data.g z.1) (v z.1) (cv (z.2 : Rm m))
        ∂V.data.muPhys) ∧
    Integrable (exactBracket V.data.g V.a) V.data.muPhys ∧
    ∫ z, exactBracket V.data.g V.a z ∂V.data.muPhys = 0 := by
  refine ⟨fun v hv hvs hvsym => V.data.defectStress_identity hv hvs hvsym,
    V.integrable_bracket, ?_⟩
  have h1 := V.exp.m8.comp V.data.MD.mono.tendsto_atTop
  have h2 := (hcubic.comp V.data.MD.mono.tendsto_atTop).div_const 2
  have h3 := h1.sub h2
  simp only [zero_div, sub_zero] at h3
  have h4 := tendsto_nhds_unique V.transport_limit (h3.congr fun k => by
    simp only [Function.comp_apply]; ring)
  linarith

end GaugeFreeTransportExact

end ExactTransport

/-! ### `[C5]` witnesses on the plane wave: a nonzero bracket with vanishing integral, and the
`ρ x⁰ ξ₀` contrast -/

section PlaneWaveTransport

open scoped SchwartzMap

/-- The swap `x⁰ ↔ x¹` of `ℝ⁴`, a linear isometry. -/
def swapL : Rm 4 ≃ₗᵢ[ℝ] Rm 4 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 4) 1)

@[simp] lemma swapL_apply0 (x : Rm 4) : swapL x 0 = x 1 := by simp [swapL]
@[simp] lemma swapL_apply1 (x : Rm 4) : swapL x 1 = x 0 := by simp [swapL]
@[simp] lemma swapL_swapL (x : Rm 4) : swapL (swapL x) = x := by ext i; simp [swapL]
@[simp] lemma norm_swapL (x : Rm 4) : ‖swapL x‖ = ‖x‖ := swapL.norm_map x

/-- The swap-symmetric bump profile `χ(x) + χ(swap x)`. -/
def pwSymFun (x : Rm 4) : ℂ := pwBumpFun x + pwBumpFun (swapL x)

lemma pwSymFun_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pwSymFun :=
  pwBumpFun_contDiff.add (pwBumpFun_contDiff.comp swapL.toContinuousLinearEquiv.contDiff)

lemma pwBumpFun_eq_zero {x : Rm 4} (hx : 2 ≤ ‖x‖) : pwBumpFun x = 0 := by
  rw [pwBumpFun, pwTheta.zero_of_le_dist (by simpa [pwTheta] using hx)]; simp

lemma pwSymFun_eq_zero {x : Rm 4} (hx : 2 ≤ ‖x‖) : pwSymFun x = 0 := by
  rw [pwSymFun, pwBumpFun_eq_zero hx, pwBumpFun_eq_zero (by rwa [norm_swapL]), add_zero]

lemma pwSymFun_hasCompactSupport : HasCompactSupport pwSymFun :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Rm 4) 2) fun x hx => pwSymFun_eq_zero (by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

/-- **The symmetric profile** as a Schwartz function. -/
def pwSym : 𝓢(Rm 4, ℂ) := pwSymFun_hasCompactSupport.toSchwartzMap pwSymFun_contDiff

lemma pwSym_apply (x : Rm 4) : pwSym x = pwSymFun x := rfl

lemma pwSym_swap (x : Rm 4) : pwSym (swapL x) = pwSym x := by
  simp only [pwSym_apply, pwSymFun, swapL_swapL, add_comm]

/-- The test point `x₀ = (0, ½, 0, 0)`. -/
def x0pt : Rm 4 := EuclideanSpace.single 1 (1 / 2)

lemma norm_x0pt : ‖x0pt‖ = 1 / 2 := by
  rw [x0pt, EuclideanSpace.single, PiLp.norm_single]; norm_num

lemma pwBumpFun_eq_one {x : Rm 4} (hx : ‖x‖ ≤ 1) : pwBumpFun x = 1 := by
  rw [pwBumpFun, pwTheta.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; simpa [pwTheta] using hx)]; simp

lemma pwSym_x0pt : pwSym x0pt = 2 := by
  rw [pwSym_apply, pwSymFun, pwBumpFun_eq_one (by rw [norm_x0pt]; norm_num),
    pwBumpFun_eq_one (by rw [norm_swapL, norm_x0pt]; norm_num)]
  norm_num

lemma pwSym_ne_zero : pwSym ≠ 0 := fun h => by
  have := pwSym_x0pt; rw [h] at this; simp at this

/-- The cutoff `θ₃ = 1` on `B(0, 3)`, supported in `B(0, 4)`. -/
def cut3 : ContDiffBump (0 : Rm 4) := ⟨3, 4, by norm_num, by norm_num⟩

/-- The linear form `x ↦ x¹ − x⁰`. -/
def dL : Rm 4 →L[ℝ] ℝ := EuclideanSpace.proj 1 - EuclideanSpace.proj 0

lemma dL_apply (x : Rm 4) : dL x = x 1 - x 0 := by simp [dL]

lemma dL_swap (x : Rm 4) : dL (swapL x) = -dL x := by simp [dL_apply]

/-- The swap-symmetric spatial factor `φ(x) = θ₃(x)(x¹ − x⁰)² + θ₃(swap x)(x¹ − x⁰)²` of the
good symbol (`(swap x)¹ − (swap x)⁰ = −(x¹ − x⁰)`). -/
def phiS (x : Rm 4) : ℝ := cut3 x * dL x ^ 2 + cut3 (swapL x) * dL (swapL x) ^ 2

lemma contDiff_phiS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phiS := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Rm 4 => dL x ^ 2 :=
    dL.contDiff.pow 2
  have hs := swapL.toContinuousLinearEquiv.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  exact (cut3.contDiff.mul h1).add ((cut3.contDiff.comp hs).mul (h1.comp hs))

lemma phiS_swap (x : Rm 4) : phiS (swapL x) = phiS x := by
  simp only [phiS, swapL_swapL, add_comm]

lemma phiS_eq_zero {x : Rm 4} (hx : 4 ≤ ‖x‖) : phiS x = 0 := by
  have h1 : cut3 x = 0 := cut3.zero_of_le_dist (by simpa [cut3] using hx)
  have h2 : cut3 (swapL x) = 0 := cut3.zero_of_le_dist (by simpa [cut3] using hx)
  simp [phiS, h1, h2]

/-- The linear form `ξ ↦ ξ₀ + ξ₁`. -/
def ellL : Rm 4 →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1

/-- **The good symbol** `a(x, ξ) = φ(x)(ξ₀ + ξ₁)`: smooth, odd, one-homogeneous, compactly
supported in `x`, with `∂_x a ≠ 0` and `∂_ξ a ≠ 0`. -/
def aGood (p : Rm 4 × Rm 4) : ℝ := phiS p.1 * ellL p.2

/-- The spatial factor `x ↦ θ₃(x) x⁰` of the contrast symbol. -/
def fBad (x : Rm 4) : ℝ := cut3 x * x 0

lemma contDiff_fBad : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fBad :=
  cut3.contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff

/-- **The contrast symbol** `a(x, ξ) = ρ(x) x⁰ ξ₀` (`ρ = θ₃ = 1` near `supp χ`). -/
def aBad (p : Rm 4 × Rm 4) : ℝ := fBad p.1 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) p.2

/-- Product symbols `f(x) L(ξ)` are genuine transport symbols. -/
lemma isExactTransportSymbol_prod {f : Rm 4 → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (L : Rm 4 →L[ℝ] ℝ) {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → f x = 0) :
    IsExactTransportSymbol fun p : Rm 4 × Rm 4 => f p.1 * L p.2 where
  smooth := ((hf.comp contDiff_fst).mul (L.contDiff.comp contDiff_snd)).contDiffOn
  homog x ξ t _ := by simp only [map_smul, smul_eq_mul]; ring
  odd x ξ := by simp only [map_neg]; ring
  compact_x := ⟨R, fun x ξ hx => by rw [hR x hx.le, zero_mul]⟩

lemma isExactTransportSymbol_aGood : IsExactTransportSymbol aGood :=
  isExactTransportSymbol_prod contDiff_phiS ellL (R := 4) fun _ hx => phiS_eq_zero hx

lemma isExactTransportSymbol_aBad : IsExactTransportSymbol aBad :=
  isExactTransportSymbol_prod contDiff_fBad _ (R := 4) fun x hx => by
    rw [fBad, cut3.zero_of_le_dist (by simpa [cut3] using hx), zero_mul]

/-- The `x`-derivative of a product symbol. -/
lemma symAx_prod {f : Rm 4 → ℝ} (hf : Differentiable ℝ f) (L : Rm 4 →L[ℝ] ℝ) (z : Xs 4)
    (α : Fin 4) : symAx (fun p : Rm 4 × Rm 4 => f p.1 * L p.2) z α =
      fderiv ℝ f z.1 (EuclideanSpace.single α 1) * L (z.2 : Rm 4) := by
  have h1 : HasFDerivAt (fun p : Rm 4 × Rm 4 => f p.1)
      ((fderiv ℝ f z.1).comp (ContinuousLinearMap.fst ℝ (Rm 4) (Rm 4))) (z.1, (z.2 : Rm 4)) :=
    (hf z.1).hasFDerivAt.comp (z.1, (z.2 : Rm 4)) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : Rm 4 × Rm 4 => L p.2)
      (L.comp (ContinuousLinearMap.snd ℝ (Rm 4) (Rm 4))) (z.1, (z.2 : Rm 4)) :=
    L.hasFDerivAt.comp (z.1, (z.2 : Rm 4)) hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : Rm 4 × Rm 4 => f p.1 * L p.2) _ (z.1, (z.2 : Rm 4)) :=
    h1.mul h2
  rw [symAx, h3.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, smul_eq_mul, mul_zero, zero_add]
  ring

/-- The Minkowski data of a plane wave (constant metric). -/
lemma metricDeriv_minkowski (x : Rm 4) (k : Fin 4) :
    metricDeriv (fun _ => (minkowskiMetric : LorentzMetric 4)) x k = 0 := by
  ext a c; simp [metricDeriv]

/-- **The bracket of a product symbol on Minkowski space**:
`{q_η, f L}(x, ω) = 2 L(ω) Σ_a η_a ω_a ∂_a f(x)`. -/
lemma exactBracket_prod_eta {f : Rm 4 → ℝ} (hf : Differentiable ℝ f) (L : Rm 4 →L[ℝ] ℝ)
    (z : Xs 4) : exactBracket (fun _ => (minkowskiMetric : LorentzMetric 4))
      (fun p : Rm 4 × Rm 4 => f p.1 * L p.2) z =
      2 * L (z.2 : Rm 4) * ∑ a, η a * (z.2 : Rm 4) a * fderiv ℝ f z.1 (EuclideanSpace.single a 1) := by
  have hd : ∀ ξ : Cov 4, dqMetric_g (minkowskiMetric : LorentzMetric 4) 0 ξ = 0 := fun ξ => by
    simp [dqMetric_g, bdot_g, contr_g, bdotI, contrI]
  simp only [exactBracket, bracketQ, metricDeriv_minkowski, hd, mul_zero, Finset.sum_const_zero,
    sub_zero]
  rw [bdot_g_minkowski]
  simp only [bdot, symAx_prod hf, cv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma om0_apply (a : Fin 4) : (om0 : Rm 4) a = ‖xi0‖⁻¹ * xi0 a := by simp [om0]
lemma om0'_apply (a : Fin 4) : (om0' : Rm 4) a = -(‖xi0‖⁻¹ * xi0 a) := by simp [om0']

lemma inv_norm_xi0_sq : ‖xi0‖⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, norm_xi0_sq]; norm_num

/-- The two null directions `±ω₀` give the same product-symbol bracket
`2 L(ω₀) ‖ξ₀‖⁻¹ (∂₁f − ∂₀f)`-type value; explicitly for the two symbols. -/
lemma sum_eta_om (s : ℝ) (D : Fin 4 → ℝ) :
    ∑ a, η a * (s * (‖xi0‖⁻¹ * xi0 a)) * D a = s * ‖xi0‖⁻¹ * (D 1 - D 0) := by
  simp only [Fin.sum_univ_four, xi0_apply, η]
  norm_num
  ring

/-- **The good bracket on the support of `μ_phys`**: at `±ω₀`,
`{q_η, a}(x, ±ω₀) = 2 (∂₁φ − ∂₀φ)(x)`. -/
lemma exactBracket_aGood {z : Xs 4} (hz : z.2 = om0 ∨ z.2 = om0') :
    exactBracket (fun _ => (minkowskiMetric : LorentzMetric 4)) aGood z =
      2 * (fderiv ℝ phiS z.1 (EuclideanSpace.single 1 1) -
        fderiv ℝ phiS z.1 (EuclideanSpace.single 0 1)) := by
  have h := exactBracket_prod_eta (contDiff_phiS.differentiable (by simp)) ellL z
  have he : aGood = fun p : Rm 4 × Rm 4 => phiS p.1 * ellL p.2 := rfl
  rw [he, h]
  have hc := inv_norm_xi0_sq
  have hL : ellL (z.2 : Rm 4) = (z.2 : Rm 4) 0 + (z.2 : Rm 4) 1 := by simp [ellL]
  rw [hL]
  set D := fderiv ℝ phiS z.1 (EuclideanSpace.single 1 1) -
    fderiv ℝ phiS z.1 (EuclideanSpace.single 0 1)
  rcases hz with hz | hz
  · have hω : ∀ a, (z.2 : Rm 4) a = 1 * (‖xi0‖⁻¹ * xi0 a) := fun a => by
      rw [hz, om0_apply, one_mul]
    simp only [hω]
    rw [sum_eta_om _ (fun a => fderiv ℝ phiS z.1 (EuclideanSpace.single a 1))]
    simp only [xi0_apply]
    norm_num
    linear_combination (4 * D) * hc
  · have hω : ∀ a, (z.2 : Rm 4) a = (-1) * (‖xi0‖⁻¹ * xi0 a) := fun a => by
      rw [hz, om0'_apply]; ring
    simp only [hω]
    rw [sum_eta_om _ (fun a => fderiv ℝ phiS z.1 (EuclideanSpace.single a 1))]
    simp only [xi0_apply]
    norm_num
    linear_combination (4 * D) * hc

/-- **The contrast bracket on the support of `μ_phys`**: at `±ω₀`,
`{q_η, ρ x⁰ ξ₀}(x, ±ω₀) = (∂₁ − ∂₀)(ρ x⁰)(x)`. -/
lemma exactBracket_aBad {z : Xs 4} (hz : z.2 = om0 ∨ z.2 = om0') :
    exactBracket (fun _ => (minkowskiMetric : LorentzMetric 4)) aBad z =
      fderiv ℝ fBad z.1 (EuclideanSpace.single 1 1) -
        fderiv ℝ fBad z.1 (EuclideanSpace.single 0 1) := by
  have h := exactBracket_prod_eta (contDiff_fBad.differentiable (by simp))
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z
  have he : aBad = fun p : Rm 4 × Rm 4 => fBad p.1 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) p.2 :=
    rfl
  rw [he, h]
  have hc := inv_norm_xi0_sq
  have hL : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) (z.2 : Rm 4) = (z.2 : Rm 4) 0 := by simp
  rw [hL]
  set D := fderiv ℝ fBad z.1 (EuclideanSpace.single 1 1) -
    fderiv ℝ fBad z.1 (EuclideanSpace.single 0 1)
  rcases hz with hz | hz
  · have hω : ∀ a, (z.2 : Rm 4) a = 1 * (‖xi0‖⁻¹ * xi0 a) := fun a => by
      rw [hz, om0_apply, one_mul]
    simp only [hω]
    rw [sum_eta_om _ (fun a => fderiv ℝ fBad z.1 (EuclideanSpace.single a 1))]
    simp only [xi0_apply]
    norm_num
    linear_combination (2 * D) * hc
  · have hω : ∀ a, (z.2 : Rm 4) a = (-1) * (‖xi0‖⁻¹ * xi0 a) := fun a => by
      rw [hz, om0'_apply]; ring
    simp only [hω]
    rw [sum_eta_om _ (fun a => fderiv ℝ fBad z.1 (EuclideanSpace.single a 1))]
    simp only [xi0_apply]
    norm_num
    linear_combination (2 * D) * hc

/-- The `ξ`-derivative of a product symbol. -/
lemma symAξ_prod {f : Rm 4 → ℝ} (hf : Differentiable ℝ f) (L : Rm 4 →L[ℝ] ℝ) (z : Xs 4)
    (α : Fin 4) : symAξ (fun p : Rm 4 × Rm 4 => f p.1 * L p.2) z α =
      f z.1 * L (EuclideanSpace.single α 1) := by
  have h1 : HasFDerivAt (fun p : Rm 4 × Rm 4 => f p.1)
      ((fderiv ℝ f z.1).comp (ContinuousLinearMap.fst ℝ (Rm 4) (Rm 4))) (z.1, (z.2 : Rm 4)) :=
    (hf z.1).hasFDerivAt.comp (z.1, (z.2 : Rm 4)) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : Rm 4 × Rm 4 => L p.2)
      (L.comp (ContinuousLinearMap.snd ℝ (Rm 4) (Rm 4))) (z.1, (z.2 : Rm 4)) :=
    L.hasFDerivAt.comp (z.1, (z.2 : Rm 4)) hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : Rm 4 × Rm 4 => f p.1 * L p.2) _ (z.1, (z.2 : Rm 4)) :=
    h1.mul h2
  rw [symAξ, h3.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul, mul_zero, add_zero]

/-- **Integration against the plane-wave physical measure**: a function equal to `G(x)` at both
null directions `±ω₀` integrates to `∫ ½ |χ|² G dx`. -/
lemma integral_planeWave_muPhys (χ : 𝓢(Rm 4, ℂ)) (F : Xs 4 → ℝ) (G : Rm 4 → ℝ)
    (hFG : ∀ z : Xs 4, z.2 = om0 ∨ z.2 = om0' → F z = G z.1) :
    ∫ z, F z ∂(planeWaveData χ).muPhys = ∫ x, 1 / 2 * ‖χ x‖ ^ 2 * G x := by
  rw [muPhys_planeWave, integral_smul_measure]
  have h1 : ∫ z, F z ∂pwRef χ = ∫ z, G z.1 ∂pwRef χ :=
    integral_congr_ae (by filter_upwards [ae_pwRef χ] with z hz using hFG z hz)
  have hν : (Measure.dirac om0 + Measure.dirac om0' : Measure (Sph 4)).real Set.univ = 2 := by
    simp [Measure.real]; norm_num
  rw [h1, pwRef, integral_fun_fst, hν, pwSpatial, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h2 : ∫ x, (ENNReal.ofReal (1 / 2 * ‖χ x‖ ^ 2)).toReal • G x =
      ∫ x, 1 / 2 * ‖χ x‖ ^ 2 * G x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖χ x‖ ^ 2), smul_eq_mul])
  rw [h2, smul_eq_mul, smul_eq_mul]
  have h12 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [h12]
  ring

lemma swapL_single0 : swapL (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [swapL]

lemma swapL_single1 : swapL (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [swapL]

/-- `Dφ(x) w = Dφ(swap x)(swap w)` from `φ ∘ swap = φ`. -/
lemma fderiv_phiS_swap (x w : Rm 4) :
    fderiv ℝ phiS x w = fderiv ℝ phiS (swapL x) (swapL w) := by
  have he : phiS = phiS ∘ swapL.toContinuousLinearEquiv := funext fun y => (phiS_swap y).symm
  conv_lhs => rw [he]
  rw [ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- **Swap-oddness of the good integrand**: `∫ ½|χ|² · 2(∂₁φ − ∂₀φ) dx = 0`. -/
lemma integral_good_eq_zero :
    ∫ x, 1 / 2 * ‖pwSym x‖ ^ 2 * (2 * (fderiv ℝ phiS x (EuclideanSpace.single 1 1) -
      fderiv ℝ phiS x (EuclideanSpace.single 0 1))) = 0 := by
  set f : Rm 4 → ℝ := fun x => 1 / 2 * ‖pwSym x‖ ^ 2 * (2 * (fderiv ℝ phiS x
    (EuclideanSpace.single 1 1) - fderiv ℝ phiS x (EuclideanSpace.single 0 1)))
  have hodd : ∀ x, f (swapL x) = -f x := fun x => by
    simp only [f, pwSym_swap]
    rw [fderiv_phiS_swap x (EuclideanSpace.single 1 1), fderiv_phiS_swap x (EuclideanSpace.single 0 1),
      swapL_single0, swapL_single1]
    ring
  have hmp := swapL.measurePreserving
  have hcomp := hmp.integral_comp swapL.toHomeomorph.measurableEmbedding f
  simp only [hodd, integral_neg] at hcomp
  linarith

/-- The local form `φ = 2 (x¹ − x⁰)²` on `B(0, 3)`. -/
lemma phiS_eventuallyEq : phiS =ᶠ[𝓝 x0pt] fun y => 2 * dL y ^ 2 := by
  have hball : Metric.ball (0 : Rm 4) 3 ∈ 𝓝 x0pt :=
    Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, norm_x0pt]; norm_num)
  filter_upwards [hball] with y hy
  rw [mem_ball_zero_iff] at hy
  have h1 : cut3 y = 1 := cut3.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; simpa [cut3] using hy.le)
  have h2 : cut3 (swapL y) = 1 := cut3.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_swapL]; simpa [cut3] using hy.le)
  rw [phiS, h1, h2, dL_swap]
  ring

lemma fderiv_phiS_x0pt (w : Rm 4) : fderiv ℝ phiS x0pt w = 4 * dL x0pt * dL w := by
  have hd := (((dL.hasFDerivAt (x := x0pt)).mul dL.hasFDerivAt).const_mul (2 : ℝ)).congr_of_eventuallyEq
    (f₁ := fun y => 2 * dL y ^ 2) (Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
  rw [phiS_eventuallyEq.fderiv_eq, hd.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

lemma dL_x0pt : dL x0pt = 1 / 2 := by simp [dL_apply, x0pt]

lemma dL_single0 : dL (EuclideanSpace.single 0 1) = -1 := by simp [dL_apply]

lemma dL_single1 : dL (EuclideanSpace.single 1 1) = 1 := by simp [dL_apply]

lemma phiS_x0pt : phiS x0pt = 1 / 2 := by
  have h := phiS_eventuallyEq.self_of_nhds
  simp only at h
  rw [h, dL_x0pt]; norm_num

/-- The bad spatial factor is `x⁰` on `B(0, 3)`. -/
lemma fBad_eventuallyEq {x : Rm 4} (hx : ‖x‖ < 3) :
    fBad =ᶠ[𝓝 x] fun y => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y := by
  have hball : Metric.ball (0 : Rm 4) 3 ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff])
  filter_upwards [hball] with y hy
  rw [mem_ball_zero_iff] at hy
  rw [fBad, cut3.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; simpa [cut3] using hy.le), one_mul]
  simp

lemma bad_integrand {x : Rm 4} :
    1 / 2 * ‖pwSym x‖ ^ 2 * (fderiv ℝ fBad x (EuclideanSpace.single 1 1) -
      fderiv ℝ fBad x (EuclideanSpace.single 0 1)) = -(1 / 2 * ‖pwSym x‖ ^ 2) := by
  by_cases h0 : pwSym x = 0
  · simp [h0]
  · have hx : ‖x‖ < 2 := by
      by_contra hc
      exact h0 (by rw [pwSym_apply]; exact pwSymFun_eq_zero (not_lt.1 hc))
    rw [(fBad_eventuallyEq (by linarith)).fderiv_eq,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).fderiv]
    simp

/-- The data of the symmetric plane wave, `[C1]`-repaired. -/
def pwSymData : SymGaugeFreeData 4 := (planeWaveData pwSym).toSym

lemma pwSymData_muPhys : pwSymData.muPhys = (1 / 2 : ℝ≥0∞) • pwRef pwSym :=
  muPhys_planeWave pwSym

lemma pwSymData_g : pwSymData.g = fun _ => (minkowskiMetric : LorentzMetric 4) := rfl

lemma pwSymData_C1 (a c : Fin 4) : ContDiff ℝ 1 fun y => (pwSymData.g y).mat a c := by
  rw [pwSymData_g]; exact contDiff_const

/-- **The good symbol's transport integral vanishes**, while its bracket does not. -/
theorem integral_exactBracket_aGood :
    ∫ z, exactBracket pwSymData.g aGood z ∂pwSymData.muPhys = 0 := by
  rw [pwSymData_g]
  show ∫ z, exactBracket (fun _ => (minkowskiMetric : LorentzMetric 4)) aGood z
    ∂(planeWaveData pwSym).muPhys = 0
  rw [integral_planeWave_muPhys pwSym _ (fun x => 2 * (fderiv ℝ phiS x (EuclideanSpace.single 1 1)
    - fderiv ℝ phiS x (EuclideanSpace.single 0 1))) fun z hz => exactBracket_aGood hz]
  exact integral_good_eq_zero

/-- **The contrast integral**: `∫ {q_η, ρ x⁰ ξ₀} dμ_phys = −½ ∫ |χ|² ≠ 0`. -/
theorem integral_exactBracket_aBad :
    ∫ z, exactBracket pwSymData.g aBad z ∂pwSymData.muPhys = -(1 / 2 * ∫ x, ‖pwSym x‖ ^ 2) := by
  rw [pwSymData_g]
  show ∫ z, exactBracket (fun _ => (minkowskiMetric : LorentzMetric 4)) aBad z
    ∂(planeWaveData pwSym).muPhys = _
  rw [integral_planeWave_muPhys pwSym _ (fun x => fderiv ℝ fBad x (EuclideanSpace.single 1 1)
    - fderiv ℝ fBad x (EuclideanSpace.single 0 1)) fun z hz => exactBracket_aBad hz]
  simp only [bad_integrand, integral_neg, integral_const_mul]

/-- **`planeWave_null_transport_witness`** (`[C5]`): a `GaugeFreeTransportExact` package on the
`[C1]`-repaired Minkowski plane wave (`χ = θ + θ ∘ swap`, `ω₀ = (1, 1, 0, 0)/√2`) with the
**genuine nonzero** symbol `a(x, ξ) = φ(x)(ξ₀ + ξ₁)`:

* `μ_phys = ¼ |χ|² dx ⊗ (δ_{ω₀} + δ_{−ω₀}) ≠ 0`;
* `a(x₀, ω₀) ≠ 0`, `∂_x a(x₀, ω₀) ≠ 0`, `∂_ξ a(x₀, ω₀) ≠ 0` at `x₀ = (0, ½, 0, 0)`, where
  `χ(x₀) = 2 ≠ 0`, and `{q_η, a}(x₀, ±ω₀) = 8 ≠ 0` (the bracket is not identically zero on
  `supp μ_phys`);
* `{q_η, a}` is integrable against `μ_phys` and `∫ {q_η, a} dμ_phys = 0` (swap-oddness of
  `∂_{ω₀♯}φ` against the swap-even `|χ|²`).

The `(M8)` package is the trivial one (`𝒜 = 0` on the field side); the principal-symbol limit is
then exactly the vanishing integral. -/
theorem planeWave_null_transport_witness :
    ∃ V : GaugeFreeTransportExact 4,
      V.data = pwSymData ∧ V.a = aGood ∧
      V.data.muPhys = (1 / 2 : ℝ≥0∞) • pwRef pwSym ∧ V.data.muPhys Set.univ ≠ 0 ∧
      pwSym x0pt ≠ 0 ∧ aGood (x0pt, (om0 : Rm 4)) ≠ 0 ∧ symAx aGood (x0pt, om0) ≠ 0 ∧
      symAξ aGood (x0pt, om0) ≠ 0 ∧
      exactBracket V.data.g V.a (x0pt, om0) = 8 ∧
      exactBracket V.data.g V.a (x0pt, om0') = 8 ∧
      Integrable (exactBracket V.data.g V.a) V.data.muPhys ∧
      ∫ z, exactBracket V.data.g V.a z ∂V.data.muPhys = 0 := by
  have htr : ∫ z, (symCoefMat (bracketForm (pwSymData.g z.1) (cv (z.2 : Rm 4)) (symAx aGood z)
      (symAξ aGood z) (metricDeriv pwSymData.g z.1)) * pwSymData.MD.D z).trace.re
      ∂pwSymData.MD.τ = 0 := by
    have h := integral_trace_bracket_sym pwSymData (symAx aGood) (symAξ aGood)
      (metricDeriv pwSymData.g) (metricDeriv_isSymm pwSymData.g)
    have h0 := integral_exactBracket_aGood
    simp only [exactBracket] at h0
    rw [h0, neg_zero] at h
    linarith
  let V : GaugeFreeTransportExact 4 :=
    { data := pwSymData
      mat_C1 := pwSymData_C1
      a := aGood
      ha := isExactTransportSymbol_aGood
      N := 1
      exp := witnessExp
      comm_limit := by rw [htr]; exact tendsto_const_nhds }
  have hb : ∀ z : Xs 4, z.1 = x0pt → (z.2 = om0 ∨ z.2 = om0') →
      exactBracket V.data.g V.a z = 8 := fun z h1 h2 => by
    show exactBracket (fun _ => (minkowskiMetric : LorentzMetric 4)) aGood z = 8
    rw [exactBracket_aGood h2, h1, fderiv_phiS_x0pt, fderiv_phiS_x0pt, dL_x0pt, dL_single0,
      dL_single1]
    norm_num
  have hdiff : Differentiable ℝ phiS := contDiff_phiS.differentiable (by simp)
  have hom : ellL (om0 : Rm 4) ≠ 0 := by
    have h0 : ellL (om0 : Rm 4) = ‖xi0‖⁻¹ * 2 := by
      have e : ellL (om0 : Rm 4) = (om0 : Rm 4) 0 + (om0 : Rm 4) 1 := rfl
      rw [e, om0_apply, om0_apply, xi0_apply, xi0_apply]; norm_num; ring
    rw [h0]
    have : ‖xi0‖ ≠ 0 := by
      intro h; have := norm_xi0_sq; rw [h] at this; norm_num at this
    positivity
  refine ⟨V, rfl, rfl, pwSymData_muPhys, ?_, by rw [pwSym_x0pt]; norm_num, ?_, ?_, ?_,
    hb _ rfl (Or.inl rfl), hb _ rfl (Or.inr rfl), V.integrable_bracket,
    integral_exactBracket_aGood⟩
  · exact muPhys_planeWave_ne_zero pwSym pwSym_ne_zero
  · show phiS x0pt * ellL (om0 : Rm 4) ≠ 0
    rw [phiS_x0pt]; exact mul_ne_zero (by norm_num) hom
  · intro h
    have := congrFun h 1
    rw [show symAx aGood (x0pt, om0) = symAx (fun p : Rm 4 × Rm 4 => phiS p.1 * ellL p.2)
      (x0pt, om0) from rfl, symAx_prod hdiff] at this
    simp only [fderiv_phiS_x0pt, dL_x0pt, dL_single1, Pi.zero_apply] at this
    exact hom (by nlinarith)
  · intro h
    have := congrFun h 0
    rw [show symAξ aGood (x0pt, om0) = symAξ (fun p : Rm 4 × Rm 4 => phiS p.1 * ellL p.2)
      (x0pt, om0) from rfl, symAξ_prod hdiff, phiS_x0pt] at this
    simp [ellL] at this

/-- **`planeWave_bad_symbol_transport_fails`** (`[C5]`, Codex's contrast): for the legitimate
transport symbol `a(x, ξ) = ρ(x) x⁰ ξ₀` (`ρ = 1` near `supp χ`) the bracket is integrable and
`∫ {q_η, a} dμ_phys = −½ ∫ |χ|² ≠ 0`. Consequently the compactly supported plane wave (which is
not an exact vacuum sequence) admits **no** `GaugeFreeTransportExact` package with this symbol and
a vanishing cubic: global transport genuinely constrains `μ_phys`. -/
theorem planeWave_bad_symbol_transport_fails :
    Integrable (exactBracket pwSymData.g aBad) pwSymData.muPhys ∧
      ∫ z, exactBracket pwSymData.g aBad z ∂pwSymData.muPhys =
        -(1 / 2 * ∫ x, ‖pwSym x‖ ^ 2) ∧
      ∫ z, exactBracket pwSymData.g aBad z ∂pwSymData.muPhys ≠ 0 ∧
      ¬ ∃ V : GaugeFreeTransportExact 4, V.data = pwSymData ∧ V.a = aBad ∧
        Tendsto V.exp.cubic atTop (𝓝 0) := by
  have hpos := integral_normSq_pos pwSym pwSym_ne_zero
  have hne : ∫ z, exactBracket pwSymData.g aBad z ∂pwSymData.muPhys ≠ 0 := by
    rw [integral_exactBracket_aBad]; intro h; linarith
  refine ⟨integrable_exactBracket pwSymData pwSymData_C1 isExactTransportSymbol_aBad,
    integral_exactBracket_aBad, hne, ?_⟩
  rintro ⟨V, hV, ha, hc⟩
  have := (V.vacuum_transport hc).2.2
  rw [hV, ha] at this
  exact hne this

end PlaneWaveTransport

/-! ### `[M4]`: the first-variation remainder, uniformly in the test direction `V` -/

section UniformRemainder

open Finset

variable {m : ℕ}

/-- The `ℓ¹` size `Σ |V_{ac}|` of a matrix. -/
def matAbs (V : Mat m) : ℝ := ∑ a, ∑ c, |V a c|

lemma matAbs_nonneg (V : Mat m) : 0 ≤ matAbs V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma dRem_add_dir (A H V V' : Mat m) (X Y : Arr m) :
    dRem A H (V + V') X Y = dRem A H V X Y + dRem A H V' X Y := by
  simp only [dRem, dCform_add_dir]; ring

lemma dRem_smul_dir (A H V : Mat m) (r : ℝ) (X Y : Arr m) :
    dRem A H (r • V) X Y = r * dRem A H V X Y := by
  simp only [dRem, dCform_smul_dir]; ring

lemma mat_eq_sum (V : Mat m) : V = ∑ a, ∑ c, V a c • Matrix.single a c (1 : ℝ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single V]
  simp [Matrix.smul_single]

/-- A functional linear in a matrix is bounded by its values on the matrix units. -/
lemma abs_linMat_le (f : Mat m → ℝ) (hadd : ∀ V V', f (V + V') = f V + f V')
    (hsm : ∀ (r : ℝ) V, f (r • V) = r * f V) {K : ℝ}
    (hK : ∀ a c, |f (Matrix.single a c 1)| ≤ K) (V : Mat m) : |f V| ≤ K * matAbs V := by
  let L : Mat m →ₗ[ℝ] ℝ :=
    { toFun := f, map_add' := hadd, map_smul' := fun r V => by simp [hsm] }
  have hexp : f V = ∑ a, ∑ c, V a c * f (Matrix.single a c 1) := by
    show L V = _
    conv_lhs => rw [mat_eq_sum V]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hexp, matAbs, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK a c) (abs_nonneg _)

/-- **`firstVar_remainder_uniform_V`** (`[M4]`): the remainder of the coordinate first-variation
identity is bounded with a constant `K` and a neighbourhood of `H = 0` **independent of the test
direction `V`**, the dependence on `V` being linear through its `ℓ¹` size:
`|½𝔡(A, H, V)(X₀ + Y, X₀ + Y) + 𝔠(A, H)(X₀ + Y, Z)|
≤ K (|V|₁ ‖H‖ (|X₀|₁ + |Y|₁)² + ‖H‖² (|X₀|₁ + |Y|₁) |Z|₁)`.
(The `𝔠` term does not involve `V`, so it carries no factor `|V|₁`.) -/
theorem firstVar_remainder_uniform_V {A : Mat m} (hA : A.det ≠ 0) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ), ∀ (V : Mat m) (X₀ Y Z : Arr m),
      |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y) / 2 + cRem A (Matrix.of M) (X₀ + Y) Z|
        ≤ K * (matAbs V * ‖M‖ * (arrAbs X₀ + arrAbs Y) ^ 2
          + ‖M‖ ^ 2 * (arrAbs X₀ + arrAbs Y) * arrAbs Z) := by
  have hunit : ∀ i : Fin m × Fin m, ∃ K, 0 ≤ K ∧ ∀ᶠ M in 𝓝 (0 : Fin m → Fin m → ℝ),
      ∀ X Y : Arr m, |dRem A (Matrix.of M) (Matrix.single i.1 i.2 1) X Y|
        ≤ K * ‖M‖ * arrAbs X * arrAbs Y := fun i => dRem_bound hA _
  choose K hK0 hK using hunit
  obtain ⟨K₂, hK₂0, hK₂⟩ := cRem_bound hA
  have hK₁0 : 0 ≤ ∑ i, K i := sum_nonneg fun i _ => hK0 i
  refine ⟨(∑ i, K i) + K₂, by positivity, ?_⟩
  filter_upwards [eventually_all.2 hK, hK₂] with M h1 h2 V X₀ Y Z
  set K₁ := ∑ i, K i
  set S := arrAbs X₀ + arrAbs Y
  have hs : arrAbs (X₀ + Y) ≤ S := arrAbs_add_le X₀ Y
  have hn := arrAbs_nonneg (X₀ + Y)
  have hMn := norm_nonneg M
  have hV := matAbs_nonneg V
  have hZ := arrAbs_nonneg Z
  have hS : 0 ≤ S := hn.trans hs
  have hd : |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y)|
      ≤ K₁ * ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y) * matAbs V := by
    refine abs_linMat_le (fun V => dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y))
      (fun V V' => dRem_add_dir _ _ _ _ _ _) (fun r V => dRem_smul_dir _ _ _ _ _ _)
      (fun a c => (h1 (a, c) _ _).trans ?_) V
    have : K (a, c) ≤ K₁ := single_le_sum (fun i _ => hK0 i) (mem_univ _)
    have : 0 ≤ ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y) := by positivity
    calc K (a, c) * ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y)
        = K (a, c) * (‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y)) := by ring
      _ ≤ K₁ * (‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y)) := by gcongr
      _ = _ := by ring
  have hsq : arrAbs (X₀ + Y) * arrAbs (X₀ + Y) ≤ S * S := mul_le_mul hs hs hn hS
  have f1 : K₁ * ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y) * matAbs V
      ≤ K₁ * (matAbs V * ‖M‖ * S ^ 2) := by
    calc K₁ * ‖M‖ * arrAbs (X₀ + Y) * arrAbs (X₀ + Y) * matAbs V
        = (K₁ * ‖M‖ * matAbs V) * (arrAbs (X₀ + Y) * arrAbs (X₀ + Y)) := by ring
      _ ≤ (K₁ * ‖M‖ * matAbs V) * (S * S) := by gcongr
      _ = _ := by ring
  have e2 := h2 (X₀ + Y) Z
  have f2 : K₂ * ‖M‖ ^ 2 * arrAbs (X₀ + Y) * arrAbs Z ≤ K₂ * (‖M‖ ^ 2 * S * arrAbs Z) := by
    calc K₂ * ‖M‖ ^ 2 * arrAbs (X₀ + Y) * arrAbs Z
        ≤ K₂ * ‖M‖ ^ 2 * S * arrAbs Z := by gcongr
      _ = _ := by ring
  have hA1 : 0 ≤ matAbs V * ‖M‖ * S ^ 2 := by positivity
  have hA2 : 0 ≤ ‖M‖ ^ 2 * S * arrAbs Z := by positivity
  have hdA := abs_nonneg (dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y))
  calc |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y) / 2 + cRem A (Matrix.of M) (X₀ + Y) Z|
      ≤ |dRem A (Matrix.of M) V (X₀ + Y) (X₀ + Y)| / 2 + |cRem A (Matrix.of M) (X₀ + Y) Z| := by
        rw [← abs_two, ← abs_div, abs_two]; exact abs_add_le _ _
    _ ≤ K₁ * (matAbs V * ‖M‖ * S ^ 2) + K₂ * (‖M‖ ^ 2 * S * arrAbs Z) := by linarith
    _ ≤ (K₁ + K₂) * (matAbs V * ‖M‖ * S ^ 2 + ‖M‖ ^ 2 * S * arrAbs Z) := by nlinarith

end UniformRemainder

/-! ### `[C2]`/`[M4]`: the coordinate divergence form `(M6)` with its `O(1 + |∂h|²)` forcing -/

section CoordM6

open Finset

variable {m : ℕ}

lemma Cform_smul_left (A : Mat m) (r : ℝ) (X Y : Arr m) :
    Cform A (r • X) Y = r * Cform A X Y := by
  simp only [Cform, Qpol, Q2_eq_Q2tri, Q2tri_smul_left, Q2tri_smul_right]; ring

lemma Cform_smul_right (A : Mat m) (r : ℝ) (X Y : Arr m) :
    Cform A X (r • Y) = r * Cform A X Y := by
  simp only [Cform, Qpol, Q2_eq_Q2tri, Q2tri_smul_left, Q2tri_smul_right]; ring

/-- A functional linear in an array is the sum of its values on the unit arrays. -/
lemma lin_arr_expand (B : Arr m → ℝ) (hadd : ∀ X Y, B (X + Y) = B X + B Y)
    (hsm : ∀ (r : ℝ) X, B (r • X) = r * B X) (W : Arr m) :
    B W = ∑ β, ∑ e, ∑ d, W β e d * B (unitArr β e d) := by
  let L : Arr m →ₗ[ℝ] ℝ :=
    { toFun := B, map_add' := hadd, map_smul' := fun r X => by simp [hsm] }
  show L W = _
  conv_lhs => rw [arr_eq_sum W]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- **The metric derivative of `C` along a general path** of invertible matrices. -/
lemma hasDerivAt_Cform_path {Ap : ℝ → Mat m} {A' : Mat m} (hA : HasMatDeriv Ap A')
    (h0 : (Ap 0).det ≠ 0) (X Y : Arr m) :
    HasDerivAt (fun t => Cform (Ap t) X Y) (dCform (Ap 0) A' X Y) 0 := by
  have hG := hasMatDeriv_inv_path hA h0
  have hj := hasDerivAt_sqrt_abs_det_path hA h0
  have h := hj.fun_mul ((hasDerivAt_Q2_path hG X Y).fun_add (hasDerivAt_Q2_path hG Y X))
  refine h.congr_deriv ?_
  simp only [dCform]

/-- **The product rule for the `(M6)` flux** `t ↦ C(A(t))(U, W(t))`. -/
lemma hasDerivAt_Cform_arrPath {Ap : ℝ → Mat m} {A' : Mat m} {Wp : ℝ → Arr m} {W' : Arr m}
    (hA : HasMatDeriv Ap A') (h0 : (Ap 0).det ≠ 0)
    (hW : ∀ c, HasMatDeriv (fun t => Wp t c) (W' c)) (U : Arr m) :
    HasDerivAt (fun t => Cform (Ap t) U (Wp t)) (dCform (Ap 0) A' U (Wp 0) + Cform (Ap 0) U W')
      0 := by
  have he : (fun t => Cform (Ap t) U (Wp t)) =
      fun t => ∑ β, ∑ e, ∑ d, Wp t β e d * Cform (Ap t) U (unitArr β e d) :=
    funext fun t => lin_arr_expand _ (Cform_add_right _ _) (fun r X => Cform_smul_right _ r _ X) _
  have h : HasDerivAt (fun t => ∑ β, ∑ e, ∑ d, Wp t β e d * Cform (Ap t) U (unitArr β e d))
      (∑ β, ∑ e, ∑ d, (W' β e d * Cform (Ap 0) U (unitArr β e d)
        + Wp 0 β e d * dCform (Ap 0) A' U (unitArr β e d))) 0 :=
    HasDerivAt.fun_sum fun β _ => HasDerivAt.fun_sum fun e _ => HasDerivAt.fun_sum fun d _ =>
      (hW β e d).fun_mul (hasDerivAt_Cform_path hA h0 U _)
  rw [he]
  refine h.congr_deriv ?_
  rw [lin_arr_expand (dCform (Ap 0) A' U) (dCform_add_right _ _ _)
    (fun r X => dCform_smul_right _ _ r _ X) (Wp 0),
    lin_arr_expand (Cform (Ap 0) U) (Cform_add_right _ _) (fun r X => Cform_smul_right _ r _ X) W']
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The `(M6)` flux component `(C^{αβ}(G) ∂_β f)_E = C(G)(E^α_E, ∂f)` (`E^α_E` the unit array). -/
def coordFlux (G f : (Fin m → ℝ) → Mat m) (α : Fin m) (E : Fin m × Fin m) (x : Fin m → ℝ) : ℝ :=
  Cform (G x) (unitArr α E.1 E.2) (dgF f x)

/-- The coordinate divergence `∂_α(C^{αβ}(G) ∂_β f)_E`. -/
def coordDiv (G f : (Fin m → ℝ) → Mat m) (E : Fin m × Fin m) (x : Fin m → ℝ) : ℝ :=
  ∑ α, pdv α (coordFlux G f α E) x

/-- The coordinate Euler–Lagrange expression of `½ C(g) ∂g ∂g` in the component `g_E`,
`½ ∂_{g_E} C (∂g, ∂g) − ∂_α(C^{αβ}(g) ∂_β g)_E`. -/
def coordEL (G : (Fin m → ℝ) → Mat m) (E : Fin m × Fin m) (x : Fin m → ℝ) : ℝ :=
  dCform (G x) (Matrix.single E.1 E.2 1) (dgF G x) (dgF G x) / 2 - coordDiv G G E x

/-- The `(M6)` forcing `F_i = ½ dC_{g_i}[E](∂g_i, ∂g_i) − ∂_α(C^{αβ}(g_i) ∂_β g)_E`. -/
def coordF (G g : (Fin m → ℝ) → Mat m) (E : Fin m × Fin m) (x : Fin m → ℝ) : ℝ :=
  dCform (G x) (Matrix.single E.1 E.2 1) (dgF G x) (dgF G x) / 2 - coordDiv G g E x

/-- The pointwise form of the forcing, in terms of the jets `A = g_i(x)`, `X₀ = ∂g(x)`,
`Y = ∂h(x)`, `Z = ∂²g(x)`. -/
def Fpt (A : Mat m) (X₀ Y : Arr m) (Z : Fin m → Arr m) (E : Fin m × Fin m) : ℝ :=
  dCform A (Matrix.single E.1 E.2 1) (X₀ + Y) (X₀ + Y) / 2 -
    ∑ α, (dCform A ((X₀ + Y) α) (unitArr α E.1 E.2) X₀ + Cform A (unitArr α E.1 E.2) (Z α))

/-- **The divergence of the flux** by the chain rule:
`∂_α(C(G) E^α ∂f) = dC_G[∂_α G](E^α, ∂f) + C(G)(E^α, ∂_α∂f)`. -/
lemma coordDiv_eq {G f : (Fin m → ℝ) → Mat m} (hG : ∀ a b, ContDiff ℝ 2 fun y => G y a b)
    (hf : ∀ a b, ContDiff ℝ 2 fun y => f y a b) {x : Fin m → ℝ} (hx : (G x).det ≠ 0)
    (E : Fin m × Fin m) :
    coordDiv G f E x = ∑ α, (dCform (G x) (dgF G x α) (unitArr α E.1 E.2) (dgF f x)
      + Cform (G x) (unitArr α E.1 E.2) (ddgF f x α)) := by
  refine sum_congr rfl fun α _ => ?_
  have h0 : ((fun t : ℝ => G (x + t • Pi.single α 1)) 0).det ≠ 0 := by simpa using hx
  have h := hasDerivAt_Cform_arrPath (hasMatDeriv_g_line (x := x) hG α) h0
    (fun c => hasMatDeriv_dgF_line (x := x) hf α c) (unitArr α E.1 E.2)
  simp only [zero_smul, add_zero] at h
  exact h.deriv

lemma pdv_add {F₁ F₂ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (h₁ : DifferentiableAt ℝ F₁ x)
    (h₂ : DifferentiableAt ℝ F₂ x) (i : Fin m) :
    pdv i (fun y => F₁ y + F₂ y) x = pdv i F₁ x + pdv i F₂ x := by
  rw [pdv_eq_fderiv (F := fun y => F₁ y + F₂ y) (h₁.add h₂), pdv_eq_fderiv h₁, pdv_eq_fderiv h₂,
    (h₁.hasFDerivAt.fun_add h₂.hasFDerivAt).fderiv]
  rfl

lemma dgF_add {g h : (Fin m → ℝ) → Mat m} (hg : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hh : ∀ a b, ContDiff ℝ 2 fun y => h y a b) (x : Fin m → ℝ) :
    dgF (g + h) x = dgF g x + dgF h x := by
  funext c; ext a b
  exact pdv_add ((hg a b).differentiable (by norm_num) x)
    ((hh a b).differentiable (by norm_num) x) c

lemma ddgF_add {g h : (Fin m → ℝ) → Mat m} (hg : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hh : ∀ a b, ContDiff ℝ 2 fun y => h y a b) (x : Fin m → ℝ) :
    ddgF (g + h) x = ddgF g x + ddgF h x := by
  funext e c; ext a b
  have hin : (fun y => pdv c (fun z => (g + h) z a b) y) =
      fun y => pdv c (fun z => g z a b) y + pdv c (fun z => h z a b) y :=
    funext fun y => pdv_add ((hg a b).differentiable (by norm_num) y)
      ((hh a b).differentiable (by norm_num) y) c
  show pdv e (fun y => pdv c (fun z => (g + h) z a b) y) x = _
  rw [hin]
  exact pdv_add (differentiable_pdv (hg a b) c x) (differentiable_pdv (hh a b) c x) e

lemma contDiff_add_entries {g h : (Fin m → ℝ) → Mat m} (hg : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hh : ∀ a b, ContDiff ℝ 2 fun y => h y a b) (a b : Fin m) :
    ContDiff ℝ 2 fun y => (g + h) y a b := (hg a b).add (hh a b)

/-- **The coordinate divergence form `(M6)`** (exact part): for `g_i = g + h` of class `C²` with
`g_i(x)` invertible, the vacuum Euler–Lagrange equation `coordEL g_i = 0` at `x` gives
`∂_α(C^{αβ}(g_i) ∂_β h)_E = F_i`. -/
theorem coord_divergence_identity {g h : (Fin m → ℝ) → Mat m}
    (hg : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (hh : ∀ a b, ContDiff ℝ 2 fun y => h y a b)
    {x : Fin m → ℝ} (hx : ((g + h) x).det ≠ 0) (E : Fin m × Fin m)
    (hEL : coordEL (g + h) E x = 0) :
    coordDiv (g + h) h E x = coordF (g + h) g E x := by
  have hgh := contDiff_add_entries hg hh
  have hsplit : coordDiv (g + h) (g + h) E x = coordDiv (g + h) g E x + coordDiv (g + h) h E x := by
    rw [coordDiv_eq hgh hgh hx, coordDiv_eq hgh hg hx, coordDiv_eq hgh hh hx, ← sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [dgF_add hg hh x, ddgF_add hg hh x]
    simp only [Pi.add_apply, dCform_add_right, Cform_add_right]
    ring
  simp only [coordEL, coordF] at hEL ⊢
  linarith

/-- The forcing in jet form. -/
lemma coordF_eq_Fpt {g h : (Fin m → ℝ) → Mat m}
    (hg : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (hh : ∀ a b, ContDiff ℝ 2 fun y => h y a b)
    {x : Fin m → ℝ} (hx : ((g + h) x).det ≠ 0) (E : Fin m × Fin m) :
    coordF (g + h) g E x = Fpt ((g + h) x) (dgF g x) (dgF h x) (ddgF g x) E := by
  rw [coordF, Fpt, coordDiv_eq (contDiff_add_entries hg hh) hg hx, dgF_add hg hh x]

/-! #### Uniform bounds on `{‖A‖_∞ ≤ R, |det A| ≥ δ}` -/

lemma continuousAt_of_shift {F : Mat m → ℝ} {M₀ : Fin m → Fin m → ℝ}
    (h : ContinuousAt (fun M : Fin m → Fin m → ℝ => F (Matrix.of M₀ + Matrix.of M)) 0) :
    ContinuousAt (fun M : Fin m → Fin m → ℝ => F (Matrix.of M)) M₀ := by
  have hs : ContinuousAt (fun M : Fin m → Fin m → ℝ => M - M₀) M₀ :=
    (continuous_sub_right M₀).continuousAt
  have hc := ContinuousAt.comp_of_eq h hs (by simp)
  refine hc.congr (Eventually.of_forall fun M => ?_)
  simp only [Function.comp_apply]
  congr 1
  ext a b
  simp

/-- A function continuous near every invertible matrix is bounded on the compact set
`{‖A‖_∞ ≤ R, |det A| ≥ δ}`. -/
lemma exists_bound_on_invertible (R δ : ℝ) (hδ : 0 < δ) (F : Mat m → ℝ)
    (hF : ∀ M₀ : Fin m → Fin m → ℝ, (Matrix.of M₀).det ≠ 0 →
      ContinuousAt (fun M : Fin m → Fin m → ℝ => F (Matrix.of M)) M₀) :
    ∃ C, 0 ≤ C ∧ ∀ M : Fin m → Fin m → ℝ, ‖M‖ ≤ R → δ ≤ |(Matrix.of M).det| →
      |F (Matrix.of M)| ≤ C := by
  set S : Set (Fin m → Fin m → ℝ) := {M | ‖M‖ ≤ R} ∩ {M | δ ≤ |detArr M|}
  have hcl : IsClosed S :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp differentiable_detArr.continuous))
  have hbd : Bornology.IsBounded S :=
    (Metric.isBounded_closedBall (x := (0 : Fin m → Fin m → ℝ)) (r := R)).subset
      fun M hM => by rw [mem_closedBall_zero_iff]; exact hM.1
  have hco : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hcont : ContinuousOn (fun M : Fin m → Fin m → ℝ => F (Matrix.of M)) S :=
    fun M hM => (hF M (by
      intro h0; have h' : δ ≤ |detArr M| := hM.2
      simp only [detArr, h0, abs_zero] at h'
      linarith)).continuousWithinAt
  obtain ⟨C, hC⟩ := hco.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun M h1 h2 => ?_⟩
  have := hC M ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma continuousAt_dCform_entry (V : Mat m) (X Y : Arr m) (M₀ : Fin m → Fin m → ℝ)
    (h0 : (Matrix.of M₀).det ≠ 0) :
    ContinuousAt (fun M : Fin m → Fin m → ℝ => dCform (Matrix.of M) V X Y) M₀ :=
  continuousAt_of_shift (F := fun A => dCform A V X Y)
    (contDiffAt_dCform h0 V X Y).continuousAt

lemma continuousAt_Cform_entry (X Y : Arr m) (M₀ : Fin m → Fin m → ℝ)
    (h0 : (Matrix.of M₀).det ≠ 0) :
    ContinuousAt (fun M : Fin m → Fin m → ℝ => Cform (Matrix.of M) X Y) M₀ :=
  continuousAt_of_shift (F := fun A => Cform A X Y) (contDiffAt_Cform h0 X Y).continuousAt

lemma arrAbs_unitArr (α a c : Fin m) : arrAbs (unitArr α a c) = 1 := by
  simp only [arrAbs, unitArr]
  rw [sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  rw [sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp

lemma matAbs_single (a c : Fin m) : matAbs (Matrix.single a c (1 : ℝ)) = 1 := by
  simp only [matAbs]
  rw [sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
  simp

lemma matAbs_le_arrAbs (X : Arr m) (α : Fin m) : matAbs (X α) ≤ arrAbs X :=
  single_le_sum (f := fun β => matAbs (X β)) (fun _ _ => matAbs_nonneg _) (mem_univ α)

/-- **Uniform trilinear bound for `dC`** on `{‖A‖_∞ ≤ R, |det A| ≥ δ}`. -/
lemma dCform_uniform_bound (R δ : ℝ) (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ M : Fin m → Fin m → ℝ, ‖M‖ ≤ R → δ ≤ |(Matrix.of M).det| →
      ∀ (V : Mat m) (X Y : Arr m),
        |dCform (Matrix.of M) V X Y| ≤ K * matAbs V * arrAbs X * arrAbs Y := by
  have hu : ∀ i : (Fin m × Fin m) × (Fin m × Fin m × Fin m) × (Fin m × Fin m × Fin m),
      ∃ C, 0 ≤ C ∧ ∀ M : Fin m → Fin m → ℝ, ‖M‖ ≤ R → δ ≤ |(Matrix.of M).det| →
        |dCform (Matrix.of M) (Matrix.single i.1.1 i.1.2 1) (unitArr i.2.1.1 i.2.1.2.1 i.2.1.2.2)
          (unitArr i.2.2.1 i.2.2.2.1 i.2.2.2.2)| ≤ C := fun i =>
    exists_bound_on_invertible R δ hδ (fun A => dCform A (Matrix.single i.1.1 i.1.2 1)
      (unitArr i.2.1.1 i.2.1.2.1 i.2.1.2.2) (unitArr i.2.2.1 i.2.2.2.1 i.2.2.2.2))
      fun M₀ h0 => continuousAt_dCform_entry _ _ _ M₀ h0
  choose C hC0 hC using hu
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hC0 i, fun M h1 h2 V X Y => ?_⟩
  have hle : ∀ i, C i ≤ ∑ i, C i := fun i => single_le_sum (fun j _ => hC0 j) (mem_univ i)
  have hunit : ∀ a c, |dCform (Matrix.of M) (Matrix.single a c 1) X Y|
      ≤ (∑ i, C i) * arrAbs X * arrAbs Y := fun a c =>
    abs_bilin_le (dCform (Matrix.of M) (Matrix.single a c 1)) (dCform_add_left _ _)
      (dCform_smul_left _ _) (dCform_add_right _ _) (dCform_smul_right _ _) (fun α a' c' β e d =>
        (hC ((a, c), (α, a', c'), (β, e, d)) M h1 h2).trans (hle _)) X Y
  have := abs_linMat_le (fun V => dCform (Matrix.of M) V X Y)
    (fun V V' => dCform_add_dir _ _ _ _ _) (fun r V => dCform_smul_dir _ _ _ _ _) hunit V
  calc |dCform (Matrix.of M) V X Y| ≤ (∑ i, C i) * arrAbs X * arrAbs Y * matAbs V := this
    _ = _ := by ring

/-- **Uniform bilinear bound for `C`** on `{‖A‖_∞ ≤ R, |det A| ≥ δ}`. -/
lemma Cform_uniform_bound (R δ : ℝ) (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ M : Fin m → Fin m → ℝ, ‖M‖ ≤ R → δ ≤ |(Matrix.of M).det| →
      ∀ X Y : Arr m, |Cform (Matrix.of M) X Y| ≤ K * arrAbs X * arrAbs Y := by
  have hu : ∀ i : (Fin m × Fin m × Fin m) × (Fin m × Fin m × Fin m),
      ∃ C, 0 ≤ C ∧ ∀ M : Fin m → Fin m → ℝ, ‖M‖ ≤ R → δ ≤ |(Matrix.of M).det| →
        |Cform (Matrix.of M) (unitArr i.1.1 i.1.2.1 i.1.2.2) (unitArr i.2.1 i.2.2.1 i.2.2.2)|
          ≤ C := fun i =>
    exists_bound_on_invertible R δ hδ (fun A => Cform A (unitArr i.1.1 i.1.2.1 i.1.2.2)
      (unitArr i.2.1 i.2.2.1 i.2.2.2)) fun M₀ h0 => continuousAt_Cform_entry _ _ M₀ h0
  choose C hC0 hC using hu
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hC0 i, fun M h1 h2 X Y => ?_⟩
  exact abs_bilin_le (Cform (Matrix.of M)) (Cform_add_left _) (Cform_smul_left _) (Cform_add_right _)
    (Cform_smul_right _) (fun α a c β e d => (hC ((α, a, c), (β, e, d)) M h1 h2).trans
      (single_le_sum (fun j _ => hC0 j) (mem_univ _))) X Y

/-- **`|F_i| ≲ 1 + |∂h|²`, uniformly**: a single constant `K = K(m, R, δ)` bounds the pointwise
forcing for every jet with `‖g_i(x)‖_∞ ≤ R`, `|det g_i(x)| ≥ δ` (equivalently `g_i, g_i⁻¹` bounded),
`|∂g(x)|₁ ≤ R` and `|∂²g(x)|₁ ≤ R` (`g` bounded in `C²`). -/
theorem Fpt_uniform_bound (R δ : ℝ) (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ (A : Mat m) (X₀ Y : Arr m) (Z : Fin m → Arr m) (E : Fin m × Fin m),
      ‖toArr A‖ ≤ R → δ ≤ |A.det| → arrAbs X₀ ≤ R → (∀ α, arrAbs (Z α) ≤ R) →
        |Fpt A X₀ Y Z E| ≤ K * (1 + arrAbs Y ^ 2) := by
  obtain ⟨Kd, hKd0, hKd⟩ := dCform_uniform_bound (m := m) R δ hδ
  obtain ⟨Kc, hKc0, hKc⟩ := Cform_uniform_bound (m := m) R δ hδ
  set K₀ := Kd * (R + 1) ^ 2 / 2 + m * (Kd * (R + 1) * R + Kc * R)
  refine ⟨2 * |K₀|, by positivity, fun A X₀ Y Z E h1 h2 hX hZ => ?_⟩
  have hR : 0 ≤ R := (arrAbs_nonneg X₀).trans hX
  set y := arrAbs Y
  have hy : 0 ≤ y := arrAbs_nonneg Y
  have hT : arrAbs (X₀ + Y) ≤ (R + 1) * (1 + y) := by
    have := arrAbs_add_le X₀ Y; nlinarith
  have hTn := arrAbs_nonneg (X₀ + Y)
  have hdA := hKd (toArr A) h1 h2
  have hcA := hKc (toArr A) h1 h2
  have t1 : |dCform A (Matrix.single E.1 E.2 1) (X₀ + Y) (X₀ + Y) / 2|
      ≤ Kd * (R + 1) ^ 2 / 2 * (1 + y) ^ 2 := by
    have h := hdA (Matrix.single E.1 E.2 1) (X₀ + Y) (X₀ + Y)
    rw [matAbs_single, mul_one] at h
    rw [abs_div, abs_two]
    have : Kd * arrAbs (X₀ + Y) * arrAbs (X₀ + Y) ≤ Kd * ((R + 1) * (1 + y)) * ((R + 1) * (1 + y)) := by
      gcongr
    have e : Kd * ((R + 1) * (1 + y)) * ((R + 1) * (1 + y)) = Kd * (R + 1) ^ 2 * (1 + y) ^ 2 := by
      ring
    have h' : |dCform A (Matrix.single E.1 E.2 1) (X₀ + Y) (X₀ + Y)| ≤ Kd * (R + 1) ^ 2 * (1 + y) ^ 2 :=
      h.trans (this.trans e.le)
    linarith
  have t2 : ∀ α, |dCform A ((X₀ + Y) α) (unitArr α E.1 E.2) X₀ + Cform A (unitArr α E.1 E.2) (Z α)|
      ≤ (Kd * (R + 1) * R + Kc * R) * (1 + y) ^ 2 := fun α => by
    have ha := hdA ((X₀ + Y) α) (unitArr α E.1 E.2) X₀
    have hb := hcA (unitArr α E.1 E.2) (Z α)
    rw [arrAbs_unitArr, mul_one] at ha
    rw [arrAbs_unitArr, mul_one] at hb
    have hmX := (matAbs_le_arrAbs (X₀ + Y) α).trans hT
    have h1y : 1 ≤ (1 + y) ^ 2 := by nlinarith
    have hlin : (1 + y) ≤ (1 + y) ^ 2 := by nlinarith
    have ha' : |dCform A ((X₀ + Y) α) (unitArr α E.1 E.2) X₀| ≤ Kd * (R + 1) * R * (1 + y) ^ 2 := by
      have hm0 := matAbs_nonneg ((X₀ + Y) α)
      have hX0 := arrAbs_nonneg X₀
      calc |dCform A ((X₀ + Y) α) (unitArr α E.1 E.2) X₀|
          ≤ Kd * matAbs ((X₀ + Y) α) * arrAbs X₀ := ha
        _ ≤ Kd * ((R + 1) * (1 + y)) * R := by gcongr
        _ = Kd * (R + 1) * R * (1 + y) := by ring
        _ ≤ Kd * (R + 1) * R * (1 + y) ^ 2 := by gcongr
    have hb' : |Cform A (unitArr α E.1 E.2) (Z α)| ≤ Kc * R * (1 + y) ^ 2 := by
      calc |Cform A (unitArr α E.1 E.2) (Z α)| ≤ Kc * arrAbs (Z α) := hb
        _ ≤ Kc * R := by gcongr; exact hZ α
        _ ≤ Kc * R * (1 + y) ^ 2 := by
          have : 0 ≤ Kc * R := by positivity
          nlinarith
    calc _ ≤ |dCform A ((X₀ + Y) α) (unitArr α E.1 E.2) X₀| + |Cform A (unitArr α E.1 E.2) (Z α)| :=
          abs_add_le _ _
      _ ≤ _ := by nlinarith
  have tsum : |∑ α, (dCform A ((X₀ + Y) α) (unitArr α E.1 E.2) X₀
      + Cform A (unitArr α E.1 E.2) (Z α))| ≤ m * ((Kd * (R + 1) * R + Kc * R) * (1 + y) ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun α _ => t2 α).trans ?_)
    simp
  have hsq : (1 + y) ^ 2 ≤ 2 * (1 + y ^ 2) := by nlinarith [sq_nonneg (1 - y)]
  have hK₀ : K₀ * (1 + y) ^ 2 ≤ |K₀| * (2 * (1 + y ^ 2)) := by
    calc K₀ * (1 + y) ^ 2 ≤ |K₀| * (1 + y) ^ 2 := by
          gcongr; exact le_abs_self _
      _ ≤ |K₀| * (2 * (1 + y ^ 2)) := by gcongr
  calc |Fpt A X₀ Y Z E|
      ≤ |dCform A (Matrix.single E.1 E.2 1) (X₀ + Y) (X₀ + Y) / 2| + |∑ α, (dCform A ((X₀ + Y) α)
          (unitArr α E.1 E.2) X₀ + Cform A (unitArr α E.1 E.2) (Z α))| := abs_sub _ _
    _ ≤ K₀ * (1 + y) ^ 2 := by
        have : K₀ * (1 + y) ^ 2 = Kd * (R + 1) ^ 2 / 2 * (1 + y) ^ 2
          + m * ((Kd * (R + 1) * R + Kc * R) * (1 + y) ^ 2) := by ring
        linarith
    _ ≤ 2 * |K₀| * (1 + y ^ 2) := by linarith

/-- **`coord_vacuum_divergence_form_M6`** (Lemma `lem:M6`, `[C2]`/`[M4]`): there is one constant
`K = K(m, R, δ)` such that for **every** pair `g, h` of class `C²` and every point `x` with
`g_i = g + h`:

* if the coordinate vacuum Euler–Lagrange equation `coordEL g_i = 0` holds at `x`, then
  `∂_α(C^{αβ}(g_i) ∂_β h)_E = F_i(x)_E` with
  `F_i = ½ dC_{g_i}[E](∂g_i, ∂g_i) − ∂_α(C^{αβ}(g_i) ∂_β g)_E`;
* whenever `‖g_i(x)‖_∞ ≤ R`, `|det g_i(x)| ≥ δ`, `|∂g(x)|₁ ≤ R`, `|∂²g(x)|₁ ≤ R`,
  `|F_i(x)_E| ≤ K (1 + |∂h(x)|₁²)`.

The constant is independent of `i`, `x`, `h`, so `F_i = O_{L^{p/2}_loc}(1)` whenever `∂h_i` is bounded
in `L^p_loc`. -/
theorem coord_vacuum_divergence_form_M6 (R δ : ℝ) (hδ : 0 < δ) :
    ∃ K, 0 ≤ K ∧ ∀ (g h : (Fin m → ℝ) → Mat m),
      (∀ a b, ContDiff ℝ 2 fun y => g y a b) → (∀ a b, ContDiff ℝ 2 fun y => h y a b) →
      ∀ x, ((g + h) x).det ≠ 0 →
        (∀ E, coordEL (g + h) E x = 0 → coordDiv (g + h) h E x = coordF (g + h) g E x) ∧
        (‖toArr ((g + h) x)‖ ≤ R → δ ≤ |((g + h) x).det| → arrAbs (dgF g x) ≤ R →
          (∀ α, arrAbs (ddgF g x α) ≤ R) →
            ∀ E, |coordF (g + h) g E x| ≤ K * (1 + arrAbs (dgF h x) ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := Fpt_uniform_bound (m := m) R δ hδ
  refine ⟨K, hK0, fun g h hg hh x hx => ⟨fun E hEL => coord_divergence_identity hg hh hx E hEL,
    fun h1 h2 h3 h4 E => ?_⟩⟩
  rw [coordF_eq_Fpt hg hh hx]
  exact hK _ _ _ _ E h1 h2 h3 h4

end CoordM6

end VacuumTransport.Microlocal
