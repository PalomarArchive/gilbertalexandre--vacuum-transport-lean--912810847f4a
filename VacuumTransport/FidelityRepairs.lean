module

public import VacuumTransport.CoordinateEinsteinM6M8
public import VacuumTransport.LpAndDiagonalCollar.FourierPDE
public import VacuumTransport.GeneralLorentzian.Null
public import VacuumTransport.HarmonicAnalysis.ConcreteM19AndCollar
public import VacuumTransport.ShrinkingBallConcrete

/-!
# Multiplier bounds, stress normalization and characteristic geometry

## Riesz–Thorin beyond simple functions

**`riesz_thorin_measurable`**: for an operator `S` on all functions, `ℂ`-linear modulo null sets on
measurable inputs (`IsAELinearOn`) and bounded `L^{p_j} → L^{q_j}` on measurable inputs
(`1 ≤ p₀ ≤ p₁ < ∞`, `1 ≤ q_j < ∞`, `σ`-finite target), `‖S f‖_{q_θ} ≤ M₀^{1−θ} M₁^θ ‖f‖_{p_θ}`
for **every** `f ∈ L^{p_θ}` (the simple-function theorem `riesz_thorin_interpolation` extended by
the large/small splitting of `f − s_n`).

## `[C6]`: Proposition 16 `(M12)` with `X₁ = −(1 − S_j)Λ⁻¹F`

`dyadic_telescope`, `tendsto_dyadic_tail` (the dyadic sum from `j + 1` telescopes to `1 − S_j`;
`dyadic_telescope_from`: from `j` it gives `1 − S_{j−1}`), and **`M12_repaired_tendsto_zero`**:
with the manuscript's sign, the `L^p` bound of `X₁` obtained **by subtraction**
`X₁ = (1 − S_j)P_b(D̂)u − X₂` (only `F ∈ L^{p/2}` is used), in both regimes `3 < p < 6` and `p ≥ 6`.

## The physical collar pairing

`triForm_re_eq_zero` gives the parity obstruction for odd real symbols on
real inputs. The homogeneous collar estimate controls the complex modulus.

## `[M3]`/`[M4]`: shrinking balls with differentiable fields and the forcing energy

`RepairedShrinkingBall` adds the forcing `F_i` with `∫ |F_i|^{p/2} ≤ M_F`; the
per-ball energies `ballEnergyF` include `ρ^{−m} ∫_{Q_k} |F|^{p/2}`;
**`energy_budget_forcing`** (`Σ ρ^m E_k ≤ C₃ + 3^m (M_p + M_F)`), `good_ball_rescaled_repaired`
(no separate differentiability hypothesis) and **`rescaled_forcing_bound`**
(`∫ |F̃_k|^{p/2} ≤ ρ^{p/2} Υ^p` on good balls).

## `[M6]`: the coefficient tensor `C_b^{αβ}` is paired in the transposed order

`SchwartzPDE.Ccoef b α β a c d e = PopL(e_α, e_β)(E_{ac})_{de}`. **`frobI_PopL`**: for symmetric
`G, U, W`, `⟨W, PopL(ξ, ζ) U⟩ = BformI G j ξ U ζ W` (`= BformI G j ζ W ξ U`, `BformI_swap`), so
**`Ccoef_eq_BformI_transpose`**: `Σ W_{de} U_{ac} C^{αβ}_{de,ac} = C^{αβ}(e_α ⊗ U, e_β ⊗ W)` with the
**amplitude `U` in the `ξ`-slot**. The other identification `BformI ξ W ζ U` is false
(`Ccoef_asymmetric_pairing`: at `ξ = e₁`, `ζ = e₂`, `W = e₁ ⊙ e₂`, `U = E₂₂` in Minkowski space the pairing
is `+½` while `BformI ξ W ζ U = −½`).

## `[M7]`: the normalization of the stress and the integrated dominant energy condition

The factor `¼` belongs to the physical measure. For a null covector
the stress tensor is `ξ ⊗ ξ`. The integrated dominant energy statement
includes both finite lower-integral and Bochner-integral bounds.

## `[M8]`: Lemma 31 off the diagonal, geometrically

`EinsteinExpansion.offdiag_smooth_covariance_ideal` covers the complement of
`Δ₀ = {b⁻¹(e, n) = 0 = q_b(n) = q_b(e)}` by definition. **`unit_pair_mem_Δ₀_iff`**: for Euclidean
unit covectors, `(e, n) ∈ Δ₀ ⟺ q_b(n) = 0 ∧ e = ±n` (two `b`-orthogonal null covectors are
collinear); **`lemma31_geometric_coverage`**: every Euclidean unit pair off the null diagonal
`{(±n, n) : q_b(n) = 0}` lies in one of the three open regions carrying smooth ideal coefficients.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal Matrix

noncomputable section

namespace VacuumTransport

/-! ### `[M6]`: the transposed coefficient pairing -/

section CoefTranspose

open Matrix SchwartzPDE

variable {m : ℕ}

/-- **`⟨W, PopL G j ξ ζ U⟩ = BformI G j ξ U ζ W`** for symmetric `G`, `U`, `W`: the polarized
Hessian operator is the `ξ ↔ U`, `ζ ↔ W` pairing of the two-covector form. -/
lemma frobI_PopL {G : Mat m} (hG : SymM G) (j : ℝ) (ξ ζ : Cov m) {U W : Mat m} (hU : SymM U)
    (hW : SymM W) : frobI W (PopL G j ξ ζ U) = BformI G j ξ U ζ W := by
  have hcW : ∀ x, contrI G W x = W *ᵥ (G *ᵥ x) := fun x => contrI_eq_mulVec x hG hW
  have hcU : ∀ x, contrI G U x = U *ᵥ (G *ᵥ x) := fun x => contrI_eq_mulVec x hG hU
  have e1 : (G *ᵥ ξ) ⬝ᵥ (W *ᵥ (G *ᵥ contrI G U ζ)) = bdotI G (contrI G U ζ) (contrI G W ξ) := by
    rw [hcW ξ, dotProduct_mulVec_symm _ _ hW, bdotI_eq_raised hG]
  have e2 : (G *ᵥ contrI G U ζ) ⬝ᵥ (W *ᵥ (G *ᵥ ξ)) = bdotI G (contrI G U ζ) (contrI G W ξ) := by
    rw [hcW ξ, bdotI_eq_raised hG]
  have e3 : frobI W (G * U * G) = ipbI G U W := by
    rw [ipbI_comm hG, ipbI_eq, hG.transpose_eq]
  have e4 : (G *ᵥ ξ) ⬝ᵥ (W *ᵥ (G *ᵥ ζ)) = bdotI G ξ (contrI G W ζ) := by
    rw [hcW ζ, bdotI_eq_raised hG]
  have e5 : frobI W G = trbI G W := by rw [trbI_eq, frobI_comm]
  have e6 : bdotI G ξ (contrI G U ζ) = bdotI G ζ (contrI G U ξ) := by
    rw [hcU ζ, hcU ξ, bdotI_eq_raised hG, bdotI_eq_raised hG, dotProduct_mulVec_symm _ _ hU]
  simp only [PopL, frobI_smul_right, frobI_add_right, frobI_sub_right, frobI_vecMulVec, e1, e2,
    e3, e4, e5, BformI, BcoreI]
  rw [e6]
  ring

/-- The two-covector form is symmetric under exchanging the two `(covector, amplitude)` slots. -/
lemma BformI_swap {G : Mat m} (hG : SymM G) (j : ℝ) (ξ ζ : Cov m) {U W : Mat m} (hU : SymM U)
    (hW : SymM W) : BformI G j ξ U ζ W = BformI G j ζ W ξ U := by
  have hcW : ∀ x, contrI G W x = W *ᵥ (G *ᵥ x) := fun x => contrI_eq_mulVec x hG hW
  have hcU : ∀ x, contrI G U x = U *ᵥ (G *ᵥ x) := fun x => contrI_eq_mulVec x hG hU
  have e1 : bdotI G (contrI G U ζ) (contrI G W ξ) = bdotI G (contrI G W ξ) (contrI G U ζ) :=
    bdotI_comm _ _ hG
  have e2 : bdotI G ξ ζ = bdotI G ζ ξ := bdotI_comm _ _ hG
  have e3 : ipbI G U W = ipbI G W U := ipbI_comm hG
  have e4 : bdotI G ζ (contrI G U ξ) = bdotI G ξ (contrI G U ζ) := by
    rw [hcU ζ, hcU ξ, bdotI_eq_raised hG, bdotI_eq_raised hG, dotProduct_mulVec_symm _ _ hU]
  have e5 : bdotI G ξ (contrI G W ζ) = bdotI G ζ (contrI G W ξ) := by
    rw [hcW ζ, hcW ξ, bdotI_eq_raised hG, bdotI_eq_raised hG, dotProduct_mulVec_symm _ _ hW]
  simp only [BformI, BcoreI]
  rw [e1, e2, e3, e4, e5]
  ring

/-- `PopL` is linear in the amplitude. -/
def PopLLin (G : Mat m) (j : ℝ) (ξ ζ : Cov m) : Mat m →ₗ[ℝ] Mat m where
  toFun U := PopL G j ξ ζ U
  map_add' U U' := by
    ext d e
    simp only [PopL, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
      mulVec_add, Pi.add_apply, contrI_add_left, trbI_add, bdotI_add_right, Matrix.mul_add,
      Matrix.add_mul, smul_eq_mul]; ring
  map_smul' r U := by
    ext d e
    simp only [PopL, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
      mulVec_smul, Pi.smul_apply, contrI_smul_left, trbI_smul, bdotI_smul_right,
      Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, RingHom.id_apply]; ring

lemma PopL_eq_sum_single (G : Mat m) (j : ℝ) (ξ ζ : Cov m) (U : Mat m) (d e : Fin m) :
    PopL G j ξ ζ U d e = ∑ a, ∑ c, U a c * PopL G j ξ ζ (Matrix.single a c 1) d e := by
  have h := congrArg (fun M => PopLLin G j ξ ζ M d e) (Matrix.matrix_eq_sum_single U)
  simp only [map_sum, Matrix.sum_apply] at h
  rw [show PopL G j ξ ζ U d e = PopLLin G j ξ ζ U d e from rfl, h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [show Matrix.single a c (U a c) = U a c • Matrix.single a c (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

/-- **`Ccoef_eq_BformI_transpose`** (`[M6]`): contracting the coefficient tensor
`(C_b^{αβ})_{de,ac} = Ccoef b α β a c d e` against symmetric `U` (input index `ac`) and `W`
(output index `de`) gives `C^{αβ}(e_α ⊗ U, e_β ⊗ W) = BformI b⁻¹ j_b e_α U e_β W`: the input
amplitude sits in the **first** (`ξ`) slot. -/
theorem Ccoef_eq_BformI_transpose [NeZero m] (b : LorentzMetric m) (α β : Fin m) {U W : Mat m}
    (hU : SymM U) (hW : SymM W) :
    ∑ d, ∑ e, W d e * ∑ a, ∑ c, U a c * Ccoef b α β a c d e
      = BformI b.inv b.jb (Pi.single α 1) U (Pi.single β 1) W := by
  rw [← frobI_PopL b.inv_symM b.jb _ _ hU hW, frobI]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [PopL_eq_sum_single]
  rfl

/-- **An asymmetric test of the coefficient slots**: in Minkowski space (`b⁻¹ = η`, `j = 1`), at `ξ = e₁`, `ζ = e₂`,
`W = e₁ ⊙ e₂`, `U = E₂₂`, the coefficient pairing is `+½ = BformI ξ U ζ W` while the
untransposed identification `BformI ξ W ζ U` equals `−½`. -/
theorem Ccoef_asymmetric_pairing :
    frobI (symI (Pi.single 1 1) (Pi.single 2 1))
        (PopL (bmat : Mat 4) 1 (Pi.single 1 1) (Pi.single 2 1) (Matrix.single 2 2 1)) = 1 / 2 ∧
      BformI (bmat : Mat 4) 1 (Pi.single 1 1) (Matrix.single 2 2 1) (Pi.single 2 1)
        (symI (Pi.single 1 1) (Pi.single 2 1)) = 1 / 2 ∧
      BformI (bmat : Mat 4) 1 (Pi.single 1 1) (symI (Pi.single 1 1) (Pi.single 2 1))
        (Pi.single 2 1) (Matrix.single 2 2 1) = -1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [frobI, PopL, BformI, BcoreI, bdotI, contrI, trbI, ipbI, symI, bmat, Fin.sum_univ_four,
    vecMulVec_apply, mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, η] <;> norm_num

end CoefTranspose

/-! ### `[M7]`: the stress normalization and the integrated dominant energy condition -/

section StressNormalization

variable {m : ℕ} [NeZero m]

/-- The integrand of the stress identity is `ξ^a ξ^b v_ab` with `ξ^a = b^{ab} ξ_b`. -/
lemma neg_dqMetric_eq_physStress (b : LorentzMetric m) (V : Mat m) (ξ : Cov m) :
    -dqMetric_g b V ξ = ∑ a, ∑ c, physStress (b.inv *ᵥ ξ) a c * V a c := by
  rw [Microlocal.neg_dqMetric_eq, bdot_g, contr_g, bdotI_eq, contrI_eq, ← Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, b.inv_symM.transpose_eq]
  simp only [physStress, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (V *ᵥ (b.inv *ᵥ ξ)) a = ∑ c, V a c * (b.inv *ᵥ ξ) c := rfl
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

open Microlocal in
/-- **`stress_identity_physStress`** (`[M7]`, first identity of `(M2)` with the manuscript's
normalization): `∫ G^{ab}(g) v_ab = ∫ ξ^a ξ^b v_ab dμ_phys`, with `ξ^a = g^{ab} ξ_b` and the physical
stress `ξ ⊗ ξ` — no factor `¼`. -/
theorem stress_identity_physStress (H : SymGaugeFreeData m) {v : Rm m → Mat m}
    (hv : Continuous v) (hvs : HasCompactSupport v) (hvsym : ∀ x, IsSymmM (v x)) :
    Integrable (fun z => ∑ a, ∑ c, physStress ((H.g z.1).inv *ᵥ cv (z.2 : Rm m)) a c *
      v z.1 a c) H.muPhys ∧
    H.defectStress v = ∫ z, ∑ a, ∑ c, physStress ((H.g z.1).inv *ᵥ cv (z.2 : Rm m)) a c
      * v z.1 a c ∂H.muPhys := by
  rw [H.defectStress_identity hv hvs hvsym]
  have he := Eventually.of_forall (f := ae H.muPhys) fun z =>
    neg_dqMetric_eq_physStress (H.g z.1) (v z.1) (cv (z.2 : Rm m))
  exact ⟨(H.integrable_contraction hv hvs).congr he, integral_congr_ae he⟩

/-- **Pointwise dominant energy for the physical stress**: `ξ(v) ξ(w) ≥ 0` for a null `ξ` and
future causal `v`, `w`. -/
lemma physStress_dominant (b : LorentzMetric m) {ξ : Cov m} (hq : qb_g b ξ = 0) (v w : Cov m)
    (hv : IsFutureCausal b v) (hw : IsFutureCausal b w) :
    0 ≤ ∑ α, ∑ β, physStress ξ α β * v α * w β := by
  exact (nullDust_stress b hq).2.2 v w hv hw

/-- The dominant energy condition `μ`-almost everywhere (no integrability needed). -/
theorem physStress_dominant_ae (g : (Fin m → ℝ) → LorentzMetric m)
    (μ : Measure ((Fin m → ℝ) × (Fin m → ℝ))) (hnull : ∀ᵐ z ∂μ, qb_g (g z.1) z.2 = 0)
    (v w : (Fin m → ℝ) → (Fin m → ℝ)) (hv : ∀ x, IsFutureCausal (g x) (v x))
    (hw : ∀ x, IsFutureCausal (g x) (w x)) :
    ∀ᵐ z ∂μ, 0 ≤ ∑ α, ∑ β, physStress z.2 α β * v z.1 α * w z.1 β := by
  filter_upwards [hnull] with z hz
  exact physStress_dominant (g z.1) hz _ _ (hv z.1) (hw z.1)

/-- **`physStress_dominant_integral`** (`[M7]`): under the **integrability hypothesis** the
integrated dominant energy is a genuine (non-vacuous) inequality: the Bochner integral equals the
finite lower integral of the a.e. nonnegative integrand, and is nonnegative. -/
theorem physStress_dominant_integral (g : (Fin m → ℝ) → LorentzMetric m)
    (μ : Measure ((Fin m → ℝ) × (Fin m → ℝ))) (hnull : ∀ᵐ z ∂μ, qb_g (g z.1) z.2 = 0)
    (v w : (Fin m → ℝ) → (Fin m → ℝ)) (hv : ∀ x, IsFutureCausal (g x) (v x))
    (hw : ∀ x, IsFutureCausal (g x) (w x))
    (hint : Integrable (fun z => ∑ α, ∑ β, physStress z.2 α β * v z.1 α * w z.1 β) μ) :
    (∫⁻ z, ENNReal.ofReal (∑ α, ∑ β, physStress z.2 α β * v z.1 α * w z.1 β) ∂μ) ≠ ∞ ∧
      ∫ z, ∑ α, ∑ β, physStress z.2 α β * v z.1 α * w z.1 β ∂μ
        = (∫⁻ z, ENNReal.ofReal (∑ α, ∑ β, physStress z.2 α β * v z.1 α * w z.1 β) ∂μ).toReal ∧
      0 ≤ ∫ z, ∑ α, ∑ β, physStress z.2 α β * v z.1 α * w z.1 β ∂μ := by
  have hae := physStress_dominant_ae g μ hnull v w hv hw
  refine ⟨hint.lintegral_lt_top.ne, integral_eq_lintegral_of_nonneg_ae hae
    hint.aestronglyMeasurable, integral_nonneg_of_ae hae⟩

end StressNormalization

/-! ### `[M8]`: the diagonal set `Δ₀` of Lemma 31 on Euclidean unit pairs -/

section Lemma31

variable {m : ℕ} [NeZero m] (b : LorentzMetric m)

lemma qb_g_add (x y : Cov m) : qb_g b (x + y) = qb_g b x + 2 * bdot_g b x y + qb_g b y := by
  simp only [qb_g, qbI, bdot_g, bdotI_add_left, bdotI_add_right, bdotI_comm y x b.inv_symM]; ring

lemma qb_g_neg (x : Cov m) : qb_g b (-x) = qb_g b x := by
  rw [show -x = (-1 : ℝ) • x by simp]
  simp only [qb_g, qbI, bdotI_smul_left, bdotI_smul_right]; ring

lemma bdot_g_neg_left (x y : Cov m) : bdot_g b (-x) y = -bdot_g b x y := by
  rw [show -x = (-1 : ℝ) • x by simp]
  simp only [bdot_g, bdotI_smul_left]; ring

/-- **The diagonal set on Euclidean unit pairs**: for `|e| = |n| = 1`,
`b⁻¹(e, n) = q_b(n) = q_b(e) = 0 ⟺ q_b(n) = 0 ∧ e = ±n` (two `b`-orthogonal null covectors are
collinear). -/
theorem unit_pair_mem_Δ₀_iff {e n : Cov m} (he : e ⬝ᵥ e = 1) (hn : n ⬝ᵥ n = 1) :
    (bdot_g b e n = 0 ∧ qb_g b n = 0 ∧ qb_g b e = 0) ↔ (qb_g b n = 0 ∧ (e = n ∨ e = -n)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : qb_g b (-(e + n)) = 0 := by rw [qb_g_neg, qb_g_add, h1, h2, h3]; ring
    obtain ⟨l, -, c₁, c₂, -, e₁, e₂, -⟩ :=
      null_triangle_collinear_g b h3 h2 h4 (by abel)
    refine ⟨h2, ?_⟩
    have hll : (c₂ * c₂) * (l ⬝ᵥ l) = 1 := by
      rw [← hn, e₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hee : (c₁ * c₁) * (l ⬝ᵥ l) = 1 := by
      rw [← he, e₁, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hsq : c₁ * c₁ = c₂ * c₂ := by
      have hl0 : l ⬝ᵥ l ≠ 0 := by intro h; rw [h, mul_zero] at hll; exact zero_ne_one hll
      exact mul_right_cancel₀ hl0 (hee.trans hll.symm)
    rcases mul_self_eq_mul_self_iff.1 hsq with h | h
    · left; rw [e₁, e₂, h]
    · right; rw [e₁, e₂, h, neg_smul]
  · rintro ⟨h2, h | h⟩
    · subst h; exact ⟨h2, h2, h2⟩
    · subst h
      refine ⟨?_, h2, by rw [qb_g_neg]; exact h2⟩
      rw [bdot_g_neg_left]
      show -qb_g b n = 0
      rw [h2, neg_zero]

/-- **`lemma31_geometric_coverage`** (`[M8]`): the three open regions
`{b⁻¹(e, n) ≠ 0}`, `{q_b(n) ≠ 0}`, `{q_b(e) ≠ 0}` carry smooth ideal coefficients and cover every
pair of Euclidean unit covectors **off the null diagonal** `{(±n, n) : q_b(n) = 0}`; by
`unit_pair_mem_Δ₀_iff` the null-diagonal pairs are exactly the uncovered ones. -/
theorem lemma31_geometric_coverage (hm : (m : ℝ) ≠ 2) (α β : ℝ) :
    IsOpen (region₁ b) ∧ IsOpen (region₂ b) ∧ IsOpen (region₃ b) ∧
      Nonempty (SmoothIdealCoeffs b α β (region₁ b)) ∧
      Nonempty (SmoothIdealCoeffs b α β (region₂ b)) ∧
      Nonempty (SmoothIdealCoeffs b α β (region₃ b)) ∧
      ∀ e n : Cov m, e ⬝ᵥ e = 1 → n ⬝ᵥ n = 1 → ¬ (qb_g b n = 0 ∧ (e = n ∨ e = -n)) →
        (e, n) ∈ region₁ b ∨ (e, n) ∈ region₂ b ∨ (e, n) ∈ region₃ b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := offdiag_smooth_covariance_ideal b hm α β
  exact ⟨h1, h2, h3, h4, h5, h6, fun e n he hn hoff =>
    h7 e n fun hΔ => hoff ((unit_pair_mem_Δ₀_iff b he hn).1 hΔ)⟩

end Lemma31

section Domination

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Three-factor Hölder integrability**: `|e| ≤ |f g h|` a.e. with `f, g, h` in Hölder-conjugate
`L^a, L^b, L^c` and `e` measurable forces `e ∈ L¹`. -/
theorem integrable_of_dom3 {a b c : ℝ≥0∞} (habc : a⁻¹ + b⁻¹ + c⁻¹ = 1)
    {f g h e : α → ℝ} (hf : MemLp f a μ) (hg : MemLp g b μ) (hh : MemLp h c μ)
    (hem : AEStronglyMeasurable e μ) (he : ∀ᵐ x ∂μ, |e x| ≤ |f x * g x * h x|) :
    Integrable e μ :=
  (norm_integral_le_holder3 habc hf hg hh hem he).1

end Domination

/-! ### `[C6]`: Proposition 16 `(M12)` with the high part `X₁ = −(1 − S_j)Λ⁻¹F` -/

section RepairedM12

/-- **Dyadic telescoping**: with `ψ_k = S_k − S_{k−1}`, `Σ_{k=j+1}^{n} ψ_k = S_n − S_j`. -/
lemma dyadic_telescope {G : Type*} [AddCommGroup G] (S : ℕ → G) {j n : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.Ioc j n, (S k - S (k - 1)) = S n - S j := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Nat.add_sub_cancel]
    abel

/-- **The dyadic tail from `j + 1`**: if `S_n → 1` then `Σ_{k=j+1}^{n} ψ_k → 1 − S_j`, the high
projection `1 − S_j` (and not `1 − S_{j−1}`, which the sum from `k = j` would give). -/
lemma tendsto_dyadic_tail {G : Type*} [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] (S : ℕ → G) {s : G} (hS : Tendsto S atTop (𝓝 s)) (j : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.Ioc j n, (S k - S (k - 1))) atTop (𝓝 (s - S j)) := by
  refine (hS.sub_const (S j)).congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (dyadic_telescope S hn).symm

/-- The sum from `k = j` instead overshoots by one band: `Σ_{k=j}^{n} ψ_k = S_n − S_{j−1}`. -/
lemma dyadic_telescope_from {G : Type*} [AddCommGroup G] (S : ℕ → G) {j n : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) : ∑ k ∈ Finset.Icc j n, (S k - S (k - 1)) = S n - S (j - 1) := by
  have h : Finset.Icc j n = Finset.Ioc (j - 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, dyadic_telescope S (by omega)]

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- **`M12_repaired_tendsto_zero`** (`[C6]`, Proposition 16 `(M12)` as in the manuscript): split
`P_b(D̂)u_i = S_j P_b(D̂)u_i + (1 − S_j)P_b(D̂)u_i` and use the equation on high frequencies,
`(1 − S_j)P_b(D̂)u_i = X₁ + X₂` with **`X₁ = −T_j F_i`**, `T_j = (1 − S_j)Λ⁻¹` (the sign of the
manuscript). Assume

* `‖T_j f‖_{p/2} ≤ C₁ 2^{−j} ‖f‖_{p/2}` (Bernstein on high frequencies) and **only**
  `‖F_i‖_{p/2} ≤ B_F` (no `L^p` bound on the forcing);
* `‖S_j P_b(D̂)u_i‖₃ ≤ C₀ 2^j w_i`, `w_i → 0`; `‖X₂‖₃ ≤ C₂ B_i`, `B_i → 0`;
* `‖(1 − S_j)P_b(D̂)u_i‖_p ≤ M_H` and `‖X₂‖_p ≤ M₂` (Mikhlin bounds of `u_i` in `L^p`);
* finite total measure when `p ≥ 6` (the fixed support of the localized fields).

Then `‖X₁‖_p ≤ M_H + M₂` **by subtraction** `X₁ = (1 − S_j)P_b(D̂)u_i − X₂`, and
`‖P_b(D̂)u_i‖₃ → 0` in **both** regimes `3 < p < 6` and `p ≥ 6`. -/
theorem M12_repaired_tendsto_zero {p : ℝ} (hp : 3 < p) {Pu : ℕ → α → E}
    {Low High X₂ : ℕ → ℕ → α → E} {T : ℕ → (α → E) → α → E} {F : ℕ → α → E} {w B : ℕ → ℝ}
    {C₀ C₁ C₂ BF MH M₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hBF : 0 ≤ BF)
    (hMH : 0 ≤ MH) (hM₂ : 0 ≤ M₂) (hw0 : ∀ i, 0 ≤ w i) (hB0 : ∀ i, 0 ≤ B i)
    (hLH : ∀ j i, Pu i = Low j i + High j i)
    (hHigh : ∀ j i, High j i = -T j (F i) + X₂ j i)
    (hT : ∀ j i, eLpNorm (T j (F i)) (ENNReal.ofReal (p / 2)) μ
      ≤ ENNReal.ofReal (C₁ * (1 / 2) ^ j) * eLpNorm (F i) (ENNReal.ofReal (p / 2)) μ)
    (hF : ∀ i, eLpNorm (F i) (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal BF)
    (hLow : ∀ j i, eLpNorm (Low j i) 3 μ ≤ ENNReal.ofReal (C₀ * 2 ^ j * w i))
    (hw : Tendsto w atTop (𝓝 0))
    (hX₂ : ∀ j i, eLpNorm (X₂ j i) 3 μ ≤ ENNReal.ofReal (C₂ * B i)) (hB : Tendsto B atTop (𝓝 0))
    (hHighp : ∀ j i, eLpNorm (High j i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal MH)
    (hX₂p : ∀ j i, eLpNorm (X₂ j i) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M₂)
    (hfin : 6 ≤ p → μ Set.univ < ⊤) :
    (∀ j i, eLpNorm (-T j (F i)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (MH + M₂)) ∧
      Tendsto (fun i => eLpNorm (Pu i) 3 μ) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hX₁p : ∀ j i, eLpNorm (-T j (F i)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (MH + M₂) := by
    intro j i
    have he : -T j (F i) = High j i - X₂ j i := by rw [hHigh j i]; abel
    rw [he, ENNReal.ofReal_add hMH hM₂]
    exact (eLpNorm_sub_le hp1).trans (add_le_add (hHighp j i) (hX₂p j i))
  have h₁ : ∀ j i, eLpNorm (-T j (F i)) (ENNReal.ofReal (p / 2)) μ
      ≤ ENNReal.ofReal (C₁ * BF * (1 / 2) ^ j) := by
    intro j i
    rw [eLpNorm_neg]
    refine (hT j i).trans ?_
    calc ENNReal.ofReal (C₁ * (1 / 2) ^ j) * eLpNorm (F i) (ENNReal.ofReal (p / 2)) μ
        ≤ ENNReal.ofReal (C₁ * (1 / 2) ^ j) * ENNReal.ofReal BF := by gcongr; exact hF i
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  refine ⟨hX₁p, M12_eLpNorm_tendsto_zero hp (X₀ := Low) (X₁ := fun j i => -T j (F i))
    (X₂ := X₂) (M := MH + M₂) (C₁ := C₁ * BF) hC₀ (by positivity) hC₂ (by positivity) hw0 hB0
    (fun j i => by rw [hLH j i, hHigh j i, add_assoc]) (fun j i => ?_) hLow hw hX₂ hB h₁
    (fun _ j i => hX₁p j i) hfin⟩
  exact aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h₁ j i))

end RepairedM12

/-! ### `[C7]`: the collar pairing is `Re(i Λ) = −Im Λ`, and multiple caps -/

section ComplexCollar

open scoped SchwartzMap FourierTransform ComplexConjugate RealInnerProductSpace
open Metric

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma re_I_mul (z : ℂ) : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]

/-- The Fourier transform of a real function is Hermitian: `conj 𝓕f(ξ) = 𝓕f(−ξ)`. -/
lemma conj_fourier_of_real {f : 𝓢(E, ℂ)} (hf : ∀ x, conj (f x) = f x) (ξ : E) :
    conj (𝓕 (⇑f) ξ) = 𝓕 (⇑f) (-ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, hf, inner_neg_right, neg_neg]
  congr 1
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

/-- **Conjugation of the trilinear form** on real inputs:
`conj Λ_σ(f₁, f₂, f₃) = Λ_{σ^♯}(f₁, f₂, f₃)` with `σ^♯(ξ₁, ξ₂) = conj σ(−ξ₁, −ξ₂)`. -/
theorem triForm_conj (σ : E → E → ℂ) {f₁ f₂ f₃ : 𝓢(E, ℂ)} (h₁ : ∀ x, conj (f₁ x) = f₁ x)
    (h₂ : ∀ x, conj (f₂ x) = f₂ x) (h₃ : ∀ x, conj (f₃ x) = f₃ x)
    (hi : Integrable (fun ξ : E × E => σ ξ.1 ξ.2 * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 *
      𝓕 (⇑f₃) (-(ξ.1 + ξ.2)))) :
    Integrable (fun ξ : E × E => conj (σ (-ξ.1) (-ξ.2)) * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 *
      𝓕 (⇑f₃) (-(ξ.1 + ξ.2))) ∧
    conj (triForm σ f₁ f₂ f₃) = triForm (fun ξ₁ ξ₂ => conj (σ (-ξ₁) (-ξ₂))) f₁ f₂ f₃ := by
  set G : E × E → ℂ := fun ξ => conj (σ (-ξ.1) (-ξ.2)) * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2
    * 𝓕 (⇑f₃) (-(ξ.1 + ξ.2)) with hG
  unfold triForm
  rw [← integral_conj]
  have hpt : ∀ ξ : E × E, conj (σ ξ.1 ξ.2 * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 * 𝓕 (⇑f₃) (-(ξ.1 + ξ.2)))
      = G (-ξ) := fun ξ => by
    simp only [hG, map_mul, conj_fourier_of_real h₁, conj_fourier_of_real h₂,
      conj_fourier_of_real h₃, Prod.fst_neg, Prod.snd_neg, neg_neg, neg_add]
  have hmp : MeasurePreserving (fun z : E × E => -z) (volume : Measure (E × E)) volume :=
    (Measure.measurePreserving_neg (volume : Measure E)).prod
      (Measure.measurePreserving_neg (volume : Measure E))
  have him : Integrable (G ∘ fun z : E × E => -z) := by
    let Z := fun ξ : E × E => σ ξ.1 ξ.2 * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 *
      𝓕 (⇑f₃) (-(ξ.1 + ξ.2))
    have hz : Integrable (fun z => conj (Z z)) :=
      hi.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
        (Eventually.of_forall fun z => by rw [Complex.norm_conj])
    exact hz.congr (Eventually.of_forall hpt)
  refine ⟨(hmp.integrable_comp_emb (MeasurableEquiv.neg (E × E)).measurableEmbedding).mp him,?_⟩
  simp only [hpt]
  exact hmp.integral_comp (MeasurableEquiv.neg (E × E)).measurableEmbedding G

/-- **Real inputs and an odd real symbol give a purely imaginary form**: if
`conj σ(−ξ₁, −ξ₂) = −σ(ξ₁, ξ₂)` (e.g. `σ` real-valued and odd, as for the first-order symbols of
the collar) and the inputs are real, then `Re Λ_σ(f₁, f₂, f₃) = 0`. So the unrepaired pairing
`Re Λ` vanishes identically on the physical (real) fields, and the physical pairing is
`Re(i Λ) = −Im Λ`. -/
theorem triForm_re_eq_zero (σ : E → E → ℂ) (hσ : ∀ ξ₁ ξ₂, conj (σ (-ξ₁) (-ξ₂)) = -σ ξ₁ ξ₂)
    {f₁ f₂ f₃ : 𝓢(E, ℂ)} (h₁ : ∀ x, conj (f₁ x) = f₁ x) (h₂ : ∀ x, conj (f₂ x) = f₂ x)
    (h₃ : ∀ x, conj (f₃ x) = f₃ x)
    (hi : Integrable (fun ξ : E × E => σ ξ.1 ξ.2 * 𝓕 (⇑f₁) ξ.1 * 𝓕 (⇑f₂) ξ.2 *
      𝓕 (⇑f₃) (-(ξ.1 + ξ.2)))) : (triForm σ f₁ f₂ f₃).re = 0 := by
  have h := (triForm_conj σ h₁ h₂ h₃ hi).2
  simp only [hσ] at h
  have hneg : triForm (fun ξ₁ ξ₂ => -σ ξ₁ ξ₂) f₁ f₂ f₃ = -triForm σ f₁ f₂ f₃ := by
    unfold triForm
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hneg] at h
  have := congrArg Complex.re h
  simp only [Complex.conj_re, Complex.neg_re] at this
  linarith

end ComplexCollar

/-! ### `[M3]`/`[M4]`: shrinking balls with differentiable fields and the forcing energy -/

section RepairedShrinking

open Metric

variable {m : ℕ}

local notation "ℝᵐ" => EuclideanSpace ℝ (Fin m)

/-- The forcing energy of a cube, `∫_{Q_k} |F|^{p/2}`. -/
def cellForcing (F : ℝᵐ → ℝ) (p ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) : ℝ≥0∞ :=
  ∫⁻ x in cell ρ N k, ‖F x‖ₑ ^ (p / 2)

/-- **The per-ball energy of the manuscript**, with the forcing term:
`E_k = 1 + ρ^{−m}(∫_{Q_k} |∂h|^p + ∫_{Q_k} |F|^{p/2})`. -/
def ballEnergyF (f F : ℝᵐ → ℝ) (p R ρ : ℝ) (k : Fin m → ℕ) : ℝ :=
  1 + ((cellEnergy f p ρ (latN R ρ) k).toReal + (cellForcing F p ρ (latN R ρ) k).toReal) / |ρ| ^ m

lemma ballEnergy_le_ballEnergyF (f F : ℝᵐ → ℝ) (p R ρ : ℝ) (k : Fin m → ℕ) :
    ballEnergy f p R ρ k ≤ ballEnergyF f F p R ρ k := by
  unfold ballEnergy ballEnergyF
  have h0 : 0 ≤ (cellForcing F p ρ (latN R ρ) k).toReal := ENNReal.toReal_nonneg
  gcongr
  linarith

lemma pow_mul_ballEnergyF (f F : ℝᵐ → ℝ) (p R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (k : Fin m → ℕ) :
    ρ ^ m * ballEnergyF f F p R ρ k = ρ ^ m + (cellEnergy f p ρ (latN R ρ) k).toReal
      + (cellForcing F p ρ (latN R ρ) k).toReal := by
  unfold ballEnergyF
  rw [abs_of_pos hρ, mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
  ring

/-- Bounded overlap for the forcing energies. -/
theorem sum_cellForcing_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {F : ℝᵐ → ℝ} (hF : Measurable F)
    (p : ℝ) : ∑ k ∈ latBox N, cellForcing F p ρ N k ≤ 3 ^ m * ∫⁻ x, ‖F x‖ₑ ^ (p / 2) :=
  sum_setLIntegral_cell_le hρ N (hF.eNorm.pow_const _)

/-- The rescaled forcing of a ball, `F̃_k(y) = ρ (χ_k F)(x_k + ρy)` (the forcing scales like a
second derivative of `w_k(y) = ρ⁻¹(χ_k h)(x_k + ρy)`). -/
def rescaledForcing (F : ℝᵐ → ℝ) (ρ : ℝ) (N : ℕ) (k : Fin m → ℕ) (y : ℝᵐ) : ℝ :=
  ρ * (latBump ρ N k (cellCenter ρ N k + ρ • y) * F (cellCenter ρ N k + ρ • y))

/-- Localized forcing energy for differentiable shrinking-ball data. -/
structure RepairedShrinkingBall (m : ℕ) (p : ℝ) extends ConcreteShrinkingBall m p where
  F : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  F_meas : ∀ i, Measurable (F i)
  MF : ℝ≥0∞
  MF_ne_top : MF ≠ ⊤
  F_le : ∀ i, ∫⁻ x, ‖F i x‖ₑ ^ (p / 2) ≤ MF

namespace RepairedShrinkingBall

variable {p : ℝ} (C : RepairedShrinkingBall m p)

/-- The budget constant `C₃ + 3^m (M_p + M_F)`. -/
def C₁F : ℝ := C.C₃ + 3 ^ m * (C.Mp.toReal + C.MF.toReal)

lemma cellForcing_ne_top (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {k : Fin m → ℕ}
    (hk : k ∈ latBox (m := m) (latN C.R ρ)) : cellForcing (C.F i) p ρ (latN C.R ρ) k ≠ ⊤ := by
  have htot := (sum_cellForcing_le hρ (latN C.R ρ) (C.F_meas i) p).trans
    (mul_le_mul_right (C.F_le i) _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    C.MF_ne_top) ((Finset.single_le_sum (fun _ _ => zero_le) hk).trans htot)

lemma cellEnergy_ne_top (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {k : Fin m → ℕ}
    (hk : k ∈ latBox (m := m) (latN C.R ρ)) : cellEnergy (C.h i) p ρ (latN C.R ρ) k ≠ ⊤ := by
  have htot := (sum_cellEnergy_le hρ (latN C.R ρ) (C.h i) p).trans
    (mul_le_mul_right (C.grad_le i) _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    C.Mp_ne_top) ((Finset.single_le_sum (fun _ _ => zero_le) hk).trans htot)

theorem forcing_sum_le (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ k ∈ latBox (m := m) (latN C.R ρ), (cellForcing (C.F i) p ρ (latN C.R ρ) k).toReal
      ≤ 3 ^ m * C.MF.toReal := by
  have htot := (sum_cellForcing_le hρ (latN C.R ρ) (C.F_meas i) p).trans
    (mul_le_mul_right (C.F_le i) _)
  have hfin : 3 ^ m * C.MF ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    C.MF_ne_top
  rw [← ENNReal.toReal_sum fun k hk => C.cellForcing_ne_top i hρ hk]
  refine (ENNReal.toReal_mono hfin htot).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num

/-- **The energy budget with the forcing term**: `Σ_k ρ^m E_k ≤ C₃ + 3^m (M_p + M_F)`. -/
theorem energy_budget_forcing (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∑ k ∈ latBox (m := m) (latN C.R ρ), ρ ^ m * ballEnergyF (C.h i) (C.F i) p C.R ρ k
      ≤ C.C₁F := by
  rw [Finset.sum_congr rfl fun k _ => pow_mul_ballEnergyF (C.h i) (C.F i) p C.R hρ k,
    Finset.sum_add_distrib, Finset.sum_add_distrib, C₁F, mul_add]
  have h1 := C.volume_budget hρ hρ1
  have h2 := C.energy_sum_le i hρ
  have h3 := C.forcing_sum_le i hρ
  linarith

/-- **Good balls rescale to bounded fields**, with differentiability taken from the data. -/
theorem good_ball_rescaled_repaired (i : ℕ) {η ρ Υ : ℝ} (hρ : 0 < ρ) (hη0 : 0 ≤ η) (hηρ : η ≤ ρ)
    (hη : ∀ x, |C.h i x| ≤ η) (hΥ : 1 ≤ Υ) {k : Fin m → ℕ}
    (hk : k ∈ latBox (m := m) (latN C.R ρ))
    (hE : ballEnergyF (C.h i) (C.F i) p C.R ρ k ≤ 1 + Υ ^ p) :
    ∫⁻ y, ‖fderiv ℝ (rescaled (C.h i) ρ (latN C.R ρ) k) y‖ₑ ^ p
      ≤ ENNReal.ofReal (goodConst m p * Υ ^ p) := by
  have hp1 : 1 ≤ p := by linarith [C.hp]
  have hE' := (ballEnergy_le_ballEnergyF (C.h i) (C.F i) p C.R ρ k).trans hE
  exact good_cell_grad_le' (C.h_diff i) hp1 hρ _ k hη0 hηρ hη hΥ
    ((ballEnergy_le_iff (C.h i) hρ (by linarith) k (C.cellEnergy_ne_top i hρ hk)).1 hE')

/-- **The rescaled forcing bound**: on a good ball (`E_k ≤ 1 + Υ^p`),
`∫ |F̃_k|^{p/2} ≤ ρ^{p/2} Υ^p`. -/
theorem rescaled_forcing_bound (i : ℕ) {ρ Υ : ℝ} (hρ : 0 < ρ) (hΥ : 0 ≤ Υ)
    {k : Fin m → ℕ} (hk : k ∈ latBox (m := m) (latN C.R ρ))
    (hE : ballEnergyF (C.h i) (C.F i) p C.R ρ k ≤ 1 + Υ ^ p) :
    ∫⁻ y, ‖rescaledForcing (C.F i) ρ (latN C.R ρ) k y‖ₑ ^ (p / 2)
      ≤ ENNReal.ofReal (ρ ^ (p / 2) * Υ ^ p) := by
  have hp2 : 0 < p / 2 := by linarith [C.hp]
  set N := latN C.R ρ
  set c := cellCenter (m := m) ρ N k
  set G : ℝᵐ → ℝ≥0∞ := fun x => ‖ρ * (latBump ρ N k x * C.F i x)‖ₑ ^ (p / 2) with hG
  have hcomp : ∫⁻ y, ‖rescaledForcing (C.F i) ρ N k y‖ₑ ^ (p / 2)
      = ENNReal.ofReal ((ρ ^ m)⁻¹) * ∫⁻ x, G x := lintegral_comp_affine G c hρ
  -- pointwise domination by the cube forcing
  have hpt : ∀ x, G x ≤ ENNReal.ofReal (ρ ^ (p / 2))
      * (cell ρ N k).indicator (fun x => ‖C.F i x‖ₑ ^ (p / 2)) x := fun x => by
    by_cases hx : x ∈ cell ρ N k
    · rw [Set.indicator_of_mem hx, hG]
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_nonneg hρ.le hp2.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp2.le]
      refine ENNReal.rpow_le_rpow ?_ hp2.le
      rw [eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg hρ.le]
      have hχ : ‖latBump ρ N k x‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (abs_latBump_le_one ρ N k x)
      calc ENNReal.ofReal ρ * (‖latBump ρ N k x‖ₑ * ‖C.F i x‖ₑ)
          ≤ ENNReal.ofReal ρ * (1 * ‖C.F i x‖ₑ) := by gcongr
        _ = ENNReal.ofReal ρ * ‖C.F i x‖ₑ := by rw [one_mul]
    · have h0 : latBump ρ N k x = 0 := by
        by_contra h; exact hx (mem_cell_of_latBump_ne_zero hρ h)
      rw [hG]
      dsimp only
      rw [h0, zero_mul, mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hp2]
      exact zero_le
  have hint : ∫⁻ x, G x ≤ ENNReal.ofReal (ρ ^ (p / 2)) * cellForcing (C.F i) p ρ N k := by
    calc ∫⁻ x, G x ≤ ∫⁻ x, ENNReal.ofReal (ρ ^ (p / 2))
          * (cell ρ N k).indicator (fun x => ‖C.F i x‖ₑ ^ (p / 2)) x := lintegral_mono hpt
      _ = ENNReal.ofReal (ρ ^ (p / 2)) * cellForcing (C.F i) p ρ N k := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator (measurableSet_cell ρ N k)]
          rfl
  -- the good-ball bound on the cube forcing
  have hfin := C.cellForcing_ne_top i hρ hk
  have hcellF : cellForcing (C.F i) p ρ N k ≤ ENNReal.ofReal (Υ ^ p * ρ ^ m) := by
    rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)]
    have hm : 0 < ρ ^ m := by positivity
    have hE2 := hE
    unfold ballEnergyF at hE2
    rw [abs_of_pos hρ, add_le_add_iff_left, div_le_iff₀ hm] at hE2
    have := ENNReal.toReal_nonneg (a := cellEnergy (C.h i) p ρ N k)
    linarith
  rw [hcomp]
  calc ENNReal.ofReal ((ρ ^ m)⁻¹) * ∫⁻ x, G x
      ≤ ENNReal.ofReal ((ρ ^ m)⁻¹) * (ENNReal.ofReal (ρ ^ (p / 2))
          * ENNReal.ofReal (Υ ^ p * ρ ^ m)) := by
        gcongr
        exact hint.trans (mul_le_mul_right hcellF _)
    _ = ENNReal.ofReal (ρ ^ (p / 2) * Υ ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- With `ρ ≤ 1`: `∫ |F̃_k|^{p/2} ≤ Υ^p`. -/
theorem rescaled_forcing_le (i : ℕ) {ρ Υ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hΥ : 0 ≤ Υ)
    {k : Fin m → ℕ} (hk : k ∈ latBox (m := m) (latN C.R ρ))
    (hE : ballEnergyF (C.h i) (C.F i) p C.R ρ k ≤ 1 + Υ ^ p) :
    ∫⁻ y, ‖rescaledForcing (C.F i) ρ (latN C.R ρ) k y‖ₑ ^ (p / 2) ≤ ENNReal.ofReal (Υ ^ p) := by
  refine (C.rescaled_forcing_bound i hρ hΥ hk hE).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp2 : 0 ≤ p / 2 := by linarith [C.hp]
  have h1 : ρ ^ (p / 2) ≤ 1 := Real.rpow_le_one hρ.le hρ1 hp2
  have h2 : 0 ≤ Υ ^ p := by positivity
  nlinarith

end RepairedShrinkingBall

end RepairedShrinking

/-! ### Riesz–Thorin for measurable functions -/

section RieszThorinMeasurable

open Set

local infixr:25 " →ₛ " => SimpleFunc

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- An operator on all functions `α → ℂ`, `ℂ`-linear modulo `ν`-null sets on a.e. strongly
measurable inputs. -/
structure IsAELinearOn (S : (α → ℂ) → β → ℂ) (μ : Measure α) (ν : Measure β) : Prop where
  add : ∀ f g, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ → S (f + g) =ᵐ[ν] S f + S g
  smul : ∀ (c : ℂ) f, AEStronglyMeasurable f μ → S (c • f) =ᵐ[ν] c • S f

lemma ofReal_inv_comb {p p₀ p₁ θ : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hpθ : 1 / p = (1 - θ) / p₀ + θ / p₁) :
    (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - θ) * (ENNReal.ofReal p₀)⁻¹
      + ENNReal.ofReal θ * (ENNReal.ofReal p₁)⁻¹ := by
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ.2]
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hp₀,
    ← ENNReal.ofReal_inv_of_pos hp₁, ← ENNReal.ofReal_mul h1θ, ← ENNReal.ofReal_mul hθ.1,
    ← ENNReal.ofReal_add (mul_nonneg h1θ (by positivity)) (mul_nonneg hθ.1 (by positivity))]
  congr 1
  have := hpθ
  simp only [one_div] at this
  rw [this]; ring

lemma one_le_ofReal {r : ℝ} (hr : 1 ≤ r) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr

/-- **`riesz_thorin_measurable`** (Palomar 2): **Riesz–Thorin for all measurable `f ∈ L^p`**, not
only simple functions. Let `S` be `ℂ`-linear modulo null sets on measurable inputs with
`‖S f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖S f‖_{q₁} ≤ M₁ ‖f‖_{p₁}` for every measurable `f`
(`1 ≤ p₀ ≤ p₁ < ∞`, `1 ≤ q₀, q₁ < ∞`, `σ`-finite target). Then for `θ ∈ [0, 1]`,
`1/p = (1 − θ)/p₀ + θ/p₁`, `1/q = (1 − θ)/q₀ + θ/q₁` and every `f ∈ L^p`,
`‖S f‖_q ≤ M₀^{1−θ} M₁^θ ‖f‖_p`. The simple approximants `s_n → f` are corrected by splitting
`f − s_n` into its large part (`|f| > 1`, small in `L^{p₀}`) and its small part (`|f| ≤ 1`, small
in `L^{p₁}`), whose images vanish in `L^{q₀}` and `L^{q₁}`, hence a.e. along a subsequence. -/
theorem riesz_thorin_measurable [SigmaFinite ν] {S : (α → ℂ) → β → ℂ} (hS : IsAELinearOn S μ ν)
    {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : 1 ≤ p₀) (hp01 : p₀ ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal q₀) ν ≤ ENNReal.ofReal M₀ * eLpNorm f (ENNReal.ofReal p₀) μ)
    (h₁ : ∀ f, AEStronglyMeasurable f μ →
      eLpNorm (S f) (ENNReal.ofReal q₁) ν ≤ ENNReal.ofReal M₁ * eLpNorm f (ENNReal.ofReal p₁) μ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpθ : 1 / p = (1 - θ) / p₀ + θ / p₁) (hqθ : 1 / q = (1 - θ) / q₀ + θ / q₁)
    {f : α → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (S f) (ENNReal.ofReal q) ν
      ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp₀0 : 0 < p₀ := by linarith
  have hp₁0 : 0 < p₁ := by linarith
  have hq₀0 : 0 < q₀ := by linarith
  have hq₁0 : 0 < q₁ := by linarith
  -- `p₀ ≤ p ≤ p₁`
  have hpp : p₀ ≤ p ∧ p ≤ p₁ := by
    have h1θ : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hi : 1 / p₁ ≤ 1 / p₀ := one_div_le_one_div_of_le hp₀0 hp01
    have hlo : 1 / p₁ ≤ 1 / p := by
      rw [hpθ]
      have : 1 / p₁ = (1 - θ) * (1 / p₁) + θ * (1 / p₁) := by ring
      rw [this, div_eq_mul_one_div (1 - θ), div_eq_mul_one_div θ]
      exact add_le_add (mul_le_mul_of_nonneg_left hi h1θ) le_rfl
    have hhi : 1 / p ≤ 1 / p₀ := by
      rw [hpθ]
      have : 1 / p₀ = (1 - θ) * (1 / p₀) + θ * (1 / p₀) := by ring
      rw [this, div_eq_mul_one_div (1 - θ), div_eq_mul_one_div θ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hθ.1)
    exact ⟨(one_div_le_one_div hp hp₀0).1 hhi, (one_div_le_one_div hp₁0 hp).1 hlo⟩
  -- Riesz–Thorin on simple functions
  set T : (α →ₛ ℂ) → β → ℂ := fun s => S s with hTdef
  have hT : IsAELinear T ν :=
    ⟨fun s t => by
      simp only [hTdef, FunLike.coe_add]
      exact hS.add _ _ s.aestronglyMeasurable t.aestronglyMeasurable,
     fun c s => by
      simp only [hTdef, FunLike.coe_smul]
      exact hS.smul c _ s.aestronglyMeasurable⟩
  have hTs₀ : ∀ s : α →ₛ ℂ, Integrable s μ →
      eLpNorm (T s) (ENNReal.ofReal q₀) ν ≤ ENNReal.ofReal M₀ * eLpNorm s (ENNReal.ofReal p₀) μ :=
    fun s _ => h₀ s s.aestronglyMeasurable
  have hTs₁ : ∀ s : α →ₛ ℂ, Integrable s μ →
      eLpNorm (T s) (ENNReal.ofReal q₁) ν ≤ ENNReal.ofReal M₁ * eLpNorm s (ENNReal.ofReal p₁) μ :=
    fun s _ => h₁ s s.aestronglyMeasurable
  have hpE := ofReal_inv_comb hp hp₀0 hp₁0 hθ hpθ
  have hqE := ofReal_inv_comb hq hq₀0 hq₁0 hθ hqθ
  -- a measurable representative of `f`
  set f' := hf.aestronglyMeasurable.mk f with hf'def
  have hf'm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'p : MemLp f' (ENNReal.ofReal p) μ := hf.ae_eq hff'
  have hSae : S f =ᵐ[ν] S f' := by
    have hd : f - f' =ᵐ[μ] 0 := hff'.mono fun x hx => by simp [hx]
    have hSd : S (f - f') =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hq₀0)).1
      (le_antisymm ((h₀ _ (hf.aestronglyMeasurable.sub hf'm.aestronglyMeasurable)).trans
        (by rw [eLpNorm_congr_ae hd, eLpNorm_zero, mul_zero])) bot_le) |>.mono fun _ h => h
    have hadd := hS.add f' (f - f') hf'm.aestronglyMeasurable
      (hf.aestronglyMeasurable.sub hf'm.aestronglyMeasurable)
    rw [show f' + (f - f') = f by abel] at hadd
    filter_upwards [hadd, hSd] with y h1 h2
    rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
  -- simple approximations
  have h0 : (0 : ℂ) ∈ range f' ∪ {0} := by simp
  set s : ℕ → α →ₛ ℂ := fun n => SimpleFunc.approxOn f' hf'm (range f' ∪ {0}) 0 h0 n with hsdef
  have hs_le : ∀ n x, ‖s n x‖ ≤ 2 * ‖f' x‖ := fun n x => by
    have := SimpleFunc.norm_approxOn_zero_le hf'm h0 x n; linarith
  have hs_lim : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f' x)) := fun x =>
    SimpleFunc.tendsto_approxOn hf'm h0 (subset_closure (by simp))
  have hs_int : ∀ n, Integrable (s n) μ := by
    intro n
    have hmem : MemLp (s n) (ENNReal.ofReal p) μ :=
      (hf'p.const_smul (2 : ℂ)).of_le (s n).aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [norm_smul] using hs_le n x)
    exact SimpleFunc.integrable_iff.2 ((SimpleFunc.memLp_iff (by simpa using hp)
      ENNReal.ofReal_ne_top).1 hmem)
  -- the two error pieces
  set U : Set α := {x | 1 < ‖f' x‖} with hU
  have hUm : MeasurableSet U := measurableSet_lt measurable_const hf'm.norm
  set d : ℕ → α → ℂ := fun n => f' - s n with hd
  have hd_le : ∀ n x, ‖d n x‖ ≤ 3 * ‖f' x‖ := fun n x => by
    calc ‖d n x‖ = ‖f' x - s n x‖ := rfl
      _ ≤ ‖f' x‖ + ‖s n x‖ := norm_sub_le _ _
      _ ≤ 3 * ‖f' x‖ := by linarith [hs_le n x]
  have hd_lim : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0) := fun x => by
    have := (tendsto_const_nhds (x := f' x)).sub (hs_lim x)
    rw [sub_self] at this
    exact this
  have hdm : ∀ n, Measurable (d n) := fun n => hf'm.sub (s n).measurable
  set u : ℕ → α → ℂ := fun n => U.indicator (d n) with hu
  set v : ℕ → α → ℂ := fun n => Uᶜ.indicator (d n) with hv
  have hf'fin : ∫⁻ x, ‖f' x‖ₑ ^ p ∂μ < ∞ := by
    have h := hf'p
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
      hf'p.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h
    have h2 := ENNReal.rpow_lt_top_of_nonneg (y := p) hp.le h.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
  -- the pointwise comparison `(3t)^r ≤ 3^r t^p` on each piece
  have hcmp : ∀ (r : ℝ) (t : ℝ), 0 < r → 0 ≤ t → t ^ r ≤ t ^ p →
      ENNReal.ofReal (3 * t) ^ r ≤ ENNReal.ofReal ((3 : ℝ) ^ r) * ENNReal.ofReal t ^ p := by
    intro r t hr ht h
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
      ENNReal.ofReal_rpow_of_nonneg ht hp.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by norm_num) ht]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hu0 : Tendsto (fun n => eLpNorm (u n) (ENNReal.ofReal p₀) μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (fun n => (hdm n).indicator hUm)
      (G := U.indicator fun x => ENNReal.ofReal (3 * ‖f' x‖)) hp₀0 ?_ ?_ ?_
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ∫⁻ x, ‖f' x‖ₑ ^ p ∂μ)
        (a := ENNReal.ofReal ((3 : ℝ) ^ p₀)) ENNReal.ofReal_ne_top hf'fin.ne) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, ← ofReal_norm]
        have hx' : 1 < ‖f' x‖ := hx
        exact hcmp p₀ _ hp₀0 (norm_nonneg _)
          (Real.rpow_le_rpow_of_exponent_le hx'.le hpp.1)
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp₀0]
    · intro n x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd_le n x)
      · simp [indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ U
      · simpa [indicator_of_mem hx] using hd_lim x
      · simp [indicator_of_notMem hx]
  have hv0 : Tendsto (fun n => eLpNorm (v n) (ENNReal.ofReal p₁) μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (fun n => (hdm n).indicator hUm.compl)
      (G := Uᶜ.indicator fun x => ENNReal.ofReal (3 * ‖f' x‖)) hp₁0 ?_ ?_ ?_
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ∫⁻ x, ‖f' x‖ₑ ^ p ∂μ)
        (a := ENNReal.ofReal ((3 : ℝ) ^ p₁)) ENNReal.ofReal_ne_top hf'fin.ne) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Uᶜ
      · rw [indicator_of_mem hx, ← ofReal_norm]
        have hx' : ‖f' x‖ ≤ 1 := not_lt.1 hx
        refine hcmp p₁ _ hp₁0 (norm_nonneg _) ?_
        rcases eq_or_lt_of_le (norm_nonneg (f' x)) with h0 | h0
        · rw [← h0, Real.zero_rpow hp₁0.ne', Real.zero_rpow hp.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge h0 hx' hpp.2
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp₁0]
    · intro n x
      by_cases hx : x ∈ Uᶜ
      · simp only [indicator_of_mem hx]
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd_le n x)
      · simp [indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ Uᶜ
      · simpa [indicator_of_mem hx] using hd_lim x
      · simp [indicator_of_notMem hx]
  -- splitting `S f'`
  have hsplit : ∀ n, S f' =ᵐ[ν] S (s n) + (S (u n) + S (v n)) := by
    intro n
    have hfs : f' = ⇑(s n) + (u n + v n) := by
      funext x
      simp only [hu, hv, Pi.add_apply, indicator_self_add_compl_apply, hd, Pi.sub_apply]
      ring
    have e1 := hS.add (s n) (u n + v n) (s n).aestronglyMeasurable
      (((hdm n).indicator hUm).add ((hdm n).indicator hUm.compl)).aestronglyMeasurable
    have e2 := hS.add (u n) (v n) ((hdm n).indicator hUm).aestronglyMeasurable
      ((hdm n).indicator hUm.compl).aestronglyMeasurable
    rw [← hfs] at e1
    filter_upwards [e1, e2] with y hy1 hy2
    rw [hy1, Pi.add_apply, Pi.add_apply, hy2, Pi.add_apply]
  -- convergence of the images of the two pieces
  have hSu : Tendsto (fun n => eLpNorm (S (u n) - 0) (ENNReal.ofReal q₀) ν) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ENNReal.ofReal M₀ * eLpNorm (u n) (ENNReal.ofReal p₀) μ) atTop
        (𝓝 (ENNReal.ofReal M₀ * 0)) := ENNReal.Tendsto.const_mul hu0 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      fun n => ?_
    rw [sub_zero]
    exact h₀ _ ((hdm n).indicator hUm).aestronglyMeasurable
  obtain ⟨φ₁, hφ₁, hae₁⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hq₀0) hSu).exists_seq_tendsto_ae
  have hSv : Tendsto (fun k => eLpNorm (S (v (φ₁ k)) - 0) (ENNReal.ofReal q₁) ν) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ENNReal.ofReal M₁ * eLpNorm (v n) (ENNReal.ofReal p₁) μ) atTop
        (𝓝 (ENNReal.ofReal M₁ * 0)) := ENNReal.Tendsto.const_mul hv0 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hb.comp hφ₁.tendsto_atTop) (fun _ => bot_le) fun k => ?_
    rw [sub_zero]
    exact h₁ _ ((hdm _).indicator hUm.compl).aestronglyMeasurable
  obtain ⟨φ₂, hφ₂, hae₂⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hq₁0) hSv).exists_seq_tendsto_ae
  set φ := φ₁ ∘ φ₂ with hφ
  have hφmono : StrictMono φ := hφ₁.comp hφ₂
  have hconv : ∀ᵐ y ∂ν, Tendsto (fun k => T (s (φ k)) y) atTop (𝓝 (S f' y)) := by
    filter_upwards [hae₁, hae₂, ae_all_iff.2 hsplit] with y hy1 hy2 hy3
    have hy1' : Tendsto (fun k => S (u (φ k)) y) atTop (𝓝 0) := hy1.comp hφ₂.tendsto_atTop
    have heq : ∀ k, T (s (φ k)) y = S f' y - (S (u (φ k)) y + S (v (φ k)) y) := fun k => by
      rw [hy3 (φ k), Pi.add_apply, Pi.add_apply]; simp [hTdef]
    simp only [heq]
    have h4 : Tendsto (fun k => S f' y - (S (u (φ k)) y + S (v (φ k)) y)) atTop
        (𝓝 (S f' y - (0 + 0))) := tendsto_const_nhds.sub (hy1'.add hy2)
    rw [add_zero, sub_zero] at h4
    exact h4
  have hsp : Tendsto (fun k => eLpNorm (⇑(s (φ k)) - f') (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_zero_of_dominated (ρ := μ) (w := fun n => ⇑(s n) - f')
      (fun n => (s n).measurable.sub hf'm) (G := fun x => ENNReal.ofReal (3 * ‖f' x‖))
      (R := p) hp ?_ ?_ ?_
    · exact h.comp hφmono.tendsto_atTop
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ∫⁻ x, ‖f' x‖ₑ ^ p ∂μ)
        (a := ENNReal.ofReal ((3 : ℝ) ^ p)) ENNReal.ofReal_ne_top hf'fin.ne) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm]
      exact hcmp p _ hp (norm_nonneg _) le_rfl
    · intro n x
      rw [← ofReal_norm, Pi.sub_apply, norm_sub_rev]
      exact ENNReal.ofReal_le_ofReal (hd_le n x)
    · intro x
      have := (hs_lim x).sub (tendsto_const_nhds (x := f' x))
      rw [sub_self] at this
      exact this
  have hfin := riesz_thorin_of_tendsto hT (one_le_ofReal hp₀) (one_le_ofReal (hp₀.trans hp01))
    (one_le_ofReal hq₀) (one_le_ofReal hq₁) hM₀ hM₁ hTs₀ hTs₁ hθ hpE hqE (f := f')
    (fun k => s (φ k)) (fun k => hs_int _) hsp hconv
  rw [eLpNorm_congr_ae hSae, eLpNorm_congr_ae hff']
  exact hfin

end RieszThorinMeasurable

end VacuumTransport
