module

public import VacuumTransport.TorusWard.Fourier

/-!
# The divergence form `(M6)` and the stress identity in a derivation algebra

Fields are elements `h_i` of a commutative `ℝ`-algebra `A` with commuting derivations `∂_α`
(for instance smooth functions on a torus). For a constant coefficient tensor
`C^{αβ}_{ik}` with the paired symmetry `C^{αβ}_{ik} = C^{βα}_{ki}`:

* `lagr`: the first-derivative Lagrangian `L = ½ C^{αβ}_{ik} ∂_αh_i ∂_βh_k`, `lagr_add` its exact
  quadratic expansion, so that `firstVar` is its first variation;
* `stress_divergence` (**`(M6)` / stress identity**): `∂_β T^β_γ = Σ_k ∂_β(C^{αβ}_{ik}∂_αh_i) ∂_γh_k`
  for the canonical stress `T^β_γ = C^{αβ}_{ik} ∂_αh_i ∂_γh_k − δ^β_γ L`;
* `probe_variation`: the variation of `L` against the probe `δh = X^γ∂_γh` is a total divergence
  plus the stress paired with `∇X`: `δL = ∂_γ(X^γ L) + ∂_βX^γ T^β_γ`;
* `coefB` is the coefficient tensor of the two-covector Hessian form, `BformI_eq_coef` its
  multilinear representation and `lagrSymbol_coefB` the identity `½ C ξξ U U = ½ P(ξ)(U,U) = ΓΓ`;
* `null_stress_symbol`: on the null kernel the metric derivative pairs with
  `¼ (ξ ⊗ ξ) j_b |U°|²_b`, the null stress of Proposition stress.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

/-! ### The bilinear form of a coefficient tensor -/

section Phi

variable {A : Type*} [CommRing A] [Algebra ℝ A] {m : ℕ} {ι : Type*} [Fintype ι]
variable (C : Fin m → Fin m → ι → ι → ℝ)

/-- `Φ(a, b) = C^{αβ}_{ik} a_{αi} b_{βk}`. -/
def PhiC (a b : Fin m → ι → A) : A := ∑ α, ∑ β, ∑ i, ∑ k, C α β i k • (a α i * b β k)

lemma sum4_pair_swap {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → ι → ι → M) :
    ∑ α, ∑ β, ∑ i, ∑ k, F α β i k = ∑ α, ∑ β, ∑ i, ∑ k, F β α k i := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma PhiC_symm (hC : ∀ α β i k, C α β i k = C β α k i) (a b : Fin m → ι → A) :
    PhiC C a b = PhiC C b a := by
  rw [PhiC, sum4_pair_swap]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by rw [hC, mul_comm]

lemma PhiC_add_left (a a' b : Fin m → ι → A) :
    PhiC C (fun α i => a α i + a' α i) b = PhiC C a b + PhiC C a' b := by
  simp only [PhiC, add_mul, smul_add, sum_add_distrib]

lemma PhiC_add_right (a b b' : Fin m → ι → A) :
    PhiC C a (fun β k => b β k + b' β k) = PhiC C a b + PhiC C a b' := by
  simp only [PhiC, mul_add, smul_add, sum_add_distrib]

lemma PhiC_zero_right (a : Fin m → ι → A) : PhiC C a (fun _ _ => 0) = 0 := by
  simp [PhiC]

lemma PhiC_sum_right {κ : Type*} (s : Finset κ) (a : Fin m → ι → A)
    (f : κ → Fin m → ι → A) :
    PhiC C a (fun β k => ∑ γ ∈ s, f γ β k) = ∑ γ ∈ s, PhiC C a (f γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PhiC_zero_right C a
  | insert γ s hγ ih =>
    simp only [sum_insert hγ]
    rw [PhiC_add_right, ih]

lemma PhiC_mul_right (c : A) (a b : Fin m → ι → A) :
    PhiC C a (fun β k => c * b β k) = c * PhiC C a b := by
  simp only [PhiC, mul_sum, mul_smul_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring_nf

/-- Pulling an outer factor `y_β` out of `Φ`. -/
lemma PhiC_outer (a : Fin m → ι → A) (y : Fin m → A) (z : ι → A) :
    PhiC C a (fun β k => y β * z k) = ∑ β, y β * ∑ α, ∑ i, ∑ k, C α β i k • (a α i * z k) := by
  rw [PhiC, sum_comm]
  refine sum_congr rfl fun β _ => ?_
  simp only [mul_sum, mul_smul_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring_nf

variable (D : Fin m → Derivation ℝ A A)

lemma PhiC_deriv (γ : Fin m) (a b : Fin m → ι → A) :
    D γ (PhiC C a b) = PhiC C (fun α i => D γ (a α i)) b + PhiC C a (fun β k => D γ (b β k)) := by
  simp only [PhiC, map_sum, Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_add,
    sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by rw [mul_comm]

end Phi

/-! ### Lagrangian, stress and the divergence identity -/

section stress

variable {A : Type*} [CommRing A] [Algebra ℝ A] {m : ℕ} {ι : Type*} [Fintype ι]
variable (D : Fin m → Derivation ℝ A A) (C : Fin m → Fin m → ι → ι → ℝ) (h : ι → A)

/-- The gradient array `∂_α h_i`. -/
def gradA (h : ι → A) : Fin m → ι → A := fun α i => D α (h i)

/-- The first-derivative Lagrangian `L = ½ C^{αβ}_{ik} ∂_αh_i ∂_βh_k`. -/
def lagr : A := (1 / 2 : ℝ) • PhiC C (gradA D h) (gradA D h)

/-- The first variation `C^{αβ}_{ik} ∂_αh_i ∂_β(δh)_k`. -/
def firstVar (δh : ι → A) : A := PhiC C (gradA D h) (gradA D δh)

/-- The divergence-form Euler–Lagrange expression `∂_β (C^{αβ}_{ik} ∂_α h_i)` of the field `k`. -/
def divEL (k : ι) : A := ∑ α, ∑ β, ∑ i, C α β i k • D β (D α (h i))

/-- The canonical stress `T^β_γ = C^{αβ}_{ik} ∂_αh_i ∂_γh_k − δ^β_γ L`. -/
def stressC (β γ : Fin m) : A :=
  ∑ α, ∑ i, ∑ k, C α β i k • (D α (h i) * D γ (h k)) - if β = γ then lagr D C h else 0

variable (hC : ∀ α β i k, C α β i k = C β α k i)
include hC

/-- `L(h + δh) = L(h) + δL + L(δh)`: `firstVar` is the first variation of `lagr`. -/
theorem lagr_add (δh : ι → A) :
    lagr D C (fun i => h i + δh i) = lagr D C h + firstVar D C h δh + lagr D C δh := by
  have hg : gradA D (fun i => h i + δh i) = fun α i => gradA D h α i + gradA D δh α i := by
    funext α i; simp [gradA]
  simp only [lagr, firstVar, hg, PhiC_add_left, PhiC_add_right]
  rw [PhiC_symm C hC (gradA D δh) (gradA D h)]
  module

/-- `∂_γ L = C^{αβ}_{ik} ∂_αh_i ∂_γ∂_βh_k`. -/
theorem deriv_lagr (γ : Fin m) :
    D γ (lagr D C h) = PhiC C (gradA D h) (fun β k => D γ (D β (h k))) := by
  rw [lagr, Derivation.map_smul, PhiC_deriv, PhiC_symm C hC (fun α i => D γ (gradA D h α i))]
  simp only [gradA]
  module

/-- **The stress identity `(M6)`**: `∂_β T^β_γ = Σ_k ∂_β(C^{αβ}_{ik}∂_αh_i) ∂_γ h_k`; in particular
the canonical stress is conserved on solutions of the divergence-form equation. -/
theorem stress_divergence (hD : ∀ α β (a : A), D α (D β a) = D β (D α a)) (γ : Fin m) :
    ∑ β, D β (stressC D C h β γ) = ∑ k, divEL D C h k * D γ (h k) := by
  have hT : ∀ β, D β (∑ α, ∑ i, ∑ k, C α β i k • (D α (h i) * D γ (h k)))
      = ∑ α, ∑ i, ∑ k, C α β i k • (D β (D α (h i)) * D γ (h k))
        + ∑ α, ∑ i, ∑ k, C α β i k • (D α (h i) * D β (D γ (h k))) := fun β => by
    simp only [map_sum, Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_add,
      sum_add_distrib]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by rw [mul_comm]
  have hL : ∑ β, ∑ α, ∑ i, ∑ k, C α β i k • (D α (h i) * D β (D γ (h k))) = D γ (lagr D C h) := by
    rw [deriv_lagr D C h hC, PhiC, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by rw [hD]; rfl
  have hE : ∑ β, ∑ α, ∑ i, ∑ k, C α β i k • (D β (D α (h i)) * D γ (h k))
      = ∑ k, divEL D C h k * D γ (h k) := by
    simp only [divEL, sum_mul, smul_mul_assoc]
    conv_lhs => arg 2; ext β; arg 2; ext α; rw [sum_comm]
    conv_lhs => arg 2; ext β; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hδ : ∑ β, D β (if β = γ then lagr D C h else 0) = D γ (lagr D C h) := by
    simp [apply_ite]
  simp only [stressC, map_sub, sum_sub_distrib, hT, sum_add_distrib, hL, hE, hδ]
  abel

/-- **Variation against a probe**: for `δh = X^γ ∂_γ h`, `δL = ∂_γ(X^γ L) + ∂_βX^γ T^β_γ`. -/
theorem probe_variation (hD : ∀ α β (a : A), D α (D β a) = D β (D α a)) (X : Fin m → A) :
    firstVar D C h (fun k => ∑ γ, X γ * D γ (h k))
      = ∑ γ, D γ (X γ * lagr D C h) + ∑ β, ∑ γ, D β (X γ) * stressC D C h β γ := by
  have hgrad : gradA D (fun k => ∑ γ, X γ * D γ (h k))
      = fun β k => ∑ γ, (X γ * D β (D γ (h k)) + D β (X γ) * D γ (h k)) := by
    funext β k
    simp only [gradA, map_sum, Derivation.leibniz, smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hsplit : ∀ γ, PhiC C (gradA D h) (fun β k => X γ * D β (D γ (h k)) + D β (X γ) * D γ (h k))
      = X γ * D γ (lagr D C h) + ∑ β, D β (X γ) * ∑ α, ∑ i, ∑ k,
          C α β i k • (D α (h i) * D γ (h k)) := fun γ => by
    have hfun : (fun β k => D β (D γ (h k))) = (fun β k => D γ (D β (h k))) :=
      funext fun β => funext fun k => hD β γ (h k)
    rw [PhiC_add_right, PhiC_mul_right, PhiC_outer, deriv_lagr D C h hC, hfun]
    rfl
  rw [firstVar, hgrad, PhiC_sum_right]
  simp only [hsplit, sum_add_distrib, Derivation.leibniz, smul_eq_mul, stressC, mul_sub,
    sum_sub_distrib]
  rw [sum_comm (f := fun β γ => D β (X γ) * ∑ α, ∑ i, ∑ k, C α β i k • (D α (h i) * D γ (h k)))]
  have hdiag : ∑ β, ∑ γ, D β (X γ) * (if β = γ then lagr D C h else 0)
      = ∑ γ, lagr D C h * D γ (X γ) := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hdiag]
  abel

end stress

/-! ### The coefficient tensor of the Hessian form -/

section coef

variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (j : ℝ)

/-- `C^{αβ}_{(a,c),(a',c')} = B(e_α, E_{ac}; e_β, E_{a'c'})`. -/
def coefB (α β : Fin m) (P Q : Fin m × Fin m) : ℝ :=
  BformI G j (Pi.single α 1) (Matrix.single P.1 P.2 1) (Pi.single β 1) (Matrix.single Q.1 Q.2 1)

variable {G}

/-- The paired symmetry of the coefficient tensor. -/
lemma coefB_symm (hG : SymM G) (α β : Fin m) (P Q : Fin m × Fin m) :
    coefB G j α β P Q = coefB G j β α Q P := by
  rw [coefB, coefB, BformI_symm j _ _ hG]

variable (G)

lemma BformI_add_ξ (ξ ξ' ζ : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j (ξ + ξ') U ζ W = BformI G j ξ U ζ W + BformI G j ξ' U ζ W := by
  simp only [BformI, BcoreI, contrI_add_right, bdotI_add_left, bdotI_add_right]; ring
lemma BformI_smul_ξ (r : ℝ) (ξ ζ : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j (r • ξ) U ζ W = r * BformI G j ξ U ζ W := by
  simp only [BformI, BcoreI, contrI_smul_right, bdotI_smul_left, bdotI_smul_right]; ring
lemma BformI_add_ζ (ξ ζ ζ' : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ U (ζ + ζ') W = BformI G j ξ U ζ W + BformI G j ξ U ζ' W := by
  simp only [BformI, BcoreI, contrI_add_right, bdotI_add_left, bdotI_add_right]; ring
lemma BformI_smul_ζ (r : ℝ) (ξ ζ : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ U (r • ζ) W = r * BformI G j ξ U ζ W := by
  simp only [BformI, BcoreI, contrI_smul_right, bdotI_smul_left, bdotI_smul_right]; ring
lemma BformI_add_U (ξ ζ : Fin m → ℝ) (U U' W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ (U + U') ζ W = BformI G j ξ U ζ W + BformI G j ξ U' ζ W := by
  simp only [BformI, BcoreI, contrI_add_left, bdotI_add_left, bdotI_add_right, ipbI_add_left,
    trbI_add]; ring
lemma BformI_smul_U (r : ℝ) (ξ ζ : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ (r • U) ζ W = r * BformI G j ξ U ζ W := by
  simp only [BformI, BcoreI, contrI_smul_left, bdotI_smul_left, bdotI_smul_right, ipbI_smul_left,
    trbI_smul]; ring
lemma BformI_add_W (ξ ζ : Fin m → ℝ) (U W W' : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ U ζ (W + W') = BformI G j ξ U ζ W + BformI G j ξ U ζ W' := by
  simp only [BformI, BcoreI, contrI_add_left, bdotI_add_right, ipbI_add_right, trbI_add]; ring
lemma BformI_smul_W (r : ℝ) (ξ ζ : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ U ζ (r • W) = r * BformI G j ξ U ζ W := by
  simp only [BformI, BcoreI, contrI_smul_left, bdotI_smul_right, ipbI_smul_right, trbI_smul]; ring

lemma vec_eq_sum_single (x : Fin m → ℝ) : x = ∑ α, x α • Pi.single α (1 : ℝ) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  refine sum_congr rfl fun α _ => ?_
  funext c; simp [Pi.single_apply]

lemma mat_eq_sum_single (U : Matrix (Fin m) (Fin m) ℝ) :
    U = ∑ P : Fin m × Fin m, U P.1 P.2 • Matrix.single P.1 P.2 (1 : ℝ) := by
  rw [Fintype.sum_prod_type' (f := fun a b => U a b • Matrix.single a b (1 : ℝ))]
  conv_lhs => rw [Matrix.matrix_eq_sum_single U]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]

lemma sum_of_additive {V : Type*} [AddCommGroup V] (f : V → ℝ) (hf : ∀ a b, f (a + b) = f a + f b)
    {κ : Type*} (s : Finset κ) (g : κ → V) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum (AddMonoidHom.mk' f hf) g s

/-- **Multilinear representation of the Hessian form by its coefficient tensor**:
`B(ξ, U; ζ, W) = C^{αβ}_{PQ} ξ_α ζ_β U_P W_Q`. -/
theorem BformI_eq_coef (ξ ζ : Fin m → ℝ) (U W : Matrix (Fin m) (Fin m) ℝ) :
    BformI G j ξ U ζ W = ∑ α, ∑ β, ∑ P : Fin m × Fin m, ∑ Q : Fin m × Fin m,
      coefB G j α β P Q * (ξ α * ζ β * U P.1 P.2 * W Q.1 Q.2) := by
  have sξ : ∀ (U : Matrix (Fin m) (Fin m) ℝ) ζ W, BformI G j ξ U ζ W
      = ∑ α, ξ α * BformI G j (Pi.single α 1) U ζ W := fun U ζ W => by
    conv_lhs => rw [vec_eq_sum_single ξ]
    exact (sum_of_additive (fun x => BformI G j x U ζ W)
      (fun a b => BformI_add_ξ G j a b ζ U W) _ _).trans
      (sum_congr rfl fun _ _ => BformI_smul_ξ G j _ _ _ _ _)
  have sζ : ∀ x (U : Matrix (Fin m) (Fin m) ℝ) W, BformI G j x U ζ W
      = ∑ β, ζ β * BformI G j x U (Pi.single β 1) W := fun x U W => by
    conv_lhs => rw [vec_eq_sum_single ζ]
    exact (sum_of_additive (fun y => BformI G j x U y W)
      (fun a b => BformI_add_ζ G j x a b U W) _ _).trans
      (sum_congr rfl fun _ _ => BformI_smul_ζ G j _ _ _ _ _)
  have sU : ∀ x y (W : Matrix (Fin m) (Fin m) ℝ), BformI G j x U y W
      = ∑ P : Fin m × Fin m, U P.1 P.2 * BformI G j x (Matrix.single P.1 P.2 1) y W :=
    fun x y W => by
    conv_lhs => rw [mat_eq_sum_single U]
    exact (sum_of_additive (fun V => BformI G j x V y W)
      (fun a b => BformI_add_U G j x y a b W) _ _).trans
      (sum_congr rfl fun _ _ => BformI_smul_U G j _ _ _ _ _)
  have sW : ∀ x y (V : Matrix (Fin m) (Fin m) ℝ), BformI G j x V y W
      = ∑ Q : Fin m × Fin m, W Q.1 Q.2 * BformI G j x V y (Matrix.single Q.1 Q.2 1) :=
    fun x y V => by
    conv_lhs => rw [mat_eq_sum_single W]
    exact (sum_of_additive (fun V' => BformI G j x V y V')
      (fun a b => BformI_add_W G j x y V a b) _ _).trans
      (sum_congr rfl fun _ _ => BformI_smul_W G j _ _ _ _ _)
  have inner : ∀ α (P : Fin m × Fin m), BformI G j (Pi.single α 1) (Matrix.single P.1 P.2 1) ζ W
      = ∑ β, ∑ Q : Fin m × Fin m, ζ β * (W Q.1 Q.2 * coefB G j α β P Q) := fun α P => by
    rw [sζ]
    refine sum_congr rfl fun β _ => ?_
    rw [sW, mul_sum]
    rfl
  rw [sξ]
  refine sum_congr rfl fun α _ => ?_
  rw [sU, mul_sum]
  simp only [inner, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **The Lagrangian symbol of the coefficient tensor is the `ΓΓ` density**:
`½ C^{αβ}_{PQ} ξ_α ξ_β U_P U_Q = ½ P(ξ)(U, U) = ΓΓ(ξ, U)` for symmetric `G` and `U`. -/
theorem lagrSymbol_coefB (hG : SymM G) (ξ : Fin m → ℝ) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : SymM U) :
    (1 / 2 : ℝ) * ∑ α, ∑ β, ∑ P : Fin m × Fin m, ∑ Q : Fin m × Fin m,
        coefB G j α β P Q * (ξ α * ξ β * U P.1 P.2 * U Q.1 Q.2) = ggDensityI G j ξ U := by
  rw [← BformI_eq_coef, ggDensityI_eq_half_PformI j ξ hG hU, BformI_diag]; ring

end coef

/-! ### The null stress -/

section nullStress

variable {m : ℕ} [NeZero m] (b : LorentzMetric m)

/-- **Null stress**: on `ker P_b(ξ)`, half the metric derivative of the symbol is
`¼ (ξ ⊗ ξ)[H] j_b ⟨U°, U°⟩_b`, where `(ξ ⊗ ξ)[H] = H(ξ♯, ξ♯)`; this is the stress
`dμ = ¼ j_g trp dM` paired with a metric variation in Proposition stress. -/
theorem null_stress_symbol (hm : (m : ℝ) ≠ 2) {ξ T : Cov m} (hT : ξ ⬝ᵥ T ≠ 0) {H : Mat m}
    (hH : IsSymmM H) {U : Mat m} (hU : IsSymmM U) (hP : Pop_g b ξ U = 0) :
    (1 / 2) * dMetricP_g b H ξ U U
      = (1 / 4) * bdot_g b (contr_g b H ξ) ξ * (b.jb * ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ U)) := by
  rw [dMetricP_g_null_kernel b hm hT hH hU hU hP hP, dqMetric_g]
  ring

/-- The null stress is nonnegative on positive metric variations of the cone direction. -/
theorem null_stress_nonneg (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0)
    {T : Cov m} (hT : ξ ⬝ᵥ T ≠ 0) {H : Mat m} (hH : IsSymmM H)
    (hpos : 0 ≤ bdot_g b (contr_g b H ξ) ξ) {U : Mat m} (hU : IsSymmM U)
    (hP : Pop_g b ξ U = 0) : 0 ≤ (1 / 2) * dMetricP_g b H ξ U U := by
  rw [null_stress_symbol b hm hT hH hU hP]
  have := screen_norm_nonneg b hm hq hξ hT hU hP
  have hj := b.jb_pos
  positivity

end nullStress

end VacuumTransport

end
