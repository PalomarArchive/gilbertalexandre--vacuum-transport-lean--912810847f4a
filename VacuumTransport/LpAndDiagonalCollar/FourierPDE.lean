module

public import VacuumTransport.SeparatedSubprincipal

/-!
# `P_b(D)` on Schwartz functions as a Fourier multiplier

On `E = EuclideanSpace ℝ (Fin m)`, with `D = −i∂`:

* **Coefficients** (`PopL`, `Ccoef`, `Pop_g_single_eq_sum`, `Pop_g_eq_sum_single`): the polarized
  Hessian operator `PopL G j ξ ζ U` is bilinear in `(ξ, ζ)` with `PopL ξ ξ = P_b(ξ)`; the coefficient
  tensor `C_b^{αβ} = PopL(e_α, e_β)` gives `P_b(ξ) = C_b^{αβ} ξ_α ξ_β`, and `P_b(ξ)` is linear in the
  amplitude.
* **The operator** (`d2`, `PbD`): `(P_b(D)w)_{de} = Σ_{a,c,α,β} (C_b^{αβ})_{de,ac} (−∂_α∂_β w_{ac})`, an
  honest second-order constant-coefficient differential operator built from `lineDerivOp`.
* **Fourier representation** (`lineDeriv_eb_eq`, `d2_eq`, `PbD_eq_fourierMultiplier`): from
  `SchwartzMap.lineDeriv_eq_fourierMultiplierCLM`, `P_b(D)` is the matrix Fourier multiplier
  `(2π)² P_b(ξ)` (Mathlib's normalization `e^{−2πi⟨x,ξ⟩}`).
* **Gauge invariance** (`PbD_symGrad`): `P_b(D)(∂_a v_c + ∂_c v_a) = 0` in `𝓢(ℝ^m, ℂ)` for every
  Schwartz covector field `v`, exactly, via `PopI_gauge` on the multiplier.
* **Non-vacuity** (`exists_schwartz_ne_zero`, `PbD_symbol_ne_zero`, `exists_gauge_witness`): a smooth
  bump in `𝓢(ℝ⁴, ℂ)` with value `1` at the origin, and a nonzero symbol entry for Minkowski space.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped SchwartzMap ContDiff
open LineDeriv Real Matrix

noncomputable section

namespace VacuumTransport

namespace SchwartzPDE

variable {m : ℕ}

/-- The coordinate basis vector `e_α` of `ℝ^m`. -/
def eb (α : Fin m) : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single α 1

lemma inner_eb (ξ : EuclideanSpace ℝ (Fin m)) (α : Fin m) : inner ℝ ξ (eb α) = ξ α := by
  simp [eb, EuclideanSpace.inner_single_right]

/-- The frequency `ξ ∈ ℝ^m` as a covector `ξ_α = ⟨ξ, e_α⟩`. -/
def covOf (ξ : EuclideanSpace ℝ (Fin m)) : Cov m := fun α => inner ℝ ξ (eb α)

lemma covOf_apply (ξ : EuclideanSpace ℝ (Fin m)) (α : Fin m) : covOf ξ α = ξ α := inner_eb ξ α

/-- A complex Fourier multiplier on `𝓢(ℝ^m, ℂ)`. -/
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ

lemma tg_coord (α : Fin m) :
    (fun ξ : EuclideanSpace ℝ (Fin m) => ((covOf ξ α : ℝ) : ℂ)).HasTemperateGrowth := by
  simp only [covOf]; fun_prop

/-- **The directional derivative as a Fourier multiplier**:
`∂_{e_α} f = 𝓕⁻¹[2πi ξ_α 𝓕f]`. -/
theorem lineDeriv_eb_eq (α : Fin m) (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∂_{eb α} f = FM (fun ξ => (2 * π * Complex.I) * ((covOf ξ α : ℝ) : ℂ)) f := by
  have hg : (fun ξ : EuclideanSpace ℝ (Fin m) => inner ℝ ξ (eb α)).HasTemperateGrowth := by
    fun_prop
  rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ hg,
    ← smul_apply, ← SchwartzMap.fourierMultiplierCLM_smul (by fun_prop)]
  rfl

/-! ### The coefficient tensor `C_b^{αβ}` -/

/-- The Hessian operator polarized in the two covectors: `PopL G j ξ ζ U` is bilinear in `(ξ, ζ)`
and `PopL G j ξ ξ U = P_b(ξ) U`. -/
def PopL (G : Mat m) (j : ℝ) (ξ ζ : Cov m) (U : Mat m) : Mat m :=
  j • ((1 / 2 : ℝ) • (vecMulVec (G *ᵥ ξ) (G *ᵥ contrI G U ζ)
        + vecMulVec (G *ᵥ contrI G U ζ) (G *ᵥ ξ))
      - (bdotI G ξ ζ / 2) • (G * U * G) - (trbI G U / 2) • vecMulVec (G *ᵥ ξ) (G *ᵥ ζ)
      + ((bdotI G ξ ζ * trbI G U - bdotI G ξ (contrI G U ζ)) / 2) • G)

lemma PopL_diag (G : Mat m) (j : ℝ) (ξ : Cov m) (U : Mat m) :
    PopL G j ξ ξ U = PopI G j ξ U := rfl

lemma isBilin_PopL (G : Mat m) (j : ℝ) (U : Mat m) (d e : Fin m) :
    IsBilinCov (fun x y => PopL G j x y U d e) where
  add_left x x' y := by
    simp only [PopL, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
      mulVec_add, Pi.add_apply, bdotI_add_left, smul_eq_mul]; ring
  smul_left r x y := by
    simp only [PopL, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
      mulVec_smul, Pi.smul_apply, bdotI_smul_left, smul_eq_mul]; ring
  add_right x y y' := by
    simp only [PopL, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
      mulVec_add, Pi.add_apply, bdotI_add_right, contrI_add_right, smul_eq_mul]; ring
  smul_right r x y := by
    simp only [PopL, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply,
      mulVec_smul, Pi.smul_apply, bdotI_smul_right, contrI_smul_right, smul_eq_mul]; ring

variable [NeZero m]

/-- **The coefficient tensor `C_b^{αβ}`** of `P_b(D) = C_b^{αβ} D_α D_β`, componentwise:
`(C_b^{αβ})_{de,ac} = PopL(e_α, e_β)(E_{ac})_{de}`. -/
def Ccoef (b : LorentzMetric m) (α β a c d e : Fin m) : ℝ :=
  PopL b.inv b.jb (Pi.single α 1) (Pi.single β 1) (Matrix.single a c 1) d e

/-- The `(d, e)` entry of `P_b(x) U`, as a real-valued function. -/
def PopEnt (b : LorentzMetric m) (x : Cov m) (U : Mat m) (d e : Fin m) : ℝ := Pop_g b x U d e

/-- **`P_b(ξ) = C_b^{αβ} ξ_α ξ_β`** entrywise on the basis matrices. -/
theorem Pop_g_single_eq_sum (b : LorentzMetric m) (x : Cov m) (a c d e : Fin m) :
    PopEnt b x (Matrix.single a c 1) d e = ∑ α, ∑ β, x α * x β * Ccoef b α β a c d e := by
  rw [PopEnt, Pop_g, ← PopL_diag]
  exact (isBilin_PopL b.inv b.jb (Matrix.single a c 1) d e).expand x x

/-- The Hessian operator `U ↦ P_b(ξ) U` as a linear map. -/
def PopLin (b : LorentzMetric m) (x : Cov m) : Mat m →ₗ[ℝ] Mat m where
  toFun U := Pop_g b x U
  map_add' U U' := by
    ext d e
    simp only [Pop_g, PopI, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      vecMulVec_apply, mulVec_add, Pi.add_apply, contrI_add_left, trbI_add, bdotI_add_right,
      Matrix.mul_add, Matrix.add_mul, smul_eq_mul]; ring
  map_smul' r U := by
    ext d e
    simp only [Pop_g, PopI, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      vecMulVec_apply, mulVec_smul, Pi.smul_apply, contrI_smul_left, trbI_smul, bdotI_smul_right,
      Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, RingHom.id_apply]; ring

/-- **Linearity of `P_b(ξ)` in the amplitude**, entrywise on the basis matrices. -/
theorem Pop_g_eq_sum_single (b : LorentzMetric m) (x : Cov m) (U : Mat m) (d e : Fin m) :
    PopEnt b x U d e = ∑ a, ∑ c, U a c * PopEnt b x (Matrix.single a c 1) d e := by
  have h := congrArg (fun M => PopLin b x M d e) (Matrix.matrix_eq_sum_single U)
  simp only [map_sum, Matrix.sum_apply] at h
  rw [show PopEnt b x U d e = PopLin b x U d e from rfl, h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [show Matrix.single a c (U a c) = U a c • Matrix.single a c (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

/-! ### Multiplier calculus -/

section Multiplier

variable {m' : ℕ}

lemma FM_smul_apply {g : EuclideanSpace ℝ (Fin m') → ℂ} (hg : g.HasTemperateGrowth) (k : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) : k • FM g f = FM (fun ξ => k * g ξ) f := by
  rw [← smul_apply, ← SchwartzMap.fourierMultiplierCLM_smul hg]; rfl

lemma FM_comp_apply {g₁ g₂ : EuclideanSpace ℝ (Fin m') → ℂ} (hg₁ : g₁.HasTemperateGrowth)
    (hg₂ : g₂.HasTemperateGrowth) (f : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) :
    FM g₁ (FM g₂ f) = FM (fun ξ => g₁ ξ * g₂ ξ) f :=
  SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hg₁ hg₂ f

lemma FM_sum_apply {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin m') → ℂ}
    (hg : ∀ i ∈ s, (g i).HasTemperateGrowth) (f : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) :
    ∑ i ∈ s, FM (g i) f = FM (fun ξ => ∑ i ∈ s, g i ξ) f := by
  rw [SchwartzMap.fourierMultiplierCLM_sum ℂ hg, sum_apply]

lemma FM_add_apply {g₁ g₂ : EuclideanSpace ℝ (Fin m') → ℂ} (hg₁ : g₁.HasTemperateGrowth)
    (hg₂ : g₂.HasTemperateGrowth) (f : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) :
    FM g₁ f + FM g₂ f = FM (fun ξ => g₁ ξ + g₂ ξ) f := by
  have := FM_sum_apply (Finset.univ : Finset (Fin 2)) (g := ![g₁, g₂])
    (fun i _ => by fin_cases i <;> assumption) f
  simpa [Fin.sum_univ_two] using this

lemma FM_zero_apply (f : 𝓢(EuclideanSpace ℝ (Fin m'), ℂ)) : FM (fun _ => (0 : ℂ)) f = 0 := by
  rw [SchwartzMap.fourierMultiplierCLM_const, zero_smul, zero_apply]

end Multiplier

/-- `∂_α ∂_β` on Schwartz functions. -/
def d2 (α β : Fin m) (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∂_{eb α} (∂_{eb β} f)

/-- **`∂_α∂_β` is the Fourier multiplier `(2πi)² ξ_α ξ_β`.** -/
theorem d2_eq (α β : Fin m) (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    d2 α β f = FM (fun ξ => (2 * π * Complex.I) ^ 2 * ((covOf ξ α : ℝ) : ℂ)
      * ((covOf ξ β : ℝ) : ℂ)) f := by
  rw [d2, lineDeriv_eb_eq, lineDeriv_eb_eq, FM_comp_apply (by simp only [covOf]; fun_prop)
    (by simp only [covOf]; fun_prop)]
  congr 2; funext ξ; ring

/-- **The linearized Einstein operator `P_b(D) = C_b^{αβ} D_α D_β`** on matrix-valued Schwartz
functions, with `D = −i∂`, so `D_α D_β = −∂_α ∂_β`:
`(P_b(D) w)_{de} = Σ_{a,c} Σ_{α,β} (C_b^{αβ})_{de,ac} (−∂_α∂_β w_{ac})`. -/
def PbD (b : LorentzMetric m) (w : Fin m → Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Fin m → Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  fun d e => ∑ a, ∑ c, ∑ α, ∑ β, ((Ccoef b α β a c d e : ℝ) : ℂ) • (-d2 α β (w a c))

/-- The symmetrized gradient `(∂v)_{ac} = ∂_a v_c + ∂_c v_a` of a covector field (the
linearized diffeomorphism `𝓛_X b`, up to the identification `X = b⁻¹v`). -/
def symGrad (v : Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Fin m → Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  fun a c => ∂_{eb a} (v c) + ∂_{eb c} (v a)

/-- The multiplier `(2π)² P_b(ξ)(E_{ac})_{de}` of `P_b(D)`. -/
def Pmult (b : LorentzMetric m) (d e a c : Fin m) (ξ : EuclideanSpace ℝ (Fin m)) : ℂ :=
  (((2 * π) ^ 2 * PopEnt b (covOf ξ) (Matrix.single a c 1) d e : ℝ) : ℂ)

/-- The multiplier `2πi ξ_γ` of `∂_γ`. -/
def Dmult (γ : Fin m) (ξ : EuclideanSpace ℝ (Fin m)) : ℂ := (2 * π * Complex.I) * ((covOf ξ γ : ℝ) : ℂ)

lemma Pmult_eq (b : LorentzMetric m) (d e a c : Fin m) :
    Pmult b d e a c = fun ξ => ∑ α, ∑ β, (((2 * π) ^ 2 * Ccoef b α β a c d e : ℝ) : ℂ)
      * ((covOf ξ α : ℝ) : ℂ) * ((covOf ξ β : ℝ) : ℂ) := by
  funext ξ
  rw [Pmult, Pop_g_single_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

lemma Pmult_tg (b : LorentzMetric m) (d e a c : Fin m) : (Pmult b d e a c).HasTemperateGrowth := by
  rw [Pmult_eq]
  refine Function.HasTemperateGrowth.sum fun α _ => Function.HasTemperateGrowth.sum fun β _ => ?_
  simp only [covOf]; fun_prop

lemma Dmult_tg (γ : Fin m) : (Dmult γ : EuclideanSpace ℝ (Fin m) → ℂ).HasTemperateGrowth := by
  unfold Dmult covOf; fun_prop

lemma lineDeriv_eb_eq' (α : Fin m) (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∂_{eb α} f = FM (Dmult α) f := lineDeriv_eb_eq α f

/-- `P_b(D)` as the sum of the entrywise multipliers `Pmult`. -/
theorem PbD_eq_sum_Pmult (b : LorentzMetric m)
    (w : Fin m → Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (d e : Fin m) :
    PbD b w d e = ∑ a, ∑ c, FM (Pmult b d e a c) (w a c) := by
  have htg : ∀ (k : ℂ) (α β : Fin m), (fun ξ : EuclideanSpace ℝ (Fin m) =>
      k * ((2 * π * Complex.I) ^ 2 * ((covOf ξ α : ℝ) : ℂ) * ((covOf ξ β : ℝ) : ℂ))).HasTemperateGrowth :=
    fun k α β => by simp only [covOf]; fun_prop
  have hterm : ∀ α β a c, ((Ccoef b α β a c d e : ℝ) : ℂ) • (-d2 α β (w a c))
      = FM (fun ξ => (-((Ccoef b α β a c d e : ℝ) : ℂ)) * ((2 * π * Complex.I) ^ 2
        * ((covOf ξ α : ℝ) : ℂ) * ((covOf ξ β : ℝ) : ℂ))) (w a c) := fun α β a c => by
    rw [d2_eq, smul_neg, ← neg_smul, FM_smul_apply (by simpa using htg 1 α β)]
  unfold PbD
  simp_rw [hterm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun α _ => FM_sum_apply Finset.univ
    (g := fun β ξ => (-((Ccoef b α β a c d e : ℝ) : ℂ)) * ((2 * π * Complex.I) ^ 2
      * ((covOf ξ α : ℝ) : ℂ) * ((covOf ξ β : ℝ) : ℂ))) (fun β _ => htg _ α β) (w a c)]
  rw [FM_sum_apply _ (fun α _ => Function.HasTemperateGrowth.sum fun β _ => htg _ α β), Pmult_eq]
  congr 2; funext ξ
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  have hI : (2 * (π : ℂ) * Complex.I) ^ 2 = -(2 * π) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  push_cast
  rw [hI]; ring

/-- **The Fourier representation of `P_b(D)`**: `P_b(D)` is the matrix Fourier multiplier
`(2π)² P_b(ξ)`, i.e. `(P_b(D) w)_{de} = Σ_{a,c} 𝓕⁻¹[(2π)² P_b(ξ)(E_{ac})_{de} 𝓕w_{ac}]`, derived from
`lineDeriv_eq_fourierMultiplierCLM`. -/
theorem PbD_eq_fourierMultiplier (b : LorentzMetric m)
    (w : Fin m → Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (d e : Fin m) :
    PbD b w d e = ∑ a, ∑ c, FM (fun ξ => (((2 * π) ^ 2
      * Pop_g b (covOf ξ) (Matrix.single a c 1) d e : ℝ) : ℂ)) (w a c) :=
  PbD_eq_sum_Pmult b w d e

/-- The real gauge identity behind `PbD_symGrad`: `P_b(x)(x ⊙ e_γ) = 0`, expanded in the basis. -/
lemma gauge_basis_sum (b : LorentzMetric m) (x : Cov m) (γ d e : Fin m) :
    ∑ a, x a * PopEnt b x (Matrix.single a γ 1) d e
      + ∑ c, x c * PopEnt b x (Matrix.single γ c 1) d e = 0 := by
  have h : PopEnt b x (symI x (Pi.single γ 1)) d e = 0 := by
    rw [PopEnt, Pop_g, PopI_gauge b.jb x (Pi.single γ 1) b.inv_symM]; rfl
  rw [Pop_g_eq_sum_single] at h
  rw [← h]
  simp only [symI, Matrix.of_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun a c => if a = γ then x c * PopEnt b x (Matrix.single a c 1) d e
    else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The gauge multiplier vanishes identically. -/
lemma gauge_multiplier_zero (b : LorentzMetric m) (d e γ : Fin m) :
    (fun ξ => ∑ a, Pmult b d e a γ ξ * Dmult a ξ + ∑ c, Pmult b d e γ c ξ * Dmult c ξ)
      = fun _ => (0 : ℂ) := by
  funext ξ
  have h := gauge_basis_sum b (covOf ξ) γ d e
  have key : ∑ a, Pmult b d e a γ ξ * Dmult a ξ + ∑ c, Pmult b d e γ c ξ * Dmult c ξ
      = (2 * π * Complex.I) * (2 * π) ^ 2 * (((∑ a, covOf ξ a * PopEnt b (covOf ξ)
        (Matrix.single a γ 1) d e + ∑ c, covOf ξ c * PopEnt b (covOf ξ)
          (Matrix.single γ c 1) d e : ℝ)) : ℂ) := by
    simp only [Pmult, Dmult]
    push_cast
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> ring
  rw [key, h]; simp

/-- **Exact linearized diffeomorphism invariance on Schwartz functions**:
`P_b(D)(∂_a v_c + ∂_c v_a) = 0` in `𝓢(ℝ^m, ℂ)` for every Schwartz covector field `v`. The
multiplier of `v_γ` is `2πi (2π)² P_b(ξ)(ξ ⊙ e_γ) = 0` by `PopI_gauge`. -/
theorem PbD_symGrad (b : LorentzMetric m) (v : Fin m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    PbD b (symGrad v) = 0 := by
  funext d e
  rw [Pi.zero_apply, Pi.zero_apply]
  have hstep : ∀ a c, FM (Pmult b d e a c) (symGrad v a c)
      = FM (fun ξ => Pmult b d e a c ξ * Dmult a ξ) (v c)
        + FM (fun ξ => Pmult b d e a c ξ * Dmult c ξ) (v a) := fun a c => by
    rw [symGrad, map_add, lineDeriv_eb_eq', lineDeriv_eb_eq',
      FM_comp_apply (Pmult_tg b d e a c) (Dmult_tg a),
      FM_comp_apply (Pmult_tg b d e a c) (Dmult_tg c)]
  rw [PbD_eq_sum_Pmult, Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun c _ =>
    hstep a c).trans Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun a c => FM (fun ξ => Pmult b d e a c ξ * Dmult a ξ) (v c)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [FM_sum_apply _ (g := fun a ξ => Pmult b d e a γ ξ * Dmult a ξ)
      (fun _ _ => (Pmult_tg b d e _ _).mul (Dmult_tg _)),
    FM_sum_apply _ (g := fun c ξ => Pmult b d e γ c ξ * Dmult c ξ)
      (fun _ _ => (Pmult_tg b d e _ _).mul (Dmult_tg _)),
    FM_add_apply (g₁ := fun ξ => ∑ a, Pmult b d e a γ ξ * Dmult a ξ)
      (g₂ := fun ξ => ∑ c, Pmult b d e γ c ξ * Dmult c ξ)
      (Function.HasTemperateGrowth.sum fun _ _ => (Pmult_tg b d e _ _).mul
    (Dmult_tg _)) (Function.HasTemperateGrowth.sum fun _ _ => (Pmult_tg b d e _ _).mul
    (Dmult_tg _)), gauge_multiplier_zero, FM_zero_apply]

/-! ### Non-vacuity -/

/-- **A nonzero Schwartz function on `ℝ⁴`**: a smooth bump (`= 1` on the unit ball, supported in the
ball of radius `2`), complexified. -/
theorem exists_schwartz_ne_zero :
    ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ), φ 0 = 1 := by
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, one_pos, one_lt_two⟩
  have h₁ : HasCompactSupport (fun x => ((f x : ℝ) : ℂ)) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  have h₂ : ContDiff ℝ ∞ (fun x => ((f x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp f.contDiff
  refine ⟨h₁.toSchwartzMap h₂, ?_⟩
  have hf0 : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  simp [hf0]

/-- **`P_b(D)` is not the zero operator**: for the Minkowski metric in `m = 4`, the Fourier symbol
`(2π)² P_η(ξ)(E₂₂)₃₃` at the spacelike frequency `ξ = e₁` equals `(2π)²/2 ≠ 0`. -/
theorem PbD_symbol_ne_zero :
    Pmult (minkowskiMetric : LorentzMetric 4) 3 3 2 2 (EuclideanSpace.single 1 1)
      = (((2 * π) ^ 2 / 2 : ℝ) : ℂ) := by
  have hcov : covOf (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = Pi.single 1 1 := by
    funext α; rw [covOf_apply]; fin_cases α <;> simp
  rw [Pmult, PopEnt, hcov, Pop_g_minkowski]
  congr 1
  simp [Pop, contr, qb, bdot, trb, η, Fin.sum_univ_four, Matrix.single_apply]
  ring

/-- **Gauge invariance on a nonzero field**: for the bump `φ ≠ 0`, the pure-gauge field
`∂_a φ + ∂_c φ` (all components `v_γ = φ`) is annihilated by `P_b(D)` for the Minkowski metric. -/
theorem exists_gauge_witness :
    ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ), φ 0 = 1 ∧
      PbD minkowskiMetric (symGrad fun _ => φ) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_ne_zero
  exact ⟨φ, hφ, PbD_symGrad _ _⟩

end SchwartzPDE

end VacuumTransport

end
