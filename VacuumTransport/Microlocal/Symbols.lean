module

public import VacuumTransport.Microlocal.Commutator

/-!
# Order-zero symbols and their `L²` theory

* **Homogeneous multipliers** (`homExt`): the `0`-homogeneous extension `ξ ↦ σ(ξ/|ξ|)` (and `0` at
  `ξ = 0`) of a continuous `σ`, bounded by `sup_{|ω|=1} |σ|` (`norm_homExt_le`), linear and
  multiplicative in `σ`, depending only on `σ` restricted to the unit sphere, and slowly varying
  (`slowlyVarying_homExt`) by `|ξ/|ξ| − η/|η|| ≤ 2|ξ − η|/|ξ|` (`norm_normalize_sub_le`).
* **The symbol class `S⁰`** (`S0Symbol`): finite sums `a(x, ξ) = Σᵢ χᵢ(x) σᵢ(ξ/|ξ|)` of
  continuous compactly supported `χᵢ` and continuous `σᵢ`, with quantization
  `Op(a) = Σᵢ χᵢ(x) σᵢ(D)` (`S0Symbol.op`) and principal symbol on `ℝ^m × 𝕊^{m−1}`
  (`S0Symbol.principal`). Every element of `C_c(ℝ^m) ⊗ C(𝕊^{m−1})` is such a symbol.
* **`L²` boundedness** (`S0Symbol.norm_op_le`): `‖Op(a)‖ ≤ Σᵢ ‖χᵢ‖_∞ ‖σᵢ‖_{𝕊}`, by Plancherel.
* **Calculus modulo compact operators**: `[ψ, Op(a)]` is completely continuous for every continuous
  compactly supported `ψ` (`S0Symbol.isCC_commutator`), and so are `Op(a) Op(b) − Op(ab)`
  (`S0Symbol.isCC_op_mul`) and `Op(a)* − Op(ā)` (`S0Symbol.isCC_op_adjoint`): the quantization is
  a `*`-homomorphism modulo compacts. Symbols vanishing at frequency infinity give completely
  continuous operators (`isCC_mulOp_fmult_of_tendsto`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology ComplexConjugate Metric
open scoped ENNReal

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### The normalization `ξ ↦ ξ/|ξ|` -/

/-- **Lipschitz bound for the normalization**: `|ξ/|ξ| − η/|η|| ≤ 2|ξ − η|/|ξ|` for `ξ ≠ 0`. -/
lemma norm_normalize_sub_le {x y : Rm m} (hx : x ≠ 0) :
    ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hx0.ne', zero_sub, norm_neg, mul_div_assoc, div_self hx0.ne']
    norm_num
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have e : ‖y‖⁻¹ • y - ‖x‖⁻¹ • x = ‖x‖⁻¹ • (y - x) + (‖y‖⁻¹ - ‖x‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : |‖y‖⁻¹ - ‖x‖⁻¹| * ‖y‖ = |‖x‖ - ‖y‖| / ‖x‖ := by
    rw [show ‖y‖⁻¹ - ‖x‖⁻¹ = (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖) by field_simp, abs_div,
      abs_of_pos (mul_pos hx0 hy0)]
    field_simp
  rw [h1]
  have h2 : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le y x
  rw [show 2 * ‖y - x‖ / ‖x‖ = ‖x‖⁻¹ * ‖y - x‖ + ‖y - x‖ / ‖x‖ by field_simp; ring]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h2 hx0.le)

/-! ### Homogeneous extensions -/

open Classical in
/-- The `0`-homogeneous extension `ξ ↦ σ(ξ/|ξ|)` of `σ`, set to `0` at `ξ = 0`. -/
def homExt (σ : Rm m → ℂ) (ξ : Rm m) : ℂ := if ξ = 0 then 0 else σ (‖ξ‖⁻¹ • ξ)

lemma homExt_of_ne {σ : Rm m → ℂ} {ξ : Rm m} (h : ξ ≠ 0) : homExt σ ξ = σ (‖ξ‖⁻¹ • ξ) := by
  simp [homExt, h]

lemma homExt_zero (σ : Rm m → ℂ) : homExt σ 0 = 0 := by simp [homExt]

lemma norm_normalize {ξ : Rm m} (h : ξ ≠ 0) : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma normalize_mem_sphere {ξ : Rm m} (h : ξ ≠ 0) : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : Rm m) 1 := by
  rw [mem_sphere_zero_iff_norm]; exact norm_normalize h

lemma homExt_smul {σ : Rm m → ℂ} {t : ℝ} (ht : 0 < t) (ξ : Rm m) :
    homExt σ (t • ξ) = homExt σ ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have htξ : t • ξ ≠ 0 := smul_ne_zero ht.ne' hξ
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [homExt_of_ne htξ, homExt_of_ne hξ, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 2
  field_simp

lemma homExt_of_norm_eq_one {σ : Rm m → ℂ} {ξ : Rm m} (h : ‖ξ‖ = 1) : homExt σ ξ = σ ξ := by
  have hξ : ξ ≠ 0 := by rintro rfl; simp at h
  rw [homExt_of_ne hξ, h, inv_one, one_smul]

/-- `homExt σ` only depends on `σ` restricted to the unit sphere. -/
lemma homExt_congr {σ τ : Rm m → ℂ} (h : ∀ ω : Rm m, ‖ω‖ = 1 → σ ω = τ ω) :
    homExt σ = homExt τ := by
  funext ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [homExt_zero]
  rw [homExt_of_ne hξ, homExt_of_ne hξ, h _ (norm_normalize hξ)]

lemma homExt_add (σ τ : Rm m → ℂ) :
    homExt (fun ω => σ ω + τ ω) = fun ξ => homExt σ ξ + homExt τ ξ := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma homExt_sub (σ τ : Rm m → ℂ) :
    homExt (fun ω => σ ω - τ ω) = fun ξ => homExt σ ξ - homExt τ ξ := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma homExt_mul (σ τ : Rm m → ℂ) :
    homExt (fun ω => σ ω * τ ω) = fun ξ => homExt σ ξ * homExt τ ξ := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma homExt_const_mul (c : ℂ) (σ : Rm m → ℂ) :
    homExt (fun ω => c * σ ω) = fun ξ => c * homExt σ ξ := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma homExt_conj (σ : Rm m → ℂ) :
    homExt (fun ω => conj (σ ω)) = fun ξ => conj (homExt σ ξ) := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma homExt_sum {ι : Type*} (s : Finset ι) (σ : ι → Rm m → ℂ) :
    homExt (fun ω => ∑ i ∈ s, σ i ω) = fun ξ => ∑ i ∈ s, homExt (σ i) ξ := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma homExt_ofReal (σ : Rm m → ℝ) :
    homExt (fun ω => (σ ω : ℂ)) = fun ξ => ((if ξ = 0 then 0 else σ (‖ξ‖⁻¹ • ξ) : ℝ) : ℂ) := by
  funext ξ; rcases eq_or_ne ξ 0 with rfl | hξ <;> simp [homExt, *]

lemma measurable_homExt {σ : Rm m → ℂ} (hσ : Continuous σ) : Measurable (homExt σ) := by
  classical
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (hσ.measurable.comp (measurable_norm.inv.smul measurable_id))

/-- The sup of `|σ|` over the unit sphere (`0` on the empty sphere). -/
def supS (σ : Rm m → ℂ) : ℝ := ⨆ ω : sphere (0 : Rm m) 1, ‖σ ω‖

lemma bddAbove_sphere {σ : Rm m → ℂ} (hσ : Continuous σ) :
    BddAbove (Set.range fun ω : sphere (0 : Rm m) 1 => ‖σ ω‖) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Rm m) 1).exists_bound_of_continuousOn hσ.continuousOn
  exact ⟨C, by rintro _ ⟨ω, rfl⟩; exact hC ω ω.2⟩

lemma supS_nonneg (σ : Rm m → ℂ) : 0 ≤ supS σ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma norm_le_supS {σ : Rm m → ℂ} (hσ : Continuous σ) {ω : Rm m} (hω : ‖ω‖ = 1) :
    ‖σ ω‖ ≤ supS σ :=
  le_ciSup (f := fun ω : sphere (0 : Rm m) 1 => ‖σ ω‖) (bddAbove_sphere hσ)
    ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩

lemma supS_le {σ : Rm m → ℂ} {C : ℝ} (hC0 : 0 ≤ C) (h : ∀ ω : Rm m, ‖ω‖ = 1 → ‖σ ω‖ ≤ C) :
    supS σ ≤ C := by
  rcases isEmpty_or_nonempty (sphere (0 : Rm m) 1) with hS | hS
  · simp [supS, hC0]
  · exact ciSup_le fun ω => h ω (mem_sphere_zero_iff_norm.mp ω.2)

lemma norm_homExt_le {σ : Rm m → ℂ} (hσ : Continuous σ) (ξ : Rm m) :
    ‖homExt σ ξ‖ ≤ supS σ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [homExt_zero, norm_zero]; exact supS_nonneg σ
  rw [homExt_of_ne hξ]; exact norm_le_supS hσ (norm_normalize hξ)

lemma bdd_homExt {σ : Rm m → ℂ} (hσ : Continuous σ) : Bdd (homExt σ) :=
  ⟨(measurable_homExt hσ).aestronglyMeasurable, supS σ, norm_homExt_le hσ⟩

/-- `‖σ(D) − τ(D)‖ ≤ sup_{𝕊} |σ − τ|`. -/
lemma norm_fmult_homExt_sub_le {σ τ : Rm m → ℂ} (hσ : Continuous σ) (hτ : Continuous τ) :
    ‖fmult (homExt σ) - fmult (homExt τ)‖ ≤ supS (fun ω => σ ω - τ ω) := by
  rw [← fmult_sub (bdd_homExt hσ) (bdd_homExt hτ), ← homExt_sub]
  exact norm_fmult_le (bdd_homExt (hσ.sub hτ)) (supS_nonneg _) (norm_homExt_le (hσ.sub hτ))

lemma norm_fmult_homExt_le {σ : Rm m → ℂ} (hσ : Continuous σ) :
    ‖fmult (homExt σ)‖ ≤ supS σ :=
  norm_fmult_le (bdd_homExt hσ) (supS_nonneg _) (norm_homExt_le hσ)

/-- **Homogeneous extensions are slowly varying.** -/
theorem slowlyVarying_homExt {σ : Rm m → ℂ} (hσ : Continuous σ) : SlowlyVarying (homExt σ) := by
  intro ε hε ρ
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : Rm m) 1).uniformContinuousOn_of_continuous hσ.continuousOn) ε hε
  refine ⟨2 * |ρ| / δ + |ρ| + 1, fun ξ ζ hξ hζ => ?_⟩
  have hρ : ‖ζ‖ ≤ |ρ| := hζ.trans (le_abs_self ρ)
  have hξpos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ
  have hξ0 : ξ ≠ 0 := norm_pos_iff.mp hξpos
  have hξζ : ξ + ζ ≠ 0 := by
    intro h
    have : ‖ξ‖ = ‖ζ‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    have h2 : 2 * |ρ| / δ + |ρ| + 1 ≤ |ρ| := by linarith
    have h3 : 0 ≤ 2 * |ρ| / δ := by positivity
    linarith
  rw [homExt_of_ne hξζ, homExt_of_ne hξ0]
  have hd := norm_normalize_sub_le (y := ξ + ζ) hξ0
  rw [add_sub_cancel_left] at hd
  have hlt : 2 * ‖ζ‖ / ‖ξ‖ < δ := by
    rw [div_lt_iff₀ hξpos]
    have h1 : 2 * |ρ| / δ < ‖ξ‖ := by linarith [abs_nonneg ρ]
    rw [div_lt_iff₀ hδ] at h1
    nlinarith
  rw [← dist_eq_norm]
  exact (hδε _ (normalize_mem_sphere hξζ) _ (normalize_mem_sphere hξ0)
    (by rw [dist_eq_norm]; exact hd.trans_lt hlt)).le

/-! ### The symbol class `S⁰` -/

/-- **Order-zero symbols** `a(x, ξ) = Σᵢ χᵢ(x) σᵢ(ξ/|ξ|)` over a finite index type: continuous
compactly supported spatial factors `χᵢ` and continuous directional factors `σᵢ` (only their values
on the unit sphere matter). -/
structure S0Symbol (m : ℕ) where
  /-- The index type of the terms. -/
  ι : Type
  [fι : Fintype ι]
  /-- The spatial factors. -/
  χ : ι → Rm m → ℂ
  /-- The directional factors. -/
  σ : ι → Rm m → ℂ
  χ_cont : ∀ i, Continuous (χ i)
  χ_supp : ∀ i, HasCompactSupport (χ i)
  σ_cont : ∀ i, Continuous (σ i)

attribute [instance] S0Symbol.fι

namespace S0Symbol

variable (a b : S0Symbol m)

/-- The full symbol `a(x, ξ) = Σᵢ χᵢ(x) σᵢ(ξ/|ξ|)`. -/
def toFun (x ξ : Rm m) : ℂ := ∑ i, a.χ i x * homExt (a.σ i) ξ

/-- The principal symbol on `ℝ^m × 𝕊^{m−1}` (evaluated at unit `ω`). -/
def principal (x ω : Rm m) : ℂ := ∑ i, a.χ i x * a.σ i ω

lemma toFun_eq_principal (x : Rm m) {ξ : Rm m} (hξ : ξ ≠ 0) :
    a.toFun x ξ = a.principal x (‖ξ‖⁻¹ • ξ) := by
  simp [toFun, principal, homExt_of_ne hξ]

/-- **The quantization** `Op(a) = Σᵢ χᵢ(x) σᵢ(D)`. -/
def op : L2 m →L[ℂ] L2 m := ∑ i, mulOp (a.χ i) ∘L fmult (homExt (a.σ i))

lemma bdd_χ (i : a.ι) : Bdd (a.χ i) := bdd_of_compactSupport (a.χ_cont i) (a.χ_supp i)

/-- An `L^∞` bound of a spatial factor. -/
def supχ (i : a.ι) : ℝ := (bdd_χ a i).2.choose

/-- **`L²` boundedness** of the quantization. -/
theorem norm_op_le : ‖a.op‖ ≤ ∑ i, max (a.supχ i) 0 * supS (a.σ i) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul (norm_mulOp_le (a.bdd_χ i) (le_max_right _ _) fun x =>
    ((a.bdd_χ i).2.choose_spec x).trans (le_max_left _ _)) (norm_fmult_homExt_le (a.σ_cont i))
    (norm_nonneg _) (le_max_right _ _)

/-- A single product symbol `χ(x) σ(ξ/|ξ|)`. -/
def single (χ σ : Rm m → ℂ) (hχ : Continuous χ) (hs : HasCompactSupport χ) (hσ : Continuous σ) :
    S0Symbol m where
  ι := Unit
  χ := fun _ => χ
  σ := fun _ => σ
  χ_cont := fun _ => hχ
  χ_supp := fun _ => hs
  σ_cont := fun _ => hσ

lemma op_single (χ σ : Rm m → ℂ) (hχ : Continuous χ) (hs : HasCompactSupport χ)
    (hσ : Continuous σ) : (single χ σ hχ hs hσ).op = mulOp χ ∘L fmult (homExt σ) := by
  simp only [op]
  exact Fintype.sum_unique (fun _ : Unit => mulOp χ ∘L fmult (homExt σ))

lemma principal_single (χ σ : Rm m → ℂ) (hχ : Continuous χ) (hs : HasCompactSupport χ)
    (hσ : Continuous σ) (x ω : Rm m) : (single χ σ hχ hs hσ).principal x ω = χ x * σ ω := by
  simp only [principal]
  exact Fintype.sum_unique (fun _ : Unit => χ x * σ ω)

lemma mulOp_comm {g₁ g₂ : Rm m → ℂ} (h₁ : Bdd g₁) (h₂ : Bdd g₂) :
    mulOp g₁ ∘L mulOp g₂ = mulOp g₂ ∘L mulOp g₁ := by
  rw [← mulOp_mul h₁ h₂, ← mulOp_mul h₂ h₁]; simp only [mul_comm]

/-- **Commutators with spatial cutoffs are compact.** -/
theorem isCC_commutator {ψ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    IsCC (mulOp ψ ∘L a.op - a.op ∘L mulOp ψ) := by
  have hψB := bdd_of_compactSupport hψ hψs
  have e : mulOp ψ ∘L a.op - a.op ∘L mulOp ψ =
      ∑ i, mulOp (a.χ i) ∘L (mulOp ψ ∘L fmult (homExt (a.σ i)) -
        fmult (homExt (a.σ i)) ∘L mulOp ψ) := by
    simp only [op, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext1 u
    have hc := congrArg (fun T : L2 m →L[ℂ] L2 m => T (fmult (homExt (a.σ i)) u))
      (mulOp_comm hψB (a.bdd_χ i))
    simp only [ContinuousLinearMap.comp_apply, sub_apply] at hc ⊢
    rw [hc, map_sub]
  rw [e]
  exact isCC_sum _ fun i _ =>
    (isCC_commutator_of_compactSupport hψ hψs (bdd_homExt (a.σ_cont i))
      (slowlyVarying_homExt (a.σ_cont i))).comp_left _

/-- The product symbol `(ab)(x, ξ) = a(x, ξ) b(x, ξ)`. -/
def mul : S0Symbol m where
  ι := a.ι × b.ι
  χ := fun p x => a.χ p.1 x * b.χ p.2 x
  σ := fun p ω => a.σ p.1 ω * b.σ p.2 ω
  χ_cont := fun _ => (a.χ_cont _).mul (b.χ_cont _)
  χ_supp := fun p => (a.χ_supp p.1).mul_right
  σ_cont := fun _ => (a.σ_cont _).mul (b.σ_cont _)

lemma sum_mul_ι {M : Type*} [AddCommMonoid M] (f : (a.mul b).ι → M) :
    ∑ p, f p = ∑ i : a.ι, ∑ j : b.ι, f (i, j) :=
  Fintype.sum_prod_type f

lemma principal_mul (x ω : Rm m) :
    (a.mul b).principal x ω = a.principal x ω * b.principal x ω := by
  rw [principal, sum_mul_ι, principal, principal, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [mul]; ring

/-- **The quantization is multiplicative modulo compacts**: `Op(a) Op(b) − Op(ab)` is completely
continuous. -/
theorem isCC_op_mul : IsCC (a.op ∘L b.op - (a.mul b).op) := by
  have e : a.op ∘L b.op - (a.mul b).op = ∑ i, ∑ j,
      mulOp (a.χ i) ∘L ((fmult (homExt (a.σ i)) ∘L mulOp (b.χ j) -
        mulOp (b.χ j) ∘L fmult (homExt (a.σ i))) ∘L fmult (homExt (b.σ j))) := by
    rw [op, op, op, sum_mul_ι, ContinuousLinearMap.finsetSum_comp]
    simp only [ContinuousLinearMap.comp_finsetSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : (a.mul b).χ (i, j) = fun x => a.χ i x * b.χ j x := rfl
    have h2 : (a.mul b).σ (i, j) = fun ω => a.σ i ω * b.σ j ω := rfl
    rw [h1, h2, mulOp_mul (a.bdd_χ i) (b.bdd_χ j), homExt_mul,
      fmult_mul (bdd_homExt (a.σ_cont i)) (bdd_homExt (b.σ_cont j))]
    ext1 u
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
  rw [e]
  refine isCC_sum _ fun i _ => isCC_sum _ fun j _ => ?_
  have h := (isCC_commutator_of_compactSupport (b.χ_cont j) (b.χ_supp j)
    (bdd_homExt (a.σ_cont i)) (slowlyVarying_homExt (a.σ_cont i))).neg
  rw [neg_sub] at h
  exact (h.comp_right _).comp_left _

/-- The conjugate symbol `ā`. -/
def conjSym : S0Symbol m where
  ι := a.ι
  χ := fun i x => conj (a.χ i x)
  σ := fun i ω => conj (a.σ i ω)
  χ_cont := fun i => Complex.continuous_conj.comp (a.χ_cont i)
  χ_supp := fun i => (a.χ_supp i).comp_left (map_zero _)
  σ_cont := fun i => Complex.continuous_conj.comp (a.σ_cont i)

lemma principal_conjSym (x ω : Rm m) : a.conjSym.principal x ω = conj (a.principal x ω) := by
  simp only [principal, map_sum, map_mul]
  rfl

/-- **The quantization is a `*`-map modulo compacts**: `Op(a)* − Op(ā)` is completely continuous. -/
theorem isCC_op_adjoint : IsCC (ContinuousLinearMap.adjoint a.op - a.conjSym.op) := by
  have e : ContinuousLinearMap.adjoint a.op - a.conjSym.op = ∑ i,
      (fmult (homExt fun ω => conj (a.σ i ω)) ∘L mulOp (fun x => conj (a.χ i x)) -
        mulOp (fun x => conj (a.χ i x)) ∘L fmult (homExt fun ω => conj (a.σ i ω))) := by
    have hs : ContinuousLinearMap.adjoint a.op =
        ∑ i, ContinuousLinearMap.adjoint (mulOp (a.χ i) ∘L fmult (homExt (a.σ i))) :=
      map_sum (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := L2 m) (F := L2 m)) _ _
    have hc : a.conjSym.op = ∑ i : a.ι,
        mulOp (fun x => conj (a.χ i x)) ∘L fmult (homExt fun ω => conj (a.σ i ω)) := rfl
    rw [hs, hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_comp, adjoint_mulOp (a.bdd_χ i),
      adjoint_fmult (bdd_homExt (a.σ_cont i)), homExt_conj]
  rw [e]
  refine isCC_sum _ fun i _ => ?_
  have h := (isCC_commutator_of_compactSupport (Complex.continuous_conj.comp (a.χ_cont i))
    ((a.χ_supp i).comp_left (map_zero _)) (bdd_homExt
      (Complex.continuous_conj.comp (a.σ_cont i)))
    (slowlyVarying_homExt (Complex.continuous_conj.comp (a.σ_cont i)))).neg
  rw [neg_sub] at h
  exact h

end S0Symbol

end VacuumTransport.Microlocal
