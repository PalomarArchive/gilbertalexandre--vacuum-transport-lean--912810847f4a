module

public import VacuumTransport.HarmonicAnalysis.CaplocTrilinear

/-!
# Concrete Mikhlin multipliers, the per-band commutator `(M20)` and a concrete `(M12)`

* **Homogeneous symbols are Mikhlin multipliers** (`norm_iteratedFDeriv_homogeneous`,
  `mikhlinSymbol_of_homogeneous_zero`, `homogeneous_zero_Lp`): a symbol smooth on `ℝ^m ∖ 0` and
  homogeneous of degree `d` satisfies `|ξ|^k |D^kσ(ξ)| = |ξ|^d |D^kσ(ξ̂)|` (scaling); for `d = 0`
  compactness of the sphere gives the Mikhlin bounds, hence `L^p` boundedness, `1 < p < ∞`. This
  covers the Riesz transforms `ξ_α/|ξ|` (`rieszSym`, `riesz_Lp`), the normalized principal symbol
  `P_b(ξ̂)` of Prop. 16 and every product of such symbols.
* **Dilation invariance** (`MikhlinSymbol.comp_smul`): `σ(c ·)` has the same Mikhlin constant, so the
  operators `σ(2^{−j}D)` are bounded on `L^p` uniformly in `j` (`mikhlin_dilate_Lp`).
* **Lemma 27 `(M20)`, band by band** (`M20_band`): `‖2^k [Δ_k, B] v‖_p ≤ C(m) ‖∇B‖_∞ ‖v‖_p`
  uniformly in `k ∈ ℤ` (the kernel estimate behind the low part of the square-function bound).
* `PrincipalLimit` obtains the full high-frequency estimate for the signed principal
  equation directly from the variable-coefficient divergence system.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

section Homogeneous

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **Scaling of the derivatives of a homogeneous symbol**: if `σ` is smooth on `ℝ^m ∖ 0` and
`σ(cη) = c^d σ(η)` for `c > 0`, then `|ξ|^k |D^kσ(ξ)| = |ξ|^d |D^kσ(ξ/|ξ|)|`. -/
theorem norm_iteratedFDeriv_homogeneous {σ : E → ℂ} {d : ℝ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ η : E, η ≠ 0 → σ (c • η) = ((c ^ d : ℝ) : ℂ) * σ η) (k : ℕ)
    {ξ : E} (hξ : ξ ≠ 0) :
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ = ‖ξ‖ ^ d * ‖iteratedFDeriv ℝ k σ (‖ξ‖⁻¹ • ξ)‖ := by
  set c := ‖ξ‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 hξ
  set w₀ : E := c⁻¹ • ξ with hw₀
  have hw₀0 : w₀ ≠ 0 := smul_ne_zero (inv_ne_zero hc0.ne') hξ
  have hcw₀ : c • w₀ = ξ := by rw [hw₀, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  set U : Set E := {0}ᶜ with hU
  have hUo : IsOpen U := isOpen_compl_singleton
  have hUu : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  set L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E with hL
  have hLU : L ⁻¹' U = U := by ext η; simp [hL, U, hc0.ne']
  have hLw₀ : L w₀ = ξ := by rw [← hcw₀]; rfl
  -- the derivative of `σ ∘ L` at `w₀`, computed by the chain rule
  have key : iteratedFDeriv ℝ k (σ ∘ L) w₀
      = (iteratedFDeriv ℝ k σ ξ).compContinuousLinearMap fun _ => L := by
    rw [← iteratedFDerivWithin_of_isOpen k hUo (hw₀0 : w₀ ∈ U)]
    have h := L.iteratedFDerivWithin_comp_right hσ hUu (by rw [hLU]; exact hUu)
      (by rw [hLw₀]; exact hξ) (i := k) (by exact_mod_cast le_top)
    rw [hLU] at h
    rw [h, hLw₀, iteratedFDerivWithin_of_isOpen k hUo (hξ : ξ ∈ U)]
  have hcomp : (iteratedFDeriv ℝ k σ ξ).compContinuousLinearMap (fun _ => L)
      = (c ^ k) • iteratedFDeriv ℝ k σ ξ := by
    ext v
    change (iteratedFDeriv ℝ k σ ξ) (fun i => c • v i) = c ^ k • (iteratedFDeriv ℝ k σ ξ) v
    rw [(iteratedFDeriv ℝ k σ ξ).map_smul_univ (fun _ => c) v, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  -- the same derivative from homogeneity
  have hhomU : EqOn (σ ∘ L) (((c ^ d : ℝ) : ℂ) • σ) U := fun η hη => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    exact hhom c hc0 η hη
  have key2 : iteratedFDeriv ℝ k (σ ∘ L) w₀ = ((c ^ d : ℝ) : ℂ) • iteratedFDeriv ℝ k σ w₀ := by
    rw [← iteratedFDerivWithin_of_isOpen k hUo (hw₀0 : w₀ ∈ U),
      iteratedFDerivWithin_congr hhomU (hw₀0 : w₀ ∈ U),
      iteratedFDerivWithin_const_smul_apply ((hσ w₀ hw₀0).of_le (by exact_mod_cast le_top)) hUu
        hw₀0, iteratedFDerivWithin_of_isOpen k hUo (hw₀0 : w₀ ∈ U)]
  have hfin := congrArg norm (key.symm.trans key2)
  rw [hcomp, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0.le k), Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hc0.le d)] at hfin
  exact hfin

/-- **Degree-zero homogeneous symbols are Mikhlin symbols**: if `σ` is smooth on `ℝ^m ∖ 0` and
`σ(cξ) = σ(ξ)` for `c > 0`, then `|ξ|^k |D^kσ(ξ)| ≤ A` for `k ≤ N`, `A` the maximum of
`|D^kσ|` over the unit sphere. -/
theorem mikhlinSymbol_of_homogeneous_zero {σ : E → ℂ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ η : E, η ≠ 0 → σ (c • η) = σ η) (N : ℕ) :
    ∃ A, MikhlinSymbol σ N A := by
  have hcont : ∀ k, ContinuousOn (fun η => ‖iteratedFDeriv ℝ k σ η‖) (sphere (0 : E) 1) := by
    intro k
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    have h1 := hσ.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hU.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ k σ) ({0}ᶜ : Set E) :=
      h1.congr fun η hη => (iteratedFDerivWithin_of_isOpen k hU hη).symm
    refine (h2.mono fun η hη => ?_).norm
    simp only [mem_sphere_iff_norm, sub_zero] at hη
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl; simp at hη
  have hb : ∀ k, ∃ B, ∀ η ∈ sphere (0 : E) 1, ‖‖iteratedFDeriv ℝ k σ η‖‖ ≤ B := fun k =>
    (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (hcont k)
  choose B hB using hb
  refine ⟨∑ k ∈ Finset.range (N + 1), max (B k) 0,
    ⟨Finset.sum_nonneg fun k _ => le_max_right _ _, hσ, fun k hk ξ hξ => ?_⟩⟩
  have h := norm_iteratedFDeriv_homogeneous (d := 0) hσ (fun c hc η hη => by
    rw [Real.rpow_zero, Complex.ofReal_one, one_mul]; exact hhom c hc η hη) k hξ
  rw [h, Real.rpow_zero, one_mul]
  have hunit : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have h1 := hB k _ hunit
  rw [norm_norm] at h1
  exact (h1.trans (le_max_left _ _)).trans (Finset.single_le_sum
    (f := fun k => max (B k) 0) (fun k _ => le_max_right _ _) (Finset.mem_range.2 (by omega)))

/-- **`L^p` boundedness of degree-zero homogeneous multipliers** (Riesz transforms, `P_b(D̂)`, cap
functions of the direction): `‖σ(D)f‖_p ≤ C ‖f‖_p`, `1 < p < ∞`, for Schwartz `f`. -/
theorem homogeneous_zero_Lp (hm : 1 ≤ m) {σ : E → ℂ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ η : E, η ≠ 0 → σ (c • η) = σ η) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, ℂ), eLpNorm (symbolOp σ f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal C * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero hσ hhom (m + 2)
  have hA1 : MikhlinSymbol σ (m + 2) (A + 1) :=
    ⟨by linarith [hA.nonneg], hA.smooth, fun k hk ξ hξ => (hA.bound k hk ξ hξ).trans (by linarith)⟩
  have hc : 0 ≤ mikhlinConst m p := czLpConst_nonneg two_pos
    (mul_nonneg mikhlinSmoothConst_nonneg czSmoothConst_nonneg) hp
  refine ⟨mikhlinConst m p * (A + 1), mul_nonneg hc (by linarith [hA.nonneg]), fun f => ?_⟩
  exact mikhlin_multiplier_Lp hm (by linarith [hA.nonneg]) hA1 hp f

/-- The Riesz symbol `ξ_α/|ξ|`. -/
def rieszSym (α : Fin m) (ξ : E) : ℂ := ((ξ α / ‖ξ‖ : ℝ) : ℂ)

lemma contDiffOn_rieszSym (α : Fin m) : ContDiffOn ℝ ∞ (rieszSym α) {0}ᶜ := by
  intro ξ hξ
  have hξ0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hn : ContDiffAt ℝ ∞ (fun η : E => ‖η‖) ξ := contDiffAt_norm ℝ hξ
  have hc : ContDiffAt ℝ ∞ (fun η : E => η α) ξ :=
    ((EuclideanSpace.proj α : E →L[ℝ] ℝ).contDiff).contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (hc.div hn hξ0)).contDiffWithinAt

lemma rieszSym_homogeneous (α : Fin m) (c : ℝ) (hc : 0 < c) (η : E) (_ : η ≠ 0) :
    rieszSym α (c • η) = rieszSym α η := by
  simp only [rieszSym, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc.le]
  congr 1
  rw [mul_div_mul_left _ _ hc.ne']

/-- **The Riesz transforms are bounded on `L^p`**, `1 < p < ∞`. -/
theorem riesz_Lp (hm : 1 ≤ m) (α : Fin m) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, ℂ), eLpNorm (symbolOp (rieszSym α) f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal C * eLpNorm (⇑f) (ENNReal.ofReal p) volume :=
  homogeneous_zero_Lp hm (contDiffOn_rieszSym α) (rieszSym_homogeneous α) hp

end Homogeneous

/-! ### Dilations, the per-band commutator `(M20)` and a concrete `(M12)` -/

section Concrete

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **Dilation invariance of the Mikhlin class**: `σ(c ·)` has the same Mikhlin constant. -/
theorem MikhlinSymbol.comp_smul {σ : E → ℂ} {N : ℕ} {A : ℝ} (hσ : MikhlinSymbol σ N A) {c : ℝ}
    (hc : 0 < c) : MikhlinSymbol (fun η => σ (c • η)) N A where
  nonneg := hσ.nonneg
  smooth := contDiffOn_comp_smul hσ.smooth hc.ne'
  bound k hk η hη := by
    have h := norm_iteratedFDeriv_comp_smul_le hσ hc hk hη
    have hη0 : 0 < ‖η‖ ^ k := pow_pos (norm_pos_iff.2 hη) k
    rw [le_div_iff₀ hη0] at h
    linarith

/-- **Uniform `L^p` bounds for the dilated multipliers** `σ(2^{−j}D)`, `1 < p < ∞`. -/
theorem mikhlin_dilate_Lp (hm : 1 ≤ m) {σ : E → ℂ} {A : ℝ} (hA : 0 < A)
    (hσ : MikhlinSymbol σ (m + 2) A) (j : ℤ) {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (fun ξ => σ ((2 : ℝ) ^ (-j) • ξ)) f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (mikhlinConst m p * A) * eLpNorm (⇑f) (ENNReal.ofReal p) volume :=
  mikhlin_multiplier_Lp hm hA (hσ.comp_smul (zpow_pos two_pos _)) hp f

/-- **Lemma 27 `(M20)`, one band at a time**: for a bounded `L`-Lipschitz coefficient `B` and
`v ∈ L^P`, `‖2^k [Δ_k, B] v‖_P ≤ C(m) L ‖v‖_P`, uniformly in `k ∈ ℤ`. -/
theorem M20_band (k : ℤ) {a : E → ℂ} {L : ℝ≥0} (ha : LipschitzWith L a) {M : ℝ}
    (haB : ∀ x, ‖a x‖ ≤ M) {P : ℝ} (hP : 1 ≤ P) {v : E → ℂ}
    (hv : MemLp v (ENNReal.ofReal P) volume) :
    eLpNorm (fun x => (2 : ℂ) ^ k * (a x * lpDelta k v x - lpDelta k (fun y => a y * v y) x))
        (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal (commConst m * L) * eLpNorm v (ENNReal.ofReal P) volume := by
  have h := eLpNorm_commutator_lpDelta_le k ha haB hP hv
  have hsm : (fun x => (2 : ℂ) ^ k * (a x * lpDelta k v x - lpDelta k (fun y => a y * v y) x))
      = ((2 : ℂ) ^ k) • fun x => a x * lpDelta k v x - lpDelta k (fun y => a y * v y) x := rfl
  rw [hsm, eLpNorm_const_smul]
  have h2 : ‖(2 : ℂ) ^ k‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ k) := by
    rw [← ofReal_norm, norm_zpow, Complex.norm_two]
  rw [h2]
  calc ENNReal.ofReal ((2 : ℝ) ^ k) * eLpNorm (fun x => a x * lpDelta k v x
        - lpDelta k (fun y => a y * v y) x) (ENNReal.ofReal P) volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ k) * (ENNReal.ofReal (commConst m * L * (2 : ℝ) ^ (-k))
        * eLpNorm v (ENNReal.ofReal P) volume) := by gcongr
    _ = ENNReal.ofReal (commConst m * L) * eLpNorm v (ENNReal.ofReal P) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (zpow_pos two_pos _).le]
        congr 2
        rw [zpow_neg]
        field_simp

lemma integrable_highInvKer (j₀ : ℤ) (n : ℕ) : Integrable (highInvKer (m := m) j₀ n) volume := by
  unfold highInvKer
  exact integrable_finsetSum' _ fun k _ => (integral_norm_invKer (j₀ + k)).1

lemma two_zpow_neg_natCast (j : ℕ) : (2 : ℝ) ^ (-(j : ℤ)) = (1 / 2) ^ j := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

lemma eLpNorm_schwartz_eq_ofReal (f : 𝓢(E, ℂ)) (q : ℝ≥0∞) :
    eLpNorm (⇑f) q volume = ENNReal.ofReal (eLpNorm (⇑f) q volume).toReal :=
  (ENNReal.ofReal_toReal (f.memLp q volume).eLpNorm_ne_top).symm

end Concrete

end VacuumTransport

end

