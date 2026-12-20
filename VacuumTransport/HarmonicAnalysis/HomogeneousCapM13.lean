module

public import VacuumTransport.HarmonicAnalysis.M7Paraproduct
public import VacuumTransport.HarmonicAnalysis.ConcreteM19AndCollar
public import VacuumTransport.ProjectedRicci
public import VacuumTransport.HarmonicAnalysis.CapPartition

/-!
# Lemma 18 (uniform homogeneous cap multipliers) and Proposition 19 `(M13)`

* `symbolOp_linear_equiv_Lp`: `L^p` bounds of a multiplier transfer to `σ ∘ L'` under a linear
  change of frequency variables (`L'` the adjoint of `L`).
* `lemma18_uniform_cap_multiplier` (**Lemma 18**): the homogeneous degree-zero cap symbol
  `χ(ξ) = ρ(δ⁻¹ θ_ν(ξ))` (`capSym`, gnomonic chart `capChart`) with a cap profile `ρ`
  (`CapProfile ρ B`) is an `L^p` multiplier, `1 < p < ∞`, with norm `≤ C(m, p) B`, independent of
  `δ > 0` and of the centre `ν`: the anisotropic rescaling `A_δ` and a rotation reduce it exactly to
  the fixed cap `δ = 1`, `ν = e₀`, which is a Mikhlin symbol (`mikhlinSymbol_capSym_one`).
* `lemma18_vanishing_cap_gain`: a factor vanishing to order `k ∈ {1, 2}` inside the cap gains
  `δ^k`.
* `prop19_homogeneous_M13`, `prop19_homogeneous_M13_cap_partition` (**Proposition 19 `(M13)`**):
  for genuine homogeneous (non-Schwartz) caps with `Σ_γ |χ_γ|² ≤ A` and `#Γ ≤ N₀ δ^{-(m-1)}`,
  `Σ_γ ‖χ_γ(D) u‖₃³ ≤ C δ^{-(m-1)/(q-2)} ‖u‖₃³` (`q ≥ 3`), by truncating the symbols
  (`capTrunc`), the Lemma 18 `L^q` endpoint, Plancherel at `L²`, Riesz–Thorin and Fatou.
* `exists_delta_cap_partition`: the explicit `δ`-cap partition of unity of `S^{m-1}` built from a
  maximal `δ`-net (`CapPartition`), with `#s ≤ C_m δ^{-(m-1)}`, uniform cap profiles, `Σ χ = 1`
  on `ξ ≠ 0`, values in `[0, 1]`, `2δ`-cap localisation and `5^m`-fold overlap.
* `matInvOp_le_of_factor` yields `projected_ricci_operator_Lp` (Minkowski case of Proposition 22,
  Step 2) for `m ≠ 2` and `1 < p < ∞`,
  `‖(q_b(D̂) R_{D̂} u)_{ab}‖_p ≤ C Σ_{e,f} ‖(P_b(D̂) u)_{ef}‖_p`, without dividing by `q_b`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

/-! ### Fourier multipliers under linear changes of the frequency variable -/

section LinearChange

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The Fourier transform under a linear change of variables**: if `L'` is the adjoint of `L`,
then `𝓕(f ∘ L)(ξ) = |det L|⁻¹ 𝓕f(L'⁻¹ ξ)`. -/
theorem fourier_comp_clm (L L' : E ≃L[ℝ] E) (hadj : ∀ x y, ⟪L x, y⟫ = ⟪x, L' y⟫)
    (f : E → ℂ) (ξ : E) :
    𝓕 (f ∘ L) ξ = ((ldet L)⁻¹ : ℝ) • 𝓕 f (L'.symm ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hin : ∀ y : E, ⟪L.symm y, ξ⟫ = ⟪y, L'.symm ξ⟫ := fun y => by
    have h := hadj (L.symm y) (L'.symm ξ)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have h := integral_comp_clm L (fun y => Real.fourierChar (-⟪L.symm y, ξ⟫) • f y)
  simp only [ContinuousLinearEquiv.symm_apply_apply, hin] at h
  simpa only [Function.comp_apply] using h

/-- **A Fourier multiplier under a linear change of variables**: with `L'` the adjoint of `L`,
`σ(D)(f ∘ L)(x) = (|det L'|/|det L|) (σ ∘ L')(D) f (L x)`. -/
theorem symbolOp_comp_clm (L L' : E ≃L[ℝ] E) (hadj : ∀ x y, ⟪L x, y⟫ = ⟪x, L' y⟫)
    (σ f : E → ℂ) (x : E) :
    symbolOp σ (f ∘ L) x = ((ldet L' / ldet L : ℝ) : ℂ) * symbolOp (σ ∘ L') f (L x) := by
  rw [symbolOp, symbolOp, Real.fourierInv_eq, Real.fourierInv_eq]
  have h := integral_comp_clm L' (fun ξ => Real.fourierChar ⟪ξ, x⟫ • (σ ξ * 𝓕 (f ∘ L) ξ))
  have hin : ∀ ζ : E, ⟪L' ζ, x⟫ = ⟪ζ, L x⟫ := fun ζ => by
    rw [real_inner_comm, ← hadj, real_inner_comm]
  have hF : ∀ ζ, 𝓕 (f ∘ L) (L' ζ) = ((ldet L)⁻¹ : ℝ) • 𝓕 f ζ := fun ζ => by
    rw [fourier_comp_clm L L' hadj, ContinuousLinearEquiv.symm_apply_apply]
  simp only [hin, hF] at h
  have h2 : ∫ ζ, Real.fourierChar ⟪ζ, L x⟫ • (σ (L' ζ) * (((ldet L)⁻¹ : ℝ) • 𝓕 f ζ))
      = (((ldet L)⁻¹ : ℝ) : ℂ) * ∫ ζ, Real.fourierChar ⟪ζ, L x⟫ • ((σ ∘ L') ζ * 𝓕 f ζ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Function.comp_apply]
    ring
  rw [h2, Complex.real_smul] at h
  have hL := ldet_pos L
  have hL' := ldet_pos L'
  have hne : (((ldet L')⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hL').ne'
  have key := h.symm
  calc ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (σ ξ * 𝓕 (f ∘ L) ξ)
      = ((ldet L' : ℝ) : ℂ) * ((((ldet L')⁻¹ : ℝ) : ℂ)
          * ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (σ ξ * 𝓕 (f ∘ L) ξ)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hL'.ne', Complex.ofReal_one,
          one_mul]
    _ = ((ldet L' : ℝ) : ℂ) * ((((ldet L)⁻¹ : ℝ) : ℂ)
          * ∫ ζ, Real.fourierChar ⟪ζ, L x⟫ • ((σ ∘ L') ζ * 𝓕 f ζ)) := by rw [key]
    _ = ((ldet L' / ldet L : ℝ) : ℂ) * ∫ ζ, Real.fourierChar ⟪ζ, L x⟫ • ((σ ∘ L') ζ * 𝓕 f ζ) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, div_eq_mul_inv]

/-- The trivial multiplier reproduces Schwartz functions. -/
lemma symbolOp_one_schwartz (g : 𝓢(E, ℂ)) : symbolOp (fun _ => (1 : ℂ)) g = ⇑g := by
  rw [symbolOp]
  simp only [one_mul]
  exact fourierInv_fourier_schwartz g

/-- **`|det L'| = |det L|` for the adjoint `L'`**, read off from `symbolOp_comp_clm` with the
trivial symbol and a Schwartz function that does not vanish at the origin. -/
theorem ldet_eq_of_adjoint (L L' : E ≃L[ℝ] E) (hadj : ∀ x y, ⟪L x, y⟫ = ⟪x, L' y⟫) :
    ldet L' = ldet L := by
  set g : 𝓢(E, ℂ) := capW m with hg
  have hg0 : g 0 = 1 := capW_eq_one m (by simp)
  have h := symbolOp_comp_clm L L' hadj (fun _ => (1 : ℂ)) g 0
  have e1 : (fun _ : E => (1 : ℂ)) ∘ L' = fun _ => (1 : ℂ) := rfl
  set gL : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L g with hgL
  have hgLc : (⇑gL : E → ℂ) = ⇑g ∘ L := rfl
  rw [e1, ← hgLc, symbolOp_one_schwartz, symbolOp_one_schwartz, hgLc, map_zero] at h
  simp only [Function.comp_apply, map_zero, hg0, mul_one] at h
  have h1 : ldet L' / ldet L = 1 := by exact_mod_cast h.symm
  have hL := ldet_pos L
  rwa [div_eq_one_iff_eq hL.ne'] at h1

/-- `σ(D)(f ∘ L) = ((σ ∘ L')(D) f) ∘ L`. -/
theorem symbolOp_comp_clm_eq (L L' : E ≃L[ℝ] E) (hadj : ∀ x y, ⟪L x, y⟫ = ⟪x, L' y⟫)
    (σ f : E → ℂ) : symbolOp σ (f ∘ L) = symbolOp (σ ∘ L') f ∘ L := by
  funext x
  rw [symbolOp_comp_clm L L' hadj, ldet_eq_of_adjoint L L' hadj,
    div_self (ldet_pos L).ne', Complex.ofReal_one, one_mul, Function.comp_apply]

/-- **Invariance of `L^p` multiplier bounds under invertible linear changes of the frequency
variable**: if `‖σ(D) g‖_p ≤ C ‖g‖_p` for all Schwartz `g`, then `‖(σ ∘ L')(D) f‖_p ≤ C ‖f‖_p`
for all Schwartz `f`, where `L'` is the adjoint of an invertible `L` (both sides scale by the same
factor `|det L|^{1/p}` under `f ↦ f ∘ L`). -/
theorem symbolOp_linear_equiv_Lp (L L' : E ≃L[ℝ] E) (hadj : ∀ x y, ⟪L x, y⟫ = ⟪x, L' y⟫)
    {σ : E → ℂ} (hσm : AEStronglyMeasurable σ volume) {B : ℝ} (hσB : ∀ ξ, ‖σ ξ‖ ≤ B)
    {p : ℝ≥0∞} {C : ℝ≥0∞}
    (hσ : ∀ g : 𝓢(E, ℂ), eLpNorm (symbolOp σ g) p volume ≤ C * eLpNorm g p volume)
    (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (σ ∘ L') f) p volume ≤ C * eLpNorm f p volume := by
  have h0 := ldet_pos L
  set fL : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f with hfL
  have hfLc : (⇑fL : E → ℂ) = ⇑f ∘ L := rfl
  set h := symbolOp σ fL with hh
  have hhm : AEStronglyMeasurable h volume :=
    (continuous_fourierInv_of_integrable (integrable_mul_fourier_schwartz hσm hσB fL))
      |>.aestronglyMeasurable
  have hfun : symbolOp (σ ∘ L') f = h ∘ L.symm := by
    funext y
    rw [hh, hfLc, symbolOp_comp_clm_eq L L' hadj, Function.comp_apply, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  set c := ENNReal.ofReal (ldet L)⁻¹ ^ (1 / p).toReal with hc
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (inv_pos.2 h0))
    ENNReal.ofReal_ne_top).ne'
  have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hback : eLpNorm h p volume = c * eLpNorm (h ∘ L.symm) p volume := by
    have := eLpNorm_comp_clm L
      (hhm.comp_quasiMeasurePreserving (quasiMeasurePreserving_clm L.symm)) p
    rw [show (h ∘ L.symm) ∘ L = h from funext fun x => by simp] at this
    exact this
  have hT := hσ fL
  rw [hback, hfLc, eLpNorm_comp_clm L f.continuous.aestronglyMeasurable] at hT
  rw [hfun]
  calc eLpNorm (h ∘ L.symm) p volume
      = c⁻¹ * (c * eLpNorm (h ∘ L.symm) p volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (C * (c * eLpNorm f p volume)) := by gcongr
    _ = C * (c⁻¹ * c) * eLpNorm f p volume := by ring
    _ = C * eLpNorm f p volume := by rw [ENNReal.inv_mul_cancel hc0 hctop, mul_one]

end LinearChange

/-! ### Algebra of Mikhlin symbols -/

section MikhlinAlgebra

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


lemma czMarcConst_pos {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hp1 : 1 < p) (hp2 : p < 2) :
    0 < czMarcConst m A B p := by
  unfold czMarcConst
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < 2 - p := by linarith
  have hw := czWeakConst_pos (m := m) hA hB
  have h3 : 0 < czWeakConst m A B ^ (1 - (2 - 2 / p)) * A ^ (2 - 2 / p) :=
    mul_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hA _)
  have h4 : 0 < (2 : ℝ) ^ (1 : ℝ) / (p - 1) + 2 ^ (2 : ℝ) / (2 - p) := by positivity
  exact mul_pos (mul_pos (by linarith) h4) (Real.rpow_pos_of_pos h3 _)

lemma czLpConst_pos {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hp : 1 < p) :
    0 < czLpConst m A B p := by
  unfold czLpConst czLpConstLow
  split_ifs with h1 h2
  · exact Real.rpow_pos_of_pos (czMarcConst_pos hA hB hp h1) _
  · exact hA
  · have h3 : 2 < p := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    have hq1 : 1 < p / (p - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact Real.rpow_pos_of_pos (czMarcConst_pos hA hB hq1 hq2) _

/-- The Mikhlin constant is positive. -/
lemma mikhlinConst_pos {p : ℝ} (hp : 1 < p) : 0 < mikhlinConst m p :=
  czLpConst_pos two_pos (mul_nonneg mikhlinSmoothConst_nonneg czSmoothConst_nonneg) hp

lemma MikhlinSymbol.mono {σ : E → ℂ} {N : ℕ} {A A' : ℝ} (hσ : MikhlinSymbol σ N A)
    (hAA' : A ≤ A') : MikhlinSymbol σ N A' :=
  ⟨hσ.nonneg.trans hAA', hσ.smooth, fun k hk ξ hξ => (hσ.bound k hk ξ hξ).trans hAA'⟩

/-- **The product of two Mikhlin symbols** (Leibniz): constant `2^N A B`. -/
theorem MikhlinSymbol.mul {σ τ : E → ℂ} {N : ℕ} {A B : ℝ} (hσ : MikhlinSymbol σ N A)
    (hτ : MikhlinSymbol τ N B) : MikhlinSymbol (fun ξ => σ ξ * τ ξ) N (2 ^ N * (A * B)) where
  nonneg := by have := hσ.nonneg; have := hτ.nonneg; positivity
  smooth := hσ.smooth.mul hτ.smooth
  bound k hk ξ hξ := by
    have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    have hξU : ξ ∈ ({0}ᶜ : Set E) := hξ
    have hL := norm_iteratedFDerivWithin_mul_le hσ.smooth hτ.smooth hU.uniqueDiffOn hξU
      (n := k) (by exact_mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ hU hξU] at hL
    have hA := hσ.nonneg
    have hB := hτ.nonneg
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k (fun ξ => σ ξ * τ ξ) ξ‖
        ≤ ‖ξ‖ ^ k * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i σ ξ‖
            * ‖iteratedFDeriv ℝ (k - i) τ ξ‖ := by gcongr
      _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((‖ξ‖ ^ i * ‖iteratedFDeriv ℝ i σ ξ‖)
            * (‖ξ‖ ^ (k - i) * ‖iteratedFDeriv ℝ (k - i) τ ξ‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i + (k - i) = k := Nat.add_sub_cancel' (by
            simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hi)
          have hp : ‖ξ‖ ^ k = ‖ξ‖ ^ i * ‖ξ‖ ^ (k - i) := by rw [← pow_add, hik]
          rw [hp]
          ring
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * B) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hi
          gcongr
          · exact hσ.bound i (hi'.trans hk) ξ hξ
          · exact hτ.bound (k - i) ((Nat.sub_le k i).trans hk) ξ hξ
      _ = 2 ^ k * (A * B) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose k
      _ ≤ 2 ^ N * (A * B) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)

/-- **The difference of two globally smooth Mikhlin symbols**: constant `A + B`. -/
theorem MikhlinSymbol.sub_of_contDiff {σ τ : E → ℂ} {N : ℕ} {A B : ℝ}
    (hσ : MikhlinSymbol σ N A) (hτ : MikhlinSymbol τ N B) (hσc : ContDiff ℝ ∞ σ)
    (hτc : ContDiff ℝ ∞ τ) : MikhlinSymbol (fun ξ => σ ξ - τ ξ) N (A + B) where
  nonneg := add_nonneg hσ.nonneg hτ.nonneg
  smooth := (hσc.sub hτc).contDiffOn
  bound k hk ξ hξ := by
    have e : iteratedFDeriv ℝ k (fun ξ => σ ξ - τ ξ) ξ
        = iteratedFDeriv ℝ k σ ξ - iteratedFDeriv ℝ k τ ξ :=
      iteratedFDeriv_sub_apply (hσc.contDiffAt.of_le (by exact_mod_cast le_top))
        (hτc.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [e]
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ - iteratedFDeriv ℝ k τ ξ‖
        ≤ ‖ξ‖ ^ k * (‖iteratedFDeriv ℝ k σ ξ‖ + ‖iteratedFDeriv ℝ k τ ξ‖) := by
          gcongr; exact norm_sub_le _ _
      _ = ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k σ ξ‖ + ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k τ ξ‖ := by ring
      _ ≤ A + B := add_le_add (hσ.bound k hk ξ hξ) (hτ.bound k hk ξ hξ)

end MikhlinAlgebra


/-! ### Homogeneous degree-zero cap symbols -/

section CapSymbols

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The gnomonic (central-projection) chart about `ν`: `θ_ν(ξ) = ⟪ξ, ν⟫⁻¹ ξ − ν`. It is constant
along rays, and for `‖ν‖ = 1` it takes values in `ν^⊥`, with `‖θ_ν(ξ)‖ = tan ∠(ξ, ν)`. -/
def capChart (ν ξ : E) : E := ⟪ξ, ν⟫⁻¹ • ξ - ν

/-- The support radius of the cap profiles. -/
def capR : ℝ := 32

lemma capR_pos : 0 < capR := by norm_num [capR]

/-- **Cap profiles**: `ρ` smooth, supported in `B̄(0, capR)`, with `‖D^k ρ‖ ≤ B` for `k ≤ m + 2`.
In the chart `u = δ⁻¹ θ_ν(ξ)` these are the manuscript's `δ`-cap functions: `χ(ξ̂) = ρ(δ⁻¹ θ_ν(ξ))`
is supported in the cap `tan ∠(ξ, ν) ≤ capR δ`, and its angular derivatives of order `k` are
`O(B δ^{-k})`. -/
structure CapProfile (ρ : E → ℂ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  support : Function.support ρ ⊆ closedBall 0 capR
  bound : ∀ k ≤ m + 2, ∀ u, ‖iteratedFDeriv ℝ k ρ u‖ ≤ B

lemma CapProfile.nonneg {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) : 0 ≤ B :=
  (norm_nonneg _).trans (hρ.bound 0 (Nat.zero_le _) 0)

lemma CapProfile.norm_le {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) (u : E) : ‖ρ u‖ ≤ B := by
  have h := hρ.bound 0 (Nat.zero_le _) u
  rwa [norm_iteratedFDeriv_zero] at h

/-- **The homogeneous degree-zero `δ`-cap symbol** about `ν` with profile `ρ`:
`χ(ξ) = ρ(δ⁻¹ θ_ν(ξ))` for `⟪ξ, ν⟫ > 0`, and `0` otherwise. It is not a Schwartz function: it is
constant along rays and discontinuous at `ξ = 0`. -/
def capSym (δ : ℝ) (ν : E) (ρ : E → ℂ) (ξ : E) : ℂ :=
  if 0 < ⟪ξ, ν⟫ then ρ (δ⁻¹ • capChart ν ξ) else 0

lemma capChart_smul (ν ξ : E) {c : ℝ} (hc : 0 < c) : capChart ν (c • ξ) = capChart ν ξ := by
  unfold capChart
  rw [real_inner_smul_left, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

/-- **Degree-zero homogeneity** of the cap symbols. -/
lemma capSym_smul (δ : ℝ) (ν : E) (ρ : E → ℂ) {c : ℝ} (hc : 0 < c) (ξ : E) :
    capSym δ ν ρ (c • ξ) = capSym δ ν ρ ξ := by
  unfold capSym
  rw [real_inner_smul_left, capChart_smul ν ξ hc]
  by_cases h : 0 < ⟪ξ, ν⟫
  · simp only [mul_pos hc h, h, ↓reduceIte]
  · have h' : ¬ 0 < c * ⟪ξ, ν⟫ := fun h' => h (pos_of_mul_pos_right h' hc.le)
    simp only [h, h', ↓reduceIte]

lemma norm_capSym_le {δ : ℝ} {ν : E} {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) (ξ : E) :
    ‖capSym δ ν ρ ξ‖ ≤ B := by
  unfold capSym
  split_ifs
  · exact hρ.norm_le _
  · rw [norm_zero]; exact hρ.nonneg

/-- The open region where a cap symbol vanishes identically. -/
def capFar (δ : ℝ) (ν : E) : Set E := {ξ | δ * capR * ⟪ξ, ν⟫ < ‖ξ - ⟪ξ, ν⟫ • ν‖}

lemma isOpen_capFar (δ : ℝ) (ν : E) : IsOpen (capFar δ ν) :=
  isOpen_lt (by fun_prop) (by fun_prop)

lemma capChart_eq (ν ξ : E) (h : ⟪ξ, ν⟫ ≠ 0) : capChart ν ξ = ⟪ξ, ν⟫⁻¹ • (ξ - ⟪ξ, ν⟫ • ν) := by
  rw [capChart, smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul]

lemma capSym_eq_zero_of_far {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ}
    (hsupp : Function.support ρ ⊆ closedBall 0 capR) {ξ : E} (hξ : ξ ∈ capFar δ ν) :
    capSym δ ν ρ ξ = 0 := by
  unfold capSym
  split_ifs with h
  · by_contra hne
    have hmem := hsupp (Function.mem_support.2 hne)
    rw [mem_closedBall, dist_zero_right, capChart_eq ν ξ h.ne', smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hmem
    have e : ‖ξ - ⟪ξ, ν⟫ • ν‖ = (δ * ⟪ξ, ν⟫) * (δ⁻¹ * ⟪ξ, ν⟫⁻¹ * ‖ξ - ⟪ξ, ν⟫ • ν‖) := by
      field_simp
    have h2 : ‖ξ - ⟪ξ, ν⟫ • ν‖ ≤ δ * capR * ⟪ξ, ν⟫ := by
      rw [e]
      calc δ * ⟪ξ, ν⟫ * (δ⁻¹ * ⟪ξ, ν⟫⁻¹ * ‖ξ - ⟪ξ, ν⟫ • ν‖) ≤ δ * ⟪ξ, ν⟫ * capR :=
            mul_le_mul_of_nonneg_left hmem (by positivity)
        _ = δ * capR * ⟪ξ, ν⟫ := by ring
    simp only [capFar, mem_ofPred_eq] at hξ
    linarith
  · rfl

lemma capSym_eventuallyEq_zero {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ}
    (hsupp : Function.support ρ ⊆ closedBall 0 capR) {ξ : E} (hξ : ξ ∈ capFar δ ν) :
    capSym δ ν ρ =ᶠ[𝓝 ξ] fun _ => 0 :=
  Filter.eventually_of_mem ((isOpen_capFar δ ν).mem_nhds hξ)
    fun _ hy => capSym_eq_zero_of_far hδ ν hsupp hy

lemma mem_capFar_of_nonpos {δ : ℝ} (hδ : 0 < δ) (ν : E) {ξ : E} (hξ : ξ ≠ 0)
    (h : ¬ 0 < ⟪ξ, ν⟫) : ξ ∈ capFar δ ν := by
  simp only [capFar, mem_ofPred_eq]
  rcases (not_lt.1 h).lt_or_eq with hlt | heq
  · have : δ * capR * ⟪ξ, ν⟫ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hδ capR_pos) hlt
    exact this.trans_le (norm_nonneg _)
  · rw [heq, mul_zero, zero_smul, sub_zero]
    exact norm_pos_iff.2 hξ

lemma contDiffOn_capChart (ν : E) : ContDiffOn ℝ ∞ (capChart ν) {ξ | 0 < ⟪ξ, ν⟫} := by
  intro ξ hξ
  have h1 : ContDiffAt ℝ ∞ (fun ξ : E => ⟪ξ, ν⟫) ξ :=
    ((innerSL ℝ ν).contDiff.contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [real_inner_comm])
  have h2 : ContDiffAt ℝ ∞ (fun ξ : E => ⟪ξ, ν⟫⁻¹) ξ := h1.inv (ne_of_gt hξ)
  exact ((h2.smul contDiffAt_id).sub contDiffAt_const).contDiffWithinAt

lemma isOpen_capPos (ν : E) : IsOpen {ξ : E | 0 < ⟪ξ, ν⟫} := isOpen_lt (by fun_prop) (by fun_prop)

/-- **Cap symbols are smooth away from the origin.** -/
theorem contDiffOn_capSym {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ} (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : Function.support ρ ⊆ closedBall 0 capR) :
    ContDiffOn ℝ ∞ (capSym δ ν ρ) {0}ᶜ := by
  intro ξ hξ
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : 0 < ⟪ξ, ν⟫
  · have hev : capSym δ ν ρ =ᶠ[𝓝 ξ] fun ξ => ρ (δ⁻¹ • capChart ν ξ) :=
      Filter.eventually_of_mem ((isOpen_capPos ν).mem_nhds h) fun y hy => by
        simp only [capSym, show 0 < ⟪y, ν⟫ from hy, ↓reduceIte]
    have hc : ContDiffAt ℝ ∞ (fun ξ => ρ (δ⁻¹ • capChart ν ξ)) ξ :=
      hρ.contDiffAt.comp ξ
        (((contDiffOn_capChart ν).contDiffAt ((isOpen_capPos ν).mem_nhds h)).const_smul δ⁻¹)
    exact hc.congr_of_eventuallyEq hev
  · exact contDiffAt_const.congr_of_eventuallyEq
      (capSym_eventuallyEq_zero hδ ν hsupp (mem_capFar_of_nonpos hδ ν hξ h))

lemma measurable_capSym (δ : ℝ) (ν : E) {ρ : E → ℂ} (hρ : Continuous ρ) :
    Measurable (capSym δ ν ρ) := by
  unfold capSym capChart
  have hi : Measurable fun ξ : E => ⟪ξ, ν⟫ := by fun_prop
  refine Measurable.ite (measurableSet_lt measurable_const hi) ?_ measurable_const
  have h2 : Measurable fun ξ : E => δ⁻¹ • (⟪ξ, ν⟫⁻¹ • ξ - ν) :=
    Measurable.const_smul (Measurable.sub (Measurable.smul hi.inv measurable_id) measurable_const) δ⁻¹
  exact hρ.measurable.comp h2

/-- The coordinate direction `e₀`. -/
abbrev e0 (hm : 1 ≤ m) : E := coordDir (⟨0, hm⟩ : Fin m)

lemma norm_e0 (hm : 1 ≤ m) : ‖e0 (m := m) hm‖ = 1 := by simp [e0, coordDir]

/-- **The anisotropic rescaling identity of Lemma 18**: if `R` is a linear isometry with
`R e₀ = ν` and `A_δ = diag(1, δ, …, δ)`, then the `δ`-cap symbol about `ν` composed with `R A_δ`
is the `1`-cap symbol about `e₀` with profile `ρ ∘ R`; the rescaled symbol does not depend on `δ`. -/
theorem capSym_rescale (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (ν : E) (ρ : E → ℂ)
    (R : E ≃ₗᵢ[ℝ] E) (hR : R (e0 hm) = ν) (η : E) :
    capSym δ ν ρ (R (aniso hδ.ne' η)) = capSym 1 (e0 hm) (ρ ∘ R) η := by
  have h0 : (⟨0, hm⟩ : Fin m).val = 0 := rfl
  have hA0 : aniso hδ.ne' η ⟨0, hm⟩ = η ⟨0, hm⟩ := by
    rw [aniso_apply]; simp [anisoD]
  have h1 : ⟪R (aniso hδ.ne' η), ν⟫ = η ⟨0, hm⟩ := by
    rw [← hR, LinearIsometryEquiv.inner_map_map, inner_coordDir, hA0]
  have h2 : ⟪η, e0 hm⟫ = η ⟨0, hm⟩ := inner_coordDir _ _
  unfold capSym
  rw [h1, h2]
  split_ifs with hpos
  · simp only [Function.comp_apply]
    congr 1
    have hvec : δ⁻¹ • ((η ⟨0, hm⟩)⁻¹ • aniso hδ.ne' η - e0 hm)
        = (1 : ℝ)⁻¹ • ((η ⟨0, hm⟩)⁻¹ • η - e0 hm) := by
      ext i
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, aniso_apply, anisoD, e0, coordDir,
        PiLp.single_apply, inv_one, one_mul]
      by_cases hi : i = ⟨0, hm⟩
      · subst hi
        simp only [↓reduceIte]
        field_simp
        ring
      · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp only [hi', hi, ↓reduceIte, sub_zero]
        field_simp
    rw [capChart, capChart, h1, h2, ← hR, ← hvec]
    simp only [map_sub, map_smul]
  · rfl

/-- Pythagoras for the chart: `‖ξ − ⟪ξ, ν⟫ ν‖² = ‖ξ‖² − ⟪ξ, ν⟫²` for a unit vector `ν`. -/
lemma norm_sub_inner_smul_sq (ν ξ : E) (hν : ‖ν‖ = 1) :
    ‖ξ - ⟪ξ, ν⟫ • ν‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, ν⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs]
  ring

/-- The compact piece of the unit sphere carrying the cap symbols with `δ = 1` about `e₀`. -/
def capK (hm : 1 ≤ m) : Set E :=
  sphere 0 1 ∩ {η | 0 ≤ ⟪η, e0 hm⟫ ∧ 1 ≤ (1 + capR ^ 2) * ⟪η, e0 hm⟫ ^ 2}

lemma isCompact_capK (hm : 1 ≤ m) : IsCompact (capK (m := m) hm) := by
  refine (isCompact_sphere 0 1).inter_right ?_
  rw [Set.ofPred_and]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le continuous_const (by fun_prop))

lemma capK_subset (hm : 1 ≤ m) : capK (m := m) hm ⊆ {ξ | 0 < ⟪ξ, e0 hm⟫} := by
  rintro η ⟨-, h0, h1⟩
  refine lt_of_le_of_ne h0 fun heq => ?_
  rw [← heq] at h1
  norm_num at h1

lemma mem_capK_of_not_far (hm : 1 ≤ m) {η : E} (hη : ‖η‖ = 1) (hfar : η ∉ capFar 1 (e0 hm)) :
    η ∈ capK hm := by
  have hfar' : ‖η - ⟪η, e0 hm⟫ • e0 hm‖ ≤ 1 * capR * ⟪η, e0 hm⟫ := not_lt.1 hfar
  rw [one_mul] at hfar'
  set t := ⟪η, e0 hm⟫
  have ht0 : 0 ≤ t := by
    by_contra h
    have : capR * t < 0 := mul_neg_of_pos_of_neg capR_pos (not_le.1 h)
    linarith [norm_nonneg (η - t • e0 hm)]
  have hsq := norm_sub_inner_smul_sq (e0 hm) η (norm_e0 hm)
  rw [hη] at hsq
  have h2 : ‖η - t • e0 hm‖ ^ 2 ≤ (capR * t) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfar' 2
  refine ⟨by simpa using hη, ht0, ?_⟩
  nlinarith

lemma exists_capChart_bound (hm : 1 ≤ m) : ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ m + 2 →
    ∀ η ∈ capK hm, ‖iteratedFDerivWithin ℝ i (capChart (e0 hm)) {ξ : E | 0 < ⟪ξ, e0 hm⟫} η‖
      ≤ D ^ i := by
  set S : Set E := {ξ | 0 < ⟪ξ, e0 hm⟫} with hS
  have hSo : IsOpen S := isOpen_capPos _
  have hcd : ContDiffOn ℝ ∞ (capChart (e0 hm)) S := contDiffOn_capChart _
  have hb : ∀ i : ℕ, ∃ C, ∀ η ∈ capK hm,
      ‖iteratedFDerivWithin ℝ i (capChart (e0 hm)) S η‖ ≤ C := by
    intro i
    have hcont := (hcd.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hSo.uniqueDiffOn).mono (capK_subset hm)
    obtain ⟨C, hC⟩ := (isCompact_capK hm).exists_bound_of_continuousOn hcont
    exact ⟨C, fun η hη => hC η hη⟩
  choose C hC using hb
  set D := 1 + ∑ i ∈ Finset.range (m + 3), |C i| with hD
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (m + 3)) => abs_nonneg (C i))
  have hD1 : 1 ≤ D := by linarith
  refine ⟨D, hD1, fun i hi1 hi2 η hη => ?_⟩
  have hsi := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (show i < m + 3 by omega))
  calc ‖iteratedFDerivWithin ℝ i (capChart (e0 hm)) S η‖ ≤ C i := hC i η hη
    _ ≤ |C i| := le_abs_self _
    _ ≤ D := by linarith
    _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)

/-- The chart-derivative constant `D_m ≥ 1`. -/
def capD (hm : 1 ≤ m) : ℝ := (exists_capChart_bound (m := m) hm).choose

lemma one_le_capD (hm : 1 ≤ m) : 1 ≤ capD (m := m) hm := (exists_capChart_bound hm).choose_spec.1

/-- **The `δ`-independent Mikhlin constant** `C_m = (m + 2)! D_m^{m+2}` of the rescaled caps. -/
def capMikhlin (hm : 1 ≤ m) : ℝ := ((m + 2).factorial : ℝ) * capD (m := m) hm ^ (m + 2)

lemma capMikhlin_pos (hm : 1 ≤ m) : 0 < capMikhlin (m := m) hm := by
  have := one_le_capD (m := m) hm
  unfold capMikhlin
  positivity

/-- **The rescaled cap symbols satisfy the Mikhlin bounds with a `δ`-independent constant**:
`capSym 1 e₀ ρ` is in the Mikhlin class with constant `C_m B` (Faà di Bruno for `ρ ∘ θ_{e₀}` on
the compact cone piece `capK`, and degree-zero homogeneity). -/
theorem mikhlinSymbol_capSym_one (hm : 1 ≤ m) {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) :
    MikhlinSymbol (capSym 1 (e0 hm) ρ) (m + 2) (capMikhlin hm * B) where
  nonneg := mul_nonneg (capMikhlin_pos hm).le hρ.nonneg
  smooth := contDiffOn_capSym one_pos _ hρ.smooth hρ.support
  bound k hk ξ hξ := by
    have hsm := contDiffOn_capSym one_pos (e0 hm) hρ.smooth hρ.support
    have hhom : ∀ c : ℝ, 0 < c → ∀ η : E, η ≠ 0 →
        capSym 1 (e0 hm) ρ (c • η) = ((c ^ (0 : ℝ) : ℝ) : ℂ) * capSym 1 (e0 hm) ρ η :=
      fun c hc η _ => by rw [Real.rpow_zero, Complex.ofReal_one, one_mul, capSym_smul _ _ _ hc]
    rw [norm_iteratedFDeriv_homogeneous hsm hhom k hξ, Real.rpow_zero, one_mul]
    set η := ‖ξ‖⁻¹ • ξ with hηdef
    have hη : ‖η‖ = 1 := by
      rw [hηdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
    have hB := hρ.nonneg
    have hC := (capMikhlin_pos hm).le
    by_cases hfar : η ∈ capFar 1 (e0 hm)
    · have hev := capSym_eventuallyEq_zero one_pos (e0 hm) hρ.support hfar
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      by_cases hk0 : k = 0
      · subst hk0
        rw [norm_iteratedFDeriv_zero, norm_zero]
        positivity
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
        positivity
    · have hK := mem_capK_of_not_far hm hη hfar
      set S : Set E := {ξ | 0 < ⟪ξ, e0 hm⟫} with hS
      have hSo : IsOpen S := isOpen_capPos _
      have hηS : η ∈ S := capK_subset hm hK
      have heq : EqOn (capSym 1 (e0 hm) ρ) (ρ ∘ capChart (e0 hm)) S := fun y hy => by
        simp only [capSym, show 0 < ⟪y, e0 hm⟫ from hy, ↓reduceIte, inv_one, one_smul,
          Function.comp_apply]
      rw [← iteratedFDerivWithin_of_isOpen k hSo hηS, iteratedFDerivWithin_congr heq hηS]
      have hfdb := norm_iteratedFDerivWithin_comp_le (g := ρ) (f := capChart (e0 hm)) (n := k)
        (s := S) (t := univ) (x := η) (N := ∞) hρ.smooth.contDiffOn (contDiffOn_capChart _)
        (by exact_mod_cast le_top) uniqueDiffOn_univ hSo.uniqueDiffOn (mapsTo_univ _ _) hηS
        (C := B) (D := capD hm)
        (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hρ.bound i (hi.trans hk) _)
        (fun i hi1 hi2 => (exists_capChart_bound hm).choose_spec.2 i hi1 (hi2.trans hk) η hK)
      refine hfdb.trans ?_
      have hD1 := one_le_capD (m := m) hm
      unfold capMikhlin
      have hf : (k.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hk
      have hp : capD hm ^ k ≤ capD hm ^ (m + 2) := pow_le_pow_right₀ hD1 hk
      calc (k.factorial : ℝ) * B * capD hm ^ k
          ≤ ((m + 2).factorial : ℝ) * B * capD hm ^ (m + 2) := by gcongr
        _ = ((m + 2).factorial : ℝ) * capD hm ^ (m + 2) * B := by ring

end CapSymbols

/-! ### Lemma 18: uniform bounds for homogeneous cap multipliers -/

section Lemma18

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A reflection sends `e₀` to any unit vector. -/
lemma exists_isometry_e0 (hm : 1 ≤ m) (ν : E) (hν : ‖ν‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R (e0 hm) = ν :=
  ⟨Submodule.reflection (ℝ ∙ (e0 hm - ν))ᗮ, Submodule.reflection_sub (by rw [norm_e0, hν])⟩

lemma CapProfile.comp_isometry {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) (R : E ≃ₗᵢ[ℝ] E) :
    CapProfile (ρ ∘ R) B where
  smooth := hρ.smooth.comp R.contDiff
  support u hu := by
    have := hρ.support (show R u ∈ Function.support ρ from hu)
    simpa [R.norm_map] using this
  bound k hk u := by
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]; exact hρ.bound k hk _

lemma aniso_symm_selfAdjoint {δ : ℝ} (hδ : δ ≠ 0) (x y : E) :
    ⟪(aniso hδ).symm x, y⟫ = ⟪x, (aniso hδ).symm y⟫ := by
  have h := inner_aniso_comm hδ ((aniso hδ).symm x) ((aniso hδ).symm y)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

lemma isometry_adjoint (R : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪R.toContinuousLinearEquiv x, y⟫ = ⟪x, R.symm.toContinuousLinearEquiv y⟫ := by
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← R.inner_map_map x (R.symm y), R.apply_symm_apply]

/-- **Transfer of a multiplier bound through the cap rescaling** `ξ ↦ A_δ⁻¹ R⁻¹ ξ`. -/
theorem symbolOp_transfer_cap {δ : ℝ} (hδ : 0 < δ) (R : E ≃ₗᵢ[ℝ] E) {σ : E → ℂ}
    (hσm : Measurable σ) {B : ℝ} (hσB : ∀ ξ, ‖σ ξ‖ ≤ B) {p : ℝ≥0∞} {C : ℝ≥0∞}
    (hσ : ∀ g : 𝓢(E, ℂ), eLpNorm (symbolOp σ g) p volume ≤ C * eLpNorm g p volume)
    (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (fun ξ => σ ((aniso hδ.ne').symm (R.symm ξ))) f) p volume
      ≤ C * eLpNorm f p volume := by
  set A := aniso (m := m) hδ.ne'
  have h1 : ∀ g : 𝓢(E, ℂ), eLpNorm (symbolOp (σ ∘ A.symm) g) p volume ≤ C * eLpNorm g p volume :=
    symbolOp_linear_equiv_Lp A.symm A.symm (aniso_symm_selfAdjoint hδ.ne')
      hσm.aestronglyMeasurable hσB hσ
  exact symbolOp_linear_equiv_Lp R.toContinuousLinearEquiv R.symm.toContinuousLinearEquiv
    (isometry_adjoint R) (σ := σ ∘ A.symm) (hσm.comp A.symm.continuous.measurable).aestronglyMeasurable
    (B := B) (fun ξ => hσB _) h1 f

/-- The constant of Lemma 18: `C(m, p) = mikhlinConst(m, p) C_m`. -/
def lemma18Const (hm : 1 ≤ m) (p : ℝ) : ℝ := mikhlinConst m p * capMikhlin (m := m) hm

lemma capSym_eq_rescaled (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (ν : E) (ρ : E → ℂ)
    (R : E ≃ₗᵢ[ℝ] E) (hR : R (e0 hm) = ν) (ξ : E) :
    capSym δ ν ρ ξ = capSym 1 (e0 hm) (ρ ∘ R) ((aniso hδ.ne').symm (R.symm ξ)) := by
  rw [← capSym_rescale hm hδ ν ρ R hR, ContinuousLinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Lemma 18 (uniform homogeneous cap multipliers)**: for every `δ > 0`, every unit centre `ν`
and every cap profile `ρ` with `C^{m+2}` bound `B`, the homogeneous degree-zero `δ`-cap
multiplier obeys `‖χ(D̂) f‖_p ≤ C(m, p) B ‖f‖_p` for `1 < p < ∞`, with `C(m, p)` independent of
`δ`, `ν` and `ρ`. Proof: rotate `ν` to `e₀` (a reflection) and rescale by `A_δ`; the rescaled
symbol is the `1`-cap symbol `capSym 1 e₀ (ρ ∘ R)` (`capSym_rescale`), a Mikhlin symbol with
constant `C_m B` (`mikhlinSymbol_capSym_one`); `L^p` multiplier bounds are invariant under linear
changes of the frequency variable (`symbolOp_linear_equiv_Lp`). -/
theorem lemma18_uniform_cap_multiplier (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {ν : E} (hν : ‖ν‖ = 1)
    {ρ : E → ℂ} {B : ℝ} (hB : 0 < B) (hρ : CapProfile ρ B) {p : ℝ} (hp : 1 < p)
    (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (capSym δ ν ρ) f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (lemma18Const hm p * B) * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  obtain ⟨R, hR⟩ := exists_isometry_e0 hm ν hν
  have hρR := hρ.comp_isometry R
  have hpos : 0 < capMikhlin hm * B := mul_pos (capMikhlin_pos hm) hB
  have hσ : ∀ g : 𝓢(E, ℂ), eLpNorm (symbolOp (capSym 1 (e0 hm) (ρ ∘ R)) g) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (mikhlinConst m p * (capMikhlin hm * B))
        * eLpNorm (⇑g) (ENNReal.ofReal p) volume :=
    fun g => mikhlin_multiplier_Lp hm hpos (mikhlinSymbol_capSym_one hm hρR) hp g
  have h := symbolOp_transfer_cap hδ R (measurable_capSym 1 _ hρR.smooth.continuous)
    (norm_capSym_le hρR) hσ f
  have hfun : (fun ξ => capSym 1 (e0 hm) (ρ ∘ R) ((aniso hδ.ne').symm (R.symm ξ)))
      = capSym δ ν ρ := funext fun ξ => (capSym_eq_rescaled hm hδ ν ρ R hR ξ).symm
  rw [hfun] at h
  refine h.trans (le_of_eq ?_)
  rw [lemma18Const, mul_assoc]

/-- **The rescaled symbol lives in a fixed cone**: `capSym 1 e₀ ρ η ≠ 0` forces `η₀ > 0` and
`|η − η₀ e₀| ≤ capR η₀`. -/
lemma capSym_one_support (hm : 1 ≤ m) {ρ : E → ℂ} (hsupp : Function.support ρ ⊆ closedBall 0 capR)
    {η : E} (h : capSym 1 (e0 hm) ρ η ≠ 0) :
    0 < η ⟨0, hm⟩ ∧ ‖η - η ⟨0, hm⟩ • e0 hm‖ ≤ capR * η ⟨0, hm⟩ := by
  have h2 : ⟪η, e0 hm⟫ = η ⟨0, hm⟩ := inner_coordDir _ _
  have hpos : 0 < ⟪η, e0 hm⟫ := by
    by_contra hc; exact h (by simp only [capSym, hc, ↓reduceIte])
  have hnf : η ∉ capFar 1 (e0 hm) := fun hf => h (capSym_eq_zero_of_far one_pos _ hsupp hf)
  have : ‖η - ⟪η, e0 hm⟫ • e0 hm‖ ≤ 1 * capR * ⟪η, e0 hm⟫ := not_lt.1 hnf
  rw [one_mul, h2] at this
  exact ⟨h2 ▸ hpos, this⟩

/-- **Support of a `δ`-cap symbol**: `χ(ξ) ≠ 0` forces `⟪ξ, ν⟫ > 0` and
`|ξ − ⟪ξ, ν⟫ ν| ≤ capR δ ⟪ξ, ν⟫`, i.e. `tan ∠(ξ, ν) ≤ capR δ`. -/
lemma capSym_support {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ}
    (hsupp : Function.support ρ ⊆ closedBall 0 capR) {ξ : E} (h : capSym δ ν ρ ξ ≠ 0) :
    0 < ⟪ξ, ν⟫ ∧ ‖ξ - ⟪ξ, ν⟫ • ν‖ ≤ δ * capR * ⟪ξ, ν⟫ := by
  have hpos : 0 < ⟪ξ, ν⟫ := by
    by_contra hc; exact h (by simp only [capSym, hc, ↓reduceIte])
  have hnf : ξ ∉ capFar δ ν := fun hf => h (capSym_eq_zero_of_far hδ ν hsupp hf)
  exact ⟨hpos, not_lt.1 hnf⟩

end Lemma18

/-! ### Truncated caps -/

section Truncation

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The lowpass `ϑ = lpBump` (`ϑ = 1` on `|ξ| ≤ 1`, `ϑ = 0` on `|ξ| ≥ 2`) as a Schwartz function. -/
def lpBumpS (m : ℕ) : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := bumpSchwartz (lpBump m)

/-- The annular truncation `τ_n(ξ) = ϑ(2^{-n}ξ) − ϑ(2^n ξ)`: equal to `1` on
`2^{1−n} ≤ |ξ| ≤ 2^n` and supported in `2^{-n} ≤ |ξ| ≤ 2^{n+1}`. -/
def truncSym (n : ℕ) (ξ : E) : ℂ := lpBumpS m (((2 : ℝ) ^ n)⁻¹ • ξ) - lpBumpS m ((2 : ℝ) ^ n • ξ)

/-- The Mikhlin constant `2 A_ϑ` of the truncations. -/
def truncA (m : ℕ) : ℝ := 2 * schwA (lpBumpS m)

lemma truncA_pos : 0 < truncA m := by have := schwA_pos (lpBumpS m); unfold truncA; positivity

lemma contDiff_truncSym (n : ℕ) : ContDiff ℝ ∞ (truncSym (m := m) n) :=
  ((lpBumpS m).smooth ⊤ |>.comp (contDiff_const_smul _)).sub
    ((lpBumpS m).smooth ⊤ |>.comp (contDiff_const_smul _))

/-- **Uniform Mikhlin bounds for the truncations**. -/
lemma mikhlinSymbol_truncSym (n : ℕ) : MikhlinSymbol (truncSym (m := m) n) (m + 2) (truncA m) := by
  have h := mikhlinSymbol_schwartz (lpBumpS m)
  have h1 := h.comp_smul (c := ((2 : ℝ) ^ n)⁻¹) (by positivity)
  have h2 := h.comp_smul (c := (2 : ℝ) ^ n) (by positivity)
  have := h1.sub_of_contDiff h2 ((lpBumpS m).smooth ⊤ |>.comp (contDiff_const_smul _))
    ((lpBumpS m).smooth ⊤ |>.comp (contDiff_const_smul _))
  unfold truncA
  rw [two_mul]
  exact this

lemma lpBumpS_apply (ξ : E) : lpBumpS m ξ = ((lpBump m ξ : ℝ) : ℂ) := rfl

lemma norm_truncSym_le (n : ℕ) (ξ : E) : ‖truncSym (m := m) n ξ‖ ≤ 1 := by
  rw [truncSym, lpBumpS_apply, lpBumpS_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_le_iff]
  have a1 := (lpBump m).nonneg (x := ((2 : ℝ) ^ n)⁻¹ • ξ)
  have a2 := (lpBump m).le_one (x := ((2 : ℝ) ^ n)⁻¹ • ξ)
  have b1 := (lpBump m).nonneg (x := (2 : ℝ) ^ n • ξ)
  have b2 := (lpBump m).le_one (x := (2 : ℝ) ^ n • ξ)
  constructor <;> linarith

lemma truncSym_eq_zero_of_lt (n : ℕ) {ξ : E} (h : ‖ξ‖ < ((2 : ℝ) ^ n)⁻¹) :
    truncSym (m := m) n ξ = 0 := by
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [truncSym, lpBumpS_apply, lpBumpS_apply, lpBump_eq_one, lpBump_eq_one, sub_self]
  · rw [norm_smul, Real.norm_of_nonneg hpos.le]
    calc 2 ^ n * ‖ξ‖ ≤ 2 ^ n * ((2 : ℝ) ^ n)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ ≤ 1 * ((2 : ℝ) ^ n)⁻¹ := by
          gcongr; exact inv_le_one_of_one_le₀ h2
      _ ≤ 1 := by rw [one_mul]; exact inv_le_one_of_one_le₀ h2

lemma truncSym_eq_zero_of_ge (n : ℕ) {ξ : E} (h : 2 * 2 ^ n ≤ ‖ξ‖) : truncSym (m := m) n ξ = 0 := by
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [truncSym, lpBumpS_apply, lpBumpS_apply, lpBump_eq_zero, lpBump_eq_zero, sub_self]
  · rw [norm_smul, Real.norm_of_nonneg hpos.le]
    nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hpos]
    linarith

lemma hasCompactSupport_truncSym (n : ℕ) : HasCompactSupport (truncSym (m := m) n) := by
  refine hasCompactSupport_of_support_subset_closedBall (R := 2 * 2 ^ n) fun ξ hξ => ?_
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hξ (truncSym_eq_zero_of_ge n (not_le.1 h).le)

lemma truncSym_eq_one (n : ℕ) {ξ : E} (h1 : ‖ξ‖ ≤ 2 ^ n) (h2 : 2 ≤ 2 ^ n * ‖ξ‖) :
    truncSym (m := m) n ξ = 1 := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [truncSym, lpBumpS_apply, lpBumpS_apply, lpBump_eq_one, lpBump_eq_zero]
  · simp
  · rw [norm_smul, Real.norm_of_nonneg hpos.le]; exact h2
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_one hpos]; exact h1

lemma tendsto_truncSym {ξ : E} (hξ : ξ ≠ 0) :
    Tendsto (fun n => truncSym (m := m) n ξ) atTop (𝓝 1) := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)
  have e1 := ht.eventually_ge_atTop ‖ξ‖
  have e2 := ht.eventually_ge_atTop (2 / ‖ξ‖)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [e1, e2] with n h1 h2
  rw [truncSym_eq_one n h1 (by rwa [div_le_iff₀ hξ0] at h2)]

/-- The cap rescaling `T = A_δ⁻¹ R⁻¹` as a continuous linear equivalence. -/
def capRescale {δ : ℝ} (hδ : 0 < δ) (R : E ≃ₗᵢ[ℝ] E) : E ≃L[ℝ] E :=
  R.symm.toContinuousLinearEquiv.trans (aniso hδ.ne').symm

lemma capRescale_apply {δ : ℝ} (hδ : 0 < δ) (R : E ≃ₗᵢ[ℝ] E) (ξ : E) :
    capRescale hδ R ξ = (aniso hδ.ne').symm (R.symm ξ) := rfl

/-- **The truncated cap symbol** `χ(ξ) τ_n(A_δ⁻¹ R⁻¹ ξ)`: a Schwartz function (smooth with
compact support in `ℝ^m ∖ 0`), equal to `χ` on a growing family of rescaled annuli. -/
def capTrunc {δ : ℝ} (hδ : 0 < δ) (ν : E) (ρ : E → ℂ) (R : E ≃ₗᵢ[ℝ] E) (n : ℕ) (ξ : E) : ℂ :=
  capSym δ ν ρ ξ * truncSym n (capRescale hδ R ξ)

lemma contDiff_capTrunc {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B)
    (R : E ≃ₗᵢ[ℝ] E) (n : ℕ) : ContDiff ℝ ∞ (capTrunc hδ ν ρ R n) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  have hT : ContDiff ℝ ∞ (fun ξ => truncSym (m := m) n (capRescale hδ R ξ)) :=
    (contDiff_truncSym n).comp (capRescale hδ R).contDiff
  by_cases hξ : ξ = 0
  · subst hξ
    set U : Set E := {y | ‖capRescale hδ R y‖ < ((2 : ℝ) ^ n)⁻¹} with hU
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have h0U : (0 : E) ∈ U := by
      simp only [hU, mem_ofPred_eq, map_zero, norm_zero]; positivity
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds h0U] with y hy
    rw [capTrunc, truncSym_eq_zero_of_lt n hy, mul_zero]
  · exact ((contDiffOn_capSym hδ ν hρ.smooth hρ.support).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξ)).mul hT.contDiffAt

lemma hasCompactSupport_capTrunc {δ : ℝ} (hδ : 0 < δ) (ν : E) (ρ : E → ℂ) (R : E ≃ₗᵢ[ℝ] E)
    (n : ℕ) : HasCompactSupport (capTrunc hδ ν ρ R n) := by
  have h := (hasCompactSupport_truncSym (m := m) n).comp_homeomorph
    (capRescale hδ R).toHomeomorph
  exact h.mul_left (f := capSym δ ν ρ)

/-- The truncated cap symbol as a Schwartz function. -/
def capTruncS {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B)
    (R : E ≃ₗᵢ[ℝ] E) (n : ℕ) : 𝓢(E, ℂ) :=
  (hasCompactSupport_capTrunc hδ ν ρ R n).toSchwartzMap (contDiff_capTrunc hδ ν hρ R n)

lemma capTruncS_apply {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B)
    (R : E ≃ₗᵢ[ℝ] E) (n : ℕ) (ξ : E) : capTruncS hδ ν hρ R n ξ = capTrunc hδ ν ρ R n ξ := rfl

lemma norm_capTrunc_le {δ : ℝ} (hδ : 0 < δ) (ν : E) (ρ : E → ℂ) (R : E ≃ₗᵢ[ℝ] E) (n : ℕ)
    (ξ : E) : ‖capTrunc hδ ν ρ R n ξ‖ ≤ ‖capSym δ ν ρ ξ‖ := by
  rw [capTrunc, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_truncSym_le n _)

/-- The `L^p` constant of the truncated caps. -/
def capLqConst (hm : 1 ≤ m) (p : ℝ) : ℝ :=
  mikhlinConst m p * (2 ^ (m + 2) * (capMikhlin (m := m) hm * truncA m))

/-- **Uniform `L^p` bounds for the truncated caps** (Lemma 18 applied to the rescaled product
`capSym 1 e₀ (ρ ∘ R) · τ_n`, a Mikhlin symbol with constant `2^{m+2} C_m B A_τ`). -/
theorem eLpNorm_symbolOp_capTrunc_le (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {ν : E} {ρ : E → ℂ}
    {B : ℝ} (hB : 0 < B) (hρ : CapProfile ρ B) (R : E ≃ₗᵢ[ℝ] E) (hR : R (e0 hm) = ν) (n : ℕ)
    {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (capTrunc hδ ν ρ R n) f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (capLqConst hm p * B) * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  have hρR := hρ.comp_isometry R
  set σ' : E → ℂ := fun η => capSym 1 (e0 hm) (ρ ∘ R) η * truncSym n η with hσ'
  have hM := (mikhlinSymbol_capSym_one hm hρR).mul (mikhlinSymbol_truncSym (m := m) n)
  have hpos : 0 < 2 ^ (m + 2) * (capMikhlin hm * B * truncA m) := by
    have := capMikhlin_pos hm; have := truncA_pos (m := m); positivity
  have hσ : ∀ g : 𝓢(E, ℂ), eLpNorm (symbolOp σ' g) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (mikhlinConst m p * (2 ^ (m + 2) * (capMikhlin hm * B * truncA m)))
        * eLpNorm (⇑g) (ENNReal.ofReal p) volume :=
    fun g => mikhlin_multiplier_Lp hm hpos hM hp g
  have hσm : Measurable σ' :=
    (measurable_capSym 1 _ hρR.smooth.continuous).mul (contDiff_truncSym n).continuous.measurable
  have hσB : ∀ η, ‖σ' η‖ ≤ B := fun η => by
    rw [hσ', norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_truncSym_le n η)).trans
      (norm_capSym_le hρR η)
  have h := symbolOp_transfer_cap hδ R hσm hσB hσ f
  have hfun : (fun ξ => σ' ((aniso hδ.ne').symm (R.symm ξ))) = capTrunc hδ ν ρ R n := by
    funext ξ
    simp only [hσ', capTrunc, capRescale_apply]
    rw [← capSym_eq_rescaled hm hδ ν ρ R hR]
  rw [hfun] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  unfold capLqConst
  ring

/-- **Pointwise convergence of the truncated cap multipliers** on Schwartz inputs (dominated
convergence in the Fourier integral). -/
theorem tendsto_symbolOp_capTrunc (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (ν : E) {ρ : E → ℂ} {B : ℝ}
    (hρ : CapProfile ρ B) (R : E ≃ₗᵢ[ℝ] E) (u : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun n => symbolOp (capTrunc hδ ν ρ R n) u x) atTop
      (𝓝 (symbolOp (capSym δ ν ρ) u x)) := by
  simp_rw [symbolOp, Real.fourierInv_eq]
  have hFi : Integrable (𝓕 (⇑u)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 u).integrable
  have : Nontrivial E := ⟨⟨0, e0 hm, fun h => by
    have := congrArg norm h; rw [norm_zero, norm_e0] at this; exact zero_ne_one this⟩⟩
  refine tendsto_integral_of_dominated_convergence (fun ξ => B * ‖𝓕 (⇑u) ξ‖) (fun n => ?_)
    (hFi.norm.const_mul _) (fun n => Eventually.of_forall fun ξ => ?_) ?_
  · have hc : Continuous (capTrunc hδ ν ρ R n) := (contDiff_capTrunc hδ ν hρ R n).continuous
    have hFc : Continuous (𝓕 (⇑u)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 u).continuous
    exact (by fun_prop : Continuous fun ξ =>
      Real.fourierChar ⟪ξ, x⟫ • (capTrunc hδ ν ρ R n ξ * 𝓕 (⇑u) ξ)).aestronglyMeasurable
  · rw [Circle.norm_smul, norm_mul]
    gcongr
    exact (norm_capTrunc_le hδ ν ρ R n ξ).trans (norm_capSym_le hρ ξ)
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    refine Tendsto.const_smul (Tendsto.mul_const _ ?_) _
    have hT : capRescale hδ R ξ ≠ 0 := fun h => hξ ((capRescale hδ R).map_eq_zero_iff.1 h)
    have h := (tendsto_truncSym (m := m) hT).const_mul (capSym δ ν ρ ξ)
    rw [mul_one] at h
    exact h

end Truncation

/-! ### Proposition 19 `(M13)` with a multiplier-type `L^q` endpoint -/

section M13Mikhlin

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The `L^q` endpoint on all of `L^q` from a bound on Schwartz inputs**: if
`‖χ(D)g‖_q ≤ C_q ‖g‖_q` for Schwartz `g`, then `‖(𝓕⁻¹χ) ∗ f‖_q ≤ C_q ‖f‖_q` for every `f ∈ L^q`
(density of `C_c^∞` and Young's inequality for the error). -/
theorem eLpNorm_kconv_fourierInv_le (χ : 𝓢(E, ℂ)) {q : ℝ} (hq : 1 ≤ q) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hχ : ∀ g : 𝓢(E, ℂ), eLpNorm (symbolOp χ g) (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal Cq * eLpNorm (⇑g) (ENNReal.ofReal q) volume)
    {f : E → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    eLpNorm (kconv (⇑(𝓕⁻ χ : 𝓢(E, ℂ))) f) (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal q) volume := by
  set K : 𝓢(E, ℂ) := 𝓕⁻ χ with hK
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hK1 : eLpNorm (⇑K) 1 volume ≠ ⊤ := (K.memLp 1 volume).eLpNorm_ne_top
  set k1 := (eLpNorm (⇑K) 1 volume).toReal with hk1
  have hk1n : 0 ≤ k1 := ENNReal.toReal_nonneg
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ := ε / (Cq + k1 + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g₀, hg1, hg2, hg3⟩ := hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hq1 hδ0
  set g : 𝓢(E, ℂ) := hg1.toSchwartzMap hg2 with hgdef
  have hgc : (⇑g : E → ℂ) = g₀ := rfl
  have hfg : MemLp (f - ⇑g) (ENNReal.ofReal q) volume := hf.sub (g.memLp _ volume)
  have hsplit : kconv (⇑K) f = kconv (⇑K) ⇑g + kconv (⇑K) (f - ⇑g) := by
    funext x
    simp only [Pi.add_apply, kconv_apply]
    rw [← integral_add (integrable_schwartz_translate_mul K hq1 (g.memLp _ volume) x)
      (integrable_schwartz_translate_mul K hq1 hfg x)]
    congr 1; funext y; simp only [Pi.sub_apply]; ring
  have hKg : kconv (⇑K) ⇑g = symbolOp χ g := by
    rw [symbolOp_schwartz_eq_kconv, hK, SchwartzMap.fourierInv_coe]
  have hgh : eLpNorm (⇑g) (ENNReal.ofReal q) volume
      ≤ eLpNorm f (ENNReal.ofReal q) volume + ENNReal.ofReal δ := by
    have : (⇑g : E → ℂ) = f - (f - ⇑g) := by abel
    rw [this]
    refine (eLpNorm_sub_le hq1).trans ?_
    rw [← hgc] at hg3
    gcongr
  calc eLpNorm (kconv (⇑K) f) (ENNReal.ofReal q) volume
      = eLpNorm (kconv (⇑K) ⇑g + kconv (⇑K) (f - ⇑g)) (ENNReal.ofReal q) volume := by rw [hsplit]
    _ ≤ eLpNorm (kconv (⇑K) ⇑g) (ENNReal.ofReal q) volume
          + eLpNorm (kconv (⇑K) (f - ⇑g)) (ENNReal.ofReal q) volume := eLpNorm_add_le hq1
    _ ≤ ENNReal.ofReal Cq * eLpNorm (⇑g) (ENNReal.ofReal q) volume
          + eLpNorm (⇑K) 1 volume * eLpNorm (f - ⇑g) (ENNReal.ofReal q) volume := by
        gcongr
        · rw [hKg]; exact hχ g
        · exact eLpNorm_kconv_le K.integrable hfg.aestronglyMeasurable hq1
    _ ≤ ENNReal.ofReal Cq * (eLpNorm f (ENNReal.ofReal q) volume + ENNReal.ofReal δ)
          + ENNReal.ofReal k1 * ENNReal.ofReal δ := by
        gcongr
        · rw [hk1, ENNReal.ofReal_toReal hK1]
        · rw [← hgc] at hg3; exact hg3
    _ = ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal q) volume
          + ENNReal.ofReal ((Cq + k1) * δ) := by
        rw [mul_add, add_assoc, ← ENNReal.ofReal_mul hCq, ← ENNReal.ofReal_mul hk1n,
          ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal q) volume + ε := by
        gcongr
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal, hδ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hε]

variable {Γ : Type*} [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- A function on `Y = Γ × ℝ^m` with measurable sections is measurable for counting × Lebesgue. -/
lemma aestronglyMeasurable_of_sections {G : Γ → E → ℂ} (hG : ∀ γ, AEStronglyMeasurable (G γ) volume) :
    AEStronglyMeasurable (fun z : Γ × E => G z.1 z.2) ((Measure.count : Measure Γ).prod volume) := by
  classical
  have h : (fun z : Γ × E => G z.1 z.2) = ∑ γ, fun z : Γ × E =>
      (if z.1 = γ then (1 : ℂ) else 0) * G γ z.2 := by
    funext z
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  refine Finset.aestronglyMeasurable_sum _ fun γ _ => ?_
  refine AEStronglyMeasurable.mul ?_ ?_
  · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
    exact measurable_fst (measurableSet_singleton γ)
  · exact (hG γ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd

/-- **The `L^r(Y)` bound from uniform section bounds**:
`‖𝒯f‖_{L^r(Y)} ≤ C N^{1/r} ‖f‖_r` if `‖(𝒯f)_γ‖_r ≤ C ‖f‖_r` for each `γ`. -/
theorem eLpNorm_capRaw_le_of_sections (χ : Γ → 𝓢(E, ℂ)) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {f : E → ℂ} (hf : AEStronglyMeasurable f volume)
    (hsec : ∀ γ, eLpNorm (kconv (capKer χ γ) f) (ENNReal.ofReal r) volume
      ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal r) volume) :
    eLpNorm (capRaw χ f) (ENNReal.ofReal r) ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (C * (Fintype.card Γ : ℝ) ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) volume := by
  rw [← ENNReal.rpow_le_rpow_iff hr, eLpNorm_count_prod_rpow (aestronglyMeasurable_capRaw χ hf) hr]
  have hterm : ∀ γ, eLpNorm (fun x => capRaw χ f (γ, x)) (ENNReal.ofReal r) volume ^ r
      ≤ (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal r) volume) ^ r := fun γ => by
    rw [capRaw_section]
    exact ENNReal.rpow_le_rpow (hsec γ) hr.le
  refine (Finset.sum_le_sum fun γ _ => hterm γ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.ofReal_mul hC,
    ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  have hN : ENNReal.ofReal ((Fintype.card Γ : ℝ) ^ (1 / r)) ^ r = (Fintype.card Γ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hr.ne', Real.rpow_one, ENNReal.ofReal_natCast]
  rw [hN]; ring

lemma capOperator_schwartz_eq {q : ℝ} (hq1 : 1 ≤ q) (χ : Γ → 𝓢(E, ℂ)) (u : 𝓢(E, ℂ)) :
    capOperator q hq1 χ u = fun z : Γ × E => symbolOp (χ z.1) u z.2 := by
  rw [capOperator_eq hq1 χ (mem_sumSpace_of_two (u.memLp 2 volume))]
  funext z
  rw [capRaw, capKer_coe, symbolOp_schwartz_eq_kconv]

/-- **Proposition 19 `(M13)` for Schwartz cap symbols with a multiplier-type `L^q` endpoint**:
if `Σ_γ |χ_γ|² ≤ A` and `‖χ_γ(D)g‖_q ≤ C_q ‖g‖_q` on Schwartz inputs (no `L¹` kernel bound), then
`‖(χ_γ(D)u)_γ‖_{L³(Y)} ≤ √A^{1−θ} (C_q N^{1/q})^θ ‖u‖₃` for `q ≥ 3`, `θ = q/(3(q−2))`. -/
theorem M13_eLpNorm_of_Lq_bound (χ : Γ → 𝓢(E, ℂ)) {q A Cq : ℝ} (hq : 3 ≤ q) (hA : 0 < A)
    (hover : ∀ ξ, ∑ γ, ‖χ γ ξ‖ ^ 2 ≤ A) (hCq : 0 < Cq)
    (hLq : ∀ γ (g : 𝓢(E, ℂ)), eLpNorm (symbolOp (χ γ) g) (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal Cq * eLpNorm (⇑g) (ENNReal.ofReal q) volume)
    (u : 𝓢(E, ℂ)) :
    eLpNorm (fun z : Γ × E => symbolOp (χ z.1) u z.2) 3 ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (Real.sqrt A ^ (1 - capTheta q)
        * (Cq * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q) * eLpNorm (⇑u) 3 volume := by
  have hq1 : 1 ≤ q := by linarith
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have h₂ : ∀ f, AEStronglyMeasurable f volume →
      eLpNorm (capOperator q hq1 χ f) (ENNReal.ofReal 2) ((Measure.count : Measure Γ).prod volume)
        ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm f (ENNReal.ofReal 2) volume := by
    intro f _
    by_cases hf : MemLp f (ENNReal.ofReal 2) volume
    · have hf2 : MemLp f 2 volume := by rwa [ENNReal.ofReal_ofNat] at hf
      rw [capOperator_eq hq1 χ (mem_sumSpace_of_two hf2)]
      exact eLpNorm_capRaw_two_le χ hA.le hover hf2
    · rw [not_lt_top_iff.1 hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hsqrt).ne']
      exact le_top
  have h_q : ∀ f, AEStronglyMeasurable f volume →
      eLpNorm (capOperator q hq1 χ f) (ENNReal.ofReal q) ((Measure.count : Measure Γ).prod volume)
        ≤ ENNReal.ofReal (Cq * (Fintype.card Γ : ℝ) ^ (1 / q))
          * eLpNorm f (ENNReal.ofReal q) volume := by
    intro f hfm
    by_cases hf : MemLp f (ENNReal.ofReal q) volume
    · rw [capOperator_eq hq1 χ (mem_sumSpace_of_q hf)]
      refine eLpNorm_capRaw_le_of_sections χ (by linarith) hCq.le hfm fun γ => ?_
      rw [capKer]
      exact eLpNorm_kconv_fourierInv_le (χ γ) hq1 hCq.le (hLq γ) hf
    · rcases isEmpty_or_nonempty Γ with hΓ | hΓ
      · rw [Measure.eq_zero_of_isEmpty (Measure.count : Measure Γ), Measure.zero_prod,
          eLpNorm_measure_zero]
        exact bot_le
      · have hpos : 0 < Cq * (Fintype.card Γ : ℝ) ^ (1 / q) :=
          mul_pos hCq (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
        rw [not_lt_top_iff.1 hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
        exact le_top
  have h := M13_eLpNorm_le_rieszThorin (capOperator_isCapLinear hq1 χ) hq hsqrt.le hCq.le h₂ h_q
    (u.memLp 3 volume)
  rwa [capOperator_schwartz_eq hq1 χ u] at h

end M13Mikhlin

/-! ### Proposition 19 `(M13)` for homogeneous degree-zero cap multipliers -/

section M13Homogeneous

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

variable {Γ : Type*} [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- **Proposition 19 `(M13)` for homogeneous cap multipliers, operator form**: for any finite
family of homogeneous degree-zero `δ`-cap symbols `χ_γ = capSym δ ν_γ ρ_γ` (unit centres, profiles
with `C^{m+2}` bound `B`; no Schwartz or `L¹`-kernel assumption on `χ_γ`) with bounded overlap
`Σ_γ |χ_γ|² ≤ A`, every `q ≥ 3` and Schwartz `u`,
`‖(χ_γ(D̂)u)_γ‖_{L³(Y)} ≤ √A^{1−θ} (C(m, q) B N^{1/q})^θ ‖u‖₃`. The `L²` endpoint is Plancherel
with bounded overlap, the `L^q` endpoint is Lemma 18 (through the uniform truncations
`capTrunc`), the interpolation is Riesz–Thorin, and the truncation is removed by Fatou. -/
theorem prop19_homogeneous_M13_eLpNorm (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (ν : Γ → E)
    (hν : ∀ γ, ‖ν γ‖ = 1) (ρ : Γ → E → ℂ) {B : ℝ} (hB : 0 < B) (hρ : ∀ γ, CapProfile (ρ γ) B)
    {q A : ℝ} (hq : 3 ≤ q) (hA : 0 < A) (hover : ∀ ξ, ∑ γ, ‖capSym δ (ν γ) (ρ γ) ξ‖ ^ 2 ≤ A)
    (u : 𝓢(E, ℂ)) :
    eLpNorm (fun z : Γ × E => symbolOp (capSym δ (ν z.1) (ρ z.1)) u z.2) 3
        ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (Real.sqrt A ^ (1 - capTheta q)
        * (capLqConst hm q * B * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q)
        * eLpNorm (⇑u) 3 volume := by
  choose R hR using fun γ => exists_isometry_e0 hm (ν γ) (hν γ)
  have hq1 : 1 < q := by linarith
  have hCq : 0 < capLqConst hm q * B := by
    have := capMikhlin_pos hm; have := truncA_pos (m := m)
    have hc : 0 < mikhlinConst m q := mikhlinConst_pos hq1
    unfold capLqConst; positivity
  set F : ℕ → Γ × E → ℂ := fun n z =>
    symbolOp (capTruncS hδ (ν z.1) (hρ z.1) (R z.1) n) u z.2 with hF
  have hbound : ∀ n, eLpNorm (F n) 3 ((Measure.count : Measure Γ).prod volume)
      ≤ ENNReal.ofReal (Real.sqrt A ^ (1 - capTheta q)
        * (capLqConst hm q * B * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q)
        * eLpNorm (⇑u) 3 volume := fun n =>
    M13_eLpNorm_of_Lq_bound (fun γ => capTruncS hδ (ν γ) (hρ γ) (R γ) n) hq hA
      (fun ξ => (Finset.sum_le_sum fun γ _ => pow_le_pow_left₀ (norm_nonneg _)
        (norm_capTrunc_le hδ (ν γ) (ρ γ) (R γ) n ξ) 2).trans (hover ξ)) hCq
      (fun γ g => eLpNorm_symbolOp_capTrunc_le hm hδ hB (hρ γ) (R γ) (hR γ) n hq1 g) u
  have hmeas : ∀ n, AEStronglyMeasurable (F n) ((Measure.count : Measure Γ).prod volume) :=
    fun n => aestronglyMeasurable_of_sections fun γ =>
      (continuous_fourierInv_of_integrable ((𝓕 u).integrable.bdd_mul
        (capTruncS hδ (ν γ) (hρ γ) (R γ) n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun ξ => (norm_capTrunc_le hδ (ν γ) (ρ γ) (R γ) n ξ).trans
          (norm_capSym_le (hρ γ) ξ)))).aestronglyMeasurable
  have hlimm : AEStronglyMeasurable (fun z : Γ × E => symbolOp (capSym δ (ν z.1) (ρ z.1)) u z.2)
      ((Measure.count : Measure Γ).prod volume) :=
    aestronglyMeasurable_of_sections fun γ =>
      (continuous_fourierInv_of_integrable (integrable_mul_fourier_schwartz
        (measurable_capSym δ (ν γ) (hρ γ).smooth.continuous).aestronglyMeasurable
        (norm_capSym_le (hρ γ)) u)).aestronglyMeasurable
  have hlim : ∀ᵐ z ∂((Measure.count : Measure Γ).prod volume),
      Tendsto (fun n => F n z) atTop (𝓝 (symbolOp (capSym δ (ν z.1) (ρ z.1)) u z.2)) :=
    Eventually.of_forall fun z => tendsto_symbolOp_capTrunc hm hδ (ν z.1) (hρ z.1) (R z.1) u z.2
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hlimm hlim).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hbound))

/-- **Proposition 19 `(M13)` for homogeneous cap multipliers, summed form** (manuscript
`eq:M13`): `Σ_γ ‖χ_γ(D̂)u‖₃³ ≤ √A^{3(1−θ)} (C(m, q) B)^{3θ} N^{1/(q−2)} ‖u‖₃³` for `q ≥ 3`,
`θ = q/(3(q − 2))`, `N = #Γ`. -/
theorem prop19_homogeneous_M13_sum (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (ν : Γ → E)
    (hν : ∀ γ, ‖ν γ‖ = 1) (ρ : Γ → E → ℂ) {B : ℝ} (hB : 0 < B) (hρ : ∀ γ, CapProfile (ρ γ) B)
    {q A : ℝ} (hq : 3 ≤ q) (hA : 0 < A) (hover : ∀ ξ, ∑ γ, ‖capSym δ (ν γ) (ρ γ) ξ‖ ^ 2 ≤ A)
    (u : 𝓢(E, ℂ)) :
    ∑ γ, eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) u) 3 volume ^ (3 : ℝ)
      ≤ ENNReal.ofReal (Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B)
        ^ (3 * capTheta q) * (Fintype.card Γ : ℝ) ^ (1 / (q - 2))) * eLpNorm (⇑u) 3 volume ^ (3 : ℝ) := by
  have hRT := prop19_homogeneous_M13_eLpNorm hm hδ ν hν ρ hB hρ hq hA hover u
  obtain ⟨hθ0, hθ1, -, hθexp⟩ := capTheta_spec_of_three_le hq
  have hF : AEStronglyMeasurable (fun z : Γ × E => symbolOp (capSym δ (ν z.1) (ρ z.1)) u z.2)
      ((Measure.count : Measure Γ).prod volume) :=
    aestronglyMeasurable_of_sections fun γ =>
      (continuous_fourierInv_of_integrable (integrable_mul_fourier_schwartz
        (measurable_capSym δ (ν γ) (hρ γ).smooth.continuous).aestronglyMeasurable
        (norm_capSym_le (hρ γ)) u)).aestronglyMeasurable
  have hC₂ : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hCq : 0 ≤ capLqConst hm q * B := by
    have := capMikhlin_pos hm; have := truncA_pos (m := m)
    have := mikhlinConst_pos (m := m) (show 1 < q by linarith)
    unfold capLqConst; positivity
  have hN : (0 : ℝ) ≤ Fintype.card Γ := Nat.cast_nonneg _
  have hpow : ∀ (x y : ℝ), 0 ≤ x → (x ^ y) ^ (3 : ℝ) = x ^ (3 * y) := fun x y hx => by
    rw [← Real.rpow_mul hx]; ring_nf
  have hcube : (Real.sqrt A ^ (1 - capTheta q) * (capLqConst hm q * B
      * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q) ^ (3 : ℝ)
      = Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
        * (Fintype.card Γ : ℝ) ^ (1 / (q - 2)) := by
    have hexp : 1 / q * (3 * capTheta q) = 1 / (q - 2) := by rw [← hθexp]; ring
    rw [Real.mul_rpow (by positivity) (by positivity), hpow _ _ hC₂, hpow _ _ (by positivity),
      Real.mul_rpow hCq (by positivity), ← Real.rpow_mul hN, hexp]
    ring
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  have hsum := eLpNorm_count_prod_rpow hF (by norm_num : (0 : ℝ) < 3)
  rw [h3, ← hsum, ← h3]
  calc eLpNorm (fun z : Γ × E => symbolOp (capSym δ (ν z.1) (ρ z.1)) u z.2) 3
        ((Measure.count : Measure Γ).prod volume) ^ (3 : ℝ)
      ≤ (ENNReal.ofReal (Real.sqrt A ^ (1 - capTheta q) * (capLqConst hm q * B
          * (Fintype.card Γ : ℝ) ^ (1 / q)) ^ capTheta q) * eLpNorm (⇑u) 3 volume) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow hRT (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hcube]

end M13Homogeneous

/-! ### `(M13)` over a finite cap set, real form with the cap count -/

section M13HomogeneousFinset

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **Proposition 19 `(M13)` for homogeneous degree-zero caps, exact manuscript form**: for a
finite family of `δ`-caps with bounded overlap `Σ_γ |χ_γ|² ≤ A` and cap count
`N_δ ≤ N₀ δ^{−(m−1)}`, every `q ≥ 3` and Schwartz `u`, each `χ_γ(D̂)u ∈ L³` and
`Σ_γ ‖χ_γ(D̂)u‖₃³ ≤ √A^{3(1−θ)} (C(m, q) B)^{3θ} N₀^{1/(q−2)} δ^{−(m−1)/(q−2)} ‖u‖₃³`. -/
theorem prop19_homogeneous_M13 (hm : 1 ≤ m) {ι : Type*} (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (ν : ι → E) (hν : ∀ γ, ‖ν γ‖ = 1) (ρ : ι → E → ℂ) {B : ℝ} (hB : 0 < B)
    (hρ : ∀ γ, CapProfile (ρ γ) B) {q A N₀ : ℝ} (hq : 3 ≤ q) (hA : 0 < A)
    (hover : ∀ ξ, ∑ γ ∈ s, ‖capSym δ (ν γ) (ρ γ) ξ‖ ^ 2 ≤ A) (hN₀ : 0 ≤ N₀)
    (hcard : (s.card : ℝ) ≤ N₀ * δ ^ (-((m : ℝ) - 1))) (u : 𝓢(E, ℂ)) :
    (∀ γ, eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) u) 3 volume ≠ ⊤) ∧
      ∑ γ ∈ s, (eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) u) 3 volume).toReal ^ 3
        ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
          * N₀ ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2))
          * (eLpNorm (⇑u) 3 volume).toReal ^ 3 := by
  have hfin : ∀ γ, eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) u) 3 volume ≠ ⊤ := fun γ => by
    have h := lemma18_uniform_cap_multiplier hm hδ (hν γ) hB (hρ γ) (by norm_num : (1 : ℝ) < 3) u
    rw [show ENNReal.ofReal 3 = 3 by simp] at h
    exact (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((u.memLp 3 volume).eLpNorm_lt_top))).ne
  refine ⟨hfin, ?_⟩
  let _ : MeasurableSpace s := ⊤
  have _ : MeasurableSingletonClass s := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h := prop19_homogeneous_M13_sum (Γ := s) hm hδ (fun γ => ν γ) (fun γ => hν γ)
    (fun γ => ρ γ) hB (fun γ => hρ γ) hq hA
    (fun ξ => by rw [Finset.sum_coe_sort s (fun γ => ‖capSym δ (ν γ) (ρ γ) ξ‖ ^ 2)]; exact hover ξ) u
  have hCq : 0 ≤ capLqConst hm q * B := by
    have := capMikhlin_pos hm; have := truncA_pos (m := m)
    have := mikhlinConst_pos (m := m) (show 1 < q by linarith)
    unfold capLqConst; positivity
  have hK : 0 ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
      * (Fintype.card s : ℝ) ^ (1 / (q - 2)) := by positivity
  have hfin3 : ∀ γ : s, eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) u) 3 volume ^ (3 : ℝ) ≠ ⊤ :=
    fun γ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfin γ)
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (u.memLp 3 volume).eLpNorm_ne_top)) h
  rw [ENNReal.toReal_sum fun γ _ => hfin3 γ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_rpow] at hR
  simp_rw [← ENNReal.toReal_rpow, rpow_three_eq, Fintype.card_coe] at hR
  rw [Finset.sum_coe_sort s (fun γ => (eLpNorm (symbolOp (capSym δ (ν γ) (ρ γ)) u) 3 volume).toReal
    ^ 3)] at hR
  refine hR.trans ?_
  have hc := card_rpow_le (q := q) hN₀ hδ (by linarith) hcard
  have hK2 : 0 ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q) := by
    positivity
  calc Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
        * (s.card : ℝ) ^ (1 / (q - 2)) * (eLpNorm (⇑u) 3 volume).toReal ^ 3
      ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
        * (N₀ ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2)))
        * (eLpNorm (⇑u) 3 volume).toReal ^ 3 := by gcongr
    _ = _ := by ring

end M13HomogeneousFinset

/-! ### Mikhlin's theorem on inverse Fourier transforms of integrable functions -/

section MikhlinFourierInv

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **Convolution with a Schwartz kernel on the Fourier side** (Fubini):
`(𝓕⁻¹κ) ∗ 𝓕⁻¹g = 𝓕⁻¹(κ g)` for Schwartz `κ` and integrable `g`. -/
theorem kconv_fourierInv_eq (κ : 𝓢(E, ℂ)) {g : E → ℂ} (hg : Integrable g) (x : E) :
    kconv (⇑(𝓕⁻ κ : 𝓢(E, ℂ))) (𝓕⁻ g) x = 𝓕⁻ (fun ξ => κ ξ * g ξ) x := by
  set K : 𝓢(E, ℂ) := 𝓕⁻ κ with hK
  have hKκ : ∀ ξ, 𝓕 (⇑K) ξ = κ ξ := fun ξ => by
    rw [hK, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rw [kconv_apply, Real.fourierInv_eq]
  simp_rw [Real.fourierInv_eq]
  have hint : Integrable (Function.uncurry fun (y ξ : E) =>
      K (x - y) * (Real.fourierChar ⟪ξ, y⟫ • g ξ)) (volume.prod volume) := by
    have hdom : Integrable (fun p : E × E => ‖K (x - p.1)‖ * ‖g p.2‖) (volume.prod volume) :=
      ((K.integrable.comp_sub_left x).norm).mul_prod hg.norm
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have h1 : AEStronglyMeasurable (fun p : E × E => K (x - p.1)) (volume.prod volume) :=
        (by fun_prop : Continuous fun p : E × E => K (x - p.1)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : E × E => (Real.fourierChar ⟪p.2, p.1⟫ : ℂ))
          (volume.prod volume) := (by fun_prop : Continuous fun p : E × E =>
            (Real.fourierChar ⟪p.2, p.1⟫ : ℂ)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun p : E × E => g p.2) (volume.prod volume) :=
        hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (h1.mul (h2.mul h3)).congr (Eventually.of_forall fun p => by
        simp [Function.uncurry, Circle.smul_def])
    · simp only [Function.uncurry, norm_mul, Circle.norm_smul]
      rfl
  have hswap := integral_integral_swap hint
  calc ∫ y, K (x - y) * ∫ ξ, Real.fourierChar ⟪ξ, y⟫ • g ξ
      = ∫ y, ∫ ξ, K (x - y) * (Real.fourierChar ⟪ξ, y⟫ • g ξ) := by
        congr 1; funext y; rw [integral_const_mul]
    _ = ∫ ξ, ∫ y, K (x - y) * (Real.fourierChar ⟪ξ, y⟫ • g ξ) := hswap
    _ = ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (κ ξ * g ξ) := by
        congr 1; funext ξ
        have h1 : ∫ y, K (x - y) * (Real.fourierChar ⟪ξ, y⟫ • g ξ)
            = (∫ y, K (x - y) * (Real.fourierChar ⟪ξ, y⟫ : ℂ)) * g ξ := by
          rw [← integral_mul_const]; congr 1; funext y
          simp only [Circle.smul_def, smul_eq_mul]; ring
        have h2 : ∫ y, K (x - y) * (Real.fourierChar ⟪ξ, y⟫ : ℂ)
            = (Real.fourierChar ⟪ξ, x⟫ : ℂ) * 𝓕 (⇑K) ξ := by
          rw [Real.fourier_eq, ← integral_const_mul]
          rw [← integral_sub_left_eq_self (fun y => K (x - y) * (Real.fourierChar ⟪ξ, y⟫ : ℂ)) volume x]
          congr 1; funext z
          simp only [sub_sub_cancel, Circle.smul_def, smul_eq_mul]
          have : (Real.fourierChar ⟪ξ, x - z⟫ : ℂ)
              = (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (Real.fourierChar (-⟪z, ξ⟫) : ℂ) := by
            rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm z ξ,
              sub_eq_add_neg]
          rw [this]; ring
        rw [h1, h2, hKκ]
        simp only [Circle.smul_def, smul_eq_mul]; ring

/-- **Mikhlin's theorem on `𝓕⁻¹(L¹)`**: for a Mikhlin symbol `σ` and integrable `g`,
`‖𝓕⁻¹(σ g)‖_p ≤ C(m, p) A ‖𝓕⁻¹g‖_p`, `1 < p < ∞`. The input `𝓕⁻¹g` need not be Schwartz (e.g.
`g = τ 𝓕u` for another bounded multiplier `τ`), so multipliers can be composed:
`‖(στ)(D)u‖_p ≤ C A ‖τ(D)u‖_p`. -/
theorem mikhlin_fourierInv_Lp (hm : 1 ≤ m) {σ : E → ℂ} {A : ℝ} (hA : 0 < A)
    (hσ : MikhlinSymbol σ (m + 2) A) {p : ℝ} (hp : 1 < p) {g : E → ℂ} (hg : Integrable g) :
    eLpNorm (𝓕⁻ (fun ξ => σ ξ * g ξ)) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (mikhlinConst m p * A) * eLpNorm (𝓕⁻ g) (ENNReal.ofReal p) volume := by
  by_cases hf : MemLp (𝓕⁻ g) (ENNReal.ofReal p) volume
  swap
  · rw [not_lt_top_iff.1 hf, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (mul_pos (mikhlinConst_pos hp) hA)).ne']
    exact le_top
  set S : ℕ → E → ℂ := fun J => kconv (dyKernelSum σ (Finset.Icc (-(J : ℤ)) J) 1) (𝓕⁻ g) with hS
  have hmeas : ∀ J, AEStronglyMeasurable (S J) volume := fun J =>
    aestronglyMeasurable_kconv (integrable_dyKernelSum hσ _ 1).1 hf.aestronglyMeasurable
  have : Nontrivial E := ⟨⟨0, e0 hm, fun h => by
    have := congrArg norm h; rw [norm_zero, norm_e0] at this; exact zero_ne_one this⟩⟩
  have hlim : ∀ x, Tendsto (fun J => S J x) atTop (𝓝 (𝓕⁻ (fun ξ => σ ξ * g ξ) x)) := by
    intro x
    simp only [hS]
    simp_rw [dyKernelSum_eq hσ, kconv_fourierInv_eq _ hg, dySumS_apply, Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ => 2 * A * ‖g ξ‖) (fun J => ?_)
      (hg.norm.const_mul _) (fun J => Eventually.of_forall fun ξ => ?_) ?_
    · have h1 : Continuous fun ξ => ∑ j ∈ Finset.Icc (-(J : ℤ)) J, (1 : ℤ → ℂ) j * dySymbol σ j ξ :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (contDiff_dySymbol hσ j).continuous
      have h2 : AEStronglyMeasurable (fun ξ : E => (Real.fourierChar ⟪ξ, x⟫ : ℂ)) volume :=
        (by fun_prop : Continuous fun ξ : E => (Real.fourierChar ⟪ξ, x⟫ : ℂ)).aestronglyMeasurable
      exact (h2.mul (h1.aestronglyMeasurable.mul hg.1)).congr (Eventually.of_forall fun ξ => by
        simp [Circle.smul_def])
    · rw [Circle.norm_smul, norm_mul]
      gcongr
      exact norm_dySum_le hσ _ 1 (fun _ => by simp) ξ
    · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      refine Tendsto.const_smul (Tendsto.mul_const _ ?_) _
      have h := (tendsto_lpPsiC_partial hξ).mul_const (σ ξ)
      rw [one_mul] at h
      refine h.congr fun J => ?_
      simp only [Pi.one_apply, one_mul, dySymbol, Finset.sum_mul]
  have hlimm : AEStronglyMeasurable (𝓕⁻ (fun ξ => σ ξ * g ξ)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall hlim)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hlimm (Eventually.of_forall hlim)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun J => ?_))
  have h := mikhlin_dyKernelSum_Lp hm hA hσ (Finset.Icc (-(J : ℤ)) J) 1 (fun _ => by simp) hp hf
  rwa [czLpConst_mikhlin hA hp, mul_comm A] at h

end MikhlinFourierInv

/-! ### Operator-level projected Ricci bound (Proposition 22, Step 2) -/

section ProjectedRicciOperator

variable {m : ℕ} [NeZero m]

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Covector coordinates `ξ ↦ (ξ_i)_i`. -/
def toCov (ξ : E) : Cov m := fun i => ξ i

/-- The unit direction `ξ̂ = ξ/|ξ|` in covector coordinates (`0` at `ξ = 0`). -/
def dirCov (ξ : E) : Cov m := toCov (‖ξ‖⁻¹ • ξ)

/-- `U ↦ P_b(ξ) U` as a linear map. -/
def PopL (ξ : Cov m) : Mat m →ₗ[ℝ] Mat m where
  toFun := Pop ξ
  map_add' := Pop_add ξ
  map_smul' r U := Pop_smul ξ r U

/-- `U ↦ q_b(ξ) R_ξ U` as a linear map. -/
def qRL (ξ : Cov m) : Mat m →ₗ[ℝ] Mat m where
  toFun U := qb ξ • Rproj ξ U
  map_add' U U' := by simp [smul_add]
  map_smul' r U := by simp [smul_comm (qb ξ) r]

/-- The scalar entry `S(ξ̂)(E_{cd})_{ab}` of a matrix multiplier. -/
def matEntry (S : Cov m → Mat m →ₗ[ℝ] Mat m) (a b c d : Fin m) (ξ : E) : ℂ :=
  ((S (dirCov ξ) (Matrix.single c d 1)) a b : ℂ)

/-- **The matrix-valued multiplier `S(D̂)`** on an `m × m` matrix of Schwartz fields:
`(S(D̂)u)_{ab} = Σ_{c,d} S(ξ̂)(E_{cd})_{ab}(D) u_{cd}`. -/
def matSymbolOp (S : Cov m → Mat m →ₗ[ℝ] Mat m) (u : Fin m → Fin m → 𝓢(E, ℂ)) (a b : Fin m) :
    E → ℂ :=
  fun x => ∑ c, ∑ d, symbolOp (matEntry S a b c d) (u c d) x

lemma one_le_m : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)

lemma dirCov_smul {c : ℝ} (hc : 0 < c) (ξ : E) : dirCov (c • ξ) = dirCov ξ := by
  unfold dirCov
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 2
  rw [mul_inv]
  field_simp

lemma nsq_dirCov {ξ : E} (hξ : ξ ≠ 0) : nsq (dirCov ξ) = 1 := by
  have h := sum_sq_eq_norm_sq (‖ξ‖⁻¹ • ξ)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)] at h
  simp only [nsq, edot, dirCov, toCov]
  simpa [sq] using h

lemma contDiff_toCov : ContDiff ℝ ∞ (toCov (m := m)) := by
  rw [contDiff_pi]; intro i
  exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff

lemma contDiffAt_dirCov {ξ : E} (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ (dirCov (m := m)) ξ := by
  have h1 : ContDiffAt ℝ ∞ (fun ξ : E => ‖ξ‖⁻¹ • ξ) ξ :=
    ((contDiffAt_norm ℝ hξ).inv (norm_ne_zero_iff.2 hξ)).smul contDiffAt_id
  exact contDiff_toCov.contDiffAt.comp ξ h1

lemma measurable_dirCov : Measurable (dirCov (m := m)) :=
  contDiff_toCov.continuous.measurable.comp (measurable_norm.inv.smul measurable_id)

lemma vRec_apply (ζ : Cov m) (Y : Mat m) (i : Fin m) :
    vRec ζ Y i = (nsq ζ)⁻¹ * (emv Y ζ i - edot ζ (emv Y ζ) / (2 * nsq ζ) * ζ i) := by
  simp [vRec, smul_eq_mul]

lemma contDiffAt_vRec_apply (Y : Mat m) (i : Fin m) {ζ : Cov m} (hζ : nsq ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun ζ => vRec ζ Y i) ζ := by
  have hn : ContDiff ℝ ∞ (fun ζ : Cov m => nsq ζ) := by unfold nsq edot; fun_prop
  have he : ∀ i, ContDiff ℝ ∞ (fun ζ : Cov m => emv Y ζ i) := fun i => by unfold emv; fun_prop
  have hd : ContDiff ℝ ∞ (fun ζ : Cov m => edot ζ (emv Y ζ)) := by unfold edot emv; fun_prop
  have hi : ContDiff ℝ ∞ (fun ζ : Cov m => ζ i) := by fun_prop
  simp_rw [vRec_apply]
  exact (hn.contDiffAt.inv hζ).mul ((he i).contDiffAt.sub
    ((hd.contDiffAt.div (contDiffAt_const.mul hn.contDiffAt) (mul_ne_zero two_ne_zero hζ)).mul
      hi.contDiffAt))

lemma QL_apply (ζ : Cov m) (X : Mat m) (a b : Fin m) :
    QL ζ X a b = -2 * (trRevInv (raise X) a b - (ζ a * vRec ζ (trRevInv (raise X)) b
      + vRec ζ (trRevInv (raise X)) a * ζ b)) := by
  simp [QL, Rproj, Gproj, sym]

lemma contDiffAt_QL_apply (X : Mat m) (a b : Fin m) {ζ : Cov m} (hζ : nsq ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun ζ => QL ζ X a b) ζ := by
  simp_rw [QL_apply]
  have ha : ContDiff ℝ ∞ (fun ζ : Cov m => ζ a) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun ζ : Cov m => ζ b) := by fun_prop
  exact contDiffAt_const.mul (contDiffAt_const.sub ((ha.contDiffAt.mul
    (contDiffAt_vRec_apply _ b hζ)).add ((contDiffAt_vRec_apply _ a hζ).mul hb.contDiffAt)))

/-- **The no-division symbol `Q_L(ξ̂)` is a Mikhlin symbol**: each entry
`ξ ↦ Q_L(ξ̂)(E_{ef})_{ab}` is smooth on `ℝ^m ∖ 0` and homogeneous of degree zero. -/
theorem mikhlinSymbol_QL_entry (a b e f : Fin m) :
    ∃ A, 0 < A ∧ MikhlinSymbol (matEntry QL a b e f) (m + 2) A := by
  have hsm : ContDiffOn ℝ ∞ (matEntry QL a b e f) {0}ᶜ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ
    have h1 : ContDiffAt ℝ ∞ (fun ζ => QL ζ (Matrix.single e f 1) a b) (dirCov ξ) :=
      contDiffAt_QL_apply _ a b (by rw [nsq_dirCov hξ0]; exact one_ne_zero)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      (h1.comp ξ (contDiffAt_dirCov hξ0))).contDiffWithinAt
  have hhom : ∀ c : ℝ, 0 < c → ∀ η : E, η ≠ 0 → matEntry QL a b e f (c • η) = matEntry QL a b e f η :=
    fun c hc η _ => by simp only [matEntry, dirCov_smul hc]
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero hsm hhom (m + 2)
  exact ⟨A + 1, by linarith [hA.nonneg], hA.mono (by linarith)⟩

/-- `P_b(ζ)` entries are continuous in `ζ`. -/
lemma continuous_Pop_apply (X : Mat m) (a b : Fin m) : Continuous fun ζ : Cov m => Pop ζ X a b := by
  simp only [Pop, Matrix.of_apply, contr, qb, bdot, trb]
  fun_prop

lemma norm_dirCov_le (ξ : E) : ‖dirCov ξ‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp only [dirCov, toCov]
  calc ‖(‖ξ‖⁻¹ • ξ) i‖ ≤ ‖‖ξ‖⁻¹ • ξ‖ := by
        exact PiLp.norm_apply_le _ i
    _ ≤ 1 := by
        rcases eq_or_ne ξ 0 with rfl | hξ
        · simp
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]

/-- The `P_b(ξ̂)` entries are bounded. -/
lemma exists_bound_Pop_entry (e f c d : Fin m) :
    ∃ B, ∀ ξ : E, ‖matEntry PopL e f c d ξ‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cov m) 1).exists_bound_of_continuousOn
    (continuous_Pop_apply (Matrix.single c d 1) e f).continuousOn
  refine ⟨B, fun ξ => ?_⟩
  have h := hB (dirCov ξ) (by rw [mem_closedBall, dist_zero_right]; exact norm_dirCov_le ξ)
  simpa [matEntry, PopL, Complex.norm_real] using h

lemma measurable_matEntry_Pop (e f c d : Fin m) : Measurable (matEntry PopL e f c d) := by
  unfold matEntry
  exact Complex.measurable_ofReal.comp
    ((continuous_Pop_apply (Matrix.single c d 1) e f).measurable.comp measurable_dirCov)

/-- **The entrywise no-division factorization** `q_b(ξ̂) R_ξ̂ = Q_L(ξ̂) P_b(ξ̂)` (`m ≠ 2`, `ξ ≠ 0`):
`(q_b R)_{ab,cd} = Σ_{e,f} (Q_L)_{ab,ef} (P_b)_{ef,cd}`. -/
lemma matEntry_qR_eq (hm2 : (m : ℝ) ≠ 2) (a b c d : Fin m) {ξ : E} (hξ : ξ ≠ 0) :
    matEntry qRL a b c d ξ = ∑ e, ∑ f, matEntry QL a b e f ξ * matEntry PopL e f c d ξ := by
  have hζ : dirCov ξ ≠ 0 := fun h => by
    have := nsq_dirCov hξ; rw [h] at this; simp [nsq, edot] at this
  simp only [matEntry, qRL, PopL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [q_Rproj_eq_QL_Pop hm2 hζ]
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Pop (dirCov ξ) (Matrix.single c d 1))]
  simp only [map_sum, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [show Matrix.single e f (Pop (dirCov ξ) (Matrix.single c d 1) e f)
      = Pop (dirCov ξ) (Matrix.single c d 1) e f • Matrix.single e f (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_comm]

lemma fourierInv_finsetSum {ι : Type*} (s : Finset ι) (h : ι → E → ℂ)
    (hi : ∀ i ∈ s, Integrable (h i)) (x : E) :
    𝓕⁻ (fun ξ => ∑ i ∈ s, h i ξ) x = ∑ i ∈ s, 𝓕⁻ (h i) x := by
  simp_rw [Real.fourierInv_eq, Finset.smul_sum]
  refine integral_finsetSum s fun i hi' => ?_
  have h := (hi i hi').bdd_mul (c := 1) (f := fun ξ => ((Real.fourierChar (inner ℝ ξ x) : Circle) : ℂ))
    (by fun_prop) (Eventually.of_forall fun ξ => by simp)
  simpa only [Circle.smul_def, smul_eq_mul] using h

lemma aestronglyMeasurable_of_contDiffOn_compl_zero {σ : E → ℂ} (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) :
    AEStronglyMeasurable σ volume := by
  have : Nontrivial E := ⟨⟨0, e0 one_le_m, fun h => by
    have := congrArg norm h; rw [norm_zero, norm_e0] at this; exact zero_ne_one this⟩⟩
  have hs : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have h := hσ.continuousOn.aestronglyMeasurable (μ := volume) hs
  rwa [Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume 0)] at h

lemma norm_mikhlinSymbol_ae_le {σ : E → ℂ} {A : ℝ} (hA : MikhlinSymbol σ (m + 2) A) :
    ∀ᵐ ξ ∂(volume : Measure E), ‖σ ξ‖ ≤ A := by
  have : Nontrivial E := ⟨⟨0, e0 one_le_m, fun h => by
    have := congrArg norm h; rw [norm_zero, norm_e0] at this; exact zero_ne_one this⟩⟩
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  have h := hA.bound 0 (Nat.zero_le _) ξ hξ
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h

lemma norm_matEntry_QL_ae_le {a b e f : Fin m} {A : ℝ} (hA : MikhlinSymbol (matEntry QL a b e f) (m + 2) A) :
    ∀ᵐ ξ ∂(volume : Measure E), ‖matEntry QL a b e f ξ‖ ≤ A :=
  norm_mikhlinSymbol_ae_le hA

/-- Apply a matrix multiplier to an array of Fourier densities. The transfer theorem
uses `L¹` densities, allowing inputs such as `2π|ξ| 𝓕w` at the low-frequency singularity. -/
def matInvOp (S : Cov m → Mat m →ₗ[ℝ] Mat m) (u : Fin m → Fin m → E → ℂ) (a b : Fin m) :
    E → ℂ :=
  fun x => ∑ c, ∑ d, 𝓕⁻ (fun ξ => matEntry S a b c d ξ * u c d ξ) x

/-- **Matrix multiplier transfer.** For `X = QP` off zero, bounded measurable `P`
and Mikhlin `Q`, each component of `X(D̂)` is bounded by the sum of the `Lᵖ`
norms of the components of `P(D̂)`. The input has integrable Fourier density. -/
theorem matInvOp_le_of_factor {X Q P : Cov m → Mat m →ₗ[ℝ] Mat m}
    (hfactor : ∀ a b c d, ∀ {ξ : E}, ξ ≠ 0 → matEntry X a b c d ξ =
      ∑ e, ∑ f, matEntry Q a b e f ξ * matEntry P e f c d ξ)
    (hQsym : ∀ a b e f, ∃ A, 0 < A ∧ MikhlinSymbol (matEntry Q a b e f) (m + 2) A)
    (hPb : ∀ e f c d, ∃ B, ∀ ξ : E, ‖matEntry P e f c d ξ‖ ≤ B)
    (hPm : ∀ e f c d, Measurable (matEntry P e f c d))
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → E → ℂ), (∀ c d, Integrable (u c d)) →
      ∀ (a b : Fin m), eLpNorm (matInvOp X u a b) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C * ∑ e, ∑ f, eLpNorm (matInvOp P u e f) (ENNReal.ofReal p) volume := by
  have hm : 1 ≤ m := one_le_m
  have : Nontrivial E := ⟨⟨0, e0 hm, fun h => by
    have := congrArg norm h; rw [norm_zero, norm_e0] at this; exact zero_ne_one this⟩⟩
  choose A hApos hA using hQsym
  choose BP hBP using hPb
  set M : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b e f => mikhlinConst m p * A a b e f with hM
  have hM0 : ∀ a b e f, 0 ≤ M a b e f := fun a b e f =>
    mul_nonneg (mikhlinConst_pos hp).le (hApos a b e f).le
  refine ⟨∑ a, ∑ b, ∑ e, ∑ f, M a b e f, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => hM0 a b e f, fun u hF a b => ?_⟩
  have hQm : ∀ e f, AEStronglyMeasurable (matEntry Q a b e f) volume := fun e f =>
    aestronglyMeasurable_of_contDiffOn_compl_zero (hA a b e f).smooth
  have hPint : ∀ e f c d, Integrable (fun ξ => matEntry P e f c d ξ * u c d ξ) volume :=
    fun e f c d => (hF c d).bdd_mul (hPm e f c d).aestronglyMeasurable
      (Eventually.of_forall (hBP e f c d))
  set g : Fin m → Fin m → E → ℂ := fun e f ξ =>
    ∑ c, ∑ d, matEntry P e f c d ξ * u c d ξ with hg
  have hgint : ∀ e f, Integrable (g e f) volume := fun e f =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hPint e f c d
  have hQgint : ∀ e f, Integrable (fun ξ => matEntry Q a b e f ξ * g e f ξ) volume := fun e f =>
    (hgint e f).bdd_mul (hQm e f) (norm_mikhlinSymbol_ae_le (hA a b e f))
  -- Inverse transform componentwise before applying the outer multiplier.
  have hP : ∀ e f, matInvOp P u e f = 𝓕⁻ (g e f) := fun e f => by
    funext x
    simp only [matInvOp, hg]
    rw [fourierInv_finsetSum _ _ (fun c _ => integrable_finsetSum _ fun d _ => hPint e f c d)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [fourierInv_finsetSum _ _ (fun d _ => hPint e f c d)]
  -- The entrywise factorization gives X = QP also at operator level.
  have hQ : matInvOp X u a b = ∑ e, ∑ f, 𝓕⁻ (fun ξ => matEntry Q a b e f ξ * g e f ξ) := by
    funext x
    have hae : (fun ξ => ∑ c, ∑ d, matEntry X a b c d ξ * u c d ξ)
        =ᵐ[volume] fun ξ => ∑ e, ∑ f, matEntry Q a b e f ξ * g e f ξ := by
      filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      calc ∑ c, ∑ d, matEntry X a b c d ξ * u c d ξ
          = ∑ c, ∑ d, ∑ e, ∑ f, matEntry Q a b e f ξ * (matEntry P e f c d ξ
              * u c d ξ) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            rw [hfactor _ _ _ _ hξ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ => ?_
            ring
        _ = ∑ c, ∑ e, ∑ d, ∑ f, matEntry Q a b e f ξ * (matEntry P e f c d ξ
              * u c d ξ) := Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ e, ∑ c, ∑ d, ∑ f, matEntry Q a b e f ξ * (matEntry P e f c d ξ
              * u c d ξ) := Finset.sum_comm
        _ = ∑ e, ∑ c, ∑ f, ∑ d, matEntry Q a b e f ξ * (matEntry P e f c d ξ
              * u c d ξ) :=
            Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ e, ∑ f, ∑ c, ∑ d, matEntry Q a b e f ξ * (matEntry P e f c d ξ
              * u c d ξ) := Finset.sum_congr rfl fun e _ => Finset.sum_comm
        _ = ∑ e, ∑ f, matEntry Q a b e f ξ * g e f ξ := by
            simp only [hg, Finset.mul_sum]
    have hqint : ∀ c d, Integrable (fun ξ => matEntry X a b c d ξ * u c d ξ) volume := by
      intro c d
      have hR : Integrable (fun ξ => ∑ e, ∑ f, matEntry Q a b e f ξ * matEntry P e f c d ξ
          * u c d ξ) volume :=
        integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => by
          simp_rw [mul_assoc]
          exact (hPint e f c d).bdd_mul (hQm e f) (norm_mikhlinSymbol_ae_le (hA a b e f))
      refine hR.congr ?_
      filter_upwards [Measure.ae_ne volume 0] with ξ hξ
      rw [hfactor _ _ _ _ hξ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
    have h1 : matInvOp X u a b x = 𝓕⁻ (fun ξ => ∑ c, ∑ d, matEntry X a b c d ξ
        * u c d ξ) x := by
      simp only [matInvOp]
      rw [fourierInv_finsetSum _ _ (fun c _ => integrable_finsetSum _ fun d _ => hqint c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [fourierInv_finsetSum _ _ (fun d _ => hqint c d)]
    have h2 : 𝓕⁻ (fun ξ => ∑ c, ∑ d, matEntry X a b c d ξ * u c d ξ) x
        = 𝓕⁻ (fun ξ => ∑ e, ∑ f, matEntry Q a b e f ξ * g e f ξ) x := by
      rw [Real.fourierInv_eq, Real.fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hae] with v hv
      rw [hv]
    rw [h1, h2, fourierInv_finsetSum _ _ (fun e _ => integrable_finsetSum _
        fun f _ => hQgint e f), Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [fourierInv_finsetSum _ _ (fun f _ => hQgint e f), Finset.sum_apply]
  rw [hQ]
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  calc eLpNorm (∑ e, ∑ f, 𝓕⁻ (fun ξ => matEntry Q a b e f ξ * g e f ξ)) (ENNReal.ofReal p) volume
      ≤ ∑ e, eLpNorm (∑ f, 𝓕⁻ (fun ξ => matEntry Q a b e f ξ * g e f ξ)) (ENNReal.ofReal p)
          volume := eLpNorm_sum_le h1p
    _ ≤ ∑ e, ∑ f, eLpNorm (𝓕⁻ (fun ξ => matEntry Q a b e f ξ * g e f ξ)) (ENNReal.ofReal p)
          volume := Finset.sum_le_sum fun e _ => eLpNorm_sum_le h1p
    _ ≤ ∑ e, ∑ f, ENNReal.ofReal (M a b e f) * eLpNorm (𝓕⁻ (g e f)) (ENNReal.ofReal p) volume :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
          mikhlin_fourierInv_Lp hm (hApos a b e f) (hA a b e f) hp (hgint e f)
    _ ≤ ∑ e, ∑ f, ENNReal.ofReal (∑ a, ∑ b, ∑ e, ∑ f, M a b e f)
          * eLpNorm (matInvOp P u e f) (ENNReal.ofReal p) volume := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
        rw [hP e f]
        gcongr
        have h4 := Finset.single_le_sum (f := fun f' => M a b e f') (fun f' _ => hM0 a b e f')
          (Finset.mem_univ f)
        have h3 := Finset.single_le_sum (f := fun e' => ∑ f', M a b e' f')
          (fun e' _ => Finset.sum_nonneg fun f' _ => hM0 a b e' f') (Finset.mem_univ e)
        have h2 := Finset.single_le_sum (f := fun b' => ∑ e', ∑ f', M a b' e' f')
          (fun b' _ => Finset.sum_nonneg fun e' _ => Finset.sum_nonneg fun f' _ => hM0 a b' e' f')
          (Finset.mem_univ b)
        have h1 := Finset.single_le_sum (f := fun a' => ∑ b', ∑ e', ∑ f', M a' b' e' f')
          (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun e' _ =>
            Finset.sum_nonneg fun f' _ => hM0 a' b' e' f') (Finset.mem_univ a)
        linarith
    _ = ENNReal.ofReal (∑ a, ∑ b, ∑ e, ∑ f, M a b e f)
          * ∑ e, ∑ f, eLpNorm (matInvOp P u e f) (ENNReal.ofReal p) volume := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]

omit [NeZero m] in
/-- Fourier densities of a Schwartz array are integrable entrywise. -/
lemma integrable_fourier_array (u : Fin m → Fin m → 𝓢(E, ℂ)) (c d : Fin m) :
    Integrable (𝓕 (⇑(u c d))) volume := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 (u c d)).integrable

/-- **Minkowski projected Ricci bound** (Proposition 22, Step 2): for `m ≠ 2`
and `1 < p < ∞` there is `C` such that for every `m × m` matrix `u` of Schwartz fields and all
`a, b`, `‖(q_b(D̂) R_{D̂} u)_{ab}‖_p ≤ C Σ_{e,f} ‖(P_b(D̂) u)_{ef}‖_p`. The proof never divides by
`q_b`: `q_b(ξ̂) R_ξ̂ = Q_L(ξ̂) P_b(ξ̂)` entrywise (`matEntry_qR_eq`), each entry of `Q_L(ξ̂)` is a
Mikhlin symbol (`mikhlinSymbol_QL_entry`), and Mikhlin's theorem applies to the non-Schwartz inputs
`(P_b(D̂)u)_{ef} = 𝓕⁻¹ g_{ef}`, `g_{ef} ∈ L¹` (`mikhlin_fourierInv_Lp`). -/
theorem projected_ricci_operator_Lp (hm2 : (m : ℝ) ≠ 2) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → 𝓢(E, ℂ)) (a b : Fin m),
      eLpNorm (matSymbolOp qRL u a b) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C * ∑ e, ∑ f, eLpNorm (matSymbolOp PopL u e f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := matInvOp_le_of_factor (m := m) (matEntry_qR_eq hm2)
    mikhlinSymbol_QL_entry exists_bound_Pop_entry measurable_matEntry_Pop hp
  exact ⟨C, hC, fun u a b => h _ (integrable_fourier_array u) a b⟩

end ProjectedRicciOperator

/-! ### Lemma 18, vanishing-factor gain -/

section VanishingGain

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Derivatives of a dilation: `‖D^i (G(c ·))(u)‖ ≤ c^i ‖D^i G(c u)‖` for `c ≥ 0`. -/
lemma norm_iteratedFDeriv_comp_smul_le' {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {c : ℝ} (hc : 0 ≤ c)
    (i : ℕ) (u : E) :
    ‖iteratedFDeriv ℝ i (fun u : E => G (c • u)) u‖ ≤ c ^ i * ‖iteratedFDeriv ℝ i G (c • u)‖ := by
  set L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E with hL
  have hcomp : (fun u : E => G (c • u)) = G ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right hG u (by exact_mod_cast le_top)]
  have hLn : ‖L‖ ≤ c := by
    rw [hL, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le
  calc ‖(iteratedFDeriv ℝ i G (L u)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ i G (L u)‖ * ∏ _j : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i G (L u)‖ * c ^ i := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
    _ = c ^ i * ‖iteratedFDeriv ℝ i G (c • u)‖ := by rw [mul_comm]; rfl

/-- **Taylor bounds for a function vanishing to order `k ∈ {1, 2}`**: if `D^j G(θ₀) = 0` for
`j < k` and `‖D^j G‖ ≤ M` for `j ≤ k`, then `‖D^i G(x)‖ ≤ M ‖x − θ₀‖^{k−i}` for `i < k`. -/
lemma norm_iteratedFDeriv_le_of_vanishing {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {θ₀ : E} (hvan : ∀ j < k, iteratedFDeriv ℝ j G θ₀ = 0) {M : ℝ}
    (hM : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) {i : ℕ} (hi : i < k) (x : E) :
    ‖iteratedFDeriv ℝ i G x‖ ≤ M * ‖x - θ₀‖ ^ (k - i) := by
  have hd1 : Differentiable ℝ G := hG.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  -- the first derivative bound and, for `k = 2`, the Lipschitz bound of `DG`
  have hDG : ∀ y, ‖fderiv ℝ G y‖ ≤ M := fun y => by
    rw [← norm_iteratedFDeriv_one]; exact hM 1 (by omega) y
  have hG0 : G θ₀ = 0 := by
    have h := hvan 0 (by omega)
    have := congrArg norm h
    rwa [norm_iteratedFDeriv_zero, norm_zero, norm_eq_zero] at this
  have hmvG : ∀ y, ‖G y‖ ≤ (⨆ _ : Unit, M) * ‖y - θ₀‖ := fun y => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G) (s := segment ℝ θ₀ y)
      (fun z _ => hd1 z) (fun z _ => hDG z) (convex_segment _ _) (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
    rw [hG0, sub_zero] at this
    simpa using this
  rcases hk with rfl | rfl
  · have hi0 : i = 0 := by omega
    subst hi0
    rw [norm_iteratedFDeriv_zero, pow_one]
    simpa using hmvG x
  · -- `k = 2`: `‖DG(y)‖ ≤ M ‖y − θ₀‖`
    have hD20 : fderiv ℝ G θ₀ = 0 := by
      have h := hvan 1 (by omega)
      have := congrArg norm h
      rwa [norm_iteratedFDeriv_one, norm_zero, norm_eq_zero] at this
    have hD2 : ∀ y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ M := fun y => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hM 2 le_rfl y
    have hlipD : ∀ y, ‖fderiv ℝ G y‖ ≤ M * ‖y - θ₀‖ := fun y => by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ G) (s := segment ℝ θ₀ y)
        (fun z _ => hdd z) (fun z _ => hD2 z) (convex_segment _ _) (left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)
      rwa [hD20, sub_zero] at this
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]
      have hb : ∀ z ∈ segment ℝ θ₀ x, ‖fderiv ℝ G z‖ ≤ M * ‖x - θ₀‖ := fun z hz => by
        refine (hlipD z).trans ?_
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by omega) x)
        gcongr
        rw [segment_eq_image'] at hz
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G) (s := segment ℝ θ₀ x)
        (fun z _ => hd1 z) hb (convex_segment _ _) (left_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _)
      rw [hG0, sub_zero] at this
      calc ‖G x‖ ≤ M * ‖x - θ₀‖ * ‖x - θ₀‖ := this
        _ = M * ‖x - θ₀‖ ^ (2 - 0) := by ring
    · rw [norm_iteratedFDeriv_one, show 2 - 1 = 1 from rfl, pow_one]
      exact hlipD x

/-- The constant of the vanishing gain. -/
def vanConst (m : ℕ) : ℝ := 2 ^ (m + 2) * (2 * capR) ^ 2

lemma vanConst_pos : 0 < vanConst m := by
  have := capR_pos; unfold vanConst; positivity

/-- **The rescaled profile of `g χ`**: if `G` vanishes to order `k ∈ {1, 2}` at a point `θ₀` with
`‖θ₀‖ ≤ capR δ`, then `ρ̃(u) = δ^{-k} G(δ u) ρ(u)` is a cap profile with bound `C M B`. -/
theorem capProfile_vanishing {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) {G : E → ℂ}
    (hG : ContDiff ℝ ∞ G) {k : ℕ} (hk : k = 1 ∨ k = 2) {θ₀ : E}
    (hvan : ∀ j < k, iteratedFDeriv ℝ j G θ₀ = 0) {M : ℝ}
    (hM : ∀ j ≤ m + 2 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ₀ : ‖θ₀‖ ≤ capR * δ) :
    CapProfile (fun u => ((δ ^ k)⁻¹ : ℂ) * (G (δ • u) * ρ u)) (vanConst m * M * B) where
  smooth := contDiff_const.mul ((hG.comp (contDiff_const_smul δ)).mul hρ.smooth)
  support u hu := by
    refine hρ.support fun h0 => hu ?_
    simp only [h0, mul_zero]
  bound n hn u := by
    have hB := hρ.nonneg
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
    have hk2 : k ≤ 2 := by omega
    have hGδ : ContDiff ℝ ∞ (fun u : E => G (δ • u)) := hG.comp (contDiff_const_smul δ)
    have e1 : iteratedFDeriv ℝ n (fun u => ((δ ^ k)⁻¹ : ℂ) * (G (δ • u) * ρ u)) u
        = ((δ ^ k)⁻¹ : ℂ) • iteratedFDeriv ℝ n (fun u => G (δ • u) * ρ u) u := by
      have := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := ((δ ^ k)⁻¹ : ℂ))
        (f := fun u => G (δ • u) * ρ u) (x := u) (i := n)
        ((hGδ.mul hρ.smooth).contDiffAt.of_le (by exact_mod_cast le_top))
      simpa only [smul_eq_mul] using this
    rw [e1, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    by_cases hu : ‖u‖ ≤ capR
    · have hL := norm_iteratedFDeriv_mul_le hGδ hρ.smooth u (n := n) (by exact_mod_cast le_top)
      have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i
          (fun u : E => G (δ • u)) u‖ * ‖iteratedFDeriv ℝ (n - i) ρ u‖
          ≤ (n.choose i : ℝ) * ((2 * capR) ^ 2 * M * δ ^ k) * B := by
        intro i hi
        have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hi
        have hρb := hρ.bound (n - i) ((Nat.sub_le n i).trans hn) u
        have hGb : ‖iteratedFDeriv ℝ i (fun u : E => G (δ • u)) u‖ ≤ (2 * capR) ^ 2 * M * δ ^ k := by
          refine (norm_iteratedFDeriv_comp_smul_le' hG hδ0.le i u).trans ?_
          have hRc : 1 ≤ 2 * capR := by have := capR_pos; norm_num [capR]
          by_cases hik : k ≤ i
          · have h1 := hM i (by omega) (δ • u)
            calc δ ^ i * ‖iteratedFDeriv ℝ i G (δ • u)‖ ≤ δ ^ k * M :=
                  mul_le_mul (pow_le_pow_of_le_one hδ0.le hδ1 hik) h1 (norm_nonneg _)
                    (pow_nonneg hδ0.le _)
              _ ≤ (2 * capR) ^ 2 * M * δ ^ k := by
                  rw [mul_comm (δ ^ k) M]
                  have : 1 ≤ (2 * capR) ^ 2 := one_le_pow₀ hRc
                  have : 0 ≤ M * δ ^ k := by positivity
                  nlinarith
          · have hlt : i < k := not_le.1 hik
            have h1 := norm_iteratedFDeriv_le_of_vanishing hG hk hvan
              (fun j hj x => hM j (by omega) x) hlt (δ • u)
            have hdist : ‖δ • u - θ₀‖ ≤ 2 * capR * δ := by
              calc ‖δ • u - θ₀‖ ≤ ‖δ • u‖ + ‖θ₀‖ := norm_sub_le _ _
                _ ≤ δ * capR + capR * δ := by
                    rw [norm_smul, Real.norm_of_nonneg hδ0.le]; gcongr
                _ = 2 * capR * δ := by ring
            calc δ ^ i * ‖iteratedFDeriv ℝ i G (δ • u)‖
                ≤ δ ^ i * (M * (2 * capR * δ) ^ (k - i)) :=
                  mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hdist _) hM0)) (pow_nonneg hδ0.le _)
              _ = (2 * capR) ^ (k - i) * M * (δ ^ i * δ ^ (k - i)) := by rw [mul_pow]; ring
              _ = (2 * capR) ^ (k - i) * M * δ ^ k := by
                  rw [← pow_add, Nat.add_sub_cancel' hlt.le]
              _ ≤ (2 * capR) ^ 2 * M * δ ^ k := by
                  gcongr
                  omega
        gcongr
      have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((2 * capR) ^ 2 * M * δ ^ k) * B
          = 2 ^ n * ((2 * capR) ^ 2 * M * δ ^ k) * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
      have hδk : 0 < δ ^ k := pow_pos hδ0 k
      have hmain : ‖iteratedFDeriv ℝ n (fun u => G (δ • u) * ρ u) u‖
          ≤ 2 ^ n * ((2 * capR) ^ 2 * M * δ ^ k) * B :=
        hL.trans ((Finset.sum_le_sum hterm).trans hsum.le)
      have h2n : (2 : ℝ) ^ n ≤ 2 ^ (m + 2) := pow_le_pow_right₀ (by norm_num) hn
      have hfin : (δ ^ k)⁻¹ * (2 ^ n * ((2 * capR) ^ 2 * M * δ ^ k) * B)
          = (2 : ℝ) ^ n * ((2 * capR) ^ 2 * M * B) := by field_simp
      have hvc : vanConst m * M * B = (2 : ℝ) ^ (m + 2) * ((2 * capR) ^ 2 * M * B) := by
        rw [vanConst]; ring
      rw [hvc]
      refine (mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hδk.le)).trans ?_
      rw [hfin]
      exact mul_le_mul_of_nonneg_right h2n (by positivity)
    · -- outside `B̄(0, capR)` the product vanishes near `u`
      have hopen : IsOpen {v : E | capR < ‖v‖} := isOpen_lt continuous_const continuous_norm
      have hev : (fun u => G (δ • u) * ρ u) =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds (not_le.1 hu)] with v hv
        have : ρ v = 0 := by
          by_contra h0
          have := hρ.support h0
          rw [mem_closedBall, dist_zero_right] at this
          exact absurd hv (not_lt.2 this)
        rw [this, mul_zero]
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ n (fun _ : E => (0 : ℂ)) u‖ = 0 := by
        by_cases hn0 : n = 0
        · subst hn0; rw [norm_iteratedFDeriv_zero, norm_zero]
        · rw [iteratedFDeriv_const_of_ne hn0, Pi.zero_apply, norm_zero]
      rw [h0, mul_zero]
      have := vanConst_pos (m := m)
      positivity

/-- **Lemma 18, vanishing-factor gain**: if `g`, written in the gnomonic chart about `ν` as `G`
(`g(ξ̂) = G(θ_ν(ξ))`), is smooth with `‖D^j G‖ ≤ M` for `j ≤ m + 2 + k` and vanishes to order
`k ∈ {1, 2}` at a point `θ₀` with `‖θ₀‖ ≤ capR δ` (a point within the cap), then
`‖(g χ)(D̂) f‖_p ≤ C(m, p) C' M B δ^k ‖f‖_p`, uniformly in `δ ∈ (0, 1]` and in the centre. -/
theorem lemma18_vanishing_cap_gain (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : E}
    (hν : ‖ν‖ = 1) {ρ : E → ℂ} {B : ℝ} (hB : 0 < B) (hρ : CapProfile ρ B) {G : E → ℂ}
    (hG : ContDiff ℝ ∞ G) {k : ℕ} (hk : k = 1 ∨ k = 2) {θ₀ : E}
    (hvan : ∀ j < k, iteratedFDeriv ℝ j G θ₀ = 0) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ j ≤ m + 2 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) (hθ₀ : ‖θ₀‖ ≤ capR * δ)
    {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ) f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (lemma18Const hm p * (vanConst m * M * B) * δ ^ k)
        * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  have hρ' := capProfile_vanishing hρ hG hk hvan hM hδ0 hδ1 hθ₀
  set ρ' : E → ℂ := fun u => ((δ ^ k)⁻¹ : ℂ) * (G (δ • u) * ρ u) with hρ'def
  have hsym : (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ)
      = fun ξ => ((δ ^ k : ℝ) : ℂ) * capSym δ ν ρ' ξ := by
    funext ξ
    simp only [capSym, hρ'def]
    split_ifs
    · rw [smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
      have hδk : ((δ : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hδ0.ne')
      push_cast
      field_simp
    · simp
  have hpos : 0 < vanConst m * M * B := by have := vanConst_pos (m := m); positivity
  have h18 := lemma18_uniform_cap_multiplier hm hδ0 hν hpos hρ' hp f
  rw [hsym, symbolOp_const_mul, show (fun x => ((δ ^ k : ℝ) : ℂ) * symbolOp (capSym δ ν ρ') (⇑f) x)
    = ((δ ^ k : ℝ) : ℂ) • symbolOp (capSym δ ν ρ') (⇑f) from rfl, eLpNorm_const_smul]
  have hc : ‖((δ ^ k : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (δ ^ k) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc]
  calc ENNReal.ofReal (δ ^ k) * eLpNorm (symbolOp (capSym δ ν ρ') f) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (δ ^ k) * (ENNReal.ofReal (lemma18Const hm p * (vanConst m * M * B))
          * eLpNorm (⇑f) (ENNReal.ofReal p) volume) := by gcongr
    _ = ENNReal.ofReal (lemma18Const hm p * (vanConst m * M * B) * δ ^ k)
          * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
        have hL : 0 ≤ lemma18Const hm p * (vanConst m * M * B) := by
          have := mikhlinConst_pos (m := m) hp; have := capMikhlin_pos hm
          unfold lemma18Const; positivity
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (δ ^ k)]

end VanishingGain

/-! ### The explicit `δ`-cap partition of unity and `(M13)` on it -/

section CapPartitionM13

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The (complex) chart profile of the explicit partition function `χ_ν` (`CapPartition`). -/
def capProf (δ : ℝ) (s : Finset E) (ν u : E) : ℂ := (capProfR δ s ν u : ℂ)

/-- The cap symbol with profile `capProf` is exactly the partition function `χ_ν`. -/
lemma capSym_capProf {ν : E} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (s : Finset E) (ξ : E) : capSym δ ν (capProf δ s ν) ξ = (capPart δ s ν ξ : ℂ) := by
  unfold capSym capProf
  split_ifs with h
  · rw [capChart, capProfR_chart hν hδ0 s h]
  · rw [capPart_eq_zero_of_inner_nonpos hν hδ0 hδ1 s (not_lt.1 h), Complex.ofReal_zero]

lemma capProfile_capProf {δ : ℝ} {s : Finset E} {ν : E} {Bp : ℝ}
    (hsm : ContDiff ℝ ∞ (capProfR δ s ν)) (hsupp : ∀ u, capProfR δ s ν u ≠ 0 → ‖u‖ ≤ 3)
    (hbd : ∀ k ≤ m + 2, ∀ u, ‖iteratedFDeriv ℝ k (capProfR δ s ν) u‖ ≤ Bp) :
    CapProfile (capProf δ s ν) Bp where
  smooth := Complex.ofRealCLM.contDiff.comp hsm
  support u hu := by
    rw [mem_closedBall, dist_zero_right]
    have h3 := hsupp u fun h => hu (by simp [capProf, h])
    exact h3.trans (by norm_num [capR])
  bound k hk u := by
    rw [show capProf δ s ν = Complex.ofRealLI ∘ capProfR δ s ν from rfl,
      LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI hsm.contDiffAt
        (by exact_mod_cast le_top)]
    exact hbd k hk u

lemma rpow_neg_dim_eq {δ : ℝ} (hδ : 0 < δ) (hm : 1 ≤ m) :
    δ ^ (-((m : ℝ) - 1)) = (δ ^ (m - 1))⁻¹ := by
  rw [Real.rpow_neg hδ.le, show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hm, Nat.cast_one], Real.rpow_natCast]

/-- **Explicit `δ`-cap partition of unity on `S^{m-1}`**: for every `δ ∈ (0, 1/4]` there is a
maximal `δ`-separated net `s` of unit centres with `#s ≤ C_m δ^{-(m-1)}`, whose degree-zero
symbols `χ_ν = capSym δ ν (capProf δ s ν)` are uniform cap profiles (`CapProfile`, constant
independent of `δ`, `s`, `ν`), sum to `1` on `ξ ≠ 0`, take values in `[0, 1]`, are supported in
the `2δ`-cap about `ν`, overlap at most `5^m` times, and satisfy `Σ_ν |χ_ν|² ≤ 1`. -/
theorem exists_delta_cap_partition (hm : 1 ≤ m) :
    ∃ Cn Bp : ℝ, 0 < Cn ∧ 0 < Bp ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∃ s : Finset E,
        (∀ ν ∈ s, ‖ν‖ = 1) ∧ (∀ ν ∈ s, ∀ ν' ∈ s, ν ≠ ν' → δ ≤ ‖ν - ν'‖) ∧
        (∀ x : E, ‖x‖ = 1 → ∃ ν ∈ s, ‖x - ν‖ < δ) ∧
        (s.card : ℝ) ≤ Cn * δ ^ (-((m : ℝ) - 1)) ∧
        (∀ ν : E, ‖ν‖ = 1 → CapProfile (capProf δ s ν) Bp) ∧
        (∀ ξ : E, ξ ≠ 0 → ∑ ν ∈ s, capSym δ ν (capProf δ s ν) ξ = 1) ∧
        (∀ ν ∈ s, ∀ ξ : E, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ capSym δ ν (capProf δ s ν) ξ = r) ∧
        (∀ ν ∈ s, ∀ ξ : E, capSym δ ν (capProf δ s ν) ξ ≠ 0 → ‖‖ξ‖⁻¹ • ξ - ν‖ < 2 * δ) ∧
        (∀ ξ : E, (s.filter fun ν => capSym δ ν (capProf δ s ν) ξ ≠ 0).card ≤ 5 ^ m) ∧
        (∀ ξ : E, ∑ ν ∈ s, ‖capSym δ ν (capProf δ s ν) ξ‖ ^ 2 ≤ 1) := by
  obtain ⟨Bp, hBp, hbounds⟩ := capProfR_bounds (m := m) (m + 2)
  refine ⟨2 * m * 3 ^ (m - 1), Bp, by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity, hBp, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨s, hs, hcov⟩ := exists_maximal_capNet hm hδ0 (by linarith)
  have hval : ∀ ν ∈ s, ∀ ξ : E, capSym δ ν (capProf δ s ν) ξ = (capPart δ s ν ξ : ℂ) :=
    fun ν hν ξ => capSym_capProf (hs.1 ν hν) hδ0 hδ1 s ξ
  have hzero : ∀ ν ∈ s, capPart δ s ν 0 = 0 := fun ν hν =>
    capPart_eq_zero_of_inner_nonpos (hs.1 ν hν) hδ0 hδ1 s (by simp)
  have hle1 : ∀ ν ∈ s, ∀ ξ : E, capPart δ s ν ξ ≤ 1 := fun ν hν ξ => by
    by_cases hξ : ξ = 0
    · rw [hξ, hzero ν hν]; norm_num
    · exact capPart_le_one hδ0 hcov hξ
  have hloc : ∀ ν ∈ s, ∀ ξ : E, capPart δ s ν ξ ≠ 0 → ‖dirN ξ - ν‖ < 2 * δ := by
    intro ν _ ξ h
    have hb : capBumpR δ ν ξ ≠ 0 := fun hb => h (by rw [capPart, hb, zero_div])
    have h3 := norm_sq_lt_of_capBumpR_ne_zero hδ0 hb
    nlinarith [norm_nonneg (dirN ξ - ν)]
  refine ⟨s, hs.1, hs.2, hcov, ?_, fun ν hν => ?_, fun ξ hξ => ?_, fun ν hν ξ => ?_, fun ν hν ξ h => ?_,
    fun ξ => ?_, fun ξ => ?_⟩
  · -- cardinality
    have h := hs.card_mul_pow_le hm hδ0 (by linarith)
    have hpos : 0 < δ ^ (m - 1) := by positivity
    rw [rpow_neg_dim_eq hδ0 hm, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact h
  · -- uniform profiles
    obtain ⟨hsm, hsupp, hbd⟩ := hbounds hδ0 hδ1 hs hcov hν
    exact capProfile_capProf hsm hsupp hbd
  · -- partition of unity
    rw [Finset.sum_congr rfl fun ν hν => hval ν hν ξ, ← Complex.ofReal_sum,
      sum_capPart hδ0 hcov hξ, Complex.ofReal_one]
  · exact ⟨capPart δ s ν ξ, capPart_nonneg δ s ν ξ, hle1 ν hν ξ, hval ν hν ξ⟩
  · rw [hval ν hν ξ] at h
    exact hloc ν hν ξ (fun h0 => h (by rw [h0, Complex.ofReal_zero]))
  · -- bounded overlap
    refine (Finset.card_le_card fun ν hν => ?_).trans (hs.card_filter_le hδ0 (dirN ξ))
    rw [Finset.mem_filter] at hν ⊢
    refine ⟨hν.1, (hloc ν hν.1 ξ fun h0 => hν.2 ?_).le⟩
    rw [hval ν hν.1 ξ, h0, Complex.ofReal_zero]
  · -- square function bound
    by_cases hξ : ξ = 0
    · refine le_of_eq_of_le (Finset.sum_eq_zero fun ν hν => ?_) zero_le_one
      rw [hval ν hν, hξ, hzero ν hν, Complex.ofReal_zero, norm_zero]
      norm_num
    calc ∑ ν ∈ s, ‖capSym δ ν (capProf δ s ν) ξ‖ ^ 2
        ≤ ∑ ν ∈ s, capPart δ s ν ξ := Finset.sum_le_sum fun ν hν => by
          rw [hval ν hν, Complex.norm_real, Real.norm_of_nonneg (capPart_nonneg δ s ν ξ)]
          nlinarith [capPart_nonneg δ s ν ξ, hle1 ν hν ξ]
      _ = 1 := sum_capPart hδ0 hcov hξ

/-- **Proposition 19 `(M13)` on the explicit `δ`-cap partition**: for `q ≥ 3` there is `C`,
independent of `δ ∈ (0, 1/4]`, such that the explicit partition of unity `χ_ν` of
`exists_delta_cap_partition` satisfies
`Σ_ν ‖χ_ν(D) u‖₃³ ≤ C δ^{-(m-1)/(q-2)} ‖u‖₃³` for every Schwartz `u` (each term finite).
The same net retains its separation, count, uniform profile bound and angular localization
for the enlarged and reflected caps in the diagonal argument. -/
theorem prop19_homogeneous_M13_cap_partition (hm : 1 ≤ m) {q : ℝ} (hq : 3 ≤ q) :
    ∃ Cn Bp C : ℝ, 0 < Cn ∧ 0 < Bp ∧ 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ s : Finset E,
      IsCapNet δ s ∧ (∀ x : E, ‖x‖ = 1 → ∃ ν ∈ s, ‖x - ν‖ < δ) ∧
      (s.card : ℝ) ≤ Cn * δ ^ (-((m : ℝ) - 1)) ∧
      (∀ ν ∈ s, CapProfile (capProf δ s ν) Bp) ∧
      (∀ ν ∈ s, ∀ ξ : E, capSym δ ν (capProf δ s ν) ξ ≠ 0 → ‖dirN ξ - ν‖ < 2 * δ) ∧
      (∀ ξ : E, ξ ≠ 0 → ∑ ν ∈ s, capSym δ ν (capProf δ s ν) ξ = 1) ∧
      ∀ u : 𝓢(E, ℂ),
        (∀ ν ∈ s, eLpNorm (symbolOp (capSym δ ν (capProf δ s ν)) u) 3 volume ≠ ⊤) ∧
        ∑ ν ∈ s, (eLpNorm (symbolOp (capSym δ ν (capProf δ s ν)) u) 3 volume).toReal ^ 3
          ≤ C * δ ^ (-((m : ℝ) - 1) / (q - 2)) * (eLpNorm (⇑u) 3 volume).toReal ^ 3 := by
  obtain ⟨Cn, Bp, hCn, hBp, hpart⟩ := exists_delta_cap_partition hm
  have hCq : 0 ≤ capLqConst hm q * Bp := by
    have := capMikhlin_pos hm; have := truncA_pos (m := m)
    have := mikhlinConst_pos (m := m) (show 1 < q by linarith)
    unfold capLqConst; positivity
  refine ⟨Cn, Bp, Real.sqrt 1 ^ (3 * (1 - capTheta q)) * (capLqConst hm q * Bp) ^ (3 * capTheta q)
    * Cn ^ (1 / (q - 2)), hCn, hBp, by positivity, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨s, hunit, hsep, hcov, hcard, hprof, hsum, -, hloc, -, hsq⟩ := hpart δ hδ0 hδ1
  refine ⟨s, ⟨hunit, hsep⟩, hcov, hcard, fun ν hν => hprof ν (hunit ν hν), hloc, hsum, fun u => ?_⟩
  have h := prop19_homogeneous_M13 hm s.attach hδ0 (fun γ => (γ : E)) (fun γ => hunit γ γ.2)
    (fun γ => capProf δ s γ) hBp (fun γ => hprof γ (hunit γ γ.2)) hq one_pos
    (fun ξ => by
      rw [Finset.sum_attach s (fun ν => ‖capSym δ ν (capProf δ s ν) ξ‖ ^ 2)]
      exact hsq ξ) hCn.le (by rw [Finset.card_attach]; exact hcard) u
  refine ⟨fun ν hν => h.1 ⟨ν, hν⟩, ?_⟩
  have h2 := h.2
  rw [Finset.sum_attach s (fun ν =>
    (eLpNorm (symbolOp (capSym δ ν (capProf δ s ν)) u) 3 volume).toReal ^ 3)] at h2
  exact h2.trans_eq (by ring)

end CapPartitionM13

end VacuumTransport
