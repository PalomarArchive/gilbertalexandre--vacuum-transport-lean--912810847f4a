module

public import VacuumTransport.Microlocal.GaugeFreeStress
public import VacuumTransport.HarmonicAnalysis.M7Commutator

/-!
# The two variations of the action (Section 2, `prop:M8`)

* `trace_bracket`: the bracket symbol `{P_g, a} = ∂_ξP_g·∂_x a − ∂_xP_g·∂_ξ a` against a
  kernel-valued density: `tr({𝐏, a} D) = −½ {q_g, a} j_g tr_phys(D)` on the cone and `0` off it,
  by both halves of `(M5)` (`bracketForm`, `bracketQ`).
* `two_inner_comm`: for symmetric `L` and skew `𝒜`, `2⟨L h, 𝒜 h⟩ = ⟨[L, 𝒜] h, h⟩`; this is the
  degree-one term of `(M8)` and, with `L = 𝔠`, the skew identity for the `𝔠`-term.
The analytic transport argument for the actual metric sequence is in
`VacuumSequence.M8`, `VacuumSequence.VacuumCubic` and `VacuumSequence.TheoremOne`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric
open scoped ENNReal ComplexConjugate ComplexOrder Matrix

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### The bracket symbol -/

section Bracket

variable [NeZero m]

/-- The Poisson bracket `{P_b, a}(U, W) = (∂_x a·∂_ξP_b)(ξ)(U, W) − Σ_k ∂_{ξ_k} a (d_bP_b(ξ)[∂_k g])(U, W)`
for the derivative data `ax = ∂_x a`, `aξ = ∂_ξ a`, `gx k = ∂_k g`. -/
def bracketForm (b : LorentzMetric m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) (U W : Mat m) : ℝ :=
  dP_g b ξ ax U W - ∑ k, aξ k * dMetricP_g b (gx k) ξ U W

/-- The Poisson bracket `{q_b, a} = ∂_ξq·∂_x a − ∂_xq·∂_ξ a`, with `∂_ξq·ζ = 2 b⁻¹(ξ, ζ)` and
`∂_k q = d_bq(ξ)[∂_k g] = −(∂_k g)(ξ♯, ξ♯)`. -/
def bracketQ (b : LorentzMetric m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) : ℝ :=
  2 * bdot_g b ξ ax - ∑ k, aξ k * dqMetric_g b (gx k) ξ

lemma isBilinArr_bracket (b : LorentzMetric m) (ξ ax aξ : Cov m) {gx : Fin m → Mat m}
    (hgx : ∀ k, IsSymmM (gx k)) : IsBilinArr (bracketForm b ξ ax aξ gx) :=
  (isBilinArr_dP b ξ ax).sub (IsBilinArr.finset_sum _ fun k =>
    (isBilinArr_dMetricP b (hgx k) ξ).const_mul (aξ k))

/-- **`tr({𝐏, a} D) = −½ {q, a} j_b tr(S_T D)` on the cone, `0` off it.** -/
theorem trace_bracket (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (ax aξ : Cov m) {gx : Fin m → Mat m} (hgx : ∀ k, IsSymmM (gx k)) {T : Cov m}
    (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ} (hD : D.IsHermitian)
    (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : coefMat (Pform_g b ξ) * D = 0) :
    (coefMat (bracketForm b ξ ax aξ gx) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * bracketQ b ξ ax aξ gx * b.jb : ℝ) : ℂ) * (coefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    refine trace_coefMat_eq b ξ hD hsym hP (isBilinArr_bracket b ξ ax aξ hgx)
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
  · have := trace_coefMat_eq b ξ hD hsym hP (isBilinArr_bracket b ξ ax aξ hgx)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        simp [bracketForm, dP_g_gauge b ξ ax v hW hPW, dMetricP_g_gauge b (hgx _) ξ v hW hPW]
    rw [this, Complex.ofReal_zero, zero_mul]

end Bracket

/-! ### Degree one and the skew identity -/

/-- **`2⟨L h, 𝒜 h⟩ = ⟨[L, 𝒜] h, h⟩`** for symmetric `L` and skew `𝒜` on a real inner product space:
the degree-one term `S''_g[h, 𝒜h]` of `(M8)`, and, with `L = 𝔠`, the identity
`2 ∫ 𝔠 ∂h · 𝒜∂h = ∫ ∂h · [𝔠, 𝒜] ∂h`. -/
theorem two_inner_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L A : V →ₗ[ℝ] V) (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y))
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) (h : V) :
    2 * inner ℝ (L h) (A h) = inner ℝ ((L ∘ₗ A - A ∘ₗ L) h) h := by
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_sub_left, hL (A h) h,
    hA (L h) h, real_inner_comm (L h) (A h)]
  ring

end VacuumTransport.Microlocal
end
