module

public import VacuumTransport.VacuumSequence.Row

/-!
# The symmetric-tensor L² defect equation

For smooth angular probes the true divergence equation applies. Uniform
approximation on the sphere then gives the result for every continuous
angular probe. All coefficients are evaluated at the actual vacuum metrics.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable [NeZero m]

lemma angular_approx {σ : Rm m → ℝ} (hσ : Continuous σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : Rm m → ℂ, Smooth τ ∧
      ‖fmult (homExt fun x => (σ x : ℂ)) - fmult (homExt τ)‖ ≤ δ := by
  let θ : ContDiffBump (0 : Rm m) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨τ,hτ,_,h⟩ := exists_smooth_approx (θ.continuous.mul hσ)
    θ.hasCompactSupport.mul_right hδ
  refine ⟨_,smooth_C hτ, (norm_fmult_homExt_sub_le (continuous_ofReal_comp hσ)
    (continuous_ofReal_comp hτ.continuous)).trans (supS_le hδ.le ?_)⟩
  intro x hx
  have hm : x ∈ closedBall (0 : Rm m) θ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, hx]
  simpa only [Pi.mul_apply, θ.one_of_mem_closedBall hm, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using h x

lemma pair_smooth_dense {u v : Fin m → ℕ → L2 m}
    (hu : ∀ a, ∃ C, ∀ k, ‖u a k‖ ≤ C) (hv : ∀ a, ∃ C, ∀ k, ‖v a k‖ ≤ C)
    (h : ∀ τ : Rm m → ℂ, Smooth τ → Tendsto
      (fun k => ∑ a, inner ℂ (u a k) (fmult (homExt τ) (v a k))) atTop (𝓝 0))
    {σ : Rm m → ℝ} (hσ : Continuous σ) :
    Tendsto (fun k => ∑ a, inner ℂ (u a k)
      (fmult (homExt fun x => (σ x : ℂ)) (v a k))) atTop (𝓝 0) := by
  choose A hA using hu
  choose B hB using hv
  have ha : ∀ a, 0 ≤ A a := fun a => (norm_nonneg _).trans (hA a 0)
  have hb : ∀ a, 0 ≤ B a := fun a => (norm_nonneg _).trans (hB a 0)
  let M := ∑ a, A a * B a
  have hm : 0 ≤ M := sum_nonneg fun a _ => mul_nonneg (ha a) (hb a)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨τ,hτ,he⟩ := angular_approx hσ hδ
  let L := fmult (homExt fun x => (σ x : ℂ)) - fmult (homExt τ)
  have hL : ∀ k, ‖∑ a, inner ℂ (u a k) (L (v a k))‖ ≤ ε / 2 := fun k => by
    calc
      _ ≤ ∑ a, A a * B a * δ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
        rw [mul_assoc, mul_comm (B a)]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (hA a k)
          ((L.le_opNorm _).trans (mul_le_mul he (hB a k) (norm_nonneg _) hδ.le))
          (norm_nonneg _) (ha a))
      _ = M * δ := (sum_mul _ _ _).symm
      _ ≤ (M + 1) * δ := by gcongr; linarith
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity : M + 1 ≠ 0)
  filter_upwards [Metric.tendsto_nhds.mp (h τ hτ) (ε / 2) (by positivity)] with k hk
  rw [dist_zero_right] at hk ⊢
  have h1 := hL k
  simp only [L, sub_apply, inner_sub_right, sum_sub_distrib] at h1
  have ht := (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h1 hk)
  rwa [sub_add_cancel, add_halves] at ht

namespace Family

variable (S : Family m)

lemma smooth_pair {σ : Rm m → ℂ} (hσ : Smooth σ) (χ ψ : Cut m) (P Q : FI m) :
    Tendsto (fun k => ∑ a, inner ℂ (S.row χ ψ P a k).L (fmult (homExt σ)
      ((dS (S.h χ k Q) a).toLp 2))) atTop (𝓝 0) := by
  have h1 := S.full_pair hσ χ (ψ.mul χ.smooth) P Q
  have h2 : ∀ a, Tendsto (fun k => inner ℂ
      ((S.row χ ψ P a k).L - (S.full (ψ.mul χ.smooth) P k a).L)
      (fmult (homExt σ) ((dS (S.h χ k Q) a).toLp 2))) atTop (𝓝 0) := by
    intro a
    obtain ⟨C,hC⟩ := S.dh_bdd χ Q a
    have ht := (S.row_error_L2 χ ψ P a).mul_const (‖fmult (homExt σ)‖ * C)
    rw [zero_mul] at ht
    refine squeeze_zero_norm (fun k => ?_) ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((fmult (homExt σ)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))) (norm_nonneg _))
  have ht := (tendsto_finsetSum (s := univ) fun a _ => h2 a).add h1
  simp only [inner_sub_left, sum_sub_distrib, sub_add_cancel, sum_const_zero, add_zero] at ht
  exact ht

/-- Actual L² (M6), tested against arbitrary smooth compact spatial functions and
arbitrary continuous angular probes. There is no sign or size restriction on the probes. -/
theorem m6 (χ ψ : Cut m) {σ : Rm m → ℝ} (hσ : Continuous σ) (P Q' : FI m) :
    Tendsto (fun k => ∑ Q, ∑ a, ∑ b,
      sf ((dS (S.h χ k Q) b).toLp 2) ((dS (S.h χ k Q') a).toLp 2)
        (fun x => ((ψ x * symCoefB (S.G k x) a b P Q : ℝ) : ℂ)) (fun w => (σ w : ℂ)))
      atTop (𝓝 0) := by
  have ht := pair_smooth_dense (m := m) (u := fun a k => (S.row χ ψ P a k).L)
    (v := fun a k => ((dS (S.h χ k Q') a).toLp 2 (volume : Measure (Rm m)) : L2 m))
    (fun a => (S.bound_row ψ.compact χ ψ P a).L2 (f := S.row χ ψ P a)
      ψ.compact (S.row_zero χ ψ P a))
    (S.dh_bdd χ Q') (fun τ hτ => S.smooth_pair (σ := τ) hτ χ ψ P Q') hσ
  exact ht.congr fun k => S.row_pair χ ψ P Q' k _

end Family
end VacuumTransport.Microlocal.VacuumSequence
