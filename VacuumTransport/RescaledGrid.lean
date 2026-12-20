module

public import VacuumTransport.RescaledEstimates

/-!
# Applying the rescaled estimates on the cubic grid

The determinant stays uniformly away from zero on a compact set for the
entire convergent family. The same compact set supplies the fixed background
jet bounds. No smallness assumption on the pointwise metric derivatives is
needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Finset
open scoped ContDiff

namespace VacuumTransport.Microlocal.VacuumSequence
open Rescaling (Point Control CutBounds)
open CubicGrid

variable {m : ℕ}

local notation "E" => Rm m

lemma norm_ev_one (a : Fin m) : ‖ev a‖ = 1 := by simp [ev]

lemma D_le (f : E → ℝ) (a : Fin m) (x : E) :
    |D a f x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one, D, ← Real.norm_eq_abs]
  simpa [norm_ev_one] using (fderiv ℝ f x).le_opNorm (ev a)

lemma DD_le {f : E → ℝ} (hf : Smooth f) (a b : Fin m) (x : E) :
    |D a (D b f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he : D a (D b f) x = fderiv ℝ (fderiv ℝ f) x (ev a) (ev b) := by
    unfold D
    rw [fderiv_clm_apply h (differentiableAt_const (ev b))]
    simp
  rw [he, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  refine ((fderiv ℝ (fderiv ℝ f) x (ev a)).le_opNorm _).trans ?_
  rw [norm_ev_one, mul_one]
  simpa [norm_ev_one] using (fderiv ℝ (fderiv ℝ f) x).le_opNorm (ev a)

/-- The same smooth test function in the coordinates of the Einstein action. -/
abbrev pull (f : E → ℝ) : Point m → ℝ := fun z => f ((coord m).symm z)

lemma pull_pdv {f : E → ℝ} (hf : Smooth f) (a : Fin m) : pdv a (pull f) = pull (D a f) := by
  funext z
  obtain ⟨x,rfl⟩ := (coord m).surjective z
  rw [pull, D_coord_symm hf]
  simp

/-- Each factor in the cubic partition satisfies the estimates used in the
product-rule bounds. -/
theorem grid_cutoff_bound (ζ : Cut m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ (N : ℕ) (k : Fin m → ℕ) (x : E),
      CutBounds ρ A (pull (piece ζ.fn ρ N k)) (coord m x) := by
  obtain ⟨A, hA, ha⟩ := piece_derivatives ζ.smooth ζ.compact 0
  obtain ⟨B, hB, hb⟩ := piece_derivatives ζ.smooth ζ.compact 1
  obtain ⟨C, hC, hc⟩ := piece_derivatives ζ.smooth ζ.compact 2
  refine ⟨A + B + C, by positivity, ?_⟩
  intro ρ hρ h1 N k x
  have hs := smooth_piece ζ.smooth ρ N k
  constructor
  · simp only [pull, ContinuousLinearEquiv.symm_apply_apply]
    have h := ha ρ hρ h1 N k x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] at h
    linarith
  · intro a
    rw [pull_pdv hs]
    simp only [pull, ContinuousLinearEquiv.symm_apply_apply]
    refine (mul_le_mul_of_nonneg_left ((D_le _ a x).trans (hb ρ hρ h1 N k x)) hρ.le).trans ?_
    rw [pow_one, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    linarith
  · intro a b
    rw [pull_pdv hs, pull_pdv (smooth_D hs b)]
    simp only [pull, ContinuousLinearEquiv.symm_apply_apply]
    refine (mul_le_mul_of_nonneg_left ((DD_le hs a b x).trans (hc ρ hρ h1 N k x))
      (sq_nonneg ρ)).trans ?_
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
    linarith

namespace Family

variable [NeZero m] (S : Family m) {K : Set (Rm m)}

/-- Compact control of the metrics and background jets, uniform in the sequence. -/
theorem grid_control (hK : IsCompact K) :
    ∃ R δ : ℝ, 0 ≤ R ∧ 0 < δ ∧ ∀ k : ℕ, ∀ x ∈ K,
      Control R δ (chart S.g) (chart S.g + S.H k) (coord m x) := by
  have hK' := (isCompact_univ (X := Idx)).prod hK
  obtain ⟨δ, hδ, hdet⟩ := hK'.exists_forall_le' S.continuous_det_b.abs.continuousOn
    (a := (0:ℝ)) (fun t _ => abs_pos.mpr (S.b t.1 t.2).det_mat_neg.ne)
  have ht : Continuous fun t : Idx × E => toArr (S.b t.1 t.2).mat :=
    continuous_pi fun i => continuous_pi fun j => S.continuous_b_elem i j
  obtain ⟨A, hA⟩ := hK'.exists_bound_of_continuousOn ht.continuousOn
  have hX : Continuous fun x => arrAbs (S.X x) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (S.smooth_X a i j).continuous.abs
  have hZ : Continuous fun x : E => ∑ a, arrAbs (ddgF (chart S.g) (coord m x) a) :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((S.reg.ddg a b i j).comp (coord m).contDiff).continuous.abs)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hZ.continuousOn
  refine ⟨|A| + |B| + |C|, δ, by positivity, hδ, fun k x hx => ?_⟩
  have hg : chart S.g + S.H k = chart (S.G k) := by rw [H, add_sub_cancel]
  rw [hg]
  have hab := le_abs_self A
  have hbb := le_abs_self B
  have hcb := le_abs_self C
  constructor
  · rw [chart_pull]
    refine (hA (k,x) ⟨Set.mem_univ _, hx⟩).trans ?_
    linarith [abs_nonneg A, abs_nonneg B, abs_nonneg C]
  · rw [chart_pull]
    exact hdet (k,x) ⟨Set.mem_univ _,hx⟩
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (by linarith [abs_nonneg A, abs_nonneg B, abs_nonneg C])
  · intro a
    refine (single_le_sum (f := fun b => arrAbs (ddgF (chart S.g) (coord m x) b))
      (fun _ _ => arrAbs_nonneg _) (mem_univ a)).trans ((le_abs_self _).trans ?_)
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (by linarith [abs_nonneg A, abs_nonneg B, abs_nonneg C])

theorem grid_small (hK : IsCompact K) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ k, 0 ≤ ε k) ∧
      ∀ k, ∀ x ∈ K, matAbs (S.H k (coord m x)) ≤ ε k := by
  let F := fun (j : Idx) (x : E) => matAbs ((S.b j x).mat - (S.g x).mat)
  have h : Continuous (Function.uncurry F) := by
    simp only [F, matAbs, Matrix.sub_apply]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact ((S.continuous_b_elem a b).sub
      ((S.smooth_g a b).continuous.comp continuous_snd)).abs
  obtain ⟨ε, he, h0, hε⟩ := sup_small hK (f := F) h (by simp [F, b_lim, matAbs])
  refine ⟨ε, he, h0, fun k x hx => ?_⟩
  simp only [H, Pi.sub_apply, chart_pull]
  exact (le_abs_self _).trans (hε k x hx)

/-- The two estimates share a single constant for all radii, all centers
and every index of the family. Both use the actual physical first derivatives. -/
theorem grid_bounds (hK : IsCompact K) (ζ : Cut m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      ∀ (N : ℕ) (i : Fin m → ℕ) (y : E),
      let x := cellCenter ρ N i + ρ • y
      let c := coord m (cellCenter ρ N i)
      let ψ := pull (piece ζ.fn ρ N i)
      x ∈ K → matAbs (S.H k (coord m x)) ≤ ρ →
      arrAbs (dgF (Rescaling.wave c ρ ψ (S.H k)) (coord m y)) ≤ A * S.weight k x ∧
      ∀ P : FI m, |Rescaling.force c ρ (chart S.g) (S.H k) ψ P (coord m y)| ≤
        A * S.weight k x ^ 2 := by
  obtain ⟨R, δ, hR, hδ, hC⟩ := S.grid_control hK
  obtain ⟨D,hD,hd⟩ := grid_cutoff_bound ζ
  obtain ⟨B,hB,hb⟩ := Rescaling.force_bound m hR hδ hD
  refine ⟨D + m*D + B, by positivity, ?_⟩
  intro k ρ hρ h1 N i y x c ψ hx hs
  have hψ : ContDiff ℝ 2 ψ :=
    ((smooth_piece ζ.smooth ρ N i).comp (coord m).symm.contDiff).of_le (by norm_num)
  have he : Rescaling.chart c ρ (coord m y) = coord m x := by
    simp only [x, c, Rescaling.chart, map_add, map_smul]
  have hc : CutBounds ρ D ψ (Rescaling.chart c ρ (coord m y)) := by
    rw [he]; exact hd ρ hρ h1 N i x
  have hh : matAbs (S.H k (Rescaling.chart c ρ (coord m y))) ≤ ρ := he.symm ▸ hs
  have hg : Control R δ (chart S.g) (chart S.g + S.H k) (Rescaling.chart c ρ (coord m y)) := by
    rw [he]; exact hC k x hx
  constructor
  · refine (Rescaling.wave_jet_bound hρ hψ (S.regH k).two hc hh).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (S.weight_pos k x).le
  · intro P
    refine (hb hρ h1 S.reg.two (S.regH k).two hψ hg hc hh P).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

end Family
end VacuumTransport.Microlocal.VacuumSequence
