module

public import VacuumTransport.VacuumSequence.Flux

/-!
# Localization of the flux

The row tested by the L² pairing differs from the localized difference
of full Euler–Lagrange fluxes by two terms. The first contains a
derivative of the cutoff and a metric difference. The second is a
coefficient difference times a fixed background derivative. Both
converge strongly to zero in L².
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

namespace Family

variable {S : Family m} {K : Set (Rm m)} {d : ℕ} {u : ℕ → Rm m → ℝ}

lemma Small.bound (h : S.Small K d u) : S.Bound K d u := by
  obtain ⟨δ,hδ,_,h⟩ := h
  obtain ⟨C,hC⟩ := hδ.bddAbove_range
  refine ⟨|C|, abs_nonneg _, fun k x hx => (h k x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self k)).trans (le_abs_self C))
    (pow_nonneg (S.weight_pos k x).le _)

lemma Small.L2 {f : ℕ → Cut m} (h : S.Small K 0 fun k => (f k).fn) (hK : IsCompact K)
    (hs : ∀ k, ∀ x ∉ K, f k x = 0) :
    Tendsto (fun k => ‖(f k).L‖) atTop (𝓝 0) := by
  have h0 := (h.mul h.bound).integral_zero (by decide) hK
    (fun k => (f k).smooth.continuous.mul (f k).smooth.continuous)
    (fun k x hx => by rw [hs k x hx, zero_mul])
  have ht := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at ht
  refine ht.congr fun k => ?_
  simp only [Function.comp_apply, ← sq, ← Cut.norm_sch_sq, Real.sqrt_sq (norm_nonneg _)]

lemma Bound.L2 {f : ℕ → Cut m} (h : S.Bound K 1 fun k => (f k).fn) (hK : IsCompact K)
    (hs : ∀ k, ∀ x ∉ K, f k x = 0) :
    ∃ C, ∀ k, ‖(f k).L‖ ≤ C := by
  obtain ⟨M,hM⟩ := h.sq.integral_bound (by decide) hK
    (fun k => (f k).smooth.continuous.pow 2)
    (fun k x hx => by rw [hs k x hx]; norm_num)
  refine ⟨Real.sqrt M,fun k => ?_⟩
  exact Real.le_sqrt_of_sq_le (by rw [Cut.L, Cut.norm_sch_sq]; exact hM k)

variable (S)

lemma bound_coeff (hK : IsCompact K) (a b : Fin m) (P Q : FI m) :
    S.Bound K 0 (fun k x => symCoefB (S.G k x) a b P Q) :=
  S.bound_of_joint hK (f := fun j x => symCoefB (S.b j x) a b P Q)
    (S.continuous_symCoefB a b P Q)

lemma small_coeff (hK : IsCompact K) (a b : Fin m) (P Q : FI m) :
    S.Small K 0 (fun k x => symCoefB (S.G k x) a b P Q - symCoefB (S.g x) a b P Q) := by
  obtain ⟨δ,hδ,h0,h⟩ := S.coeff_uniform hK
  exact ⟨δ,hδ,h0, fun k x hx => by simpa using h k x hx a b P Q⟩

def atom (χ ψ : Cut m) (P Q : FI m) (a b : Fin m) (k : ℕ) : Cut m :=
  (ψ.mul (smooth_symCoefB (S.smooth_G k) a b P Q)).mul
    (smooth_D (S.comp χ k Q).smooth b)

def row (χ ψ : Cut m) (P : FI m) (a : Fin m) (k : ℕ) : Cut m :=
  Cut.total fun Q : FI m => Cut.total fun b => S.atom χ ψ P Q a b k

lemma atom_apply (χ ψ : Cut m) (P Q : FI m) (a b : Fin m) (k : ℕ) (x : Rm m) :
    S.atom χ ψ P Q a b k x =
      ψ x * symCoefB (S.G k x) a b P Q * D b (S.comp χ k Q) x := rfl

lemma row_apply (χ ψ : Cut m) (P : FI m) (a : Fin m) (k : ℕ) (x : Rm m) :
    S.row χ ψ P a k x = ∑ Q : FI m, ∑ b, S.atom χ ψ P Q a b k x := rfl

lemma row_zero (χ ψ : Cut m) (P : FI m) (a : Fin m) (k : ℕ) (x : Rm m)
    (hx : x ∉ tsupport ψ.fn) : S.row χ ψ P a k x = 0 := by
  simp only [S.row_apply, S.atom_apply, Cut.zero hx, zero_mul, sum_const_zero]

lemma bound_row (hK : IsCompact K) (χ ψ : Cut m) (P : FI m) (a : Fin m) :
    S.Bound K 1 (fun k x => S.row χ ψ P a k x) := by
  simp only [S.row_apply, S.atom_apply]
  exact Bound.sum fun Q => Bound.sum fun b =>
    ((S.bound_fixed hK ψ.smooth.continuous).mul (S.bound_coeff hK a b P Q)).mul
      (S.bound_diff χ hK Q b)

lemma row_error (χ ψ : Cut m) (P : FI m) (a : Fin m) (k : ℕ) (x : Rm m) :
    S.row χ ψ P a k x - S.full (ψ.mul χ.smooth) P k a x =
      ∑ Q, ∑ b,
        (ψ x * symCoefB (S.G k x) a b P Q * S.comp (χ.diff b) k Q x +
          (symCoefB (S.G k x) a b P Q - symCoefB (S.g x) a b P Q) *
            (-(ψ x * χ x * S.X x b Q.1 Q.2))) := by
  rw [S.row_apply, S.full_apply, flux_components, flux_components]
  simp only [← sum_sub_distrib, Finset.mul_sum, ← S.Y_add_X, Pi.add_apply, Matrix.add_apply]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun b _ => ?_
  rw [S.atom_apply, S.comp_diff]
  simp only [comp, Cut.mul, Cut.diff]
  ring

lemma small_row_error (hK : IsCompact K) (χ ψ : Cut m) (P : FI m) (a : Fin m) :
    S.Small K 0 (fun k x => S.row χ ψ P a k x - S.full (ψ.mul χ.smooth) P k a x) := by
  simp only [S.row_error]
  have hb := S.bound_fixed hK ψ.smooth.continuous
  exact Small.sum fun Q => Small.sum fun b =>
    ((hb.mul (S.bound_coeff hK a b P Q)).mul_small (S.small_comp (χ.diff b) hK Q)).add
      ((S.small_coeff hK a b P Q).mul (((hb.mul (S.bound_fixed hK χ.smooth.continuous)).mul
        (S.bound_X hK b Q.1 Q.2)).neg))

lemma row_error_L2 (χ ψ : Cut m) (P : FI m) (a : Fin m) :
    Tendsto (fun k => ‖(S.row χ ψ P a k).L - (S.full (ψ.mul χ.smooth) P k a).L‖)
      atTop (𝓝 0) := by
  simp_rw [← Cut.L_sub]
  apply Small.L2 (S := S) (K := tsupport ψ.fn) _ ψ.compact
  · intro k x hx
    change S.row χ ψ P a k x - S.full (ψ.mul χ.smooth) P k a x = 0
    rw [S.row_zero χ ψ P a k x hx, S.full_apply]
    simp only [Cut.mul, Cut.zero hx, zero_mul, sub_zero]
  · exact S.small_row_error ψ.compact χ ψ P a

lemma atom_L (χ ψ : Cut m) (P Q : FI m) (a b : Fin m) (k : ℕ) :
    (S.atom χ ψ P Q a b k).L =
      mulOp (fun x => ((ψ x * symCoefB (S.G k x) a b P Q : ℝ) : ℂ))
        ((dS (S.h χ k Q) b).toLp 2) := by
  have hc : Bdd (fun x => ((ψ x * symCoefB (S.G k x) a b P Q : ℝ) : ℂ)) :=
    bdd_of_compactSupport (continuous_ofReal_comp
    (ψ.smooth.continuous.mul (smooth_symCoefB (S.smooth_G k) a b P Q).continuous))
    (hasCompactSupport_ofReal_comp ψ.compact.mul_right)
  apply Lp.ext
  filter_upwards [(S.atom χ ψ P Q a b k).sch.coeFn_toLp 2 (volume : Measure (Rm m)),
    coeFn_mulOp hc.memLp ((dS (S.h χ k Q) b).toLp 2),
    (dS (S.h χ k Q) b).coeFn_toLp 2 (volume : Measure (Rm m))] with x hx hy hz
  rw [Cut.L, hx, hy, hz, h, Cut.dS_apply, Cut.sch_apply, S.atom_apply, Complex.ofReal_mul]

lemma row_pair (χ ψ : Cut m) (P Q' : FI m) (k : ℕ) (σ : Rm m → ℂ) :
    ∑ a, inner ℂ (S.row χ ψ P a k).L (fmult (homExt σ)
      ((dS (S.h χ k Q') a).toLp 2)) =
    ∑ Q, ∑ a, ∑ b, sf ((dS (S.h χ k Q) b).toLp 2) ((dS (S.h χ k Q') a).toLp 2)
      (fun x => ((ψ x * symCoefB (S.G k x) a b P Q : ℝ) : ℂ)) σ := by
  conv_rhs => rw [Finset.sum_comm]
  simp only [row, Cut.L_total, sum_inner]
  refine sum_congr rfl fun a _ => sum_congr rfl fun Q _ => sum_congr rfl fun b _ => ?_
  have hc : Bdd (fun x => ((ψ x * symCoefB (S.G k x) a b P Q : ℝ) : ℂ)) :=
    bdd_of_compactSupport (continuous_ofReal_comp
    (ψ.smooth.continuous.mul (smooth_symCoefB (S.smooth_G k) a b P Q).continuous))
    (hasCompactSupport_ofReal_comp ψ.compact.mul_right)
  rw [S.atom_L, sf, inner_mulOp_real_swap hc]

end Family
end VacuumTransport.Microlocal.VacuumSequence
