module

public import VacuumTransport.VacuumSequence.Coefficients

/-!
# Local estimates for the coordinate Einstein Lagrangian

Uniform convergence on each spatial compact controls the undifferentiated
coefficients. Products of at most three first derivatives are then integrable
with bounds uniform over the whole vacuum sequence.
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

variable (S : Family m) {K : Set (Rm m)} {d e : ℕ}

lemma coeff_uniform (hK : IsCompact K) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k, 0 ≤ δ k) ∧
      ∀ k x, x ∈ K → ∀ a b P Q,
        |symCoefB (S.G k x) a b P Q - symCoefB (S.g x) a b P Q| ≤ δ k := by
  let F := fun j x => ∑ a, ∑ b, ∑ P, ∑ Q,
    |symCoefB (S.b j x) a b P Q - symCoefB (S.g x) a b P Q|
  have hF : Continuous (Function.uncurry F) := by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ => ?_
    exact ((S.continuous_symCoefB a b P Q).sub
      ((S.continuous_symCoefB a b P Q).comp
        (continuous_const (y := limIdx) |>.prodMk continuous_snd))).abs
  obtain ⟨δ, hδ, h0, h⟩ := sup_small hK hF (by simp [F, b_lim])
  refine ⟨δ, hδ, h0, fun k x hx a b P Q => le_trans ?_ ((le_abs_self _).trans (h k x hx))⟩
  unfold F
  have hs : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι), (∀ i, 0 ≤ f i) →
      f i ≤ ∑ l, f l := fun f i hf => single_le_sum (f := f) (fun l _ => hf l) (mem_univ i)
  refine le_trans ?_ (hs _ a (by intros; positivity))
  refine le_trans ?_ (hs _ b (by intros; positivity))
  refine le_trans ?_ (hs _ P (by intros; positivity))
  exact hs (fun R => |symCoefB (S.G k x) a b P R - symCoefB (S.g x) a b P R|) Q
    (fun _ => abs_nonneg _)

abbrev U (k : ℕ) (x : Rm m) : Arr m := dgF (chart (S.G k)) (coord m x)

lemma smooth_U (k : ℕ) (a i j : Fin m) : Smooth fun x => S.U k x a i j :=
  ((S.regG k).dg a i j).comp (coord m).contDiff

lemma bound_X (hK : IsCompact K) (a i j : Fin m) :
    S.Bound K 0 (fun _ x => S.X x a i j) := S.bound_fixed hK (S.smooth_X a i j).continuous

lemma bound_U (hK : IsCompact K) (a i j : Fin m) :
    S.Bound K 1 (fun k x => S.U k x a i j) := by
  simp only [U, ← S.Y_add_X, Pi.add_apply, Matrix.add_apply]
  exact ((S.bound_X hK a i j).up (Nat.zero_le 1)).add (S.bound_Y K a i j)

lemma bound_C (hK : IsCompact K) {A B : ℕ → Rm m → Arr m}
    (ha : ∀ a i j, S.Bound K d (fun k x => A k x a i j))
    (hb : ∀ a i j, S.Bound K e (fun k x => B k x a i j)) :
    S.Bound K (d + e) (fun k x => Cform (S.G k x).mat (A k x) (B k x)) := by
  conv => arg -1; ext k x; rw [Cform_sum]
  refine Bound.sum fun P => Bound.sum fun a => Bound.sum fun Q => Bound.sum fun b => ?_
  exact (ha a P.1 P.2).mul ((hb b Q.1 Q.2).mul (S.bound_of_joint hK
    (f := fun j x => Cform (S.b j x).mat (unitArr a P.1 P.2) (unitArr b Q.1 Q.2))
    (S.continuous_C_entry _ _)))

lemma small_C (hK : IsCompact K) {A B : ℕ → Rm m → Arr m}
    (ha : ∀ a i j, S.Bound K d (fun k x => A k x a i j))
    (hb : ∀ a i j, S.Bound K e (fun k x => B k x a i j)) :
    S.Small K (d + e) (fun k x =>
      Cform (S.G k x).mat (A k x) (B k x) - Cform (S.g x).mat (A k x) (B k x)) := by
  conv =>
    arg -1; ext k x
    congr
    · rw [Cform_sum]
    · rw [Cform_sum]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact Small.sum fun P => Small.sum fun a => Small.sum fun Q => Small.sum fun b =>
    (ha a P.1 P.2).mul_small ((hb b Q.1 Q.2).mul_small (S.small_C_entry hK _ _))

lemma bound_dC (hK : IsCompact K) (Z : Mat m) {A B : ℕ → Rm m → Arr m}
    (ha : ∀ a i j, S.Bound K d (fun k x => A k x a i j))
    (hb : ∀ a i j, S.Bound K e (fun k x => B k x a i j)) :
    S.Bound K (d + e) (fun k x => dCform (S.G k x).mat Z (A k x) (B k x)) := by
  conv => arg -1; ext k x; rw [dCform_sum]
  refine Bound.sum fun P => Bound.sum fun a => Bound.sum fun Q => Bound.sum fun b => ?_
  exact (ha a P.1 P.2).mul ((hb b Q.1 Q.2).mul (S.bound_of_joint hK
    (f := fun j x => dCform (S.b j x).mat Z (unitArr a P.1 P.2) (unitArr b Q.1 Q.2))
    (S.continuous_dC_entry _ _ _)))

lemma small_dC (hK : IsCompact K) (Z : Mat m) {A B : ℕ → Rm m → Arr m}
    (ha : ∀ a i j, S.Bound K d (fun k x => A k x a i j))
    (hb : ∀ a i j, S.Bound K e (fun k x => B k x a i j)) :
    S.Small K (d + e) (fun k x =>
      dCform (S.G k x).mat Z (A k x) (B k x) - dCform (S.g x).mat Z (A k x) (B k x)) := by
  conv =>
    arg -1; ext k x
    congr
    · rw [dCform_sum]
    · rw [dCform_sum]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact Small.sum fun P => Small.sum fun a => Small.sum fun Q => Small.sum fun b =>
    (ha a P.1 P.2).mul_small ((hb b Q.1 Q.2).mul_small (S.small_dC_entry hK _ _ _))

end Family
end VacuumTransport.Microlocal.VacuumSequence
