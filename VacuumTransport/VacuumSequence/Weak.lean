module

public import VacuumTransport.VacuumSequence.Estimates

/-!
# Weak products of the actual metric sequence

Integration by parts replaces a single perturbation derivative by an
undifferentiated, locally uniformly small field. The weak product identities
below retain precisely the terms quadratic in the perturbation derivatives.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


/-- Vanishing against arbitrary compactly supported smooth scalar tests. -/
structure Vanishes (u : ℕ → Rm m → ℝ) : Prop where
  cont : ∀ k, Continuous (u k)
  test : ∀ χ : Cut m, Tendsto (fun k => ∫ x, χ x * u k x) atTop (𝓝 0)

namespace Vanishes

variable {u v : ℕ → Rm m → ℝ}

lemma congr (hu : Vanishes u) (h : ∀ k x, u k x = v k x) : Vanishes v :=
  funext (fun k => funext (h k)) ▸ hu

lemma add (hu : Vanishes u) (hv : Vanishes v) :
    Vanishes (fun k x => u k x + v k x) := by
  refine ⟨fun k => (hu.cont k).add (hv.cont k), fun χ => ?_⟩
  have ht := (hu.test χ).add (hv.test χ)
  rw [add_zero] at ht
  exact ht.congr fun k => by
    simp only [mul_add, integral_add (χ.left (hu.cont k)) (χ.left (hv.cont k))]

lemma mul (hu : Vanishes u) {f : Rm m → ℝ} (hf : Smooth f) :
    Vanishes (fun k x => u k x * f x) := by
  refine ⟨fun k => (hu.cont k).mul hf.continuous, fun χ => ?_⟩
  refine (hu.test (χ.mul hf)).congr fun k => integral_congr_ae (Eventually.of_forall fun x => ?_)
  change χ x * f x * _ = _
  ring

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℕ → Rm m → ℝ}
    (h : ∀ i, Vanishes (f i)) : Vanishes (fun k x => ∑ i, f i k x) := by
  refine ⟨fun k => continuous_finsetSum _ fun i _ => (h i).cont k, fun χ => ?_⟩
  have ht := tendsto_finsetSum (s := Finset.univ) fun i _ => (h i).test χ
  simp only [Finset.sum_const_zero] at ht
  exact ht.congr fun k => by
    simp only [Finset.mul_sum]
    exact (integral_finsetSum _ fun i _ => χ.left ((h i).cont k)).symm

lemma arr {B : Rm m → Arr m → ℝ} {Y : ℕ → Rm m → Arr m}
    (hadd : ∀ x A A', B x (A + A') = B x A + B x A')
    (hsm : ∀ x (r : ℝ) A, B x (r • A) = r * B x A)
    (hB : ∀ Z, Smooth fun x => B x Z)
    (hY : ∀ a i j, Vanishes fun k x => Y k x a i j) :
    Vanishes fun k x => B x (Y k x) := by
  conv => arg -1; ext k x; rw [lin_arr_sum _ (hadd x) (hsm x)]
  exact sum fun P => sum fun a => (hY a P.1 P.2).mul (hB _)

end Vanishes

variable [NeZero m]

namespace Family

variable (S : Family m)

lemma vanishes_of_small {u : ℕ → Rm m → ℝ} {d : ℕ} (hd : d ≤ 3)
    (h : ∀ {K}, IsCompact K → S.Small K d u) (hc : ∀ k, Continuous (u k)) : Vanishes u := by
  refine ⟨hc, fun χ => ?_⟩
  exact ((S.bound_fixed χ.compact χ.smooth.continuous).mul_small (h χ.compact)).integral_zero
    (by simpa using hd) χ.compact (fun k => χ.smooth.continuous.mul (hc k))
    (fun _ _ hx => by rw [Cut.zero hx, zero_mul])

lemma vanishes_Y (a i j : Fin m) :
    Vanishes (fun k x => S.Y k x a i j) :=
  ⟨fun k => (S.smooth_Y k a i j).continuous, fun χ => S.linear_limit χ a (i,j)⟩


lemma weak_C {R T : Rm m → Arr m} {A B : ℕ → Rm m → Arr m}
    (hR : ∀ a i j, Smooth fun x => R x a i j)
    (hT : ∀ a i j, Smooth fun x => T x a i j)
    (hA : ∀ k a i j, Smooth fun x => A k x a i j)
    (hB : ∀ k a i j, Smooth fun x => B k x a i j)
    (hAb : ∀ {K}, IsCompact K → ∀ a i j, S.Bound K 1 (fun k x => A k x a i j))
    (hBb : ∀ {K}, IsCompact K → ∀ a i j, S.Bound K 1 (fun k x => B k x a i j))
    (ha : ∀ a i j, Vanishes fun k x => A k x a i j)
    (hb : ∀ a i j, Vanishes fun k x => B k x a i j) :
    Vanishes fun k x =>
      Cform (S.G k x).mat (R x + A k x) (T x + B k x) -
      Cform (S.g x).mat (R x) (T x) - Cform (S.g x).mat (A k x) (B k x) := by
  have h1 : Vanishes fun k x => Cform (S.G k x).mat (R x + A k x) (T x + B k x) -
      Cform (S.g x).mat (R x + A k x) (T x + B k x) := by
    apply S.vanishes_of_small (d := 1 + 1) (by decide)
    · exact fun hK => S.small_C hK
        (fun a i j => ((S.bound_fixed hK (hR a i j).continuous).up (Nat.zero_le 1)).add
          (hAb hK a i j))
        (fun a i j => ((S.bound_fixed hK (hT a i j).continuous).up (Nat.zero_le 1)).add
          (hBb hK a i j))
    intro k
    have hr : ∀ a i j, Smooth fun x => (R x + A k x) a i j :=
      fun a i j => (hR a i j).add (hA k a i j)
    have ht : ∀ a i j, Smooth fun x => (T x + B k x) a i j :=
      fun a i j => (hT a i j).add (hB k a i j)
    exact ((smooth_Cform (S.smooth_G k) (fun x => (S.G k x).det_mat_neg.ne)
      hr ht).sub (smooth_Cform S.smooth_g (fun x => (S.g x).det_mat_neg.ne) hr ht)).continuous
  have h2 : Vanishes fun k x => Cform (S.g x).mat (R x) (B k x) :=
    Vanishes.arr (B := fun x => Cform (S.g x).mat (R x))
      (fun x => Cform_add_right _ _) (fun _ _ _ => Cform_smul_right _ _ _ _)
      (fun Z => smooth_Cform S.smooth_g (fun x => (S.g x).det_mat_neg.ne)
        hR (fun _ _ _ => contDiff_const)) hb
  have h3 : Vanishes fun k x => Cform (S.g x).mat (A k x) (T x) :=
    Vanishes.arr (B := fun x Z => Cform (S.g x).mat Z (T x))
      (fun _ _ _ => Cform_add_left _ _ _ _) (fun _ _ _ => Cform_smul_left _ _ _ _)
      (fun Z => smooth_Cform S.smooth_g (fun x => (S.g x).det_mat_neg.ne)
        (fun _ _ _ => contDiff_const) hT) ha
  exact ((h1.add h2).add h3).congr fun k x => by
    simp only [Cform_add_left, Cform_add_right]
    ring

lemma weak_dC (V : Mat m) :
    Vanishes fun k x =>
      dCform (S.G k x).mat V (S.U k x) (S.U k x) -
      dCform (S.g x).mat V (S.X x) (S.X x) -
      dCform (S.g x).mat V (S.Y k x) (S.Y k x) := by
  have h1 : Vanishes fun k x => dCform (S.G k x).mat V (S.U k x) (S.U k x) -
      dCform (S.g x).mat V (S.U k x) (S.U k x) :=
    S.vanishes_of_small (d := 1 + 1) (by decide)
      (fun hK => S.small_dC hK V (S.bound_U hK) (S.bound_U hK))
      (fun k => ((smooth_dCform (H := fun _ => V) (S.smooth_G k) (fun x => (S.G k x).det_mat_neg.ne)
        (fun _ _ => contDiff_const) (S.smooth_U k) (S.smooth_U k)).sub
        (smooth_dCform (H := fun _ => V) S.smooth_g (fun x => (S.g x).det_mat_neg.ne)
          (fun _ _ => contDiff_const) (S.smooth_U k) (S.smooth_U k))).continuous)
  have h2 : Vanishes fun k x => dCform (S.g x).mat V (S.X x) (S.Y k x) :=
    Vanishes.arr (B := fun x => dCform (S.g x).mat V (S.X x))
      (fun x => dCform_add_right _ _ _) (fun _ _ _ => dCform_smul_right _ _ _ _ _)
      (fun Z => smooth_dCform (H := fun _ => V) (V := fun _ => Z)
        S.smooth_g (fun x => (S.g x).det_mat_neg.ne)
        (fun _ _ => contDiff_const) S.smooth_X (fun _ _ _ => contDiff_const)) S.vanishes_Y
  exact ((h1.add h2).add h2).congr fun k x => by
    simp only [U, ← S.Y_add_X, dCform_add_left, dCform_add_right,
      dCform_comm (S.g x).mat V (S.Y k x) (S.X x)]
    ring

lemma weak_flux (Z : Arr m) :
    Vanishes fun k x => Cform (S.G k x).mat Z (S.U k x) - Cform (S.g x).mat Z (S.X x) := by
  have h1 : Vanishes fun k x => Cform (S.G k x).mat Z (S.U k x) -
      Cform (S.g x).mat Z (S.U k x) :=
    S.vanishes_of_small (d := 0 + 1) (by decide)
      (fun hK => S.small_C (A := fun _ _ => Z) hK (fun _ _ _ => S.bound_fixed hK continuous_const) (S.bound_U hK))
      (fun k => ((smooth_Cform (U := fun _ => Z) (S.smooth_G k) (fun x => (S.G k x).det_mat_neg.ne)
        (fun _ _ _ => contDiff_const) (S.smooth_U k)).sub
        (smooth_Cform (U := fun _ => Z) S.smooth_g (fun x => (S.g x).det_mat_neg.ne)
          (fun _ _ _ => contDiff_const) (S.smooth_U k))).continuous)
  have h2 : Vanishes fun k x => Cform (S.g x).mat Z (S.Y k x) :=
    Vanishes.arr (B := fun x => Cform (S.g x).mat Z)
      (fun x => Cform_add_right _ _) (fun _ _ _ => Cform_smul_right _ _ _ _)
      (fun W => smooth_C_entry S.smooth_g (fun x => (S.g x).det_mat_neg.ne) Z W)
      S.vanishes_Y
  exact (h1.add h2).congr fun k x => by
    simp only [U, ← S.Y_add_X, Cform_add_right]
    ring

end Family
end VacuumTransport.Microlocal.VacuumSequence
