module

public import VacuumTransport.VacuumSequence.CubicTerms

/-!
# Uniform cubic and coefficient-freezing estimates on shrinking tiles
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

local notation "E" => Rm m

open Mixed

namespace Cubic

local notation "J" => (FI m × Fin m)


/-- Simultaneous bounds on the coefficients and their first spatial derivatives,
including the Lipschitz estimate on the compact set of physical centers. -/
lemma compact_coeff {g : E → Mat m} (hg : ∀ i j, Smooth fun x => g x i j)
    (hne : ∀ x, (g x).det ≠ 0) {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Q i j, ∀ x ∈ K,
      ‖coeff g Q i j x‖ ≤ L ∧ (∀ α, ‖D α (coeff g Q i j) x‖ ≤ L) ∧
        ∀ z ∈ K, ‖coeff g Q i j x - coeff g Q i j z‖ ≤ L * ‖x - z‖ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let F := fun I : FI m × J × J => coeff g I.1 I.2.1 I.2.2
  have hs : ∀ I, Smooth (F I) := fun I => smooth_coeff hg hne _ _ _
  have hcomp := isCompact_closedBall (0 : E) R
  choose C hC using fun I => hcomp.exists_bound_of_continuousOn
    ((hs I).continuous.continuousOn)
  choose B hB using fun I => hcomp.exists_bound_of_continuousOn
    (((hs I).continuous_fderiv (by simp)).continuousOn)
  let L := ∑ I, (|C I| + |B I|)
  have hL (I) : |C I| + |B I| ≤ L :=
    Finset.single_le_sum (f := fun I => |C I| + |B I|) (fun _ _ => by positivity)
      (Finset.mem_univ I)
  refine ⟨L, Finset.sum_nonneg fun _ _ => by positivity, fun Q i j x hx => ?_⟩
  let I := (Q,i,j)
  have hD (y) (hy : y ∈ closedBall (0 : E) R) : ‖fderiv ℝ (F I) y‖ ≤ L :=
    (hB I y hy).trans ((le_abs_self _).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hL I)))
  refine ⟨(hC I _ (hR hx)).trans ((le_abs_self _).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (hL I))), fun α => ?_, fun z hz => ?_⟩
  · refine ((fderiv ℝ (F I) x).le_opNorm (ev α)).trans ?_
    simp only [ev, PiLp.norm_single, norm_one, mul_one]
    exact hD _ (hR hx)
  · exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hs I).differentiable (by simp) y) hD (hR hz) (hR hx)

lemma D_phys (T : Tile m) {f : E → ℝ} (hf : Smooth f) (α : Fin m) (x : E) :
    D α (f ∘ T.phys) x = T.radius * D α f (T.phys x) := by
  have ht : HasFDerivAt T.phys (T.radius • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).const_smul T.radius).const_add T.center
  rw [D, ((hf.differentiable (by simp) _).hasFDerivAt.comp x ht).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, D]

lemma D_constant (α : Fin m) (t : ℝ) (x : E) : D α (fun _ => t) x = 0 := by
  simp [D]

lemma D_phys_sub (T : Tile m) {f : E → ℝ} (hf : Smooth f) (α : Fin m) (x : E) :
    D α ((f ∘ T.phys) - (fun _ => f T.center)) x = T.radius * D α f (T.phys x) := by
  exact (D_sub (hf.comp T.smooth_phys) contDiff_const α x).trans
    (by rw [D_phys T hf, D_constant, sub_zero])

/-- With the tile radius at most one, freezing the varying coefficient at the
center costs one power of the radius uniformly over any fixed compact set. -/
theorem rescaled_cubic [NeZero m] {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ)
    {g : E → Mat m} (hg : ∀ i j, Smooth fun x => g x i j)
    (hne : ∀ x, (g x).det ≠ 0) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ T : Tile m, (∀ y ∈ box m 1, T.phys y ∈ K) →
      ∀ w : FI m → Cut m, (∀ Q, tsupport (w Q).fn ⊆ box m 1) →
      ‖cubic (g ∘ T.phys) a w‖ₑ ≤ C * (∑ Q, grad 3 (w Q).sch) ^ 3 ∧
      ‖cubic (g ∘ T.phys) a w - cubic (fun _ => g T.center) a w‖ₑ ≤
        C * ENNReal.ofReal T.radius * (∑ Q, grad 3 (w Q).sch) ^ 3 := by
  obtain ⟨C,hC,h⟩ := cyclic_bound ha hh ho
  obtain ⟨L,hL,hf⟩ := compact_coeff hg hne hK
  obtain ⟨R,hR⟩ := (compact_box m 1).exists_bound_of_continuousOn
    (continuous_id (X := E)).continuousOn
  let M := L * max 1 R
  have hM : L ≤ M := le_mul_of_one_le_right hL (le_max_left _ _)
  have hM0 := hL.trans hM
  refine ⟨C * ENNReal.ofReal M, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
    fun T hT w hw => ?_⟩
  have hcen : T.center ∈ K := by
    simpa [Tile.phys] using hT 0 (by intro α; simp)
  have hs (Q i j) : Smooth (coeff (g ∘ T.phys) Q i j) :=
    (smooth_coeff hg hne Q i j).comp T.smooth_phys
  have hz (Q i j) : Smooth (coeff (fun _ : E => g T.center) Q i j) := contDiff_const
  have hd (Q i j α y) (hy : y ∈ box m 1) :
      ‖T.radius * D α (coeff g Q i j) (T.phys y)‖ ≤ M * T.radius := by
    rw [norm_mul, Real.norm_of_nonneg T.pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (((hf Q i j _ (hT y hy)).2.1 α).trans hM) T.pos.le
  constructor
  · rw [cubic, density_eq_cyclic]
    refine h hs (fun Q i j y hy => ?_) (fun Q i j α y hy => ?_) w hw
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hf Q i j _ (hT y hy)).1.trans hM)
    · change ‖D α (coeff g Q i j ∘ T.phys) y‖ₑ ≤ _
      rw [D_phys T (smooth_coeff hg hne Q i j), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hd Q i j α y hy).trans
        (mul_le_of_le_one_right hM0 T.small))
  · rw [cubic_sub_eq hs hz ha hh, mul_assoc C, ← ENNReal.ofReal_mul hM0]
    refine h (fun Q i j => (hs Q i j).sub (hz Q i j)) (fun Q i j y hy => ?_)
      (fun Q i j α y hy => ?_) w hw
    · rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine ((hf Q i j _ (hT y hy)).2.2 T.center hcen).trans ?_
      rw [Tile.phys, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg T.pos.le,
        mul_comm T.radius, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hR y hy).trans (le_max_right _ _)) hL) T.pos.le
    · change ‖D α ((coeff g Q i j ∘ T.phys) - (fun _ => coeff g Q i j T.center)) y‖ₑ ≤ _
      rw [D_phys_sub T (smooth_coeff hg hne Q i j), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hd Q i j α y hy)

/-- A change of constant background within the compact set costs the distance
between centers, independently of the rescaled fields. -/
theorem frozen_difference [NeZero m] {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ)
    {g : E → Mat m} (hg : ∀ i j, Smooth fun x => g x i j)
    (hne : ∀ x, (g x).det ≠ 0) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x ∈ K, ∀ z ∈ K,
      ∀ w : FI m → Cut m, (∀ Q, tsupport (w Q).fn ⊆ box m 1) →
      ‖cubic (fun _ => g x) a w - cubic (fun _ => g z) a w‖ₑ ≤
        C * ‖x - z‖ₑ * (∑ Q, grad 3 (w Q).sch) ^ 3 := by
  obtain ⟨C,hC,h⟩ := cyclic_bound ha hh ho
  obtain ⟨L,hL,hf⟩ := compact_coeff hg hne hK
  refine ⟨C * ENNReal.ofReal L, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
    fun x hx z hz w hw => ?_⟩
  have hs (u : E) (Q i j) : Smooth (coeff (fun _ : E => g u) Q i j) := contDiff_const
  rw [cubic_sub_eq (hs x) (hs z) ha hh, mul_assoc C, ← ofReal_norm (x-z),
    ← ENNReal.ofReal_mul hL]
  refine h (fun Q i j => (hs x Q i j).sub (hs z Q i j)) (fun Q i j _ _ => ?_)
    (fun Q i j α y _ => ?_) w hw
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hf Q i j _ hx).2.2 z hz)
  · change ‖D α (fun _ => coeff g Q i j x - coeff g Q i j z) y‖ₑ ≤ _
    rw [D_constant, eNorm_zero]
    exact zero_le

end Cubic

end VacuumTransport.Microlocal.VacuumSequence
