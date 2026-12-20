module

public import VacuumTransport.HarmonicAnalysis.DyadicShells
public import VacuumTransport.HarmonicAnalysis.JointProjections

/-!
# Uniform derivative bounds after removing a small parameter

One additional joint derivative gives Lipschitz dependence in the parameter
in the required spatial seminorm on a compact set. This gives the normalized profiles for the
separated error without assuming scale-by-scale symbol bounds.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

section Parameter

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F : ℝ → X → Y} {s : Set ℝ}

/-- Spatial derivatives retain the remaining joint regularity. -/
lemma spatial_derivative_regular {N : ℕ} (hF : ContDiffOn ℝ N (Function.uncurry F) (s ×ˢ univ))
    (i k : ℕ) (hik : i + k ≤ N) :
    ContDiffOn ℝ k (fun p : ℝ × X => iteratedFDeriv ℝ i (F p.1) p.2) (s ×ˢ univ) := by
  induction i generalizing k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff.comp_contDiffOn
      (hF.of_le (by exact_mod_cast (show k ≤ N by omega)))
  | succ i ih =>
    have hD := ContDiffOn.fderiv_right (𝕜 := ℝ) (f := fun t => iteratedFDeriv ℝ i (F t))
      (n := k) (s := s) isOpen_univ (by
        rw [← Nat.cast_one (R := ℕ∞ω), ← Nat.cast_add]
        exact ih (k+1) (by omega))
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => X) Y).symm.contDiff
      |>.comp_contDiffOn hD

/-- A parameter derivative bound on the compact cylinder. -/
lemma spatial_derivative_lipschitz [ProperSpace X] (hs : IsOpen s)
    {N : ℕ} (hF : ContDiffOn ℝ (N+1 : ℕ) (Function.uncurry F) (s ×ˢ univ)) {r R : ℝ}
    (hr : 0 ≤ r) (hr' : Icc 0 r ⊆ s) (hR : 0 ≤ R) (i : ℕ) (hi : i ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), t ∈ Icc 0 r → ∀ z ∈ closedBall (0 : X) R,
      ‖iteratedFDeriv ℝ i (F t) z - iteratedFDeriv ℝ i (F 0) z‖ ≤ C * t := by
  let D := fun t z => iteratedFDeriv ℝ i (F t) z
  have hD : ContDiffOn ℝ 1 (Function.uncurry D) (s ×ˢ univ) := by
    rw [← Nat.cast_one (R := ℕ∞ω)]
    exact spatial_derivative_regular hF i 1 (by omega)
  have hD' := ContDiffOn.fderiv_left (f := D) (n := 0) (s := univ) hs
    (by simpa using hD)
  have hcomp := (isCompact_Icc (a := 0) (b := r)).prod (isCompact_closedBall (0 : X) R)
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn
    (hD'.continuousOn.mono (prod_mono hr' (subset_univ _)))
  have hz : (0 : ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr
  refine ⟨C, (norm_nonneg _).trans (hC (0, 0) ⟨hz, mem_closedBall_self hR⟩),
    fun t ht z hZ => ?_⟩
  have hdf : ∀ u ∈ Icc 0 r, DifferentiableAt ℝ (fun y => D y z) u := by
    intro u hu
    have h := hD.contDiffAt ((hs.prod isOpen_univ).mem_nhds
      (show (u, z) ∈ _ from ⟨hr' hu, mem_univ _⟩))
    exact (h.comp (f := fun y : ℝ => (y,z)) u (by fun_prop)).differentiableAt (by simp)
  have hm := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_fderiv_le
    hdf (fun u hu => hC (u,z) ⟨hu,hZ⟩) hz ht
  rwa [sub_zero, Real.norm_of_nonneg ht.1] at hm

/-- A `C^{N+1}` family supported in a fixed compact ball, vanishing at parameter
zero, has spatial derivatives through order `N` of order `O(t)` as `t ↓ 0`. -/
theorem family_derivative_bound [ProperSpace X] (hs : IsOpen s)
    {N : ℕ} (hF : ContDiffOn ℝ (N+1 : ℕ) (Function.uncurry F) (s ×ˢ univ)) (h0 : F 0 = 0)
    {r R : ℝ} (hr : 0 ≤ r) (hr' : Icc 0 r ⊆ s) (hR : 0 ≤ R)
    (hS : ∀ t ∈ Icc 0 r, Function.support (F t) ⊆ closedBall (0 : X) R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 r, ∀ i ≤ N, ∀ z,
      ‖iteratedFDeriv ℝ i (F t) z‖ ≤ C * t := by
  have hb : ∀ i ≤ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 r, ∀ z,
      ‖iteratedFDeriv ℝ i (F t) z‖ ≤ C * t := by
    intro i hi
    obtain ⟨C,hC,h⟩ := spatial_derivative_lipschitz hs hF hr hr' hR i hi
    refine ⟨C, hC, fun t ht z => ?_⟩
    rcases eq_or_ne (iteratedFDeriv ℝ i (F t) z) 0 with hz | hz
    · rw [hz, norm_zero]; exact mul_nonneg hC ht.1
    have hm := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := F t) i hz
    have hz' := (closure_minimal (hS t ht) isClosed_closedBall) hm
    simpa only [h0, iteratedFDeriv_zero, Pi.zero_apply, sub_zero] using h t ht z hz'
  choose C hC h using fun i : Fin (N+1) => hb i.val (Nat.le_of_lt_succ i.isLt)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B, (hC 0).trans (hB (mem_range_self 0)), fun t ht i hi z => ?_⟩
  let j : Fin (N+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact (h j t ht z).trans (mul_le_mul_of_nonneg_right (hB (mem_range_self j)) ht.1)

end Parameter

/-- Divide out the small dyadic ratio, on positive parameters only. -/
def normalizeFamily (F : ℝ → E2 → ℂ) (t : ℝ) : E2 → ℂ := t⁻¹ • F t

lemma normalizeFamily_cancel {F : ℝ → E2 → ℂ} {t : ℝ} (ht : 0 < t) (z : E2) :
    Complex.ofReal t * normalizeFamily F t z = F t z := by
  rw [normalizeFamily, Pi.smul_apply, ← Complex.real_smul, smul_inv_smul₀ ht.ne']

/-- Divide by the small parameter without losing symbol control. -/
theorem normalizeFamily_bound {F : ℝ → E2 → ℂ} {s : Set ℝ} (hs : IsOpen s)
    (hF : ContDiffOn ℝ (m + 1 + (m + 1) + 1 : ℕ) (Function.uncurry F) (s ×ˢ univ))
    (h0 : F 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : Icc 0 r ⊆ s)
    (hS : ∀ t ∈ Icc 0 r, ∀ u v, F t (jn u v) ≠ 0 → (1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2) ∧
      (1 / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 r, DoubleAnnulus (normalizeFamily F t) C := by
  have hB : ∀ t ∈ Icc 0 r, Function.support (F t) ⊆ closedBall 0 3 := by
    intro t ht z hz
    obtain ⟨⟨-, hu⟩, -, hv⟩ := hS t ht (pr₁ z) (pr₂ z) (by rw [jn_pr]; exact hz)
    have he := norm_jn_sq (pr₁ z) (pr₂ z)
    rw [jn_pr] at he
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (pr₁ z), norm_nonneg (pr₂ z)]
  obtain ⟨C, hC, h⟩ := family_derivative_bound hs hF h0 hr hr' (by norm_num) hB
  refine ⟨C, hC, fun t ht => ?_⟩
  have ht' : t ∈ Icc 0 r := ⟨ht.1.le, ht.2⟩
  have he : ContDiff ℝ (m + 1 + (m + 1) + 1 : ℕ) (F t) := hF.comp_contDiff (f := fun z => (t,z))
    (by fun_prop) (fun z => ⟨hr' ht', mem_univ z⟩)
  refine ⟨(he.const_smul t⁻¹).of_le (by exact_mod_cast Nat.le_succ _), fun u v hne => hS t ht' u v (fun hz => ?_), fun i hi z => ?_⟩
  · exact hne (by rw [normalizeFamily, Pi.smul_apply, hz, smul_zero])
  · rw [normalizeFamily, iteratedFDeriv_const_smul_apply (he.of_le (by exact_mod_cast hi.trans (Nat.le_succ _))).contDiffAt,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht'.1), inv_mul_le_iff₀ ht.1, mul_comm t]
    exact h t ht' i hi z

end VacuumTransport
end
