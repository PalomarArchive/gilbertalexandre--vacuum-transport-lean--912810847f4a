module

public import VacuumTransport.VacuumSequence.M11
public import VacuumTransport.VacuumSequence.CubeDifference
public import VacuumTransport.VacuumSequence.CubicRescaling
public import VacuumTransport.VacuumSequence.TileSummation

/-!
# Localizing the metric cubic

The probe is formed from the actual compactly supported perturbation.
The test is split inside its plateau. The two pieces and every factor
of the cubic partition can then act directly on the metric difference.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => Rm m
local notation "J" => (Fin m × FI m)

lemma Cut.eq_of_fn_eq {χ ψ : Cut m} (h : ∀ x, χ x = ψ x) : χ = ψ := by
  have he := funext h
  cases χ; cases ψ
  congr

def Cut.cube (ζ : Cut m) : Cut m :=
  ⟨fun x => ζ x ^ 3, ζ.smooth.pow 3,
    HasCompactSupport.intro ζ.compact (fun x hx => by simp [Cut.zero hx])⟩

namespace Family

variable [NeZero m] (S : Family m) (a : Angular m)

abbrev background (x : E) := (S.g x).mat

lemma background_det (x : E) : (S.background x).det ≠ 0 := (S.g x).det_mat_neg.ne

def localized (ζ : Cut m) (k : ℕ) := cubic S.background a (S.comp ζ k)

def tested (χ₀ χ φ : Cut m) (k : ℕ) :=
  ∫ x, testedDensity S.background (S.comp χ₀ k) (probe a χ φ (S.comp χ₀ k)) x

lemma multiply_comp {ζ χ : Cut m} (hχ : ∀ x ∈ tsupport ζ.fn, χ x = 1) (k : ℕ) :
    multiply ζ (S.comp χ k) = S.comp ζ k := by
  funext P
  refine Cut.eq_of_fn_eq fun x => ?_
  change ζ x * (χ x * S.H k (coord m x) P.1 P.2) = ζ x * _
  by_cases hx : x ∈ tsupport ζ.fn
  · rw [hχ _ hx, one_mul]
  · rw [Cut.zero hx, zero_mul, zero_mul]

lemma cutoff_limit {ζ χ : Cut m} (hχ : ∀ x ∈ tsupport ζ.fn, χ x = 1) :
    Tendsto (fun k => (∫ x, ζ x ^ 3 * cubicDensity S.background a (S.comp χ k) x)
      - S.localized a ζ k) atTop (𝓝 0) := by
  have h := m11 S.smooth_g S.background_det (S.controlled χ) a ζ
  simp only [S.multiply_comp hχ] at h
  exact h

theorem tested_to_two_cubics {χ₀ χ φ : Cut m}
    (h₀ : tsupport χ.fn ⊆ interior {x | χ₀ x = 1})
    (h : tsupport φ.fn ⊆ interior {x | χ x = 1}) :
    ∃ ζ₁ ζ₂ : Cut m, tsupport ζ₁.fn ⊆ interior {x | χ₀ x = 1} ∧
      tsupport ζ₂.fn ⊆ interior {x | χ₀ x = 1} ∧
      (∀ x, φ x = ζ₁ x ^ 3 - ζ₂ x ^ 3) ∧
      Tendsto (fun k => S.tested a χ₀ χ φ k -
        (S.localized a ζ₁ k - S.localized a ζ₂ k)) atTop (𝓝 0) := by
  have hh (x) (hx : x ∈ tsupport φ.fn) : χ x = 1 := interior_subset (h hx)
  have hφ : tsupport φ.fn ⊆ interior {x | χ₀ x = 1} :=
    fun x hx => h₀ (subset_tsupport _ (show χ x ≠ 0 by rw [hh x hx]; exact one_ne_zero))
  obtain ⟨ζ₁,ζ₂,h₁,h₂,he⟩ := exists_cube_diff_on isOpen_interior φ hφ
  refine ⟨ζ₁,ζ₂,h₁,h₂,he,?_⟩
  have hA := skew_to_cubic S.smooth_g S.background_det (S.controlled χ₀) a χ φ hh
  have hB := S.cutoff_limit (χ := χ₀) (ζ := ζ₁) a (fun _ hx => interior_subset (h₁ hx))
  have hC := S.cutoff_limit (χ := χ₀) (ζ := ζ₂) a (fun _ hx => interior_subset (h₂ hx))
  have ht := (hA.add hB).sub hC
  rw [zero_add, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  have hc := cubic_continuous S.smooth_g S.background_det a (S.comp χ₀ k)
  have h₁' : Integrable (fun x => ζ₁ x ^ 3 * cubicDensity S.background a (S.comp χ₀ k) x) :=
    ζ₁.cube.left hc
  have h₂' : Integrable (fun x => ζ₂ x ^ 3 * cubicDensity S.background a (S.comp χ₀ k) x) :=
    ζ₂.cube.left hc
  dsimp only [tested, background]
  simp_rw [he, sub_mul]
  rw [integral_sub h₁' h₂']
  ring

omit [NeZero m] in
/-- A compact support can be enclosed in a coordinate box independently of
the mesh parameter. -/
lemma cutoff_box (ζ : Cut m) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport ζ.fn ⊆ box m R := by
  obtain ⟨R,hR⟩ := ζ.compact.isBounded.subset_closedBall (0 : E)
  refine ⟨|R|,abs_nonneg _,fun x hx j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x j).trans ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_abs_self R))

def tileCubic (ζ : Cut m) (T : Tile m) (k : ℕ) :=
  cubic (S.background ∘ T.phys) a (T.component ζ S k)

open Tile

/-- At each fixed positive mesh the residual after summing the rescaled
physical cubics converges to zero. -/
theorem fixed_mesh (ζ : Cut m) {R : ℝ} (hR : tsupport ζ.fn ⊆ box m R)
    (ρ : ℝ) (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    Tendsto (fun k => S.localized a ζ k - ∑ i, ρ ^ m *
      S.tileCubic a ζ (mesh R hρ h₁ i) k) atTop (𝓝 0) := by
  let ι := ↥(latBox (m := m) (latN R ρ))
  let t : ι → Tile m := mesh R hρ h₁
  obtain ⟨χ,hχ⟩ := enclosing_cut ζ.compact
  let u (k : ℕ) (x : E) := cubicDensity S.background a (S.comp χ k) x
  have hct (k : ℕ) : Continuous (u k) :=
    cubic_continuous S.smooth_g S.background_det a (S.comp χ k)
  have hs (i : ι) : tsupport ((t i).test ζ).fn ⊆ tsupport ζ.fn :=
    (CubicGrid.piece_support ζ.fn hρ _ _).trans inter_subset_right
  have h (i : ι) := S.cutoff_limit a (χ := χ) (ζ := (t i).test ζ)
    (fun x hx => hχ x (hs i hx))
  have hsum := tendsto_finsetSum (univ : Finset ι) (fun i _ => h i)
  rw [sum_const_zero] at hsum
  have ht := hsum.sub (S.cutoff_limit a hχ)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  have hcov (x : E) (hx : ζ x ≠ 0) (j : Fin m) :
      |x j| ≤ ρ * latN R ρ := by
    refine (hR (subset_tsupport _ hx) j).trans ?_
    rw [← div_le_iff₀' hρ]
    exact Nat.le_ceil _
  have hpart (x : E) : ∑ i : ι, (t i).test ζ x ^ 3 = ζ x ^ 3 := by
    have h' := CubicGrid.piece_partition hρ (latN R ρ) hcov x
    rw [← sum_attach] at h'
    exact h'
  have hI : ∑ i : ι, (∫ x, (t i).test ζ x ^ 3 * u k x) =
      ∫ x, ζ x ^ 3 * u k x := by
    rw [← integral_finsetSum (f := fun i : ι => fun x => (t i).test ζ x ^ 3 * u k x)
      _ (fun i _ => ((t i).test ζ).cube.left (hct k))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [← sum_mul, hpart])
  have hJ (i : ι) : S.localized a ((t i).test ζ) k = ρ ^ m * S.tileCubic a ζ (t i) k :=
    (t i).cubic_component ζ S k a.hom S.background
  change (∑ i : ι, ((∫ x, (t i).test ζ x ^ 3 * u k x) -
    S.localized a ((t i).test ζ) k)) - ((∫ x, ζ x ^ 3 * u k x) - S.localized a ζ k) = _
  simp_rw [hJ]
  rw [sum_sub_distrib, hI]
  exact sub_sub_sub_cancel_left _ _ _

end Family
end VacuumTransport.Microlocal.VacuumSequence
