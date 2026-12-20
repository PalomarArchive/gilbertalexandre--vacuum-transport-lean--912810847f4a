module

public import VacuumTransport.HarmonicAnalysis.AngularExtension
public import VacuumTransport.HarmonicAnalysis.AngularDiagonal

/-!
# Successive limits in the completed angular dual

Each functional acts on the whole Banach completion. Its value on an actual test is
fixed by the separated Fourier multiplier. Restriction to smooth tests recovers the
identities used in the angular calculus.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

open SepBands
variable {ι : Type*} {D : SepBands m} {u : ℕ → ι → L3Field m} {I : Filter ℕ} {G : Filter ℤ}
local notation "V" => AngularCompletion m
local notation "L" => L3Field m

/-- Successive limits of uniformly bounded functionals on completed jets.
The inner and outer filters are independent. -/
structure AngularNExtraction (D : SepBands m) (u : ℕ → ι → L)
    (I : Filter ℕ) (G : Filter ℤ) where
  value : ℕ → ℤ → ι → ι → ι → V →L[ℝ] ℂ
  inner : ℤ → ι → ι → ι → V →L[ℝ] ℂ
  outer : ι → ι → ι → V →L[ℝ] ℂ
  realizes : ∀ i K A B C Ψ, value i K A B C (AngularN.embed Ψ) =
    D.finiteAction K Ψ (u i A) (u i B) (u i C)
  first : ∀ K A B C x, Tendsto
    (fun i => value i K A B C x) I (𝓝 (inner K A B C x))
  second : ∀ A B C x, Tendsto (fun K => inner K A B C x) G (𝓝 (outer A B C x))
  uniform : ∃ R : ℝ, 0 ≤ R ∧ (∀ i K A B C, ‖value i K A B C‖ ≤ R) ∧
    (∀ K A B C, ‖inner K A B C‖ ≤ R) ∧ ∀ A B C, ‖outer A B C‖ ≤ R

private theorem continuous_scalar_action (D : SepBands m) {M : ℝ}
    (hu : ∀ i A, ‖u i A‖ ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ t : ℕ → ℤ → ι → ι → ι → V →L[ℝ] ℂ,
      (∀ i K A B C, ‖t i K A B C‖ ≤ R) ∧ ∀ i K A B C Ψ,
      t i K A B C (AngularN.embed Ψ) = D.finiteAction K Ψ (u i A) (u i B) (u i C) := by
  obtain ⟨P,hP,F,hF,he⟩ := D.continuous_action
  let f (i : ℕ) (K : ℤ) (A B C : ι) : V →ₗ[ℝ] ℂ :=
    { toFun := fun x => F K x (u i A) (u i B) (u i C)
      map_add' := fun x y => by simp only [map_add,add_apply]
      map_smul' := fun c x => by simp only [map_smul,smul_apply,RingHom.id_apply] }
  have hb (i K A B C) (x : V) : ‖f i K A B C x‖ ≤ P * |M| ^ 3 * ‖x‖ := by
    rw [mul_right_comm]
    have h (A) := (hu i A).trans (le_abs_self M)
    exact norm_tri_bound ((F K).le_of_opNorm_le (hF K) x) (h A) (h B) (h C)
  refine ⟨_,by positivity,fun i K A B C => (f i K A B C).mkContinuous _ (hb i K A B C),
    fun i K A B C => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hb i K A B C),
    fun i K A B C Ψ => ?_⟩
  change F K (AngularN.embed Ψ) _ _ _ = _
  rw [he]

/-- Existence on the entire completed space for arbitrary ultrafilters.
The sequential extraction below realizes these same limits on countable systems. -/
theorem finite_extraction_exists (D : SepBands m) {M : ℝ}
    (hu : ∀ i A, ‖u i A‖ ≤ M) (I : Ultrafilter ℕ) (G : Ultrafilter ℤ) :
    Nonempty (AngularNExtraction D u (↑I) (↑G)) := by
  obtain ⟨R,hR,t,ht,he⟩ := continuous_scalar_action D hu
  choose f hf h₁ using fun K A B C =>
    angular_dual_limit I (fun i => t i K A B C) hR (fun i => ht i K A B C)
  choose T hT h₂ using fun A B C =>
    angular_dual_limit G (fun K => f K A B C) hR (fun K => hf K A B C)
  exact ⟨⟨t,f,T,he,h₁,h₂,R,hR,ht,hf,hT⟩⟩

namespace AngularNExtraction
variable (X : AngularNExtraction D u I G)

theorem finite_first (K : ℤ) (A B C : ι) (Ψ : AngularN m) :
    Tendsto (fun i => D.finiteAction K Ψ (u i A) (u i B) (u i C)) I
      (𝓝 (X.inner K A B C (AngularN.embed Ψ))) :=
  (X.first K A B C _).congr fun i => X.realizes i K A B C Ψ

/-- Smooth restriction uses the same pairings and limits. -/
def smooth : AngularExtraction D u I G where
  inner K A B C := (X.inner K A B C).toLinearMap.comp (AngularN.embed.comp smoothInclusion)
  outer A B C := (X.outer A B C).toLinearMap.comp (AngularN.embed.comp smoothInclusion)
  first K A B C Ψ := by
    have h := X.finite_first K A B C (smoothInclusion Ψ)
    simp only [D.finiteAction_smooth] at h
    exact h
  second A B C Ψ := X.second A B C (AngularN.embed (smoothInclusion Ψ))

/-- Uniform bound stated directly in the critical derivative seminorm. -/
theorem order_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (Ψ : AngularN m) (B : ℝ),
      0 ≤ B → Transfer.AngularBound Ψ.val B → ∀ a b c,
        (∀ K, ‖X.inner K a b c Ψ.embed‖ ≤ R * B) ∧
        ‖X.outer a b c Ψ.embed‖ ≤ R * B := by
  obtain ⟨R,hR,-,hi,ho⟩ := X.uniform
  refine ⟨R,hR,fun Ψ B hB hb a b c => ?_⟩
  have hh : R * ‖Ψ.embed‖ ≤ R * B :=
    mul_le_mul_of_nonneg_left ((Ψ.norm_jet_le hB).mpr hb) hR
  exact ⟨fun K => ((X.inner K a b c).le_of_opNorm_le (hi K a b c) _).trans hh,
    ((X.outer a b c).le_of_opNorm_le (ho a b c) _).trans hh⟩

end AngularNExtraction

end VacuumTransport
