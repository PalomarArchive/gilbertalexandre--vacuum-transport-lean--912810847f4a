module

public import VacuumTransport.HarmonicAnalysis.AngularFiniteLimits
public import VacuumTransport.HarmonicAnalysis.AngularDenseJets

/-!
# Ordinary subsequences for the two-direction distribution

The first subsequence works for every integer gap and every field triple. The second
subsequence sends the gap to infinity after the field limits. Both converge on the
whole completed space and therefore on all finite-order tests.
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

variable {ι : Type*} [Countable ι] {D : SepBands m} {u : ℕ → ι → L3Field m}
  {I : Filter ℕ} {G : Filter ℤ}

/-- Retain the very same limits along ordinary subsequences. -/
theorem AngularNExtraction.refine [I.NeBot] [G.NeBot]
    (X : AngularNExtraction D u I G) {σ : ℕ → ℕ} {κ : ℕ → ℤ}
    (hI : I ≤ map σ atTop) (hG : G ≤ map κ atTop) :
    ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
      ∃ Y : AngularNExtraction D u (map (σ ∘ φ) atTop) (map (κ ∘ ψ) atTop),
        Y.value = X.value ∧ Y.inner = X.inner ∧ Y.outer = X.outer := by
  obtain ⟨R,hR,hv,hi,-⟩ := X.uniform
  obtain ⟨d,hd⟩ := smooth_jet_countable m
  obtain ⟨φ,hφ,h⟩ := angular_diagonal hI hd
    (fun i (p : ℤ × ι × ι × ι) => X.value i p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => X.inner p.1 p.2.1 p.2.2.1 p.2.2.2)
    hR (fun i p => hv i _ _ _ _) (fun p => X.first _ _ _ _)
  obtain ⟨ψ,hψ,h'⟩ := angular_diagonal hG hd
    (fun K (p : ι × ι × ι) => X.inner K p.1 p.2.1 p.2.2)
    (fun p => X.outer p.1 p.2.1 p.2.2)
    hR (fun K p => hi K _ _ _) (fun p => X.second _ _ _)
  exact ⟨φ,ψ,hφ,hψ,
    ⟨X.value,X.inner,X.outer,X.realizes,
      fun K a b c x => tendsto_map'_iff.mpr (h (K,a,b,c) x),
      fun a b c x => tendsto_map'_iff.mpr (h' (a,b,c) x),X.uniform⟩,rfl,rfl,rfl⟩

/-- Every pair of input sequences admits sub-subsequences giving both limits.
No smoothness is required of the fields. -/
theorem finite_angular_subsequences (D : SepBands m) {M : ℝ}
    (hu : ∀ i A, ‖u i A‖ ≤ M) (σ : ℕ → ℕ) (κ : ℕ → ℤ) :
    ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
      Nonempty (AngularNExtraction D u (map (σ ∘ φ) atTop) (map (κ ∘ ψ) atTop)) := by
  obtain ⟨X⟩ := finite_extraction_exists D hu
    (Ultrafilter.of (map σ atTop)) (Ultrafilter.of (map κ atTop))
  obtain ⟨φ,ψ,hφ,hψ,Y,-⟩ := X.refine (Ultrafilter.of_le _) (Ultrafilter.of_le _)
  exact ⟨φ,ψ,hφ,hψ,⟨Y⟩⟩

/-- The two successive ordinary subsequences in the extraction argument,
with all gaps at least eight. -/
theorem finite_angular_extraction (D : SepBands m) {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (κ : ℕ → ℤ), StrictMono σ ∧ StrictMono κ ∧ (∀ n, 8 ≤ κ n) ∧
      Tendsto κ atTop atTop ∧
      Nonempty (AngularNExtraction D u (map σ atTop) (map κ atTop)) := by
  obtain ⟨σ,ψ,hσ,hψ,h⟩ := finite_angular_subsequences D hu id (fun n => (n:ℤ) + 8)
  refine ⟨σ,fun n => (ψ n : ℤ) + 8,hσ,fun i j hij => ?_,fun n => ?_,?_,h⟩
  · exact add_lt_add_left (by exact_mod_cast hψ hij) _
  · change 8 ≤ (ψ n : ℤ) + 8
    omega
  · refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop b.toNat)] with n hn
    omega

/-- Literal sequential form, on every finite-order angular test. -/
theorem angular_successive_limits (D : SepBands m) {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (κ : ℕ → ℤ), StrictMono σ ∧ StrictMono κ ∧ (∀ n, 8 ≤ κ n) ∧
    Tendsto κ atTop atTop ∧ ∃ R : ℝ, 0 ≤ R ∧
    ∃ (t : ℤ → ι → ι → ι → AngularCompletion m →L[ℝ] ℂ)
      (T : ι → ι → ι → AngularCompletion m →L[ℝ] ℂ),
      (∀ K a b c, ‖t K a b c‖ ≤ R) ∧ (∀ a b c, ‖T a b c‖ ≤ R) ∧
      (∀ K a b c (Ψ : AngularN m), Tendsto
        (fun n => D.finiteAction K Ψ (u (σ n) a) (u (σ n) b) (u (σ n) c)) atTop
        (𝓝 (t K a b c Ψ.embed))) ∧
      ∀ a b c x, Tendsto (fun n => t (κ n) a b c x) atTop (𝓝 (T a b c x)) := by
  obtain ⟨σ,κ,hσ,hκ,hk,ht,⟨X⟩⟩ := finite_angular_extraction D hu
  obtain ⟨R,hR,-,hi,ho⟩ := X.uniform
  exact ⟨σ,κ,hσ,hκ,hk,ht,R,hR,X.inner,X.outer,hi,ho,
    fun K a b c Ψ => tendsto_map'_iff.mp (X.finite_first K a b c Ψ),
    fun a b c x => tendsto_map'_iff.mp (X.second a b c x)⟩

end VacuumTransport
