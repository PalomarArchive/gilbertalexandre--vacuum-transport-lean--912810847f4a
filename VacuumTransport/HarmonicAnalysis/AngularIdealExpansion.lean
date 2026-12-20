module

public import VacuumTransport.HarmonicAnalysis.AngularIdealPartition

/-!
# The exterior of (M15) belongs to the smooth four-generator ideal

In each of the three regions we expand the principal outputs in matrix
units and the inputs in symmetric matrix units. The partition extends
the local coefficients by zero. On the product of unit spheres the
complement of the signed collar is exactly a sum of these three pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section
namespace VacuumTransport.AngularIdeal

open Microlocal Principal

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Y" => (Cov m × Cov m)

/-- Array-valued angular tests with three matrix component slots. -/
abbrev Tests (m : ℕ) := FI m → FI m → FI m → AngularFn m

/-- A sum of the three principal generators and the mixed one. -/
def expansion (b : LorentzMetric m) (Z₁ Z₂ Z₃ : Tests m) (X : FI m → AngularFn m)
    (A B C : FI m) : AngularFn m :=
  (∑ P, (Z₁ P B C).mul (lowDir b P A)) +
  (∑ P, (Z₂ A P C).mul (highDir b P B)) +
  (∑ P, (Z₃ A B P).mul (highDir b P C)) +
  (X A).mul (mixedDir b B C)

lemma expansion_apply (b : LorentzMetric m) (Z₁ Z₂ Z₃ : Tests m) (X : FI m → AngularFn m)
    (A B C : FI m) (e n : E) :
    (expansion b Z₁ Z₂ Z₃ X A B C).val e n =
      (∑ P, (Z₁ P B C).val e n * coefficient b P A e) +
      (∑ P, (Z₂ A P C).val e n * coefficient b P B n) +
      (∑ P, (Z₃ A B P).val e n * coefficient b P C n) +
      (X A).val e n * dP_g b (toCov n) (toCov e) (unit B) (unit C) := by
  simp only [expansion, Submodule.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, AngularFn.mul_apply, lowDir, highDir, mixedDir]

lemma linear_pop (b : LorentzMetric m) (e : E) (A : FI m) (L : Mat m → ℝ)
    (hadd : ∀ H K, L (H+K) = L H + L K) (hsmul : ∀ (c : ℝ) H, L (c • H) = c * L H) :
    L (Pop_g b (toCov e) (unit A)) = ∑ P, L (Eu P) * coefficient b P A e := by
  rw [mat_eq_sum_single (Pop_g b (toCov e) (unit A)), sum_of_additive L hadd]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hsmul, coefficient_pop, mul_comm]

/-- Localize a test to the interior of a region before using any local
coefficient with a denominator. -/
def localTest {U : Set Y} {χ : E × E → ℝ} (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ covPair ⁻¹' U) (W : AngularFn m)
    {F : Y → ℝ} (hF : ContDiffOn ℝ ∞ F U) : AngularFn m :=
  ⟨fun e n => W.val e n * extend U χ F (e,n),
    W.smooth.mul (extend_smooth hU hχ hs hF).contDiffOn⟩

lemma localTest_apply {U : Set Y} {χ : E × E → ℝ} (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ covPair ⁻¹' U) (W : AngularFn m)
    {F : Y → ℝ} (hF : ContDiffOn ℝ ∞ F U) (e n : E) :
    (localTest hU hχ hs W hF).val e n = W.val e n * χ (e,n) * F (toCov e, toCov n) := by
  simp only [localTest, extend_eq hs, covPair, mul_assoc]

theorem local_expansion (b : LorentzMetric m) {U : Set Y} {χ : E × E → ℝ}
    (T : SmoothIdealCoeffs b 1 0 U) (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ covPair ⁻¹' U) (W : AngularFn m) :
    ∃ (Z₁ Z₂ Z₃ : Tests m) (X : FI m → AngularFn m), ∀ A B C e n,
      (expansion b Z₁ Z₂ Z₃ X A B C).val e n =
        W.val e n * χ (e,n) * dMetricP_g b (unit A) (toCov n) (unit B) (unit C) := by
  refine ⟨fun P B C => localTest hU hχ hs W (T.smooth₁ (Eu P) (unit B) (unit C)),
    fun A P C => localTest hU hχ hs W (T.smooth₂ (unit A) (Eu P) (unit C)),
    fun A B P => localTest hU hχ hs W (T.smooth₃ (unit A) (unit B) (Eu P)),
    fun A => localTest hU hχ hs W (T.smooth_X (unit A)), fun A B C e n => ?_⟩
  rw [expansion_apply]
  simp only [localTest_apply, mul_assoc, ← Finset.mul_sum]
  by_cases hz : χ (e,n) = 0
  · simp [hz]
  have hp : (toCov e, toCov n) ∈ U := hs (subset_tsupport χ hz)
  have h := T.factor _ _ hp _ _ _ (unit_symm A) (unit_symm B) (unit_symm C)
  simp only [PsiUnred, one_mul, zero_mul, add_zero] at h
  have h₁ := T.trilinear₁ (toCov e) (toCov n)
  have h₂ := T.trilinear₂ (toCov e) (toCov n)
  have h₃ := T.trilinear₃ (toCov e) (toCov n)
  rw [linear_pop b e A (fun H => T.Θ₁ (toCov e) (toCov n) H (unit B) (unit C))
        (fun H K => h₁.add₁ H K _ _) (fun c H => h₁.smul₁ c H _ _),
      linear_pop b n B (fun H => T.Θ₂ (toCov e) (toCov n) (unit A) H (unit C))
        (fun H K => h₂.add₂ _ H K _) (fun c H => h₂.smul₂ c _ H _),
      linear_pop b n C (fun H => T.Θ₃ (toCov e) (toCov n) (unit A) (unit B) H)
        (fun H K => h₃.add₃ _ _ H K) (fun c H => h₃.smul₃ c _ _ H)] at h
  rw [h]
  ring

/-- The exterior component of (M15) is a finite sum of smooth elements of
the ideal at all unit pairs. No choice of charts or their cutoffs is needed
from the caller. -/
theorem exterior_expansion (b : LorentzMetric m) (hdim : (m:ℝ) ≠ 2) {a : Cov m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) :
    ∃ (Z₁ Z₂ Z₃ : Fin 3 → Tests m) (X : Fin 3 → FI m → AngularFn m),
      ∀ A B C e n, ‖e‖ = 1 → ‖n‖ = 1 →
        ((m15Test b ha hhom hodd (unit A) (unit B) (unit C)).exterior δ).val e n =
          (∑ i, expansion b (Z₁ i) (Z₂ i) (Z₃ i) (X i) A B C).val e n := by
  obtain ⟨U, χ, hU, hT, hχ, hs, hsum⟩ := outside_partition b hdim hδ
  choose Z₁ Z₂ Z₃ X heq using fun i => local_expansion b (Classical.choice (hT i))
    (hU i) (hχ i) (hs i) (exteriorWeight ha δ)
  refine ⟨Z₁, Z₂, Z₃, X, fun A B C e n he hn => ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, heq, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hw : (exteriorWeight ha δ).val e n * (∑ i, χ i (e,n)) =
      (exteriorWeight ha δ).val e n := by
    by_cases h : (e,n) ∈ outside m δ
    · rw [hsum _ h, mul_one]
    · rw [exteriorWeight_zero ha hδ hd he hn h, zero_mul]
  rw [hw]
  simp only [AngularFn.exterior, Submodule.coe_sub, Pi.sub_apply, AngularFn.collar, m15Test,
    psiAngular, Psi_g, exteriorWeight]
  ring

end VacuumTransport.AngularIdeal
