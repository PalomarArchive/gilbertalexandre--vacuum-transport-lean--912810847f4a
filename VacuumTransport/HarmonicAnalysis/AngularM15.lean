module

public import VacuumTransport.HarmonicAnalysis.AngularIdealExpansion
public import VacuumTransport.HarmonicAnalysis.MixedM21

/-!
# The separated angular limit vanishes for the frozen Einstein system

The full (M21) limit, after subtraction of the principal term and
extension from odd products, gives the fourth generator. The smooth
exterior expansion vanishes by all four identities. The signed collar
estimate then forces the tensor pairing itself to vanish.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

open Microlocal Principal Mixed AngularIdeal

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "J" => (Fin m × FI m)

namespace AngularExtraction

variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ}
  {w : ℕ → FI m → 𝓢(EuclideanSpace ℝ (Fin m),ℂ)} {p : ℝ}
  (X : AngularExtraction D (normalized w) I G)

/-- The mixed identity (J4) for unrestricted smooth tests, from the localized
system (M9) and the subprincipal limit (M21). -/
theorem mixed [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (A : FI m) (Ψ : AngularFn m) :
    ∑ P, ∑ Q, X.outer A P Q (Ψ.mul (mixedDir b P Q)) = 0 := by
  obtain ⟨M, hM, hu⟩ := H.lambda_bound_norm hp.le
  refine X.mixed_of_odd_products hG hM hu b A ?_ Ψ
  intro r f hr hh ho hf
  rw [← X.outer_variation hI b hp H hs]
  exact Mixed.M21_outer D hlow hp H (frozen_symm b) A hr (fun t ht x => hh t x ht)
    ho hf hI X hG

private lemma third_sum_zero {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℂ)
    (h : ∀ A B P, ∑ C, f A B C P = 0) : ∑ A, ∑ B, ∑ C, ∑ P, f A B C P = 0 := by
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun P _ => h A B P

private lemma second_sum_zero {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℂ)
    (h : ∀ A C P, ∑ B, f A B C P = 0) : ∑ A, ∑ B, ∑ C, ∑ P, f A B C P = 0 := by
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun C _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun P _ => h A C P

private lemma first_sum_zero {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℂ)
    (h : ∀ B C P, ∑ A, f A B C P = 0) : ∑ A, ∑ B, ∑ C, ∑ P, f A B C P = 0 := by
  rw [Finset.sum_comm]
  exact second_sum_zero _ h

theorem ideal_zero [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (Z₁ Z₂ Z₃ : Tests m) (Y : FI m → AngularFn m) :
    X.pairing (expansion b Z₁ Z₂ Z₃ Y) = 0 := by
  simp only [pairing, expansion, map_add, map_sum, Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_).trans
    (show (0:ℂ) + 0 + 0 + 0 = 0 by simp)
  · exact first_sum_zero _ fun R S P => X.principal_first hI b hp H hs P R S (Z₁ P R S)
  · exact second_sum_zero _ fun R S P => X.principal_second hI b hp H hs P R S (Z₂ R P S)
  · exact third_sum_zero _ fun R S P => X.principal_third hI hG b hp H hs P R S (Z₃ R S P)
  · exact Finset.sum_eq_zero fun A _ => X.mixed hI hG hlow b hp H hs A (Y A)

lemma pairing_sum {κ : Type*} [Fintype κ] (Φ : κ → Tests m) :
    X.pairing (fun A B C => ∑ i, Φ i A B C) = ∑ i, X.pairing (Φ i) := by
  have h (A B : FI m) : ∑ C, X.outer A B C (∑ i, Φ i A B C) =
      ∑ i, ∑ C, X.outer A B C (Φ i A B C) := by
    simp only [map_sum]
    rw [Finset.sum_comm]
  have h' (A : FI m) : ∑ B, ∑ C, X.outer A B C (∑ i, Φ i A B C) =
      ∑ i, ∑ B, ∑ C, X.outer A B C (Φ i A B C) := by
    simp only [h]
    rw [Finset.sum_comm]
  simp only [pairing, h']
  rw [Finset.sum_comm]

theorem exterior_M15 [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) {a : Cov m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) :
    X.pairing (fun A B C => (m15Test b ha hhom hodd (unit A) (unit B) (unit C)).exterior δ) = 0 := by
  have hdim : (m:ℝ) ≠ 2 := by
    have := D.dim
    exact_mod_cast (by omega : m ≠ 2)
  obtain ⟨Z₁, Z₂, Z₃, Y, heq⟩ := exterior_expansion b hdim ha hhom hodd hδ hd
  let Φ := fun i => expansion b (Z₁ i) (Z₂ i) (Z₃ i) (Y i)
  refine Eq.trans ?_ ((X.pairing_sum Φ).trans (Finset.sum_eq_zero fun i _ =>
    X.ideal_zero hI hG hlow b hp H hs (Z₁ i) (Z₂ i) (Z₃ i) (Y i)))
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => X.outer_congr A B C (heq A B C)

/-- The (M15) tensor vanishes in every simultaneous extracted limit
of the normalized sequence. -/
theorem M15 [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (hlow : D.low = bumpC) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) {a : Cov m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) :
    X.pairing (fun A B C => m15Test b ha hhom hodd (unit A) (unit B) (unit C)) = 0 := by
  obtain ⟨M, _, hu⟩ := H.lambda_bound_norm hp.le
  exact X.diagonal_M15 hG hu b ha hhom hodd unit fun _ hδ hd =>
    X.exterior_M15 hI hG hlow b hp H hs ha hhom hodd hδ hd

end AngularExtraction

/-- Ordinary convergence for any scalar sequence satisfying the (BA1)
reduction to the separated (M15) tensor. The only field assumptions are
those of the symmetric frozen system. -/
theorem M15_tendsto_of_BA1 (D : SepBands m) (hlow : D.low = bumpC)
    (b : LorentzMetric m) {p : ℝ} (hp : 3 < p)
    {w : ℕ → FI m → 𝓢(E,ℂ)} {B : ℕ → J → J → 𝓢(E,ℂ)}
    (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) {a : Cov m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) {L : ℕ → ℂ} {R : ℝ}
    (hBA : ∀ K : ℤ, 8 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ‖L i - Complex.I * (∑ A, ∑ B, ∑ C,
        D.action K (m15Test b ha hhom hodd (unit A) (unit B) (unit C))
          (normalized w i A) (normalized w i B) (normalized w i C))‖ ≤
        R * (2:ℝ)^(-K) + ε) : Tendsto L atTop (𝓝 0) := by
  obtain ⟨M, _, hu⟩ := H.lambda_bound_norm hp.le
  exact angular_tendsto_of_BA1 (u := normalized w) D hu
    (fun A B C => m15Test b ha hhom hodd (unit A) (unit B) (unit C)) hBA
    fun _ _ hI hG X => X.M15 hI hG hlow b hp H hs ha hhom hodd

end VacuumTransport
