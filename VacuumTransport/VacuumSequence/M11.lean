module

public import VacuumTransport.VacuumSequence.Components

/-!
# The fixed-cutoff cubic identities (M11)

The multiplier and all ordinary derivatives are evaluated on the actual
compact perturbations. A differentiated probe can grow, so the error
with two small amplitudes is integrated by parts before taking the
limit. The only analytic input about multiplier commutators is (M7).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable {g : Rm m → Mat m}
variable (hg : ∀ i j, Smooth fun x => g x i j) (hne : ∀ x, (g x).det ≠ 0)

def multiply (ζ : Cut m) (u : FI m → Cut m) : FI m → Cut m :=
  fun P => ζ.mul (u P).smooth

def probe (a : Angular m) (χ φ : Cut m) (u : FI m → Cut m) : FI m → Cut m :=
  fun P => skew a χ φ (u P)

include hg hne in
lemma contracted_rem {K : Set (Rm m)} (hK : IsCompact K)
    {f : FI m → Slot m → Slot m → ℕ → Rm m → ℝ}
    (hz : ∀ T I J k x, x ∉ K → f T I J k x = 0)
    (hr : ∀ T I J (c : Cut m), Remainder (fun k x => c x * f T I J k x)) :
    Remainder (fun k x =>
      ∑ T, ∑ I, ∑ J, dEntry (g x) (Eu T) I J * f T I J k x) := by
  obtain ⟨θ,hθ⟩ := enclosing_cut hK
  refine Remainder.sum fun T => Remainder.sum fun I => Remainder.sum fun J => ?_
  let c := θ.mul (smooth_dC_entry hg hne (Eu T) (basisArr I) (basisArr J))
  refine (hr T I J c).congr fun k x => ?_
  by_cases hx : x ∈ K
  · change θ x * _ * _ = _
    rw [hθ _ hx, one_mul]
    rfl
  · rw [hz T I J k x hx, mul_zero, mul_zero]

variable [NeZero m]

lemma skew_D_zero (a : Angular m) (u : Cut m) {χ φ : Cut m} {x : Rm m}
    (hχ : x ∉ tsupport χ.fn) (hφ : x ∉ tsupport φ.fn) (r : Fin m) :
    D r (skew a χ φ u) x = 0 := by
  rw [D_skew, skew_zero _ _ (Cut.zero hχ) (Cut.zero hφ),
    skew_zero _ _ (show χ.diff r x = 0 from Cut.D_zero hχ r) (Cut.zero hφ),
    skew_zero _ _ (Cut.zero hχ) (show φ.diff r x = 0 from Cut.D_zero hφ r), add_zero, add_zero]

variable {w : ℕ → FI m → Cut m} (hw : ∀ P, Controlled (fun k => w k P))
variable (a : Angular m) (χ φ ζ : Cut m)

include hg hne hw

lemma skew_remainder :
    Remainder (fun k x => testedDensity g (w k) (probe a χ φ (w k)) x -
      (χ x * φ x) * cubicDensity g a (w k) x) := by
  let f := fun (T : FI m) (I J : Slot m) k x =>
    testedVertex (w k T) (w k I.1) (w k J.1) (skew a χ φ (w k T)) (skew a χ φ (w k J.1))
      I.2 J.2 x - (χ x * φ x) * vertex (w k T) (w k I.1) (w k J.1) I.2 J.2 a x
  have hz : ∀ T I J k x, x ∉ tsupport χ.fn ∪ tsupport φ.fn → f T I J k x = 0 := by
    intro T I J k x hx
    obtain ⟨hχ,hφ⟩ := not_or.mp hx
    simp only [f, testedVertex, skew_zero _ _ (Cut.zero hχ) (Cut.zero hφ),
      skew_D_zero _ _ hχ hφ, Cut.zero hχ, zero_mul, mul_zero, add_zero, sub_zero]
  have hr : ∀ T I J (b : Cut m), Remainder (fun k x => b x * f T I J k x) := fun T I J b =>
    ((LBound.cut b ∞).mul_null (r := 1)
      ((hw T).skew_slots a χ (hw I.1) (hw J.1) φ I.2 J.2)).rem
  refine (contracted_rem hg hne (χ.compact.union φ.compact) hz hr).congr fun k x => ?_
  rw [tested_components, cubic_components]
  simp only [Finset.mul_sum, ← sum_sub_distrib, f, probe]
  exact sum_congr rfl fun T _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

lemma cutoff_remainder :
    Remainder (fun k x => cubicDensity g a (multiply ζ (w k)) x -
      ζ x ^ 3 * cubicDensity g a (w k) x) := by
  let f := fun (T : FI m) (I J : Slot m) k x =>
    vertex (ζ.mul (w k T).smooth) (ζ.mul (w k I.1).smooth) (ζ.mul (w k J.1).smooth) I.2 J.2 a x -
      ζ x ^ 3 * vertex (w k T) (w k I.1) (w k J.1) I.2 J.2 a x
  have hz : ∀ T I J k x, x ∉ tsupport ζ.fn → f T I J k x = 0 := by
    intro T I J k x hx
    have h0 : ∀ u : Cut m, D I.2 (ζ.mul u.smooth) x = 0 := fun u => by
      change D I.2 (fun y => ζ y * u y) x = 0
      rw [D_mul ζ.smooth u.smooth, Cut.zero hx, Cut.D_zero hx, zero_mul, zero_mul, add_zero]
    simp only [f, vertex, h0, Cut.zero hx, mul_zero, zero_mul, add_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hr : ∀ T I J (b : Cut m), Remainder (fun k x => b x * f T I J k x) := by
    intro T I J b
    have h1 := ((LBound.cut b ∞).mul_null (r := 1)
      ((hw T).first_slot a ζ (hw I.1) (hw J.1) I.2 J.2)).rem
    have h2 := (hw T).second_slot a ζ (hw I.1) (hw J.1) b I.2 J.2
    exact (h1.add (h2.scale 2)).congr fun k x => by simp only [f,vertex]; ring
  refine (contracted_rem hg hne ζ.compact hz hr).congr fun k x => ?_
  rw [cubic_components, cubic_components]
  simp only [Finset.mul_sum, ← sum_sub_distrib, f, multiply]
  exact sum_congr rfl fun T _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

/-- First cutoff identity, for the compact skew test. -/
theorem skew_to_cubic (hχ : ∀ x ∈ tsupport φ.fn, χ x = 1) :
    Tendsto (fun k =>
      (∫ x, testedDensity g (w k) (probe a χ φ (w k)) x) -
        ∫ x, φ x * cubicDensity g a (w k) x) atTop (𝓝 0) := by
  refine Remainder.limit_sub (fun k => tested_integrable hg hne _ _)
    (fun k => φ.left (cubic_continuous hg hne a (w k))) ?_
  refine (skew_remainder hg hne hw a χ φ).congr fun k x => ?_
  by_cases hx : x ∈ tsupport φ.fn
  · rw [hχ _ hx, one_mul]
  · rw [Cut.zero hx, mul_zero]

/-- The cubic may be localized by putting one copy of ζ on each input.
The sequence, ordinary derivatives and Fourier multiplier are unchanged. -/
theorem m11 :
    Tendsto (fun k => (∫ x, ζ x ^ 3 * cubicDensity g a (w k) x) -
      cubic g a (multiply ζ (w k))) atTop (𝓝 0) := by
  let ζ3 : Cut m := ⟨fun x => ζ x ^ 3, ζ.smooth.pow 3, HasCompactSupport.intro ζ.compact
    (fun x hx => by simp [Cut.zero hx])⟩
  have h := Remainder.limit_sub
    (fun k => cubic_integrable hg hne a (multiply ζ (w k)))
    (fun k => ζ3.left (cubic_continuous hg hne a (w k))) (cutoff_remainder hg hne hw a ζ)
  have h' := h.neg
  rw [neg_zero] at h'
  exact h'.congr fun k => neg_sub _ _

end VacuumTransport.Microlocal.VacuumSequence
