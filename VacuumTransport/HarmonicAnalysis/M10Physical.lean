module

public import VacuumTransport.HarmonicAnalysis.M10Coordinates
public import VacuumTransport.HarmonicAnalysis.M10Vertex

/-!
# The physical cubic equals its normalized angular form

The cyclic permutations act on the conservation plane by measure-preserving
maps. Their average produces the full three-slot vertex and the factor 1/3.
The axes are handled by oddness before cancelling the three radii.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric FourierTransform Finset
open scoped ComplexConjugate SchwartzMap Matrix
namespace VacuumTransport.FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence
variable {m : ℕ}
local notation "E" => Rm m

lemma undivided_rot (a : Angular m) (u v w : Cut m) (p : E × E) :
    undivided a v w u (rPlane p) = undivided a u v w p := by
  simp only [undivided, rPlane_apply, third_rot, Complex.ofReal_add]
  ring

lemma testSum_axes (a : Angular m) {p : E × E} (hp : p ∉ regularPlane) :
    testSum a p = 0 := by
  have h : a 0 = 0 := by
    have h := a.odd 0
    rw [neg_zero] at h
    linarith
  by_cases h₁ : p.1 = 0
  · simp [testSum, third, h₁, h, a.odd]
  by_cases h₂ : p.2 = 0
  · simp [testSum, third, h₂, h, a.odd]
  have h₃ : third p = 0 := Classical.byContradiction fun he => hp ⟨h₁, h₂, he⟩
  have h₄ : p.1 = -p.2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h₃)
  rw [testSum, h₃, h, h₄, a.odd]
  ring

variable [NeZero m]

lemma renormalize (b : LorentzMetric m) (a : Angular m) (A B C : FI m)
    (u v w : Cut m) (p : E × E) :
    undivided a u v w p * (-vertex b A B C p.1 p.2 (third p) : ℝ) =
      Complex.I * (m14 b a A B C p.1 p.2 * lamDensity u.sch p.1 *
        lamDensity v.sch p.2 * lamDensity w.sch (third p)) := by
  have hr : m14 b a A B C p.1 p.2 * (mass p : ℂ) =
      (testSum a p : ℂ) * (vertex b A B C p.1 p.2 (third p) : ℂ) := by
    by_cases hp : p ∈ regularPlane
    · rw [m14_eq, ← Complex.ofReal_mul, div_mul_cancel₀ _ (mass_ne_zero hp),
        Complex.ofReal_mul]
    · rw [m14_zero _ _ _ _ _ hp, testSum_axes a hp, Complex.ofReal_zero, zero_mul, zero_mul]
  simp only [testSum, mass, Complex.ofReal_mul] at hr
  simp only [undivided, lamDensity, ← SchwartzMap.fourier_coe, Complex.ofReal_neg]
  linear_combination (norm := ring) (Complex.I * (2 * Real.pi : ℂ)^3 *
    𝓕 u.sch p.1 * 𝓕 v.sch p.2 * 𝓕 w.sch (third p)) * (-hr)

lemma cyclic_blocks (b : LorentzMetric m) (a : Angular m) (w : FI m → Cut m)
    (A B C : FI m) (p : E × E) :
    freqBlock b.mat a w A B C p + freqBlock b.mat a w B C A (rPlane p) +
      freqBlock b.mat a w C A B (rPlane (rPlane p)) =
    Complex.I * (m14 b a A B C p.1 p.2 * lamDensity (w A).sch p.1 *
      lamDensity (w B).sch p.2 * lamDensity (w C).sch (third p)) := by
  rw [← renormalize, freqBlock, freqBlock, freqBlock, undivided_rot,
    undivided_rot, undivided_rot, ← mul_add, ← mul_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  simp only [rPlane_apply, third_rot, third_rot', pairedCoeff, vertex]
  exact congrArg (fun r : ℝ => undivided a (w A) (w B) (w C) p * (r : ℂ))
    (Vcyc_rankOne b _ _ _ (Principal.unit_symm _) (Principal.unit_symm _) (Principal.unit_symm _))

lemma integral_blocks (b : LorentzMetric m) (a : Angular m) (w : FI m → Cut m)
    (A B C : FI m) :
    (∫ p, freqBlock b.mat a w A B C p) + (∫ p, freqBlock b.mat a w B C A p) +
      (∫ p, freqBlock b.mat a w C A B p) =
    Complex.I * act (m14 b a A B C) (w A).sch (w B).sch (w C).sch := by
  have hi := fun D₁ D₂ D₃ => (match_block b.mat a w D₁ D₂ D₃).freq
  have h₂ := rPlane_preserving.integrable_comp_of_integrable (hi B C A)
  have h₃ := rPlane_preserving.integrable_comp_of_integrable
    (rPlane_preserving.integrable_comp_of_integrable (hi C A B))
  unfold act
  rw [← integral_const_mul]
  simp_rw [← cyclic_blocks b a w A B C]
  rw [integral_add, integral_add]
  · rw [rPlane_preserving.integral_comp' (freqBlock b.mat a w B C A),
      rPlane_preserving.integral_comp' (fun p => freqBlock b.mat a w C A B (rPlane p)),
      rPlane_preserving.integral_comp']
  · exact hi A B C
  · exact h₂
  · exact (hi A B C).add h₂
  · exact h₃

lemma sum_cycle {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℂ) :
    ∑ A, ∑ B, ∑ C, f B C A = ∑ A, ∑ B, ∑ C, f A B C := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Exact (M10)–(M14) transformation on the symmetric compact fields. -/
theorem cubic_eq (b : LorentzMetric m) (a : Angular m) (w : FI m → Cut m)
    (hs : ∀ i j, (w (i,j)).sch = (w (j,i)).sch) :
    (cubic (fun _ => b.mat) a w : ℂ) =
    Complex.I / 3 * ∑ A, ∑ B, ∑ C, act (m14 b a A B C) (w A).sch (w B).sch (w C).sch := by
  let f := fun A B C => ∫ p, freqBlock b.mat a w A B C p
  have e : ∑ A, ∑ B, ∑ C, (f A B C + f B C A + f C A B) =
      Complex.I * ∑ A, ∑ B, ∑ C, act (m14 b a A B C) (w A).sch (w B).sch (w C).sch := by
    simp only [mul_sum]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ =>
      sum_congr rfl fun C _ => integral_blocks b a w A B C
  simp only [sum_add_distrib] at e
  rw [sum_cycle (fun A B C => f B C A), sum_cycle f] at e
  rw [match_cubic b.mat a w hs, div_mul_eq_mul_div, ← e]
  change (∑ A, ∑ B, ∑ C, f A B C) = _
  ring

end VacuumTransport.FlatCubic
end
