module

public import VacuumTransport.Controls.BeatPullbackTest
public import VacuumTransport.Controls.BeatPullbackResonance

/-!
# A nonzero ordered resonance and its failed high-slot exchange

The support restrictions isolate the ordered triple (+a, +b, −c).
In the reflected action the middle slot carries the (2,2) polarization,
which vanishes on both signs of the b frequency.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open Microlocal Microlocal.VacuumSequence FlatCubic

local notation "E" => Rm 4
local notation "S" => 𝓢(E, ℂ)

variable {t r : ℝ} (χ : Cut 4) (D : SepBands 4) (K : ℤ) {Ψ : AngularFn 4}


open SquareModes
local notation "ω" => SquareModes.freq

lemma contribution_zero (P Q R : FI 4) (ht : 0 < t) (i k l : Label)
    (h : Ψ.val (dirN (ω t i)) (dirN (ω t k)) = 0) :
    contribution χ D K Ψ P Q R t i k l = 0 := by
  simp only [contribution,SepBands.symbol,sepSym_eq_mul D.low D.band K (angularTest Ψ.val)]
  simp [angularTest,h,ne_zero ht.ne']

lemma select (P Q R : FI 4) (ht : 0 < t)
    (h : ∀ i k : Label, ¬ (i = (0,true) ∧ k = (1,true)) →
      Ψ.val (dirN (ω t i)) (dirN (ω t k)) = 0) :
    pairing χ D K Ψ P Q R t = contribution χ D K Ψ P Q R t (0,true) (1,true) (2,false) := by
  unfold pairing
  rw [Finset.sum_eq_single_of_mem (0,true) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (1,true) (Finset.mem_univ _)]
    · apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      intro l _ hl
      have hn : ω t (0,true) + ω t (1,true) + ω t l ≠ 0 := fun hs =>
        hl (injective ht.ne' (eq_neg_of_add_eq_zero_right hs))
      simp [contribution,hn]
    · exact fun k _ hk => Finset.sum_eq_zero fun l _ =>
        contribution_zero χ D K P Q R ht _ _ l (h _ _ (fun hp => hk hp.2))
  · exact fun i _ hi => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
      contribution_zero χ D K P Q R ht _ _ l (h _ _ (fun hp => hi hp.1))

/-- The coefficient remaining after removing the third polarization.
The factor of four comes from the three cosines and the factor two in
the (2,2)-entry of the first polarization. -/
def amplitude (t : ℝ) : ℂ :=
  D.weight K (A t) B * (t:ℂ)^2 * (‖C t‖:ℂ) / 4 * (∫ x, χ.sch x ^ 3)

lemma polar_A (t : ℝ) : polar (A t) (2,2) = 2*t := by
  simp [polar,A,Endpoint.axis,ev]; ring

lemma polar_B : polar B (1,2) = 1 := by simp [polar,B,Endpoint.axis,ev]

lemma polar_B_zero : polar B (2,2) = 0 := by simp [polar,B,Endpoint.axis,ev]

lemma polar_C (t : ℝ) : polar (C t) (2,2) = 2*t := by
  simp [polar,A,B,C,Endpoint.axis,ev]; ring

lemma norm_A (ht : 0 < t) : ‖A t‖ = t := by
  rw [A,norm_smul,Real.norm_eq_abs,abs_of_pos ht,ev_unit,mul_one]

lemma selected_entry (R : FI 4) (ht : 0 < t)
    (h : ∀ i k : Label, ¬ (i = (0,true) ∧ k = (1,true)) →
      Ψ.val (dirN (ω t i)) (dirN (ω t k)) = 0) :
    pairing χ D K Ψ (2,2) (1,2) R t =
      amplitude χ D K t * (Ψ.val (ev 2) B : ℂ) * (polar (C t) R : ℂ) := by
  rw [select χ D K _ _ _ ht h]
  have hz : ω t (0,true) + ω t (1,true) + ω t (2,false) = 0 := add_neg_cancel (C t)
  have hn : A t ≠ 0 ∧ B ≠ 0 := ⟨ne_zero ht.ne' (0,true),ne_zero ht.ne' (1,true)⟩
  rw [contribution,ite_eq_left hz]
  change D.symbol K Ψ (A t) B * coeffL (A t) (2,2) * coeffL B (1,2) *
    coeffL (C t) R * _ = _
  rw [SepBands.symbol,sepSym_eq_mul,angularTest,ite_eq_left hn,dir_A ht,dir_B,amplitude]
  simp only [SepBands.weight,coeffL,polar_A,polar_B,norm_A ht,show ‖B‖ = 1 from ev_unit 1]
  push_cast
  ring

lemma Isolates.center (hΨ : Isolates t r Ψ) (ht : 0 < t) : Ψ.val (ev 2) B = 1 := by
  rw [← dir_A ht,← dir_B]
  exact (hΨ.values (0,true) (1,true)).trans (ite_eq_left ⟨rfl,rfl⟩)

lemma Isolates.entry (hΨ : Isolates t r Ψ) (R : FI 4) (ht : 0 < t) :
    pairing χ D K Ψ (2,2) (1,2) R t = amplitude χ D K t * (polar (C t) R : ℂ) := by
  have he := hΨ.center ht
  rw [selected_entry χ D K R ht (fun i k h => by rw [hΨ.values,ite_eq_right h]),
    he,Complex.ofReal_one,mul_one]

lemma Isolates.entry_mul (hΨ : Isolates t r Ψ) (R : FI 4) (ht : 0 < t) (Φ : AngularFn 4) :
    pairing χ D K (Ψ.mul Φ) (2,2) (1,2) R t =
      amplitude χ D K t * (Φ.val (ev 2) B : ℂ) * (polar (C t) R : ℂ) := by
  have he := hΨ.center ht
  rw [selected_entry χ D K R ht,AngularFn.mul_apply,he,one_mul]
  exact fun i k h => by rw [AngularFn.mul_apply,hΨ.values,ite_eq_right h,zero_mul]

private lemma reverse_carrier (t : ℝ) (k : Label) :
    ω t (k.1,!k.2) = -ω t k := by
  cases h : k.2 <;> simp [SquareModes.freq,h]

lemma Isolates.reflected (hΨ : Isolates t r Ψ) (P R : FI 4) (ht : 0 < t) :
    pairing χ D K Ψ.flipHigh P (2,2) R t = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases hk : k.1 = 1
  · have hz : weightsL t (2,2) k = 0 := by
      rw [weightsL,hk]
      change coeffL B (2,2) = 0
      simp [coeffL,polar_B_zero]
    simp [contribution,hz]
  · apply contribution_zero χ D K _ _ _ ht
    rw [AngularFn.flipHigh_apply,← dirN_negate,← reverse_carrier,hΨ.values]
    exact ite_eq_right fun h => hk (congrArg Prod.fst h.2)

end VacuumTransport.Beats.Exchange
