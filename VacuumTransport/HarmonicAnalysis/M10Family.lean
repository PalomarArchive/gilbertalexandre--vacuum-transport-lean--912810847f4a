module

public import VacuumTransport.HarmonicAnalysis.M10Action

/-!
# Tensor contractions on the frequency plane

Cyclic rotation preserves a fully contracted integral. It therefore suffices
to prove estimates and principal cancellation in the first slot, without
introducing additional hypotheses about the principal residuals.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)


abbrev TriFamily (d : ℕ) :=
  FI d → FI d → FI d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ

def BoundedFamily (F : TriFamily m) : Prop := ∀ A B C, BoundedTri (F A B C)

def finSum (F : TriFamily m) (w : FI m → S) : ℂ :=
  ∑ A, ∑ B, ∑ C, act (F A B C) (w A) (w B) (w C)

def cyclic (F : TriFamily m) : TriFamily m :=
  fun A B C ξ η => F B C A η (third (ξ,η))

lemma BoundedFamily.cycle {F : TriFamily m} (h : BoundedFamily F) : BoundedFamily (cyclic F) :=
  fun A B C => (h B C A).rot

lemma BoundedFamily.add {F G : TriFamily m} (h : BoundedFamily F) (k : BoundedFamily G) :
    BoundedFamily (F + G) := fun A B C => (h A B C).add (k A B C)

lemma BoundedFamily.sum {ι : Type*} {s : Finset ι} {F : ι → TriFamily m}
    (h : ∀ i ∈ s, BoundedFamily (F i)) : BoundedFamily (∑ i ∈ s, F i) := by
  intro A B C
  have he : (∑ i ∈ s, F i) A B C = fun ξ η => ∑ i ∈ s, F i A B C ξ η := by
    funext ξ η
    simp only [Finset.sum_apply]
  rw [he]
  exact BoundedTri.sum (fun i hi => h i hi A B C)

lemma sum_rotate {ι : Type*} [Fintype ι] (v : ι → ι → ι → ℂ) :
    (∑ A, ∑ B, ∑ C, v B C A) = ∑ A, ∑ B, ∑ C, v A B C := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma finSum_cyclic (F : TriFamily m) (w : FI m → S) :
    finSum (cyclic F) w = finSum F w := by
  unfold finSum cyclic
  simp only [act_rot]
  exact sum_rotate (fun A B C => act (F A B C) (w A) (w B) (w C))

lemma finSum_add [NeZero m] {F G : TriFamily m} (h : BoundedFamily F) (k : BoundedFamily G)
    (w : FI m → S) : finSum (F + G) w = finSum F w + finSum G w := by
  unfold finSum
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => ?_
  exact act_add (h A B C) (k A B C) _ _ _

lemma finSum_sum [NeZero m] {ι : Type*} {s : Finset ι} {F : ι → TriFamily m}
    (h : ∀ i ∈ s, BoundedFamily (F i)) (w : FI m → S) :
    finSum (∑ i ∈ s, F i) w = ∑ i ∈ s, finSum (F i) w := by
  unfold finSum
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  have he : (∑ i ∈ s, F i) A B C = fun ξ η => ∑ i ∈ s, F i A B C ξ η := by
    funext ξ η
    simp only [Finset.sum_apply]
  rw [he]
  exact act_sum (fun i hi => h i hi A B C) _ _ _

/-- Vanishing is tracked after contraction of all tensor indices. Individual
components need not tend to zero before the principal contraction. -/
structure Vanishes (w : ℕ → FI m → S) (F : TriFamily m) : Prop where
  bdd : BoundedFamily F
  lim : Tendsto (fun i => finSum F (w i)) atTop (𝓝 0)

lemma Vanishes.cycle {w : ℕ → FI m → S} {F : TriFamily m} (h : Vanishes w F) :
    Vanishes w (cyclic F) :=
  ⟨h.bdd.cycle, by simpa only [finSum_cyclic] using h.lim⟩

lemma Vanishes.add [NeZero m] {w : ℕ → FI m → S} {F G : TriFamily m}
    (h : Vanishes w F) (k : Vanishes w G) : Vanishes w (F + G) :=
  ⟨h.bdd.add k.bdd, by simpa only [finSum_add h.bdd k.bdd, add_zero] using h.lim.add k.lim⟩

lemma Vanishes.sum [NeZero m] {w : ℕ → FI m → S} {ι : Type*} {s : Finset ι}
    {F : ι → TriFamily m} (h : ∀ i ∈ s, Vanishes w (F i)) : Vanishes w (∑ i ∈ s, F i) := by
  have hb (i : ι) (hi : i ∈ s) := (h i hi).bdd
  refine ⟨BoundedFamily.sum hb, ?_⟩
  simp only [finSum_sum hb]
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum s (fun i hi => (h i hi).lim)

def turn (p : E × E) : E × E := (p.2,third p)

lemma turn_smooth : ContDiff ℝ ∞ (turn (m := m)) := contDiff_snd.prodMk third_smooth

lemma turn_sq (p : E × E) : turn (turn p) = (third p,p.1) := Prod.ext rfl (third_rot p)

lemma turn_cube (p : E × E) : turn (turn (turn p)) = p := by
  rw [turn_sq p]
  exact Prod.ext rfl (third_rot' p)

lemma turn_smul (r : ℝ) (p : E × E) : turn (r • p) = r • turn p :=
  Prod.ext rfl (third_dil r p)

lemma turn_regular {p : E × E} : turn p ∈ regularPlane ↔ p ∈ regularPlane := by
  change p.2 ≠ 0 ∧ third p ≠ 0 ∧ third (p.2,third p) ≠ 0 ↔
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ third p ≠ 0
  rw [third_rot]
  tauto

lemma PlaneSymbol.turn {σ : E × E → ℂ} (h : PlaneSymbol σ) : PlaneSymbol (σ ∘ turn) where
  smooth := h.smooth.comp turn_smooth.contDiffOn (fun _ hp => turn_regular.mpr hp)
  scale r hr p hp := by
    rw [Function.comp_apply, Function.comp_apply, turn_smul]
    exact h.scale r hr _ (turn_regular.mpr hp)

lemma cut_turn (K : ℤ) (σ : E × E → ℂ) (p : E × E) :
    cut K (σ ∘ turn) p.1 p.2 = cut K σ (turn p).1 (turn p).2 := by
  rw [cut, cut, Prod.mk.eta, Prod.mk.eta]
  by_cases hp : p ∈ regularPlane
  · rw [ite_eq_left hp, ite_eq_left (turn_regular.mpr hp), Function.comp_apply, rest_cycle]
    change _ = rest K p.2 (third p) (third (p.2,third p)) * _
    rw [third_rot]
  rw [ite_eq_right hp, ite_eq_right (mt turn_regular.mp hp)]

end FlatCubic

end VacuumTransport
end
