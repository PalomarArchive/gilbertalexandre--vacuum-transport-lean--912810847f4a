module

public import VacuumTransport.Atlas.CountableCover
public import VacuumTransport.VacuumSequence.Partition

/-!
# Smooth cutoffs on a countable coordinate cover

A Euclidean plateau function supported inside the coordinate range
extends by zero to the base. Its regularity in every chart follows
from the smooth transitions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Cover

variable {M : Type*} [TopologicalSpace M] (A : Cover M m)


def SmoothFn (f : M → ℝ) : Prop :=
  ∀ j : ℕ, ContDiffOn ℝ ∞ (f ∘ (A.e j).symm) (A.e j).target

structure Weight (i : ℕ) (f : M → ℝ) : Prop where
  smooth : A.SmoothFn f
  compact : HasCompactSupport f
  support : tsupport f ⊆ (A.e i).source

structure Plateau (i : ℕ) (f : M → ℝ) : Prop extends A.Weight i f where
  bounds : ∀ x, f x ∈ Icc 0 1

variable {A} {i j : ℕ} {f g : M → ℝ}

lemma SmoothFn.continuous (hf : A.SmoothFn f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨j,hj⟩ := A.covers x
  have he : f =ᶠ[𝓝 x] (f ∘ (A.e j).symm) ∘ A.e j := by
    filter_upwards [(A.e j).open_source.eventually_mem hj] with y hy
    simp only [Function.comp_apply, (A.e j).left_inv hy]
  exact (((hf j).continuousOn.continuousAt ((A.e j).open_target.mem_nhds
    ((A.e j).map_source hj))).comp ((A.e j).continuousAt hj)).congr he.symm

lemma SmoothFn.mul (hf : A.SmoothFn f) (hg : A.SmoothFn g) :
    A.SmoothFn (fun x => f x * g x) :=
  fun j => (hf j).mul (hg j)

lemma SmoothFn.one_sub (hf : A.SmoothFn f) : A.SmoothFn (fun x => 1 - f x) :=
  fun j => contDiffOn_const.sub (hf j)

lemma Weight.mul (hf : A.Weight i f) (hg : A.SmoothFn g) :
    A.Weight i (fun x => f x * g x) :=
  ⟨hf.smooth.mul hg, hf.compact.mul_right, tsupport_mul_subset_left.trans hf.support⟩

lemma Plateau.cut (hf : A.Plateau i f) (hg : A.Plateau j g) :
    A.Plateau i (fun x => f x * (1 - g x)) := by
  refine ⟨hf.toWeight.mul hg.smooth.one_sub, ?_⟩
  intro x
  obtain ⟨h₁,h₂⟩ := hf.bounds x
  obtain ⟨h₃,h₄⟩ := hg.bounds x
  exact ⟨mul_nonneg h₁ (sub_nonneg.mpr h₄),
    (mul_le_of_le_one_right h₁ (sub_le_self _ h₃)).trans h₂⟩

lemma Weight.zero (hf : A.Weight i f) {x : M} (hx : x ∉ (A.e i).source) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.support h)

variable (A)

def extend (i : ℕ) (χ : Cut m) : M → ℝ :=
  (A.e i).source.indicator (χ.fn ∘ A.e i)

variable {A} {χ : Cut m}

lemma extend_mem {x : M} (hx : x ∈ (A.e i).source) :
    A.extend i χ x = χ (A.e i x) :=
  indicator_of_mem hx _

variable [T2Space M]

lemma extend_support (hχ : tsupport χ.fn ⊆ (A.e i).target) :
    tsupport (A.extend i χ) ⊆ (A.e i).symm '' tsupport χ.fn := by
  have hi := χ.compact.isCompact.image_of_continuousOn ((A.e i).continuousOn_symm.mono hχ)
  apply closure_minimal _ hi.isClosed
  intro x hx
  by_cases h : x ∈ (A.e i).source
  · exact ⟨A.e i x, subset_tsupport _ (fun he => hx ((extend_mem h).trans he)),
      (A.e i).left_inv h⟩
  exact (hx (indicator_of_notMem h _)).elim

lemma extend_smooth (hχ : tsupport χ.fn ⊆ (A.e i).target) :
    A.SmoothFn (A.extend i χ) := by
  intro j x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hi : (A.e j).symm x ∈ (A.e i).source
  · have hs : x ∈ (A.change i j).e.source := ⟨hx, hi⟩
    refine (χ.smooth.contDiffAt.comp x
      ((A.change i j).smooth.contDiffAt ((A.change i j).e.open_source.mem_nhds hs))).congr_of_eventuallyEq ?_
    filter_upwards [(A.change i j).e.open_source.eventually_mem hs] with y hy
    exact extend_mem (A.source_iff.mp hy).2
  have he : (A.e j).symm x ∉ tsupport (A.extend i χ) := by
    intro h
    obtain ⟨u,hu,he⟩ := extend_support hχ h
    exact hi (he ▸ (A.e i).map_target (hχ hu))
  have hc : ContDiffAt ℝ ∞ (fun _ => (0 : ℝ)) x := contDiffAt_const
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [((A.e j).continuousAt_symm hx).eventually
    ((isClosed_tsupport _).isOpen_compl.eventually_mem he)] with y hy
  change A.extend i χ ((A.e j).symm y) = 0
  exact image_eq_zero_of_notMem_tsupport hy


lemma extend_weight (hχ : tsupport χ.fn ⊆ (A.e i).target) : A.Weight i (A.extend i χ) := by
  have hi := χ.compact.isCompact.image_of_continuousOn ((A.e i).continuousOn_symm.mono hχ)
  refine ⟨extend_smooth hχ, hi.of_isClosed_subset (isClosed_tsupport _) (extend_support hχ),
    (extend_support hχ).trans ?_⟩
  exact image_subset_iff.mpr fun _ h => (A.e i).map_target (hχ h)

theorem plateau {K : Set M} (hK : IsCompact K) (hU : K ⊆ (A.e i).source) :
    ∃ f : M → ℝ, A.Plateau i f ∧ K ⊆ interior {x | f x = 1} := by
  have hc := hK.image_of_continuousOn ((A.e i).continuousOn.mono hU)
  have ht : A.e i '' K ⊆ (A.e i).target := image_subset_iff.mpr fun _ h =>
    (A.e i).map_source (hU h)
  obtain ⟨χ,hχ,h1,hb⟩ := plateau_in hc (A.e i).open_target ht
  refine ⟨A.extend i χ, ⟨extend_weight hχ, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ (A.e i).source
    · rw [extend_mem hx]
      exact hb _
    rw [extend, indicator_of_notMem hx]
    exact ⟨le_rfl,zero_le_one⟩
  · intro x hx
    have hp := mem_interior_iff_mem_nhds.mp (h1 (mem_image_of_mem (A.e i) hx))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [((A.e i).continuousAt (hU hx)).preimage_mem_nhds hp,
      (A.e i).open_source.eventually_mem (hU hx)] with y hy hs
    exact (extend_mem hs).trans hy

end Cover

end VacuumTransport.Atlas
