module

public import VacuumTransport.Atlas.CountableCover

/-!
# Global homogeneous observables

Each observable is given by continuous formulas in the charts,
homogeneous of degree two off the zero section and compatible
under the actual cotangent changes. Support is compact on the base.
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


local notation "E" => Rm m

abbrev Formula (m : ℕ) := ℕ → Rm m → Rm m → ℝ

def Supported (F : Formula m) (K : Set M) : Prop :=
  ∀ i, ∀ x ∈ (A.e i).target, (A.e i).symm x ∉ K → ∀ ξ : Rm m, ξ ≠ 0 → F i x ξ = 0

structure Observable (F : Formula m) : Prop where
  continuous : ∀ i, ContinuousOn (Function.uncurry (F i))
    ((A.e i).target ×ˢ ({0} : Set (Rm m))ᶜ)
  homogeneous : ∀ i, ∀ x ∈ (A.e i).target, ∀ ξ : Rm m, ξ ≠ 0 → ∀ t : ℝ, 0 < t →
    F i x (t • ξ) = t ^ 2 * F i x ξ
  overlap : ∀ i j, ∀ x ∈ (A.change i j).e.target, ∀ ξ : Rm m, ξ ≠ 0 →
    F i x ξ = F j ((A.change i j).e.symm x) ((A.change i j).fiber x ξ)
  compact : ∃ K, IsCompact K ∧ A.Supported F K

variable {A} {F G : Formula m} {K L : Set M}

lemma Supported.mono (h : A.Supported F K) (hsub : K ⊆ L) : A.Supported F L :=
  fun i x hx hn => h i x hx (fun hk => hn (hsub hk))

lemma Supported.add (hF : A.Supported F K) (hG : A.Supported G K) : A.Supported (F + G) K := by
  intro i x hx hk ξ hξ
  exact (congrArg₂ (· + ·) (hF i x hx hk ξ hξ) (hG i x hx hk ξ hξ)).trans (zero_add 0)

lemma Supported.smul (hF : A.Supported F K) (c : ℝ) : A.Supported (c • F) K := by
  intro i x hx hk ξ hξ
  change c * F i x ξ = 0
  rw [hF i x hx hk ξ hξ, mul_zero]

lemma Observable.add (hF : A.Observable F) (hG : A.Observable G) : A.Observable (F + G) := by
  refine ⟨fun i => (hF.continuous i).add (hG.continuous i), ?_, ?_, ?_⟩
  · intro i x hx ξ hξ t ht
    simp only [Pi.add_apply, hF.homogeneous i x hx ξ hξ t ht,
      hG.homogeneous i x hx ξ hξ t ht, mul_add]
  · intro i j x hx ξ hξ
    exact congrArg₂ (· + ·) (hF.overlap i j x hx ξ hξ) (hG.overlap i j x hx ξ hξ)
  obtain ⟨K,hK,hk⟩ := hF.compact
  obtain ⟨L,hL,hl⟩ := hG.compact
  exact ⟨_,hK.union hL,(hk.mono subset_union_left).add (hl.mono subset_union_right)⟩

lemma Observable.smul (hF : A.Observable F) (c : ℝ) : A.Observable (c • F) := by
  refine ⟨fun i => continuousOn_const.mul (hF.continuous i), ?_, ?_, ?_⟩
  · intro i x hx ξ hξ t ht
    change c * F i x (t • ξ) = _ * (c * F i x ξ)
    rw [hF.homogeneous i x hx ξ hξ t ht, mul_left_comm]
  · intro i j x hx ξ hξ
    exact congrArg (c * ·) (hF.overlap i j x hx ξ hξ)
  obtain ⟨K,hK,hk⟩ := hF.compact
  exact ⟨_,hK,hk.smul c⟩

variable (A)

def tests : Submodule ℝ (Formula m) where
  carrier := {F | A.Observable F}
  add_mem' hF hG := Observable.add hF hG
  smul_mem' c _ hF := Observable.smul hF c
  zero_mem' := by
    refine ⟨fun _ => continuousOn_const, ?_, ?_, ∅, isCompact_empty, ?_⟩
    · intros
      simp
    · intros
      rfl
    intro i x hx hk ξ hξ
    rfl

variable {A}

lemma test_observable (F : A.tests) : A.Observable F := F.property

end Cover

end VacuumTransport.Atlas
