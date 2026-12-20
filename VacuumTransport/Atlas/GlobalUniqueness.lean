module

public import VacuumTransport.Atlas.GlobalSupport

/-!
# Uniqueness from the individual chart formulas

Agreement on all observables supported inside a single chart
determines the global linear functional. The comparison also handles
the freedom of extending formulas outside their chart domains.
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


def weightFormula (f : M → ℝ) (F : Formula m) : Formula m :=
  fun i x ξ => f ((A.e i).symm x) * F i x ξ

/-- Each single-chart observable has its ordinary finite integral
in that chart. No global partition is mentioned here. -/
def Represents (μ : ℕ → Measure (Xs m)) (L : A.tests →ₗ[ℝ] ℝ) : Prop :=
  ∀ F : A.tests, ∀ K : Set M, IsCompact K → A.Supported F K →
    ∀ i, K ⊆ (A.e i).source →
      Integrable (fun z : Xs m => F.val i z.1 z.2) (μ i) ∧
        L F = ∫ z, F.val i z.1 z.2 ∂μ i

variable {A} {F : Formula m} {i : ℕ} {f : M → ℝ}

lemma weightFormula_supported (A : Cover M m) (f : M → ℝ) (F : Formula m) :
    A.Supported (A.weightFormula f F) (tsupport f) := by
  intro j x _ hx ξ _
  rw [weightFormula,image_eq_zero_of_notMem_tsupport hx,zero_mul]

lemma Weight.observable (hf : A.Weight i f) (hF : A.Observable F) :
    A.Observable (A.weightFormula f F) := by
  refine ⟨?_, ?_, ?_, _, hf.compact, A.weightFormula_supported f F⟩
  · intro j
    have hm : MapsTo Prod.fst ((A.e j).target ×ˢ ({0} : Set (Rm m))ᶜ) (A.e j).target :=
      fun _ h => h.1
    exact (((hf.smooth j).continuousOn).comp continuous_fst.continuousOn hm).mul (hF.continuous j)
  · intro j x hx ξ hξ t ht
    simp only [weightFormula, hF.homogeneous _ x hx ξ hξ t ht]
    ring
  · intro j k x hx ξ hξ
    simp only [weightFormula, A.position hx, hF.overlap j k x hx ξ hξ]

variable {μ : ℕ → Measure (Xs m)} {L L' : A.tests →ₗ[ℝ] ℝ}

lemma Represents.agree (h : A.Represents μ L) (h' : A.Represents μ L')
    (F : A.tests) {K : Set M} (hK : IsCompact K) (hf : A.Supported F K)
    {i : ℕ} (hi : K ⊆ (A.e i).source) : L F = L' F :=
  (h F K hK hf i hi).2.trans (h' F K hK hf i hi).2.symm

variable [T2Space M]

theorem Represents.unique (h : A.Represents μ L) (h' : A.Represents μ L') :
    L = L' := by
  classical
  ext F
  obtain ⟨K,hK,hf⟩ := (test_observable F).compact
  obtain ⟨P,hP⟩ := A.partition hK
  let G : ℕ → A.tests := fun j => if hj : j ∈ P.s then
      ⟨A.weightFormula (P.χ j) F,(P.cut j hj).toWeight.observable (test_observable F)⟩
    else 0
  have he (j) (hj : j ∈ P.s) : (G j).val = A.weightFormula (P.χ j) F := by
    simp only [G,dite_eq_left hj]
  have hs : L (∑ j ∈ P.s, G j) = L' (∑ j ∈ P.s, G j) := by
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine h.agree h' _ (P.cut j hj).compact ?_ (P.cut j hj).support
    rw [he j hj]
    exact A.weightFormula_supported _ _
  have hd : A.Supported (F - ∑ j ∈ P.s, G j).val ∅ := by
    intro i x hx _ ξ hξ
    rw [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    have ht : (∑ j ∈ P.s, (G j).val i x ξ) =
        (∑ j ∈ P.s, P.χ j ((A.e i).symm x)) * F.val i x ξ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [he j hj]; rfl
    rw [ht]
    by_cases hk : (A.e i).symm x ∈ K
    · rw [hP.sum_eq hk,one_mul,sub_self]
    rw [hf i x hx hk ξ hξ,mul_zero,sub_self]
  have heq := h.agree h' _ isCompact_empty hd (empty_subset (A.e 0).source)
  rw [map_sub,map_sub,hs] at heq
  linarith only [heq]

theorem Realized.represents [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p}
    {r : Selection} (h : A.Realized X r μ) : A.Represents μ h.integral :=
  fun F _ hK hf _ hi => h.integral_on_chart F hK hf hi

end Cover

end VacuumTransport.Atlas
