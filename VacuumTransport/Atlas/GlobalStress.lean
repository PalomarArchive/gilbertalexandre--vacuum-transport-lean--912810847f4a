module

public import VacuumTransport.Atlas.GlobalTensor

/-!
# The global stress identity

The Einstein pairing is a finite sum of ordinary coordinate
integrals using any subordinate partition. Each summand is finite.
The identity with the global angular functional in particular gives
independence of the chosen localization.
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


open Transition
local notation "E" => Rm m

def tensorPiece (i : ℕ) (f : M → ℝ) (v : Tensor m) : E → Mat m :=
  (A.e i).target.indicator fun x => f ((A.e i).symm x) • v i x

variable {A} {i : ℕ} {f : M → ℝ} {v : Tensor m}

lemma tensorPiece_mem {x : E} (hx : x ∈ (A.e i).target) :
    A.tensorPiece i f v x = f ((A.e i).symm x) • v i x :=
  indicator_of_mem hx _

lemma tensorPiece_support :
    Function.support (A.tensorPiece i f v) ⊆ A.e i '' tsupport f := by
  intro x hx
  by_cases ht : x ∈ (A.e i).target
  · exact A.unchart_image ht (subset_tsupport _ (fun he => hx (by
      rw [tensorPiece_mem ht, he, zero_smul])))
  exact (hx (indicator_of_notMem ht _)).elim

lemma TestTensor.tensorPiece_properties (hv : A.TestTensor v) (hf : A.Weight i f) :
    Continuous (A.tensorPiece i f v) ∧ HasCompactSupport (A.tensorPiece i f v) ∧
    (∀ x, IsSymmM (A.tensorPiece i f v x)) ∧ tsupport (A.tensorPiece i f v) ⊆ (A.e i).target := by
  have hc := hf.compact.isCompact.image_of_continuousOn ((A.e i).continuousOn.mono hf.support)
  have hi : A.e i '' tsupport f ⊆ (A.e i).target :=
    image_subset_iff.mpr fun _ h => (A.e i).map_source (hf.support h)
  have hs : tsupport (A.tensorPiece i f v) ⊆ A.e i '' tsupport f :=
    closure_minimal tensorPiece_support hc.isClosed
  refine ⟨supported_continuous hc.isClosed (A.e i).open_target hi ?_ tensorPiece_support,
    hc.of_isClosed_subset (isClosed_tsupport _) hs, ?_, hs.trans hi⟩
  · exact ((hf.smooth.continuous.comp_continuousOn (A.e i).continuousOn_symm).smul
      (hv.continuous i)).congr fun _ hx => tensorPiece_mem hx
  intro x j k
  by_cases hx : x ∈ (A.e i).target
  · rw [tensorPiece_mem hx, Matrix.smul_apply, Matrix.smul_apply, hv.symmetric i x hx j k]
  simp [tensorPiece,hx]

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {r : Selection}
  {μ : ℕ → Measure (Xs m)}

lemma stress_piece :
    stressDensity (X i).g (A.tensorPiece i f v) = A.localize i f (stress X v) := by
  funext z
  by_cases hx : z.1 ∈ (A.e i).target
  · rw [localize_mem hx, stressDensity, tensorPiece_mem hx]
    simp only [stress, dqMetric_g, bdot_g, contr_g, contrI_smul_left, bdotI_smul_left, neg_neg]
  rw [localize_zero hx]
  exact stressDensity_zero _ (indicator_of_notMem hx _)

lemma Realized.stress_piece (h : A.Realized X r μ) (hv : A.TestTensor v) (hf : A.Weight i f) :
    Integrable (einDensity (X i).g (A.tensorPiece i f v)) ∧
    Integrable (A.localize i f (Cover.stress X v)) (μ i) ∧
    (∫ y, einDensity (X i).g (A.tensorPiece i f v) y) =
      ∫ z, A.localize i f (Cover.stress X v) z ∂μ i := by
  obtain ⟨hc,hk,hs,ht⟩ := hv.tensorPiece_properties hf
  have he := (h.solution i).stress _ hc hk hs (ht.trans (h.fixed.domains i).subset)
  rw [Cover.stress_piece] at he
  exact he

variable [T2Space M]

theorem Realized.stress (h : A.Realized X r μ) (hv : A.TestTensor v)
    {K : Set M} (hk : A.TensorSupported v K) {P : A.Partition} (hP : P.Covers K) :
    (∀ i ∈ P.s, Integrable (einDensity (X i).g (A.tensorPiece i (P.χ i) v))) ∧
      (∑ i ∈ P.s, ∫ y, einDensity (X i).g (A.tensorPiece i (P.χ i) v) y) =
        h.integral (h.fixed.stressTest hv) := by
  refine ⟨fun i hi => (h.stress_piece hv (P.cut i hi).toWeight).1, ?_⟩
  rw [h.integral_eq _ (hk.stress X) hP]
  exact Finset.sum_congr rfl fun i hi => (h.stress_piece hv (P.cut i hi).toWeight).2.2

end Cover

end VacuumTransport.Atlas
