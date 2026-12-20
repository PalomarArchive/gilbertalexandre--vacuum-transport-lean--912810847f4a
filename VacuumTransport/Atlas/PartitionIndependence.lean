module

public import VacuumTransport.Atlas.LocalEvaluation
public import VacuumTransport.Atlas.CoverPartition

/-!
# Independence of the finite smooth partition

Refining two partitions by all pairwise products reduces the two
finite sums to chart integrals of the same localized observables.
The partitions need only cover the supports in question.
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


variable {A} {F G : Formula m} {K L : Set M} {i : ℕ} {f : M → ℝ}

def Partition.value (P : A.Partition) (μ : ℕ → Measure (Xs m)) (F : Formula m) : ℝ :=
  ∑ i ∈ P.s, ∫ z, A.localize i (P.χ i) F z ∂μ i

lemma split_localize (P : A.Partition) (hP : P.Covers K) (hF : A.Supported F K) :
    A.localize i f F = (fun z => ∑ j ∈ P.s, A.localize i (fun u => f u * P.χ j u) F z) := by
  funext z
  by_cases hx : z.1 ∈ (A.e i).target
  · simp only [localize_mem hx, ← Finset.sum_mul, ← Finset.mul_sum]
    by_cases hu : (A.e i).symm z.1 ∈ K
    · rw [hP.sum_eq hu, mul_one]
    rw [hF i _ hx hu _ (ne_of_mem_sphere z.2.property one_ne_zero), mul_zero, mul_zero]
  simp only [localize_zero hx, Finset.sum_const_zero]

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {r : Selection}
  {μ : ℕ → Measure (Xs m)}

lemma Realized.refine_integral (h : A.Realized X r μ) (hF : A.Observable F)
    (hf : A.Weight i f) (hK : A.Supported F K) (P : A.Partition) (hP : P.Covers K) :
    (∫ z, A.localize i f F z ∂μ i) =
      ∑ j ∈ P.s, ∫ z, A.localize i (fun u => f u * P.χ j u) F z ∂μ i := by
  rw [split_localize P hP hK]
  exact integral_finsetSum _ fun j hj =>
    h.localize_integrable hF (hf.mul (P.cut j hj).smooth)

lemma Realized.mixed_eq (h : A.Realized X r μ) (hF : A.Observable F)
    {j : ℕ} {g : M → ℝ} (hf : A.Weight i f) (hg : A.Weight j g) :
    (∫ z, A.localize i (fun u => f u * g u) F z ∂μ i) =
      ∫ z, A.localize j (fun u => g u * f u) F z ∂μ j := by
  have he : (fun u => g u * f u) = (fun u => f u * g u) := funext fun _ => mul_comm _ _
  have hj := hg.mul hf.smooth
  rw [he] at hj ⊢
  exact h.localize_eq hF (hf.mul hg.smooth) hj

theorem Realized.partition_eq (h : A.Realized X r μ) (hF : A.Observable F)
    {P Q : A.Partition} (hK : A.Supported F K) (hP : P.Covers K)
    (hL : A.Supported F L) (hQ : Q.Covers L) :
    P.value μ F = Q.value μ F := by
  calc
    P.value μ F =
        ∑ i ∈ P.s, ∑ j ∈ Q.s, ∫ z,
          A.localize i (fun u => P.χ i u * Q.χ j u) F z ∂μ i :=
      Finset.sum_congr rfl fun i hi =>
        h.refine_integral hF (P.cut i hi).toWeight hL Q hQ
    _ = ∑ j ∈ Q.s, ∑ i ∈ P.s, ∫ z,
          A.localize j (fun u => Q.χ j u * P.χ i u) F z ∂μ j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi =>
        h.mixed_eq hF (P.cut i hi).toWeight (Q.cut j hj).toWeight
    _ = Q.value μ F := (Finset.sum_congr rfl fun j hj =>
      h.refine_integral hF (Q.cut j hj).toWeight hK P hP).symm

lemma Realized.value_add (h : A.Realized X r μ) (hF : A.Observable F) (hG : A.Observable G)
    (P : A.Partition) : P.value μ (F + G) = P.value μ F + P.value μ G := by
  rw [Partition.value, Partition.value, Partition.value, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← integral_add (h.localize_integrable hF (P.cut i hi).toWeight)
    (h.localize_integrable hG (P.cut i hi).toWeight)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hx : z.1 ∈ (A.e i).target
  · simp only [localize_mem hx, Pi.add_apply, mul_add]
  simp [localize_zero hx]

omit [NeZero m] in
lemma Partition.value_smul (P : A.Partition) (c : ℝ) :
    P.value μ (c • F) = c * P.value μ F := by
  rw [Partition.value, Partition.value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hx : z.1 ∈ (A.e i).target
  · simp only [localize_mem hx, Pi.smul_apply, smul_eq_mul]
    ring
  simp [localize_zero hx]

end Cover

end VacuumTransport.Atlas
