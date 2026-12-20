module

public import VacuumTransport.Atlas.PhysicalMeasure
public import VacuumTransport.VacuumSequence.Partition

/-!
# Antipodal symmetry and removal of cutoffs

Both patch measures are even. The normalized map commutes with the
antipodal involution, so averaging removes the parity restriction on
tests. A plateau equal to one on the position support removes both
spatial cutoffs.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable (T : Transition m)

lemma A_reverse (z : Xs m) : T.A (reverseDirection z) = -T.A z := by
  have H : cv (-(z.2 : Rm m)) = -cv (z.2 : Rm m) := funext fun i => by simp [cv]
  simp only [A, reverseDirection_fst, reverseDirection_snd, H, Matrix.mulVec_neg, map_neg]

lemma r_reverse (z : Xs m) : T.r (reverseDirection z) = T.r z := by
  simp only [r, T.A_reverse, norm_neg]

lemma n_reverse (z : Xs m) : T.n (reverseDirection z) = -T.n z := by
  simp only [n, T.A_reverse, norm_neg, smul_neg]

lemma move_reverse (z : Xs m) :
    T.move (reverseDirection z) = reverseDirection (T.move z) := by
  by_cases hx : z.1 ∈ T.e.target
  · rw [T.move_eq (show (reverseDirection z).1 ∈ T.e.target from hx), T.move_eq hx]
    exact Prod.ext rfl (Subtype.ext (T.n_reverse z))
  · simp [move, hx]

def doubled (F : Xs m → ℝ) (z : Xs m) := F z + F (reverseDirection z)

lemma pull2_doubled (F : Xs m → ℝ) : T.pull2 (doubled F) = doubled (T.pull2 F) := by
  funext z
  by_cases hx : z.1 ∈ T.e.target
  · simp only [doubled, pull2_of_mem hx,
      pull2_of_mem (show (reverseDirection z).1 ∈ T.e.target from hx),
      T.r_reverse, T.move_reverse, mul_add]
  · simp only [doubled, pull2_zero hx,
      pull2_zero (show (reverseDirection z).1 ∉ T.e.target from hx), add_zero]

lemma integral_doubled {μ : Measure (Xs m)} (he : μ.map reverseDirection = μ)
    {F : Xs m → ℝ} (hF : Continuous F) (hi : Integrable F μ) :
    (∫ z, doubled F z ∂μ) = 2 * ∫ z, F z ∂μ := by
  have hp : MeasurePreserving reverseDirection μ μ := ⟨measurable_reverseDirection,he⟩
  have hm := integral_map (μ := μ) measurable_reverseDirection.aemeasurable
    hF.aestronglyMeasurable
  rw [he] at hm
  have hv : Integrable (fun z => F (reverseDirection z)) μ :=
    (hp.integrable_comp hF.aestronglyMeasurable).mpr hi
  unfold doubled
  rw [integral_add hi hv, ← hm, two_mul]

variable [NeZero m] {T} {X Y : Source m} {K : Set (Rm m)} {F : Xs m → ℝ}

theorem Related.even_compact (h : T.Related X Y)
    (hK : IsCompact K) (hk : K ⊆ T.e.source)
    (hF : Continuous F) (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0)
    (hp : ∀ z, F (reverseDirection z) = F z) :
    (∫ z, F z ∂Y.H.muPhys) = ∫ z, T.pull2 F z ∂X.H.muPhys := by
  obtain ⟨χ,hsub,hχ,_⟩ := plateau_in hK T.e.open_source hk
  let a : Test T := ⟨χ, hsub⟩
  have hd : (fun z : Xs m => a z.1 * a z.1 * F z) = F := by
    funext z
    by_cases hz : z.1 ∈ K
    · have he : a z.1 = 1 := interior_subset (hχ hz)
      rw [he, one_mul, one_mul]
    simp [hc z hz]
  have v := h.even_pair a a hF hp
  rw [hd] at v
  exact v

/-- Change of variables on a common realization of the matrix defects.
The new coordinates are the source of the chart map `T.e`. -/
theorem Related.transfer (h : T.Related X Y)
    (hX : X.H.muPhys.map reverseDirection = X.H.muPhys)
    (hY : Y.H.muPhys.map reverseDirection = Y.H.muPhys)
    (hK : IsCompact K) (hk : K ⊆ T.e.source)
    (hF : Continuous F) (hc : ∀ z : Xs m, z.1 ∉ K → F z = 0) :
    (∫ z, F z ∂Y.H.muPhys) = ∫ z, T.pull2 F z ∂X.H.muPhys := by
  have hd : Continuous (doubled F) := hF.add (hF.comp continuous_reverseDirection)
  have hes : ∀ z : Xs m, z.1 ∉ K → doubled F z = 0 := fun z hz => by
    rw [doubled, hc z hz, hc (reverseDirection z) hz, add_zero]
  have he := h.even_compact hK hk hd hes (fun z => by
    rw [doubled, doubled, reverseDirection_reverseDirection, add_comm])
  have hp := T.pull2_continuous hK hk hF hc
  rw [T.pull2_doubled, integral_doubled hY hF (Y.H.physical_integrable hF hK hc),
    integral_doubled hX hp (X.H.physical_integrable hp
      (hK.image_of_continuousOn (T.e.continuousOn.mono hk)) (pull2_support hc))] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he

end Transition

end VacuumTransport.Atlas
