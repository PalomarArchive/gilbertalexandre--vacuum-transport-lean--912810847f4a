module

public import VacuumTransport.Atlas.GlobalFunctional

/-!
# Local identification, null support and antipodal invariance

The global functional restricted to one chart recovers exactly the
integral on its Euclidean unit cosphere. It ignores off-cone changes
and is invariant under direction reversal.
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


variable {A}

def flip (F : Formula m) : Formula m := fun i x ξ => F i x (-ξ)

lemma Observable.flip {F : Formula m} (hF : A.Observable F) : A.Observable (flip F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    let d (z : Rm m × Rm m) := (z.1,-z.2)
    have hd : Continuous d := continuous_fst.prodMk continuous_snd.neg
    exact (hF.continuous i).comp hd.continuousOn fun _ h =>
      ⟨h.1,neg_ne_zero.mpr h.2⟩
  · intro i x hx ξ hξ t ht
    unfold Cover.flip
    rw [← smul_neg, hF.homogeneous i x hx _ (neg_ne_zero.mpr hξ) t ht]
  · intro i j x hx ξ hξ
    unfold Cover.flip
    rw [hF.overlap i j x hx _ (neg_ne_zero.mpr hξ)]
    simp only [Transition.fiber, map_neg, Matrix.mulVec_neg]
  obtain ⟨K,hK,hc⟩ := hF.compact
  exact ⟨_,hK,fun i x hx hu ξ hξ => hc i x hx hu _ (neg_ne_zero.mpr hξ)⟩

def reversed (F : A.tests) : A.tests :=
  ⟨flip F, (test_observable F).flip⟩

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {r : Selection}
  {μ : ℕ → Measure (Xs m)}

lemma Realized.ae_target (h : A.Realized X r μ) (i : ℕ) :
    ∀ᵐ z ∂μ i, z.1 ∈ (A.e i).target := by
  rw [h.fixed.domains]
  exact (h.solution i).null.mono fun _ hz => hz.1

variable [T2Space M]

theorem Realized.integral_on_chart (h : A.Realized X r μ) (F : A.tests)
    {K : Set M} (hK : IsCompact K) (hF : A.Supported F K)
    {i : ℕ} (hi : K ⊆ (A.e i).source) :
    Integrable (fun z : Xs m => F.val i z.1 z.2) (μ i) ∧
      h.integral F = ∫ z, F.val i z.1 z.2 ∂μ i := by
  obtain ⟨χ,hχ,h1⟩ := plateau hK hi
  let P : A.Partition := ⟨{i},fun _ => χ,by simpa using hχ⟩
  have hp : P.Covers K := by
    intro x hx
    have hp' : ∀ᶠ y in 𝓝 x, χ y = 1 := mem_interior_iff_mem_nhds.mp (h1 hx)
    simpa only [P, Finset.sum_singleton] using hp'
  have he : A.localize i χ F =ᵐ[μ i] fun z => F.val i z.1 z.2 := by
    filter_upwards [h.ae_target i] with z hz
    rw [localize_mem hz]
    by_cases hu : (A.e i).symm z.1 ∈ K
    · rw [show χ _ = 1 from interior_subset (h1 hu), one_mul]
    rw [hF i z.1 hz hu _ (ne_of_mem_sphere z.2.property one_ne_zero), mul_zero]
  refine ⟨(h.localize_integrable (test_observable F) hχ.toWeight).congr he, ?_⟩
  rw [h.integral_eq F hF hp]
  simpa only [P, Finset.sum_singleton] using integral_congr_ae he

theorem Realized.integral_of_eq_on_null (h : A.Realized X r μ) (F G : A.tests)
    (he : ∀ i, ∀ x ∈ (A.e i).target, ∀ ξ : Rm m, ‖ξ‖ = 1 →
      qb_g ((X i).g x) (cv ξ) = 0 → F.val i x ξ = G.val i x ξ) :
    h.integral F = h.integral G := by
  obtain ⟨K,hK,hF⟩ := (test_observable F).compact
  obtain ⟨L,hL,hG⟩ := (test_observable G).compact
  obtain ⟨P,hP⟩ := A.partition (hK.union hL)
  rw [h.integral_eq F (hF.mono subset_union_left) hP,
    h.integral_eq G (hG.mono subset_union_right) hP]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [h.ae_target i,(h.solution i).null] with z hz hq
  rw [localize_mem hz, localize_mem hz,
    he i _ hz _ (mem_sphere_zero_iff_norm.mp z.2.property) hq.2]

theorem Realized.integral_reversed (h : A.Realized X r μ) (F : A.tests) :
    h.integral (reversed F) = h.integral F := by
  obtain ⟨K,hK,hF⟩ := (test_observable F).compact
  obtain ⟨P,hP⟩ := A.partition hK
  have hf : A.Supported (reversed F) K :=
    fun i x hx hu ξ hξ => hF i x hx hu _ (neg_ne_zero.mpr hξ)
  rw [h.integral_eq (reversed F) hf hP,h.integral_eq F hF hP]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc := localize_continuous (test_observable F) (P.cut i hi).toWeight
  have hm := integral_map (μ := μ i) measurable_reverseDirection.aemeasurable
    hc.aestronglyMeasurable
  rw [(h.solution i).even] at hm
  rw [hm]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_target i] with z hz
  rw [localize_mem hz,localize_mem (show (reverseDirection z).1 ∈ (A.e i).target from hz)]
  rfl

end Cover

end VacuumTransport.Atlas
