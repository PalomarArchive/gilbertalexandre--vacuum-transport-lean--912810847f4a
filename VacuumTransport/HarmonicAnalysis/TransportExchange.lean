module

public import VacuumTransport.HarmonicAnalysis.TransportConvolution

/-!
# Exchange of the spatial and defect integrals

The support of the translated integrands lies in a single compact set
over each compact set of translation parameters. This supplies the
Fubini hypotheses and continuity at zero of the integrated bracket.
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

namespace Microlocal
open VacuumSequence


namespace TransportSymbolOn

/-- A uniform compact spatial support after translation by points of `T`. -/
def spatialSum (K T : Set (Rm m)) : Set (Rm m) :=
  (fun p : Rm m × Rm m => p.1 + p.2) '' (K ×ˢ T)

lemma compact_spatialSum {K T : Set (Rm m)} (hK : IsCompact K) (hT : IsCompact T) :
    IsCompact (spatialSum K T) := (hK.prod hT).image (continuous_fst.add continuous_snd)

lemma mem_spatialSum {K T : Set (Rm m)} {x y : Rm m} (hy : y ∈ K) (ht : x-y ∈ T) :
    x ∈ spatialSum K T := ⟨(y,x-y),⟨hy,ht⟩,add_sub_cancel _ _⟩

lemma mem_spatialSum' {K T : Set (Rm m)} {x t : Rm m} (ht : t ∈ T) (hy : x-t ∈ K) :
    x ∈ spatialSum K T := ⟨(x-t,t),⟨hy,ht⟩,sub_add_cancel _ _⟩

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

lemma derivative_off {K : Set (Rm m)} (hK : IsClosed K)
    (hzero : ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0) {x : Rm m} (hx : x ∉ K) (ξ : Rm m) :
    fderiv ℝ a (x,ξ) = 0 := by
  have h : a =ᶠ[𝓝 (x,ξ)] fun _ => 0 := by
    filter_upwards [(hK.isOpen_compl.preimage continuous_fst).mem_nhds hx] with q hq
    exact hzero q.1 hq q.2
  rw [h.fderiv_eq]
  simp

variable [NeZero m] {g : Rm m → LorentzMetric m}

lemma compact_tensor (ha : TransportSymbolOn U a) (φ : Cut m) :
    HasCompactSupport (fun p : Rm m × Xs m => exactBracket g (tensor φ a p.1) p.2) := by
  obtain ⟨K,hK,_,hzero⟩ := ha.compact_x
  have hs := compact_spatialSum hK φ.compact
  refine HasCompactSupport.intro
    (hK.prod (hs.prod (isCompact_univ (X := Sph m)))) ?_
  rintro ⟨y,z⟩ hp
  rw [ha.tensor_formula]
  by_cases hy : y ∈ K
  · have ht : z.1-y ∉ tsupport φ.fn :=
      fun h => hp ⟨hy, mem_spatialSum hy h, mem_univ _⟩
    have hd : fderiv ℝ φ.fn (z.1-y) = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp ht).fderiv_eq]
      simp
    simp [image_eq_zero_of_notMem_tsupport ht,hd]
  simp [derivative_off hK.isClosed hzero hy, hzero y hy]

lemma compact_shifted (ha : TransportSymbolOn U a) (φ : Cut m) :
    HasCompactSupport (fun p : Rm m × Xs m => φ p.1 * shiftedBracket g a p.1 p.2) := by
  obtain ⟨K,hK,_,hzero⟩ := ha.compact_x
  have hs := compact_spatialSum hK φ.compact
  refine HasCompactSupport.intro
    (φ.compact.prod (hs.prod (isCompact_univ (X := Sph m)))) ?_
  rintro ⟨t,z⟩ hp
  by_cases ht : t ∈ tsupport φ.fn
  · have hy : z.1-t ∉ K := fun h => hp ⟨ht, mem_spatialSum' ht h, mem_univ _⟩
    simp [shiftedBracket, derivative_off hK.isClosed hzero hy]
  simp [image_eq_zero_of_notMem_tsupport ht]

variable {μ : Measure (Xs m)} [IsLocallyFiniteMeasure μ]

lemma shifted_continuousAt (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) :
    ContinuousAt (fun t => ∫ z, shiftedBracket g a t z ∂μ) 0 := by
  obtain ⟨K,hK,_,hzero⟩ := ha.compact_x
  let T := closedBall (0 : Rm m) 1
  have hT := isCompact_closedBall (0 : Rm m) 1
  have hs := (compact_spatialSum hK hT).prod (isCompact_univ (X := Sph m))
  refine ContinuousOn.continuousAt
    (continuousOn_integral_of_compact_support (f := shiftedBracket g a) (s := T)
      hs (ha.continuous_shifted hinv hg).continuousOn ?_) (closedBall_mem_nhds _ one_pos)
  intro t z ht hz
  have hy : z.1-t ∉ K := fun h => hz ⟨mem_spatialSum' ht h,mem_univ _⟩
  rw [shiftedBracket, derivative_off hK.isClosed hzero hy]
  rfl

lemma shifted_integrable (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) (φ : Cut m) :
    Integrable (fun p : Rm m × Xs m => φ p.1 * shiftedBracket g a p.1 p.2)
      (volume.prod μ) :=
    ((φ.smooth.continuous.comp continuous_fst).mul
      (ha.continuous_shifted hinv hg)).integrable_of_hasCompactSupport (ha.compact_shifted φ)

lemma exchange (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) (φ : Cut m) :
    (∫ y, ∫ z, exactBracket g (tensor φ a y) z ∂μ) =
      ∫ t, φ t * ∫ z, shiftedBracket g a t z ∂μ := by
  have h₁ : Integrable (fun p : Rm m × Xs m => exactBracket g (tensor φ a p.1) p.2)
      (volume.prod μ) :=
    (ha.continuous_tensor hinv hg φ).integrable_of_hasCompactSupport (ha.compact_tensor φ)
  have h₂ := ha.shifted_integrable (μ := μ) hinv hg φ
  simp_rw [← integral_const_mul]
  conv_lhs => rw [integral_integral_swap h₁]
  conv_rhs => rw [integral_integral_swap h₂]
  exact integral_congr_ae (Eventually.of_forall fun z => ha.tensor_integral hinv hg φ z)

lemma shifted_product_integrable (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) (φ : Cut m) :
    Integrable (fun t => φ t * ∫ z, shiftedBracket g a t z ∂μ) := by
  simp_rw [← integral_const_mul]
  exact (ha.shifted_integrable (μ := μ) hinv hg φ).integral_prod_left

end TransportSymbolOn

end Microlocal

end VacuumTransport
end
