module

public import VacuumTransport.Microlocal.ReverseDirection
public import VacuumTransport.AntipodalAndEL

/-!
# Local uniqueness for phase-space measures

Cutoffs vanish on a neighborhood of the boundary of the testing region.
This allows box tests with supports genuinely inside the overlap, even if
the measures have infinite total mass. An exhaustion by bounded base
regions is sufficient.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}


variable [NeZero m]

/-- Shrink a ball cutoff before approaching the indicator. Ordinary
`openApprox` may have support meeting the boundary of `U`. -/
def insideApprox (U : Set (Rm m)) (n : ℕ) (x : Rm m) : ℝ :=
  max 0 (2 * openApprox U n x - 1)

lemma continuous_insideApprox (U : Set (Rm m)) (n : ℕ) : Continuous (insideApprox U n) :=
  continuous_const.max ((continuous_const.mul (continuous_openApprox U n)).sub continuous_const)

lemma insideApprox_range (U : Set (Rm m)) (n : ℕ) (x : Rm m) :
    0 ≤ insideApprox U n x ∧ insideApprox U n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [openApprox_le_one U n x])⟩

lemma insideApprox_support (U : Set (Rm m)) (n : ℕ) : tsupport (insideApprox U n) ⊆ U := by
  have h : tsupport (insideApprox U n) ⊆ {x | 1 ≤ 2 * openApprox U n x} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_le continuous_const (continuous_const.mul (continuous_openApprox U n)))
    by_contra hn
    exact hx (max_eq_left (sub_nonpos.mpr (le_of_not_ge hn)))
  refine h.trans fun x hx => ?_
  by_contra hnot
  have h0 := openApprox_eq_zero U n (x := x) fun h' => hnot h'.1
  change 1 ≤ 2 * openApprox U n x at hx
  linarith

lemma tendsto_insideApprox {U : Set (Rm m)} (ho : IsOpen U) {x : Rm m} (hx : x ∈ U) :
    Tendsto (fun n => insideApprox U n x) atTop (𝓝 1) := by
  have h := tendsto_openApprox ho x
  rw [indicator_of_mem hx, Pi.one_apply] at h
  have h' := (tendsto_const_nhds (x := (0 : ℝ))).max (((h.const_mul 2).sub_const 1))
  norm_num at h'
  exact h'

lemma insideApprox_box {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) (U : Set (Rm m)) (n : ℕ) :
    IsBoxTest (insideApprox U n * ψ) σ :=
  ⟨(continuous_insideApprox U n).mul h.1, h.2.1.mul_left, h.2.2.1,
    fun x => ⟨mul_nonneg (insideApprox_range U n x).1 (h.2.2.2.1 x).1,
      (mul_le_of_le_one_left (h.2.2.2.1 x).1 (insideApprox_range U n x).2).trans
        (h.2.2.2.1 x).2⟩, h.2.2.2.2⟩

lemma tendsto_inside_box {μ : Measure (Xs m)} {U : Set (Rm m)} (ho : IsOpen U)
    [IsFiniteMeasure (μ.restrict (Prod.fst ⁻¹' U))]
    {ψ σ : Rm m → ℝ} (h : IsBoxTest ψ σ) :
    Tendsto (fun n => ∫ z, (insideApprox U n * ψ) z.1 * σ z.2 ∂μ) atTop
      (𝓝 (∫ z, ψ z.1 * σ z.2 ∂μ.restrict (Prod.fst ⁻¹' U))) := by
  let f := fun n (z : Xs m) => (insideApprox U n * ψ) z.1 * σ z.2
  have he (n) : ∫ z in Prod.fst ⁻¹' U, f n z ∂μ = ∫ z, f n z ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : z.1 ∉ tsupport (insideApprox U n) := fun h' => hz (insideApprox_support U n h')
    simp only [f, Pi.mul_apply, image_eq_zero_of_notMem_tsupport h0, zero_mul]
  refine Tendsto.congr he (tendsto_integral_of_dominated_convergence (F := f) (fun _ => 1)
    (fun n => (measurable_boxTest (insideApprox_box h U n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun z => ?_) ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (boxTest_nonneg (insideApprox_box h U n) z)]
    exact boxTest_le_one (insideApprox_box h U n) z
  filter_upwards [ae_restrict_mem (ho.measurableSet.preimage measurable_fst)] with z hz
  simpa only [f, Pi.mul_apply, one_mul] using ((tendsto_insideApprox ho (show z.1 ∈ U from hz)).mul_const
    (ψ z.1)).mul_const (σ z.2)

/-- Product tests supported in `U` determine the local restriction of two
measures finite on bounded base sets. -/
theorem restrict_eq_of_local_tests {μ ν : Measure (Xs m)} {U : Set (Rm m)}
    (ho : IsOpen U) (hμ : ∀ R : ℝ, μ {z | ‖z.1‖ ≤ R} < ⊤)
    (hν : ∀ R : ℝ, ν {z | ‖z.1‖ ≤ R} < ⊤)
    (h : ∀ ψ σ : Rm m → ℝ, IsBoxTest ψ σ → tsupport ψ ⊆ U →
      ∫ z, ψ z.1 * σ z.2 ∂μ = ∫ z, ψ z.1 * σ z.2 ∂ν) :
    μ.restrict (Prod.fst ⁻¹' U) = ν.restrict (Prod.fst ⁻¹' U) := by
  let V (n : ℕ) := U ∩ ball (0 : Rm m) n
  have hv (n) : IsOpen (V n) := ho.inter isOpen_ball
  have hf (ρ : Measure (Xs m)) (hρ : ∀ R : ℝ, ρ {z | ‖z.1‖ ≤ R} < ⊤) (n : ℕ) :
      IsFiniteMeasure (ρ.restrict (Prod.fst ⁻¹' V n)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show (Prod.fst ⁻¹' V n : Set (Xs m)) ⊆ {z | ‖z.1‖ ≤ (n : ℝ)} from
      fun _ hz => (mem_ball_zero_iff.mp hz.2).le)).trans_lt (hρ n)
  have eq (n) : μ.restrict (Prod.fst ⁻¹' V n) = ν.restrict (Prod.fst ⁻¹' V n) := by
    have := hf μ hμ n
    have := hf ν hν n
    refine measure_eq_of_boxTest fun ψ σ hψ => ?_
    refine tendsto_nhds_unique ((tendsto_inside_box (μ := μ) (hv n) hψ).congr fun k => ?_)
      (tendsto_inside_box (μ := ν) (hv n) hψ)
    exact h _ _ (insideApprox_box hψ (V n) k) (tsupport_mul_subset_left.trans
      ((insideApprox_support _ _).trans inter_subset_left))
  ext s hs
  let B (n : ℕ) := s ∩ (Prod.fst ⁻¹' V n)
  have monoB : Monotone B := fun i j hij => inter_subset_inter_right _
    (preimage_mono (inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr hij))))
  have hB : ⋃ n, B n = s ∩ (Prod.fst ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact ⟨hn.1, hn.2.1⟩
    rintro ⟨hz, hu⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z.1‖
    exact mem_iUnion.mpr ⟨n, hz, hu, mem_ball_zero_iff.mpr hn⟩
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← hB]
  refine tendsto_nhds_unique ((tendsto_measure_iUnion_atTop (μ := μ) monoB).congr fun n => ?_)
    (tendsto_measure_iUnion_atTop (μ := ν) monoB)
  exact (Measure.restrict_apply hs).symm.trans
    ((congrArg (fun ρ : Measure (Xs m) => ρ s) (eq n)).trans (Measure.restrict_apply hs))

namespace SymGaugeFreeData

variable (H : SymGaugeFreeData m)

/-- For a real wave sequence the entire physical measure, including every
Borel restriction, is invariant under antipodal reversal. -/
theorem muPhys_reverseDirection (hreal : ∀ k P x, (H.h k P x).im = 0) :
    H.muPhys.map reverseDirection = H.muPhys := by
  have hμ (R : ℝ) : H.muPhys.map reverseDirection {z | ‖z.1‖ ≤ R} < ⊤ := by
    rw [Measure.map_apply measurable_reverseDirection
      (measurableSet_le measurable_fst.norm measurable_const)]
    exact H.muPhys_lt_top R
  suffices e : (H.muPhys.map reverseDirection).restrict (Prod.fst ⁻¹' (univ : Set (Rm m))) =
      H.muPhys.restrict (Prod.fst ⁻¹' (univ : Set (Rm m))) by simpa using e
  refine restrict_eq_of_local_tests isOpen_univ hμ H.muPhys_lt_top fun ψ σ h _ => ?_
  rw [integral_map measurable_reverseDirection.aemeasurable
    (measurable_boxTest h).aestronglyMeasurable]
  have e := H.physMeasure_even_of_real hreal
    (ψ := fun x => (ψ x : ℂ)) (σ := fun ω => (σ ω : ℂ))
    (Complex.continuous_ofReal.comp h.1)
    (h.2.1.mono fun x hx hz => hx (by simp [hz]))
    (Complex.continuous_ofReal.comp h.2.2.1)
  simp only [← Complex.ofReal_mul, integral_complex_ofReal] at e
  exact Complex.ofReal_injective e

theorem measurePreserving_reverseDirection (hreal : ∀ k P x, (H.h k P x).im = 0) :
    MeasurePreserving reverseDirection H.muPhys H.muPhys :=
  ⟨measurable_reverseDirection, H.muPhys_reverseDirection hreal⟩

end SymGaugeFreeData

end VacuumTransport.Microlocal
