module

public import VacuumTransport.HarmonicAnalysis.AngularLimits

/-!
# Common subsequences on a dense family of test functions

A cluster limit along a finer filter is attained along one ordinary subsequence
simultaneously for all countably many pairings. The domain can be any separable
normed vector space with a prescribed dense test family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {V ι α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ}

/-- Pointwise scalar ultralimits of bounded families give genuine members
of the continuous dual. -/
theorem angular_dual_limit (U : Ultrafilter α) (F : α → V →L[ℝ] ℂ)
    (hR : 0 ≤ R) (hb : ∀ i, ‖F i‖ ≤ R) :
    ∃ T : V →L[ℝ] ℂ, ‖T‖ ≤ R ∧ ∀ x, Tendsto (fun i => F i x) (↑U) (𝓝 (T x)) := by
  have hlim (x : V) : ∃ z, ‖z‖ ≤ R * ‖x‖ ∧
      Tendsto (fun i => F i x) (↑U) (𝓝 z) := by
    obtain ⟨z, h, hz⟩ := (isCompact_closedBall (0:ℂ) (R * ‖x‖)).ultrafilter_le_nhds'
      (U.map fun i => F i x) (show ∀ᶠ i in (U : Filter α), F i x ∈ closedBall (0:ℂ) (R * ‖x‖) from
        Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr
          ((F i).le_of_opNorm_le (hb i) x))
    exact ⟨z,mem_closedBall_zero_iff.mp h,hz⟩
  choose t ht h using hlim
  let f : V →ₗ[ℝ] ℂ :=
    { toFun := t
      map_add' := fun x y => tendsto_nhds_unique (h (x+y))
        (((h x).add (h y)).congr fun i => (map_add _ x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (h (c • x))
        (((h x).const_smul c).congr fun i => (map_smul _ c x).symm) }
  exact ⟨f.mkContinuous R ht,ContinuousLinearMap.opNorm_le_bound _ hR ht,h⟩

/-- Realize every prescribed filtered limit along a common subsequence.
The countable product is indexed both by the pairings and by the chosen
smooth dense test family. -/
theorem angular_diagonal [Countable ι] {I : Filter α} [I.NeBot]
    {σ : ℕ → α} (hI : I ≤ map σ atTop) {d : ℕ → V} (hd : DenseRange d)
    (F : α → ι → V →L[ℝ] ℂ) (T : ι → V →L[ℝ] ℂ)
    (hR : 0 ≤ R) (hb : ∀ n i, ‖F n i‖ ≤ R)
    (h : ∀ i x, Tendsto (fun n => F n i x) I (𝓝 (T i x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i x, Tendsto (fun n => F (σ (φ n)) i x) atTop (𝓝 (T i x)) := by
  let f (n : α) (p : ι × ℕ) := F n p.1 (d p.2)
  let t (p : ι × ℕ) := T p.1 (d p.2)
  have ht : Tendsto f I (𝓝 t) := tendsto_pi_nhds.mpr fun p => h p.1 (d p.2)
  have hc : MapClusterPt t atTop (f ∘ σ) := by
    change ClusterPt t (map (f ∘ σ) atTop)
    rw [← map_map]
    exact ht.mapClusterPt.mono hI
  obtain ⟨φ,hφ,hf⟩ := hc.tendsto_subseq
  refine ⟨φ,hφ,fun i x => ?_⟩
  have he : Equicontinuous (fun n => ⇑(F (σ (φ n)) i)) :=
    (LipschitzWith.uniformEquicontinuous _ ⟨R,hR⟩ fun n =>
      (F (σ (φ n)) i).lipschitzWith.weaken (hb _ _)).equicontinuous
  refine hd.induction_on (p := fun y =>
    Tendsto (fun n => F (σ (φ n)) i y) atTop (𝓝 (T i y))) x
    (he.isClosed_setOfPred_tendsto (T i).continuous) fun k => ?_
  exact tendsto_pi_nhds.mp hf (i,k)

end VacuumTransport
