module

public import VacuumTransport.HarmonicAnalysis.AngularJets
public import VacuumTransport.HarmonicAnalysis.AngularMollification
public import VacuumTransport.HarmonicAnalysis.AngularDensity

/-!
# Smooth angular jets form a countable dense test family

Cutting off only near the two axes preserves the entire germ at each pair of unit
vectors. A single mollification then approximates every jet simultaneously.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

namespace AngularN

lemma unitShell_germ {x : E} (hx : ‖x‖ = 1) : ∀ᶠ y in 𝓝 x, unitShell y = 1 := by
  have h : closedBall 1 unitShellBump.rIn ∈ 𝓝 (‖x‖ ^ 2) :=
    closedBall_mem_nhds_of_mem (by simp [mem_ball,hx,unitShellBump])
  filter_upwards [(continuous_norm.pow 2).continuousAt.preimage_mem_nhds h] with y hy
  exact unitShellBump.one_of_mem_closedBall hy

/-- Cut off both axes before convolving in the ambient product space. -/
def cut (Ψ : AngularN m) (z : E × E) :=
  (angularExtension Ψ.val (jointCombine z)).re

lemma cut_regular (Ψ : AngularN m) : ContDiff ℝ (triOrder m) (cut Ψ) :=
  Complex.reCLM.contDiff.comp
    ((angularExtension_regular (by simp) Ψ.regular).comp jointCombine.contDiff)

lemma cut_eq (Ψ : AngularN m) (z : E × E) :
    cut Ψ z = unitShell z.1 * unitShell z.2 * Ψ.val z.1 z.2 := by
  change (angularExtension Ψ.val (jn z.1 z.2)).re = _
  simp only [angularExtension,pr₁_jn,pr₂_jn,Complex.ofReal_re]

lemma cut_compact (Ψ : AngularN m) : HasCompactSupport (cut Ψ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E × E) 2)
  intro z hz
  have h : unitShell z.1 ≠ 0 ∧ unitShell z.2 ≠ 0 := by
    constructor <;> intro h <;> exact hz (by simp [cut_eq,h])
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(Transfer.unitShell_support h.1).2,(Transfer.unitShell_support h.2).2⟩

lemma cut_germ (Ψ : AngularN m) {z : E × E} (hz : z ∈ spherePair m) :
    cut Ψ =ᶠ[𝓝 z] Function.uncurry Ψ.val := by
  filter_upwards [continuous_fst.continuousAt.eventually
    (unitShell_germ (mem_sphere_zero_iff_norm.mp hz.1)),continuous_snd.continuousAt.eventually
    (unitShell_germ (mem_sphere_zero_iff_norm.mp hz.2))] with y hy hy'
  rw [cut_eq,hy,hy',one_mul,one_mul]
  rfl

theorem smooth_approximation (Ψ : AngularN m) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : AngularFn m, dist Ψ.embed (embed (smoothInclusion Φ)) < ε := by
  obtain ⟨f,hf,hb⟩ := finite_mollification Measure.addHaar Ψ.cut_regular Ψ.cut_compact (half_pos hε)
  let Φ : AngularFn m := ⟨Function.curry f, hf.contDiffOn⟩
  refine ⟨Φ,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_comm,dist_eq_norm,← map_sub,norm_embed,map_sub]
  refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z =>
    (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i => ?_
  have h := hb i.val (Nat.le_of_lt_succ i.isLt) z.val
  rw [(Ψ.cut_germ z.property).iteratedFDeriv ℝ i.val |>.eq_of_nhds,dist_eq_norm] at h
  exact h

end AngularN

theorem smooth_jet_dense :
    DenseRange (fun Ψ : AngularFn m => AngularN.embed (smoothInclusion Ψ)) := by
  intro x
  let s := Set.range (fun Ψ : AngularFn m => AngularN.embed (smoothInclusion Ψ))
  apply AngularN.dense_embed.induction_on (p := fun z => z ∈ closure s) x isClosed_closure
  intro Ψ
  exact (Metric.mem_closure_iff (s := s)).mpr (by
    intro ε hε
    obtain ⟨Φ,hΦ⟩ := Ψ.smooth_approximation hε
    exact ⟨_,⟨Φ,rfl⟩,hΦ⟩)

/-- A countable dense family of smooth angular tests in the completed norm. -/
theorem smooth_jet_countable (n : ℕ) :
    ∃ d : ℕ → AngularFn n, DenseRange (fun k => AngularN.embed (smoothInclusion (d k))) := by
  obtain ⟨s,hs,hc,hd⟩ := (smooth_jet_dense (m := n)).exists_countable_dense_subset
  obtain ⟨f,rfl⟩ := hc.exists_eq_range hd.nonempty
  choose d he using fun k => hs (Set.mem_range_self k)
  refine ⟨d, ?_⟩
  rw [show (fun k => AngularN.embed (smoothInclusion (d k))) = f from funext he]
  exact hd

end VacuumTransport
