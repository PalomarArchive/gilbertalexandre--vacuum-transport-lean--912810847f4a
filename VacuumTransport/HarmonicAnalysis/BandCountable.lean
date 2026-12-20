module

public import VacuumTransport.HarmonicAnalysis.BandFinite

/-!
# The converse square-function estimate for countable bands

Finite spectral synthesis controls all finite sums outside a given
set of indices by the remaining square mass. Dominated convergence
forces this mass to zero and gives unconditional Lᵖ convergence, with
the same bound on the limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


namespace BandSynthesis

local notation "E" => EuclideanSpace ℝ (Fin m)

def mass (g : ℤ → E → ℂ) (x : E) := ∑' k, ‖g k x‖ₑ ^ 2

def tail (g : ℤ → E → ℂ) (F : Finset ℤ) (x : E) :=
  mass g x - ∑ k ∈ F, ‖g k x‖ₑ ^ 2

lemma mass_measurable {s : ℝ} {g : ℤ → E → ℂ}
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal s) volume) :
    AEMeasurable (mass g) volume :=
  AEMeasurable.tsum fun k => (hg k).aestronglyMeasurable.eNorm.pow_const 2

lemma tail_measurable {s : ℝ} {g : ℤ → E → ℂ}
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal s) volume) (F : Finset ℤ) :
    AEMeasurable (tail g F) volume :=
  (mass_measurable hg).sub (Finset.aemeasurable_fun_sum F fun k _ =>
    (hg k).aestronglyMeasurable.eNorm.pow_const 2)


lemma finset_le_tail (g : ℤ → E → ℂ) (x : E) {F G : Finset ℤ} (hd : Disjoint G F) :
    ∑ k ∈ G, ‖g k x‖ₑ ^ 2 ≤ tail g F x := by
  have hn : (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => ENNReal.pow_ne_top eNorm_ne_top
  unfold tail
  have hsum : (∑ k ∈ G, ‖g k x‖ₑ ^ 2) + (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ≤ mass g x := by
    rw [← Finset.sum_union hd]
    exact sum_le_tsum _
  have := tsub_le_tsub_right hsum (∑ k ∈ F, ‖g k x‖ₑ ^ 2)
  rwa [ENNReal.add_sub_cancel_right hn] at this

lemma tail_small {s : ℝ} (hs : 0 < s) {g : ℤ → E → ℂ}
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal s) volume)
    (hm : (∫⁻ x, mass g x ^ (s/2)) ≠ ⊤) :
    Tendsto (fun F : Finset ℤ => ∫⁻ x, tail g F x ^ (s/2)) atTop (𝓝 0) := by
  have hs' : 0 < s/2 := by positivity
  have h := ae_lt_top' ((mass_measurable hg).pow_const (s/2)) hm
  have hl (x : E) (hx : mass g x ^ (s/2) < ⊤) :
      Tendsto (fun F : Finset ℤ => tail g F x ^ (s/2)) atTop (𝓝 0) := by
    have hn : mass g x ≠ ⊤ := by
      intro ht
      rw [ht,ENNReal.top_rpow_of_pos hs'] at hx
      exact lt_irrefl _ hx
    have ht : Tendsto (fun F : Finset ℤ => ∑ k ∈ F, ‖g k x‖ₑ ^ 2) atTop (𝓝 (mass g x)) :=
      CompleteLattice.summable.hasSum
    have hv := ENNReal.Tendsto.sub (tendsto_const_nhds (x := mass g x)) ht (Or.inl hn)
    rw [tsub_self] at hv
    simpa only [tail,Function.comp_def,ENNReal.zero_rpow_of_pos hs'] using
      (ENNReal.continuous_rpow_const (y := s/2)).continuousAt.tendsto.comp hv
  have hd := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
    (f := fun _ : E => 0) (l := (atTop : Filter (Finset ℤ)))
    (F := fun F x => tail g F x ^ (s/2)) (fun x => mass g x ^ (s/2))
    (Eventually.of_forall fun F => (tail_measurable hg F).pow_const _)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      ENNReal.rpow_le_rpow tsub_le_self hs'.le) hm (h.mono hl)
  simpa only [lintegral_zero] using hd


lemma coe_sum {s : ℝ} {g : ℤ → E → ℂ}
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal s) volume) (F : Finset ℤ) :
    (⇑(∑ k ∈ F, (hg k).toLp (g k))) =ᵐ[volume] (∑ k ∈ F, g k) := by
  refine (Lp.coeFn_finsetSum F _).trans ?_
  filter_upwards [ae_all_iff.mpr fun k => (hg k).coeFn_toLp] with x hx
  simp only [Finset.sum_apply,hx]

/-- Synthesis for every countable family of distributionally band-supported inputs
with finite square function. The net runs over every finite subset of ℤ. -/
theorem countable (nm : 1 ≤ m) {s : ℝ} (hs : 1 < s) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (g : ℤ → E → ℂ),
      (∀ k, MemLp (g k) (ENNReal.ofReal s) volume) → (∀ k, Supported k (g k)) →
      (∫⁻ x, mass g x ^ (s/2)) ≠ ⊤ →
      ∃ f : E → ℂ, MemLp f (ENNReal.ofReal s) volume ∧
        Tendsto (fun F : Finset ℤ => eLpNorm ((∑ k ∈ F, g k) - f)
          (ENNReal.ofReal s) volume) atTop (𝓝 0) ∧
        eLpNorm f (ENNReal.ofReal s) volume ≤ K * (∫⁻ x, mass g x ^ (s/2)) ^ (1/s) := by
  obtain ⟨K,hK,hf⟩ := finite nm hs
  refine ⟨K,hK,fun g hg hb hm => ?_⟩
  have hs0 : 0 < s := by linarith
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr hs.le⟩
  let v := fun k => (hg k).toLp (g k)
  have bound (F : Finset ℤ) :
      ‖∑ k ∈ F, v k‖ₑ ≤ K * (∫⁻ x, (∑ k ∈ F, ‖g k x‖ₑ ^ 2) ^ (s/2)) ^ (1/s) := by
    rw [Lp.eNorm_def,eLpNorm_congr_ae (coe_sum hg F)]
    exact hf F g hg hb
  have small : Tendsto (fun F : Finset ℤ =>
      K * (∫⁻ x, tail g F x ^ (s/2)) ^ (1/s)) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_rpow_const (y := 1/s)).continuousAt.tendsto.comp
      (tail_small hs0 hg hm)
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by positivity : 0 < 1/s),mul_zero]
      using ENNReal.Tendsto.const_mul ht (Or.inr hK)
  have sum : Summable v := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨F,hF⟩ := (small.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    refine ⟨F,fun G hG => ?_⟩
    have he : ‖∑ k ∈ G, v k‖ₑ < ENNReal.ofReal ε := by
      refine lt_of_le_of_lt ((bound G).trans ?_) hF
      apply mul_le_mul_right
      exact ENNReal.rpow_le_rpow (lintegral_mono fun x =>
        ENNReal.rpow_le_rpow (finset_le_tail g x hG) (by positivity)) (by positivity)
    rw [← ofReal_norm] at he
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp he
  let u := ∑' k, v k
  refine ⟨⇑u,Lp.memLp _,?_,?_⟩
  · have hlim : Tendsto (fun F : Finset ℤ => ∑ k ∈ F, v k) atTop (𝓝 u) := sum.hasSum
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
    refine hlim.congr fun F => ?_
    exact eLpNorm_congr_ae ((coe_sum hg F).sub Filter.EventuallyEq.rfl)
  · rw [← Lp.eNorm_def]
    refine le_of_tendsto' (continuous_eNorm.continuousAt.tendsto.comp sum.hasSum) fun F =>
      (bound F).trans ?_
    apply mul_le_mul_right
    exact ENNReal.rpow_le_rpow (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (sum_le_tsum F) (by positivity)) (by positivity)

end BandSynthesis

end VacuumTransport
