module

public import VacuumTransport.VacuumSequence.HessianOperator

/-!
# Differentiation of the integrated action

We integrate the change in the coordinate action density under a compact
perturbation. A uniform interval of nonsingularity is obtained on the
perturbation support. The scalar derivatives are then dominated on a
fixed compact set, even when the background action itself is infinite.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Set

namespace Jet

lemma first_at (u v : Jet m) (t : ℝ) (hu : valid (u + t • v)) :
    HasDerivAt (fun s : ℝ => energy (u + s • v)) (first (u + t • v) v) t := by
  have hl : HasDerivAt (fun s : ℝ => u + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add u
  exact ((smooth_at hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hl

lemma second_at (u v w : Jet m) (t : ℝ) (hu : valid (u + t • v)) :
    HasDerivAt (fun s : ℝ => first (u + s • v) w) (second (u + t • v) v w) t := by
  have hl : HasDerivAt (fun s : ℝ => u + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add u
  have h := (((smooth_at hu).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt _ hl
  simpa only [first, second, map_zero, add_zero] using! h.clm_apply (hasDerivAt_const t w)

end Jet

lemma compact_derivative {F G : ℝ → Rm m → ℝ} {K : Set (Rm m)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ t ∈ closedBall 0 δ, Continuous (F t))
    (hg : ∀ p : ℝ × Rm m, p.1 ∈ closedBall 0 δ →
      ContinuousAt (fun q => G q.1 q.2) p)
    (hz : ∀ t x, x ∉ K → F t x = 0 ∧ G t x = 0)
    (hd : ∀ x, ∀ t ∈ closedBall 0 δ, HasDerivAt (fun s => F s x) (G t x) t) :
    (∀ᶠ t in 𝓝 (0 : ℝ), Integrable (F t)) ∧ Integrable (G 0) ∧
      HasDerivAt (fun t => ∫ x, F t x) (∫ x, G 0 x) 0 := by
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (F t) := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hδ] with t ht
    exact (hf t ht).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => (hz t x hx).1)
  have hc : Continuous (G 0) := continuous_iff_continuousAt.mpr fun x =>
    (hg (0,x) (mem_closedBall_self hδ.le)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hgc : ContinuousOn (fun p : ℝ × Rm m => G p.1 p.2) (closedBall (0 : ℝ) δ ×ˢ K) :=
    fun p hp => (hg p hp.1).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod hK).exists_bound_of_continuousOn hgc
  have hb : Integrable (K.indicator (fun _ => C)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine ⟨hi, hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (closedBall_mem_nhds _ hδ) (hi.mono fun _ h => h.aestronglyMeasurable)
    hi.self_of_nhds hc.aestronglyMeasurable ?_ hb (Eventually.of_forall hd)⟩
  refine Eventually.of_forall fun x t ht => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC (t,x) ⟨ht,hx⟩
  · rw [indicator_of_notMem hx, (hz t x hx).2, norm_zero]

variable [NeZero m]

def varied (g : Rm m → LorentzMetric m) (w : FI m → Cut m) (t : ℝ) (x : Rm m) :=
  baseJet g x + t • testJet w x

variable {g : Rm m → LorentzMetric m} (hg : Reg (chart g))
include hg

lemma varied_smooth (w : FI m → Cut m) :
    Smooth (fun p : ℝ × Rm m => varied g w p.1 p.2) :=
  ((smooth_baseJet hg).comp contDiff_snd).add
    (contDiff_fst.smul ((smooth_testJet w).comp contDiff_snd))

lemma varied_valid (w : FI m → Cut m) :
    ∃ δ > (0 : ℝ), ∀ t ∈ closedBall 0 δ, ∀ x, Jet.valid (varied g w t x) := by
  let K := ⋃ P, tsupport (w P).fn
  have hk : IsCompact K := isCompact_iUnion fun P => (w P).compact
  let f := fun p : ℝ × Rm m => varied g w p.1 p.2
  have ho : IsOpen (f ⁻¹' {u | Jet.valid u}) :=
    Jet.isOpen_valid.preimage (varied_smooth hg w).continuous
  have hu : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' {u | Jet.valid u} := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change Jet.valid (varied g w t x)
    rw [varied, show t = 0 from ht, zero_smul, add_zero]
    exact base_valid g x
  obtain ⟨U,W,hU,_,h0,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton hk ho hu
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (h0 (mem_singleton _)))
  refine ⟨δ/2, by positivity, fun t ht x => ?_⟩
  by_cases hx : x ∈ K
  · exact hUW (a := (t,x)) ⟨hb (closedBall_subset_ball (by linarith) ht), hW hx⟩
  · rw [varied, testJet_zero w hx, smul_zero, add_zero]
    exact base_valid g x


def actionChange (g : Rm m → LorentzMetric m) (w : FI m → Cut m) (t : ℝ) :=
  ∫ x, Jet.energy (varied g w t x) - Jet.energy (baseJet g x)

def firstChange (g : Rm m → LorentzMetric m) (w t : FI m → Cut m) (s : ℝ) :=
  ∫ x, Jet.first (varied g w s x) (testJet t x)

lemma varied_smooth_x (w : FI m → Cut m) (t : ℝ) : Smooth (varied g w t) :=
  (smooth_baseJet hg).add ((contDiff_const (c := t)).smul (smooth_testJet w))

lemma first_change_deriv (w : FI m → Cut m) :
    (∀ᶠ t in 𝓝 (0 : ℝ), Integrable (fun x => Jet.energy (varied g w t x) -
      Jet.energy (baseJet g x))) ∧
    Integrable (firstDensity g w) ∧
    HasDerivAt (actionChange g w) (∫ x, firstDensity g w x) 0 := by
  obtain ⟨δ,hδ,hv⟩ := varied_valid hg w
  let F := fun t x => Jet.energy (varied g w t x) - Jet.energy (baseJet g x)
  let G := fun t x => Jet.first (varied g w t x) (testJet w x)
  have he : firstDensity g w = G 0 := by
    funext x
    simp only [G, varied, zero_smul, add_zero]
    exact (Jet.first_eq (g x).det_mat_neg.ne _ _ _).symm
  rw [he]
  refine compact_derivative (F := F) (G := G) (isCompact_iUnion fun P => (w P).compact) hδ
    (fun t ht => ((Jet.smooth_energy (varied_smooth_x hg w t) (hv t ht)).sub
      (Jet.smooth_energy (smooth_baseJet hg) (base_valid g))).continuous)
    (fun p hp => ?_) (fun t x hx => ?_) (fun x t ht => ?_)
  · have h := (Jet.smooth_at (hv p.1 hp p.2)).fderiv_right (m := 0) (by simp)
    exact (h.continuousAt.comp (f := fun q : ℝ × Rm m => varied g w q.1 q.2) (x := p)
      (varied_smooth hg w).continuous.continuousAt).clm_apply
      ((smooth_testJet w).continuous.comp continuous_snd).continuousAt
  · simp only [F, G, varied, testJet_zero w hx, smul_zero, add_zero, sub_self, Jet.first,
      map_zero, and_self]
  · exact (Jet.first_at (baseJet g x) (testJet w x) t (hv t ht x)).sub_const _

lemma second_change_deriv (w t : FI m → Cut m) :
    (∀ᶠ s in 𝓝 (0 : ℝ), Integrable (fun x => Jet.first (varied g w s x) (testJet t x))) ∧
    Integrable (hessian g w t) ∧
    HasDerivAt (firstChange g w t) (∫ x, hessian g w t x) 0 := by
  obtain ⟨δ,hδ,hv⟩ := varied_valid hg w
  let F := fun s x => Jet.first (varied g w s x) (testJet t x)
  let G := fun s x => Jet.second (varied g w s x) (testJet w x) (testJet t x)
  have he : hessian g w t = G 0 := by
    funext x
    simp only [G, hessian, varied, zero_smul, add_zero]
  rw [he]
  refine compact_derivative (F := F) (G := G) (isCompact_iUnion fun P => (t P).compact) hδ
    (fun s hs => (Jet.smooth_first (varied_smooth_x hg w s) (smooth_testJet t)
      (hv s hs)).continuous) (fun p hp => ?_) (fun s x hx => ?_) (fun x s hs => ?_)
  · have h := (Jet.smooth_at (hv p.1 hp p.2)).fderiv_right (m := 1) (by simp)
    have h' := h.fderiv_right (m := 0) (by simp)
    exact ((h'.continuousAt.comp (f := fun q : ℝ × Rm m => varied g w q.1 q.2) (x := p)
      (varied_smooth hg w).continuous.continuousAt).clm_apply
      ((smooth_testJet w).continuous.comp continuous_snd).continuousAt).clm_apply
        ((smooth_testJet t).continuous.comp continuous_snd).continuousAt
  · simp only [F, G, testJet_zero t hx, Jet.first, Jet.second, map_zero, and_self]
  · exact Jet.second_at (baseJet g x) (testJet w x) (testJet t x) s (hv s hs x)

/-- The symmetric operator is the derivative of the first variation
under genuine compactly supported perturbations. -/
theorem actionL_deriv (w : FI m → Cut m) {t : FI m → Cut m} (ht : SymTest t) :
    HasDerivAt (firstChange g w t) (tensorPair (actionL hg w) t) 0 := by
  rw [actionL_pair hg _ ht]
  exact (second_change_deriv hg w t).2.2

end VacuumTransport.Microlocal.VacuumSequence
