module

public import VacuumTransport.VacuumSequence.RosenEinstein

/-!
# Genuine vacuum backreaction

Every physical measure obtained for the rotating sequence has
positive time-time moment against a nonnegative interior cutoff.
The weak-limit Ricci curvature is nonzero at the origin.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


variable {p : ℝ} {hp : 3 < p} {r : Selection} {μ : Measure (Xs 4)}

theorem probe_identity (h : (sequence hp).EinsteinVlasov r μ)
    (w : Pt) {χ : E → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hs : tsupport χ ⊆ dom) :
    Integrable (fun x : Pt => 2 * (w 0 + w 1) ^ 2 * χ ((coord 4).symm x) * cos (phase x) ^ 2) ∧
    Integrable (fun z : Xs 4 =>
      χ z.1 * bdot_g (background.metric z.1) (cv (z.2 : E)) w ^ 2) μ ∧
    (∫ x : Pt, 2 * (w 0 + w 1) ^ 2 * χ ((coord 4).symm x) * cos (phase x) ^ 2) =
      ∫ z, χ z.1 * bdot_g (background.metric z.1) (cv (z.2 : E)) w ^ 2 ∂μ := by
  have hv : Continuous (probe w χ) := hc.smul continuous_const
  have hv' : HasCompactSupport (probe w χ) :=
    hk.isCompact.of_isClosed_subset (isClosed_tsupport _) (probe_support w χ)
  have ht := h.stress _ hv hv' (probe_symm _ _) ((probe_support w χ).trans hs)
  change Integrable (einDensity background.metric (probe w χ)) ∧
    Integrable (stressDensity background.metric (probe w χ)) μ ∧
    (∫ y, einDensity background.metric (probe w χ) y) =
      ∫ z, stressDensity background.metric (probe w χ) z ∂μ at ht
  have he : einDensity background.metric (probe w χ) =
      fun x => 2 * (w 0 + w 1) ^ 2 * χ ((coord 4).symm x) * cos (phase x) ^ 2 :=
    funext (probe_einstein hs)
  have hd : stressDensity background.metric (probe w χ) =
      fun z => χ z.1 * bdot_g (background.metric z.1) (cv (z.2 : E)) w ^ 2 :=
    funext (probe_stress w χ)
  rwa [he,hd] at ht

theorem time_moment (h : (sequence hp).EinsteinVlasov r μ)
    {χ : E → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ dom) :
    Integrable (fun x : Pt => 2 * χ ((coord 4).symm x) * cos (phase x) ^ 2) ∧
    Integrable (fun z : Xs 4 => χ z.1 * (z.2 : E) 0 ^ 2) μ ∧
    (∫ x : Pt, 2 * χ ((coord 4).symm x) * cos (phase x) ^ 2) =
      ∫ z, χ z.1 * (z.2 : E) 0 ^ 2 ∂μ := by
  have ht := probe_identity h timeDir hc hk hs
  have hw : (timeDir 0 + timeDir 1) ^ 2 = 1 := by norm_num [timeDir]
  simpa only [hw, mul_one, pair_time, neg_sq] using ht

theorem null_moment (h : (sequence hp).EinsteinVlasov r μ)
    {χ : E → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ dom) :
    Integrable (fun z : Xs 4 => χ z.1 * ((z.2 : E) 0 + (z.2 : E) 1) ^ 2) μ ∧
      (∫ z, χ z.1 * ((z.2 : E) 0 + (z.2 : E) 1) ^ 2 ∂μ) = 0 := by
  have ht := probe_identity h n hc hk hs
  have hw : (n 0 + n 1) ^ 2 = 0 := by norm_num [n]
  simpa only [hw,mul_zero,zero_mul,integral_zero,pair_null,neg_sq] using
    And.intro ht.2.1 ht.2.2.symm

theorem positive_moment (h : (sequence hp).EinsteinVlasov r μ) :
    ∃ χ : Cut 4, tsupport χ.fn ⊆ dom ∧ (∀ x, 0 ≤ χ x) ∧ χ 0 = 1 ∧
      Integrable (fun z : Xs 4 => χ z.1 * (z.2 : E) 0 ^ 2) μ ∧
      0 < ∫ z, χ z.1 * (z.2 : E) 0 ^ 2 ∂μ := by
  obtain ⟨χ,hs,h1,hb⟩ := plateau_in isCompact_singleton open_dom
    (singleton_subset_iff.mpr zero_mem_dom)
  have hc := χ.smooth.continuous
  have hv : χ 0 = 1 := interior_subset (h1 (mem_singleton _))
  obtain ⟨hi,hj,he⟩ := time_moment h hc χ.compact hs
  refine ⟨χ,hs,fun x => (hb x).1,hv,hj,?_⟩
  rw [← he]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Pt)) ?_ hi ?_ ?_
  · unfold phase
    fun_prop
  · exact fun x => mul_nonneg (mul_nonneg (by norm_num) (hb _).1) (sq_nonneg _)
  simp only [map_zero, hv,phase,Pi.zero_apply,sub_zero,Real.cos_zero,one_pow,mul_one]
  norm_num

theorem physical_nonzero (h : (sequence hp).EinsteinVlasov r μ) : μ ≠ 0 := by
  obtain ⟨_,_,_,_,_,hi⟩ := positive_moment h
  intro he
  simp [he] at hi

lemma limit_not_vacuum (hp : 3 < p) : RicF (chart (sequence hp).g) 0 0 0 = 2 := by
  have hx : 0 < cos (phase 0) := by simp [phase]
  change RicF (chart background.metric) 0 0 0 = 2
  rw [background_ricci hx]
  norm_num [n]

/-- The nonzero witness satisfies all the sequence hypotheses and
both conclusions of Theorem 1 for the same extracted measure. -/
theorem backreaction (hp : 3 < p) :
    ∃ (S : OpenChart 4 p) (r : Selection) (μ : Measure (Xs 4)),
      S.EinsteinVlasov r μ ∧ μ ≠ 0 ∧ RicF (chart S.g) 0 0 0 = 2 := by
  obtain ⟨r,μ,h⟩ := (sequence hp).vacuum_transport hp
  exact ⟨sequence hp, r, μ, h, physical_nonzero h, limit_not_vacuum hp⟩

theorem backreaction_at_origin (hp : 3 < p) :
    ∃ (S : OpenChart 4 p) (r : Selection) (μ : Measure (Xs 4)),
      (0 : E) ∈ S.dom ∧ S.EinsteinVlasov r μ ∧ μ ≠ 0 ∧ RicF (chart S.g) 0 0 0 = 2 := by
  obtain ⟨r,μ,h⟩ := (sequence hp).vacuum_transport hp
  exact ⟨sequence hp, r, μ, zero_mem_dom, h, physical_nonzero h, limit_not_vacuum hp⟩

end VacuumTransport.Microlocal.VacuumSequence.Rosen
