module

public import VacuumTransport.HarmonicAnalysis.M10Far
public import VacuumTransport.HarmonicAnalysis.NearAction

/-!
# Vanishing of the comparable remainder

At a fixed frequency gap, the near-collinear part gains a full angular
power in a single slot. Proposition 19 costs less than this gain. The far
sum tends to zero at every fixed positive resolution, so the two limits
give cancellation on the entire comparable region.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

open Principal

variable [NeZero m]

lemma finSum_bound {F : TriFamily m} (hf : BoundedFamily F)
    {D : FI m → FI m → FI m → ℝ} {κ M : ℝ}
    (hD : ∀ A B C, ∃ T : L3Tri m, RealizesTri (F A B C) T ∧ ‖T‖ ≤ D A B C * κ)
    {w : FI m → S} (hw : ∀ A, ‖LambdaL3 (w A)‖ ≤ M) :
    ‖finSum F w‖ ≤ (∑ A, ∑ B, ∑ C, D A B C) * κ * M ^ 3 := by
  unfold finSum
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)))
  obtain ⟨T,hT,hb⟩ := hD A B C
  rw [act_eq (hf A B C) hT]
  exact norm_tri_bound hb (hw A) (hw B) (hw C)

variable (b : LorentzMetric m) (a : Angular m)

lemma near_bounded {K : ℤ} (hK : 8 ≤ K)
    {δ R : ℝ} {s : Finset E} {U V W : E → L →L[ℂ] L}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hc : CollarCaps δ R s U V W) :
    BoundedFamily (∑ t ∈ nearTriples δ s, capSector b a K δ s t) :=
  BoundedFamily.sum (fun _ ht => capSector_bounded b a hK hδ hd hc (near_subset _ _ ht))

theorem near_finSum_bound (hm : 3 ≤ m) {K : ℤ} (hK : 8 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {δ R : ℝ} {s : Finset E} {U V W : E → L →L[ℂ] L},
      0 < δ → δ ≤ 1/100 → 0 ≤ R → CollarCaps δ R s U V W →
      ∀ {M : ℝ} {w : FI m → S}, (∀ A, ‖LambdaL3 (w A)‖ ≤ M) →
        ‖finSum (∑ t ∈ nearTriples δ s, capSector b a K δ s t) w‖ ≤ D * (δ * R) * M ^ 3 := by
  choose D hD hb using fun A B C => near_action hm b a A B C hK
  refine ⟨∑ A, ∑ B, ∑ C, D A B C, Finset.sum_nonneg fun A _ =>
    Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun C _ => hD A B C,
    fun {_ _ _ _ _ _} hδ hd hR hc {_ _} hw => ?_⟩
  refine finSum_bound (near_bounded b a hK hδ hd hc) (D := D) ?_ hw
  intro A B C
  obtain ⟨T,hT,ht⟩ := hb A B C hδ hd hR hc
  rw [← mul_assoc]
  refine ⟨T,?_,ht⟩
  convert hT using 1
  funext ξ η
  simp only [Finset.sum_apply,capSector_apply]

/-- Vanishing at a fixed dyadic gap. First choose the resolution of the
signed angular net, then let the sequence parameter tend to infinity. -/
theorem regular_vanish (hm : 4 ≤ m)
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K) :
    Vanishes w (regularFamily b a K) := by
  have hm' : 1 ≤ m := by omega
  have hm₄ : (4 : ℝ) ≤ m := by exact_mod_cast hm
  let q : ℝ := m + 2
  let α := 1 - ((m:ℝ)-1) / (q-2)
  have hq : 3 ≤ q := by unfold q; linarith
  have hα : 0 < α := cap_exponent_pos (by unfold q; linarith) hm'
  obtain ⟨M,hM,hu⟩ := H.bound
  obtain ⟨C,hC,hc⟩ := exists_homogeneous_collar_caps hm' hq
  obtain ⟨R,hR,hb⟩ := near_finSum_bound b a (by omega) hK
  have ht : Tendsto (fun δ : ℝ => R * C * δ ^ α * M ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.const_mul
      (R * C)).mul_const (M ^ 3)
    rw [Real.zero_rpow hα.ne', mul_zero, zero_mul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  refine ⟨regular_bounded b a hK, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have he := ht.eventually (gt_mem_nhds (half_pos hε))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/100 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd,hδ'⟩ := (hpos.and (hsmall.and he)).exists
  obtain ⟨s,U,V,W,hcaps⟩ := hc δ hδ hd.le
  have hl := far_vanish b a (by linarith) H hK hδ hd.le hcaps
  have hn := near_bounded b a hK hδ hd.le hcaps
  have hne := fun i => hb hδ hd.le (by positivity) hcaps (hu i)
  have hpow : δ * (C * δ ^ (-((m : ℝ) - 1) / (q-2))) = C * δ ^ α := by
    rw [show α = 1 + (-((m : ℝ) - 1) / (q-2)) by unfold α; ring, Real.rpow_add hδ, Real.rpow_one]
    ring
  filter_upwards [Metric.tendsto_nhds.mp hl.lim _ (half_pos hε)] with i hi
  rw [dist_zero_right,regular_split b a K hcaps,finSum_add hl.bdd hn]
  have hi' := hne i
  rw [hpow, ← mul_assoc R C] at hi'
  rw [dist_zero_right] at hi
  exact (norm_add_le _ _).trans_lt ((add_lt_add hi (hi'.trans_lt hδ')).trans_eq (add_halves ε))

end FlatCubic

end VacuumTransport
end
