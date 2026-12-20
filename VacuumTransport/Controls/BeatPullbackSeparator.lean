module

public import VacuumTransport.Controls.WaveSymbol
public import VacuumTransport.Controls.WaveScales
public import VacuumTransport.Controls.WaveEscape
public import VacuumTransport.Controls.WaveResonance

/-!
# Dyadic translations of a separated symbol

The low and high frequencies may vary together at a fixed ratio.
A neighbourhood of each nonzero high carrier sees finitely many bands.
This gives continuity for every smooth choice of the two cutoffs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


local notation "E" => EuclideanSpace ℝ (Fin m)

namespace SepBands

variable (D : SepBands m)

/-- The fixed-gap weight multiplying a separated angular profile. -/
def weight (K : ℤ) : E → E → ℂ := sepSym D.low D.band K (fun _ _ => 1)

lemma weight_dilate (K j : ℤ) (ξ η : E) :
    D.weight K ((2 : ℝ) ^ j • ξ) ((2 : ℝ) ^ j • η) = D.weight K ξ η := by
  simp only [weight,sepSym]
  rw [← (Equiv.addLeft j).tsum_eq (fun k : ℤ =>
    D.low ((2 : ℝ) ^ (K-k) • ((2 : ℝ) ^ j • ξ)) * (1 : ℂ) *
      D.band ((2 : ℝ) ^ (-k) • ((2 : ℝ) ^ j • η)) *
      D.band ((2 : ℝ) ^ (-k) • (-((2 : ℝ) ^ j • ξ + (2 : ℝ) ^ j • η))))]
  refine tsum_congr fun k => ?_
  simp only [show Equiv.addLeft j k = j + k from rfl, ← smul_add,← smul_neg,smul_smul,
    ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    show K - (j+k) + j = K-k by ring, show -(j+k) + j = -k by ring]

theorem weight_continuousAt (K : ℤ) {p : E × E} (hp : p.2 ≠ 0) :
    ContinuousAt (Function.uncurry (D.weight K)) p := by
  have h₀ := norm_pos_iff.mpr hp
  obtain ⟨l,hl⟩ := (two_zpow_neg_tendsto_zero.eventually
    (gt_mem_nhds (show 0 < ‖p.2‖ / 4 by positivity))).exists
  obtain ⟨u,hu⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (4 * ‖p.2‖))).exists
  let I := Finset.Icc (-l) (u:ℤ)
  let f := fun q : E × E => ∑ k ∈ I, D.low ((2 : ℝ) ^ (K-k) • q.1) * (1 : ℂ) *
    D.band ((2 : ℝ) ^ (-k) • q.2) * D.band ((2 : ℝ) ^ (-k) • (-(q.1 + q.2)))
  have hf : Continuous f := by
    have hc := D.lowCS.smooth.continuous
    have hb := D.bandCS.smooth.continuous
    unfold f
    refine continuous_finsetSum I fun k _ => ?_
    fun_prop
  refine hf.continuousAt.congr ?_
  have h₁ : ∀ᶠ q : E × E in 𝓝 p, ‖p.2‖/2 < ‖q.2‖ :=
    continuousAt_const.eventually_lt continuous_snd.norm.continuousAt (by linarith)
  have h₂ : ∀ᶠ q : E × E in 𝓝 p, ‖q.2‖ < 2*‖p.2‖ :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [h₁,h₂] with q hq hq'
  symm
  refine tsum_eq_sum (s := I) fun k hk => ?_
  have hz : D.band ((2 : ℝ) ^ (-k) • q.2) = 0 := by
    by_contra hn
    obtain ⟨ha,hb⟩ := D.bandSupport _ hn
    rw [norm_zpow_smul,zpow_neg,le_inv_mul_iff₀ (by positivity)] at ha
    rw [norm_zpow_smul,zpow_neg,inv_mul_le_iff₀ (by positivity)] at hb
    apply hk
    rw [Finset.mem_Icc, ← zpow_le_zpow_iff_right₀ (one_lt_two : (1:ℝ) < 2),
      ← zpow_le_zpow_iff_right₀ (one_lt_two : (1:ℝ) < 2),zpow_natCast]
    constructor <;> linarith
  rw [hz,mul_zero,zero_mul]

open Beats

lemma weight_translate (K : ℤ) (Ψ : AngularFn m) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (x y : E) :
    Tendsto (fun i => D.symbol K Ψ (x + (slow u).p i) (y + (slow v).p i))
      atTop (𝓝 (D.symbol K Ψ u v)) := by
  have hc := (D.weight_continuousAt K (p := (u,v)) hv).tendsto.comp
    (((slow u).shifted x).prodMk_nhds ((slow v).shifted y))
  simp only [Function.comp_def,Function.uncurry_def,slow,Beats.low,
    ← zpow_natCast,← zpow_neg,weight_dilate] at hc
  simp only [symbol,sepSym_eq_mul D.low D.band K (angularTest Ψ.val)]
  exact hc.mul (angular_limit (slow u) (slow v) Ψ hu hv x y)

lemma symbol_eventually_zero (Ψ : AngularFn m) {u : E} (hu : u ≠ 0) (v : E) :
    ∀ᶠ K : ℤ in atTop, D.symbol K Ψ u v = 0 := by
  have ht := (two_zpow_neg_tendsto_zero.const_mul ((2:ℝ) ^ (3:ℤ))).mul_const ‖v‖
  rw [mul_zero,zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds
    (show 0 < 2 * ‖u‖ by exact mul_pos two_pos (norm_pos_iff.mpr hu)))] with K hK
  by_contra h
  have hb := (sepSym_geometry D.lowSupport D.bandSupport h).2.2.2.1
  rw [sub_eq_add_neg,zpow_add₀ two_ne_zero] at hb
  exact (not_lt_of_ge hb) hK

end SepBands

namespace Beats

open FlatCubic

/-- Exact resonance law for a fixed gap. The unnormalized vectors enter
both the dyadic weight and the three factors from the multiplier Λ. -/
theorem fixed_gap_packet [NeZero m] (D : SepBands m) (K : ℤ) (Ψ : AngularFn m)
    (χ : 𝓢(E, ℂ)) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (w : E) :
    Tendsto (fun j => act (D.symbol K Ψ)
      ((slow u).wave χ j) ((slow v).wave χ j) ((slow w).wave χ j)) atTop
      (𝓝 (if u + v + w = 0 then
        D.symbol K Ψ u v * (‖u‖ : ℂ) * ‖v‖ * ‖w‖ * ∫ x, χ x ^ 3 else 0)) := by
  split
  · next hz =>
    refine resonant _ _ _ χ (D.triSymbol K Ψ) (D.weight_translate K Ψ hu hv) ?_
    intro j
    simp only [slow,← smul_add,hz,smul_zero]
  · next hz =>
    refine escaping _ _ _ _ (D.triSymbol K Ψ) ?_
    simp only [slow,← smul_add]
    exact fast_escape low_large (slow (u + v + w)).along hz

end Beats

end VacuumTransport
