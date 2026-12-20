module

public import VacuumTransport.HarmonicAnalysis.CollarSeminorm
public import VacuumTransport.HarmonicAnalysis.TrilinearCompletion
public import VacuumTransport.HarmonicAnalysis.SeparatedLeading

/-!
# Finite synthesis for the separated diagonal collar

The estimate is in the operator norm of continuous trilinear forms. This keeps
the three fields independent, and permits arbitrary uniformly bounded sequences
in the final limiting argument.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m

/-- Each separated symbol is a fixed dyadic multiplier times the angular test. -/
lemma sepSym_finset_sum {ι : Type*} (s : Finset ι) (χ d : E → ℂ) (K : ℤ)
    (Φ : ι → E → E → ℂ) :
    sepSym χ d K (fun ξ η => ∑ i ∈ s, Φ i ξ η) =
      fun ξ η => ∑ i ∈ s, sepSym χ d K (Φ i) ξ η := by
  funext ξ η
  rw [sepSym_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (sepSym_eq_mul _ _ _ _ _ _).symm

theorem norm_tri_apply_le (T : L3Tri m) (f g h : L) :
    ‖T f g h‖ ≤ ‖T‖ * ‖f‖ * ‖g‖ * ‖h‖ := by
  refine ((T f g).le_opNorm h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
  exact ((T f).le_opNorm g).trans (mul_le_mul_of_nonneg_right (T.le_opNorm f) (norm_nonneg g))

private lemma norm_tri_of_unit {T : L3Tri m} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ f g h : L, ‖f‖ = 1 → ‖g‖ = 1 → ‖h‖ = 1 → ‖T f g h‖ ≤ D) :
    ‖T‖ ≤ D := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hD
  intro f hf
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hD
  intro g hg
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hD fun h hh => hb f g h hf hg hh

/-- Count each projected norm at most twice the single-sign packing number,
including the third projection centred at the antipode. -/
theorem collar_net_opNorm_le {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {s : Finset E} {H S F : E → L →L[ℂ] L} (hc : CollarCaps δ C s H S F)
    {T : E × E → L3Tri m}
    (hT : ∀ p ∈ activePairs δ s, ∀ f g h : L,
      ‖T p f g h‖ ≤ B * ‖S p.1 f‖ * ‖S p.2 g‖ * ‖F p.2 h‖) :
    ‖∑ p ∈ activePairs δ s, T p‖ ≤ B * ((2 * 13 ^ m : ℕ) : ℝ) * C := by
  refine norm_tri_of_unit (by positivity) fun f g h hf hg hh => ?_
  simp only [sum_apply]
  let A := ((2 * 13 ^ m : ℕ) : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hfst : ∑ p ∈ activePairs δ s, ‖S p.1 f‖ ^ 3 ≤ A * C := by
    refine (sum_pairs_fst_le (activePairs_subset δ s) (f := fun ν => ‖S ν f‖ ^ 3)
      (fun _ => by positivity) (activePairs_fst hδ hc.net)).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [hf, one_pow, mul_one] using hc.sharp.2 f) hA
  have hsnd : ∑ p ∈ activePairs δ s, ‖S p.2 g‖ ^ 3 ≤ A * C := by
    refine (sum_pairs_snd_le (activePairs_subset δ s) (f := fun ν => ‖S ν g‖ ^ 3)
      (fun _ => by positivity) (activePairs_snd hδ hc.net)).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [hg, one_pow, mul_one] using hc.sharp.2 g) hA
  have hthd : ∑ p ∈ activePairs δ s, ‖F p.2 h‖ ^ 3 ≤ A * C := by
    refine (sum_pairs_snd_le (activePairs_subset δ s) (f := fun ν => ‖F ν h‖ ^ 3)
      (fun _ => by positivity) (activePairs_snd hδ hc.net)).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [hh, one_pow, mul_one] using hc.flat.2 h) hA
  have hsum : ∑ p ∈ activePairs δ s,
      (‖S p.1 f‖ ^ 3 + ‖S p.2 g‖ ^ 3 + ‖F p.2 h‖ ^ 3) ≤ 3 * (A * C) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  calc
    _ ≤ ∑ p ∈ activePairs δ s, ‖T p f g h‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ activePairs δ s, B / 3 *
        (‖S p.1 f‖ ^ 3 + ‖S p.2 g‖ ^ 3 + ‖F p.2 h‖ ^ 3) := by
      refine Finset.sum_le_sum fun p hp => (hT p hp f g h).trans ?_
      have hmul := mul3_le_cube_avg (norm_nonneg (S p.1 f)) (norm_nonneg (S p.2 g))
        (norm_nonneg (F p.2 h))
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hmul hB).trans_eq (by ring))
    _ ≤ B / 3 * (3 * (A * C)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B * A * C := by ring

/-- Assemble the true Fourier pairing on the full signed collar from the
localized estimates on a single net. -/
theorem collar_synthesis {χ d : E → ℂ} {K : ℤ} {Ψ : E → E → ℝ}
    {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {s : Finset E} {H S F : E → L →L[ℂ] L} (hc : CollarCaps δ C s H S F)
    (hl : ∀ ν ∈ s, ∀ ω₁ ∈ s,
      (∃ A, TriSymbol (sepSym χ d K (collarPiece δ s Ψ ν ω₁)) A) ∧
      ∀ f g h : 𝓢(E, ℂ),
        ‖triForm (sepSym χ d K (collarPiece δ s Ψ ν ω₁)) f g h‖ₑ ≤ ENNReal.ofReal B *
          eLpNorm (symbolOp (sharpCap δ ν) f) 3 volume *
          eLpNorm (symbolOp (sharpCap δ ω₁) g) 3 volume *
          eLpNorm (symbolOp (flatCap δ ω₁) h) 3 volume) :
    ∃ T : L3Tri m, RealizesTri (sepSym χ d K (collarTest δ Ψ)) T ∧
      ‖T‖ ≤ B * ((2 * 13 ^ m : ℕ) : ℝ) * C := by
  let Φ (p : E × E) := collarPiece δ s Ψ p.1 p.2
  have h (p : E × E) (hp : p ∈ activePairs δ s) :
      ∃ T : L3Tri m, RealizesTri (sepSym χ d K (Φ p)) T ∧
        ∀ f g k : L, ‖T f g k‖ ≤ B * ‖S p.1 f‖ * ‖S p.2 g‖ * ‖F p.2 k‖ := by
    obtain ⟨hν, hω⟩ := Finset.mem_product.mp (activePairs_subset δ s hp)
    obtain ⟨⟨_, hσ⟩, hb⟩ := hl _ hν _ hω
    exact exists_localized_trilinear_completion hσ (hc.sharp.1 _ hν)
      (hc.sharp.1 _ hω) (hc.flat.1 _ hω) hB hb
  choose! T hT using h
  refine ⟨∑ p ∈ activePairs δ s, T p, ?_,
    collar_net_opNorm_le hδ hC hB hc (fun p hp => (hT p hp).2)⟩
  have he : collarTest δ Ψ = fun ξ η => ∑ p ∈ activePairs δ s, Φ p ξ η :=
    funext fun ξ => funext (collarTest_eq_sum hδ Ψ hc.localized hc.partition ξ)
  rw [he, sepSym_finset_sum]
  exact RealizesTri.sum (φ := fun p => sepSym χ d K (Φ p)) (fun p hp => (hT p hp).1)

/-- The geometric and analytic reduction to the localized form of Lemma 20.
All cap data, including the two enlarged families and the seminorm constant, are
constructed here. -/
theorem homogeneous_collar_of_caploc (hm : 1 ≤ m) {q : ℝ} (hq : 3 ≤ q)
    {χ d : E → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ (K : ℤ) (δ : ℝ), (2 : ℝ) ^ (3 - K) ≤ δ → δ ≤ 1/100 →
      ∀ (ν ω₁ : E), ‖ν‖ = 1 → ‖ω₁‖ = 1 → ∀ (Φ : E → E → ℂ) (B : ℝ),
      SepCapTest δ ν ω₁ Φ B →
        (∃ A, TriSymbol (sepSym χ d K Φ) A) ∧
        ∀ f g h : 𝓢(E, ℂ), ‖triForm (sepSym χ d K Φ) f g h‖ₑ ≤ ENNReal.ofReal (C * B) *
          eLpNorm (symbolOp (sharpCap δ ν) f) 3 volume *
          eLpNorm (symbolOp (sharpCap δ ω₁) g) 3 volume *
          eLpNorm (symbolOp (flatCap δ ω₁) h) 3 volume)
    {Ψ : E → E → ℝ} (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain m))
    {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ u v| ≤ M * δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1/100 →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ → ∃ T : L3Tri m,
        RealizesTri (sepSym χ d K (collarTest δ Ψ)) T ∧
          ‖T‖ ≤ D * δ ^ (1 - ((m:ℝ) - 1) / (q - 2)) := by
  obtain ⟨B, hB, hb⟩ := collarPiece_seminorm hΨ hM hnear
  obtain ⟨A, hA, ha⟩ := exists_homogeneous_collar_caps hm hq
  refine ⟨C * B * ((2 * 13 ^ m : ℕ) : ℝ) * A, by positivity, fun δ hδ hd K hK => ?_⟩
  obtain ⟨s, H, S, F, hc⟩ := ha δ hδ hd
  have htest := hb hδ hd hc.net hc.cover hc.localized
  obtain ⟨T, hT, ht⟩ := collar_synthesis (χ := χ) (d := d) (K := K) (Ψ := Ψ)
    hδ (by positivity) (show 0 ≤ C * (B * δ) by positivity) hc
    (fun ν hν ω₁ hω => hl K δ hK hd ν ω₁ (hc.net.1 ν hν) (hc.net.1 ω₁ hω)
      _ _ (htest ν hν ω₁ hω))
  refine ⟨T, hT, ht.trans_eq ?_⟩
  rw [show δ ^ (1 - ((m:ℝ) - 1) / (q - 2)) = δ * δ ^ (-((m:ℝ) - 1) / (q - 2)) by
    rw [sub_eq_add_neg, Real.rpow_add hδ, Real.rpow_one, neg_div]]
  ring

end VacuumTransport
