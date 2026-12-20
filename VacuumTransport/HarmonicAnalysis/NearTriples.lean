module

public import VacuumTransport.HarmonicAnalysis.M10Density
public import VacuumTransport.HarmonicAnalysis.ComparableCaploc

/-!
# Packing for near-collinear comparable triples

Each centre has boundedly many partners within either signed cap.
Projecting the triples onto a pair costs one packing factor, and the
remaining projection onto a single centre costs another. The cube sum
for the enlarged cap family then controls the full trilinear norm.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.FlatCubic

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m
local notation "Triple" => (E × E × E)

def nearTriples (δ : ℝ) (s : Finset E) : Finset Triple :=
  (s ×ˢ s ×ˢ s).filter fun t =>
    (‖t.1 - t.2.1‖ ≤ 4*δ ∨ ‖t.1 + t.2.1‖ ≤ 4*δ) ∧
    (‖t.1 - t.2.2‖ ≤ 4*δ ∨ ‖t.1 + t.2.2‖ ≤ 4*δ)

lemma nearTriples_pairs {δ : ℝ} (hδ : 0 < δ) {s : Finset E} {t : Triple}
    (ht : t ∈ nearTriples δ s) :
    (t.1,t.2.1) ∈ activePairs δ s ∧ (t.1,t.2.2) ∈ activePairs δ s := by
  simp only [nearTriples, activePairs, Finset.mem_filter, Finset.mem_product, dist_eq_norm,
    sub_neg_eq_add] at ht ⊢
  have h : 4 * δ ≤ 6 * δ := by linarith
  have h' (x : E) (hx : ‖t.1 - x‖ ≤ 4 * δ ∨ ‖t.1 + x‖ ≤ 4 * δ) :
      ‖t.1 - x‖ ≤ 6 * δ ∨ ‖t.1 + x‖ ≤ 6 * δ :=
    hx.imp (fun h₁ => h₁.trans h) (fun h₁ => h₁.trans h)
  exact ⟨⟨⟨ht.1.1, ht.1.2.1⟩, h' _ ht.2.1⟩, ⟨⟨ht.1.1, ht.1.2.2⟩, h' _ ht.2.2⟩⟩

private theorem near_pair_sum {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s)
    (p q : Triple → E) (hp : ∀ t ∈ nearTriples δ s, (t.1,p t) ∈ activePairs δ s)
    (hq : ∀ t ∈ nearTriples δ s, (t.1,q t) ∈ activePairs δ s)
    (he : ∀ u v, u.1 = v.1 → p u = p v → q u = q v → u = v)
    (f : E × E → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ nearTriples δ s, f (t.1,p t) ≤
      ((2 * 13 ^ m : ℕ) : ℝ) * ∑ u ∈ activePairs δ s, f u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => (t.1, p t))
    (t := activePairs δ s) hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  let S := (nearTriples δ s).filter fun t => (t.1,p t) = u
  have hcard : S.card ≤ 2 * 13 ^ m := by
    refine le_trans (Finset.card_le_card_of_injOn (fun t : Triple => (t.1,q t)) ?_ ?_)
      (activePairs_fst hδ hs u.1)
    · intro t ht
      obtain ⟨ht', ht''⟩ := Finset.mem_filter.mp ht
      have ht₁ := congrArg Prod.fst ht''
      exact Finset.mem_filter.mpr ⟨hq t ht', ht₁⟩
    · intro x hx y hy h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      have h₃ := congrArg Prod.snd ((Finset.mem_filter.mp hx).2.trans
        (Finset.mem_filter.mp hy).2.symm)
      exact he x y h₁ h₃ h₂
  rw [Finset.sum_congr rfl (g := fun _ => f u)
    (fun t ht => congrArg f (Finset.mem_filter.mp ht).2), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf _)

/-- The three coordinate projections have a common bounded multiplicity. -/
theorem near_triple_sums {δ : ℝ} (hδ : 0 < δ) {s : Finset E} (hs : IsCapNet δ s)
    (f : E → ℝ) (hf : ∀ x, 0 ≤ f x) :
    let R := ((2 * 13 ^ m : ℕ) : ℝ) ^ 2 * ∑ x ∈ s, f x
    (∑ t ∈ nearTriples δ s, f t.1) ≤ R ∧ (∑ t ∈ nearTriples δ s, f t.2.1) ≤ R ∧
      (∑ t ∈ nearTriples δ s, f t.2.2) ≤ R := by
  let p := fun t : Triple => t.2.1
  let q := fun t : Triple => t.2.2
  have hp : ∀ t ∈ nearTriples δ s, (t.1,p t) ∈ activePairs δ s :=
    fun _ h => (nearTriples_pairs hδ h).1
  have hq : ∀ t ∈ nearTriples δ s, (t.1,q t) ∈ activePairs δ s :=
    fun _ h => (nearTriples_pairs hδ h).2
  have he : ∀ u v : Triple, u.1 = v.1 → p u = p v → q u = q v → u = v :=
    fun _ _ h₁ h₂ h₃ => Prod.ext h₁ (Prod.ext h₂ h₃)
  have h₁ := sum_pairs_fst_le (activePairs_subset δ s) hf (activePairs_fst hδ hs)
  have h₂ := sum_pairs_snd_le (activePairs_subset δ s) hf (activePairs_snd hδ hs)
  dsimp only
  rw [sq, mul_assoc]
  have hA : (0:ℝ) ≤ ((2 * 13 ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
  exact ⟨(near_pair_sum hδ hs p q hp hq he (fun t => f t.1) (fun _ => hf _)).trans
      (mul_le_mul_of_nonneg_left h₁ hA),
    (near_pair_sum hδ hs p q hp hq he (fun t => f t.2) (fun _ => hf _)).trans
      (mul_le_mul_of_nonneg_left h₂ hA),
    (near_pair_sum hδ hs q p hq hp (fun u v h a b => he u v h b a)
      (fun t => f t.2) (fun _ => hf _)).trans (mul_le_mul_of_nonneg_left h₂ hA)⟩

/-- Sum a localized comparable bound over all near-collinear triples. -/
theorem near_net_opNorm_le {δ C B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {s : Finset E} {H S F : E → L →L[ℂ] L} (hc : CollarCaps δ C s H S F)
    {T : Triple → L3Tri m}
    (hT : ∀ t ∈ nearTriples δ s, ∀ f g h : L,
      ‖T t f g h‖ ≤ B * ‖S t.1 f‖ * ‖S t.2.1 g‖ * ‖S t.2.2 h‖) :
    ‖∑ t ∈ nearTriples δ s, T t‖ ≤ B * ((2 * 13 ^ m : ℕ) : ℝ) ^ 2 * C := by
  let A := ((2 * 13 ^ m : ℕ) : ℝ) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hR : 0 ≤ B * A * C := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
  intro f hf
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
  intro g hg
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hR
  intro h hh
  simp only [sum_apply]
  have hb (u : L) (hu : ‖u‖ = 1) : A * (∑ x ∈ s, ‖S x u‖ ^ 3) ≤ A * C :=
    mul_le_mul_of_nonneg_left (by simpa only [hu, one_pow, mul_one] using hc.sharp.2 u) hA
  have he (u : L) := near_triple_sums hδ hc.net (fun x => ‖S x u‖ ^ 3) (fun _ => by positivity)
  have h₁ := (he f).1.trans (hb f hf)
  have h₂ := (he g).2.1.trans (hb g hg)
  have h₃ := (he h).2.2.trans (hb h hh)
  have hsum : ∑ t ∈ nearTriples δ s,
      (‖S t.1 f‖ ^ 3 + ‖S t.2.1 g‖ ^ 3 + ‖S t.2.2 h‖ ^ 3) ≤ 3 * (A * C) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  calc
    _ ≤ ∑ t ∈ nearTriples δ s, ‖T t f g h‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ nearTriples δ s, B / 3 *
        (‖S t.1 f‖ ^ 3 + ‖S t.2.1 g‖ ^ 3 + ‖S t.2.2 h‖ ^ 3) := by
      refine Finset.sum_le_sum fun t ht => (hT t ht f g h).trans ?_
      have hmul := mul3_le_cube_avg (norm_nonneg (S t.1 f)) (norm_nonneg (S t.2.1 g))
        (norm_nonneg (S t.2.2 h))
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hmul hB).trans_eq (by ring))
    _ ≤ B / 3 * (3 * (A * C)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B * A * C := by ring

open Microlocal.VacuumSequence

/-- The homogeneous partition symbol for one centre. -/
def baseCap (δ : ℝ) (s : Finset E) (ν : E) := capSym δ ν (capProf δ s ν)

/-- Subtract the linear Ward term centred at `l` on the `ν` cap. -/
def gainCap (a : Angular m) (δ : ℝ) (s : Finset E) (l ν ξ : E) :=
  ((a (dirN ξ) - a l * ⟪l, dirN ξ⟫ : ℝ) : ℂ) * baseCap δ s ν ξ

end VacuumTransport.FlatCubic
