module

public import VacuumTransport.VacuumSequence.LocalCubic

/-!
# Reduction to the constant-background cubic

The exponent `p > 3` rules out concentration. The background varies by
a term tending to zero even for moving centers. The only flat estimate
required here concerns a single symmetric sequence satisfying (M9) with
the limiting Lorentzian matrix.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => Rm m

variable [NeZero m]

/-- The constant-coefficient conclusion of (M10) for physical symmetric waves. -/
def FlatLimit (m : ℕ) [NeZero m] (p : ℝ) (a : Angular m) : Prop :=
  ∀ (b : LorentzMetric m) (B : ℕ → Fin m × FI m → Fin m × FI m → 𝓢(Rm m, ℂ)) (w : ℕ → FI m → Cut m),
    Mixed.M9Sequence p (Principal.frozen b) B (fun n Q => (w n Q).sch) →
    (∀ n i j, (w n (i,j)).sch = (w n (j,i)).sch) →
    Tendsto (fun n => cubic (fun _ => b.mat) a (w n)) atTop (𝓝 0)

namespace Family

variable (S : Family m) (a : Angular m) (ζ : Cut m) {p : ℝ}

theorem tile_growth (hp : 3 < p) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : Tile m, t.radius * t.size ≤ R → ∀ k,
      t.Close S k → ‖S.tileCubic a ζ t k‖ₑ ≤ C * t.energy S k p ^ (3 / p) := by
  have hK := compact_box m (R+2)
  obtain ⟨A,hA,ha⟩ := Cubic.rescaled_cubic a.smooth a.hom a.odd S.smooth_g S.background_det hK
  obtain ⟨B,hB,hb⟩ := Tile.sum_grad S ζ hp hK
  refine ⟨A * B ^ 3, by finiteness, fun t ht k hc => ?_⟩
  have hu := (ha t (fun _ hy => t.region_box ht (t.phys_mem_region (Tile.box_mono hy)))
    (t.component ζ S k) (t.component_support ζ S k)).1
  refine hu.trans ((mul_le_mul_right (pow_le_pow_left' (hb t k (t.region_box ht) hc) 3)
    _).trans_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← mul_assoc]
  push_cast
  rw [show 1 / p * 3 = 3 / p by ring]

private lemma small_product {u : ℕ → ℝ} {ε : ℕ → ℝ≥0∞} {A B : ℝ≥0∞}
    (he : Tendsto ε atTop (𝓝 0)) (ha : A ≠ ⊤) (hb : B ≠ ⊤)
    (hu : ∀ n, ‖u n‖ₑ ≤ A * ε n * B) : Tendsto u atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul he (Or.inr ha)) (Or.inr hb)
  rw [mul_zero, zero_mul] at h
  exact tendsto_zero_iff_eNorm_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hu)

/-- Freezing first at each center and then at the limiting center. -/
theorem good_limit (hp : 3 < p) (flat : FlatLimit m p a)
    (t : ℕ → Tile m) (ν : ℕ → ℕ) (c : E)
    (hν : Tendsto ν atTop atTop) (hc : Tendsto (fun n => (t n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (t n).radius) atTop (𝓝 0))
    (hclose : ∀ n, (t n).Close S (ν n)) (L : ℝ≥0∞) (hL : L ≠ ⊤)
    (he : ∀ n, (t n).energy S (ν n) p ≤ L) :
    Tendsto (fun n => S.tileCubic a ζ (t n) (ν n)) atTop (𝓝 0) := by
  let w := fun n => (t n).component ζ S (ν n)
  let v := fun n x => cubic (fun _ => S.background x) a (w n)
  obtain ⟨H⟩ := Tile.M9_of_good S ζ hp hν hc hr hclose hL he
  have h₀ : Tendsto (fun n => v n c) atTop (𝓝 0) :=
    flat (S.g c) _ w H (fun n => (t n).w_symmetric ζ S (ν n))
  obtain ⟨K,hK,hk⟩ := Tile.regions_compact hc hr
  have hm (n : ℕ) : (t n).center ∈ K := by
    have h := hk n ((t n).phys_mem_region (show (0 : E) ∈ box m 2 from fun _ => by simp))
    simpa [Tile.phys] using h
  have hm' := hK.isClosed.mem_of_tendsto hc (Eventually.of_forall hm)
  obtain ⟨A,hA,ha⟩ := Cubic.rescaled_cubic a.smooth a.hom a.odd S.smooth_g S.background_det hK
  obtain ⟨B,hB,hb⟩ := Tile.sum_grad S ζ hp hK
  obtain ⟨D,hD,hd⟩ := Cubic.frozen_difference a.smooth a.hom a.odd S.smooth_g S.background_det hK
  have hp' : 0 < p := by linarith
  let G := (B * L ^ (1 / p)) ^ 3
  have hG : G ≠ ⊤ := ENNReal.pow_ne_top
    (ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by positivity) hL))
  have hg (n : ℕ) : (∑ P, Mixed.grad 3 (w n P).sch) ^ 3 ≤ G :=
    pow_le_pow_left' ((hb _ _ (hk n) (hclose n)).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (he n) (by positivity)) _)) 3
  have hs (n : ℕ) : ∀ P, tsupport (w n P).fn ⊆ box m 1 := (t n).component_support ζ S (ν n)
  have h₁ : Tendsto (fun n => S.tileCubic a ζ (t n) (ν n) - v n (t n).center) atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal hr
    rw [ENNReal.ofReal_zero] at ht
    exact small_product ht hA hG fun n => (ha (t n) (fun _ hy =>
      hk n ((t n).phys_mem_region (Tile.box_mono hy))) (w n) (hs n)).2.trans
        (mul_le_mul_right (hg n) _)
  have h₂ : Tendsto (fun n => v n (t n).center - v n c) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (t n).center - c) atTop (𝓝 0) := by
      simpa using hc.sub_const c
    exact small_product (tendsto_zero_iff_eNorm_tendsto_zero.1 ht) hD hG fun n =>
      (hd _ (hm n) _ hm' (w n) (hs n)).trans (mul_le_mul_right (hg n) _)
  simpa only [sub_add_sub_cancel, sub_add_cancel, zero_add] using (h₁.add h₂).add h₀

theorem localized_small (hp : 3 < p) (hen : S.EnergyBound p) (flat : FlatLimit m p a) :
    Tendsto (S.localized a ζ) atTop (𝓝 0) := by
  obtain ⟨R,hR,hr⟩ := cutoff_box ζ
  obtain ⟨C,hC,h⟩ := S.tile_growth a ζ hp (R+1)
  exact Tile.tendsto_of_good S hp hR hen _ _ hC h (S.good_limit a ζ hp flat)
    (S.fixed_mesh a ζ hr)

theorem tested_small (hp : 3 < p) (hen : S.EnergyBound p) (flat : FlatLimit m p a)
    {χ₀ χ φ : Cut m} (h₀ : tsupport χ.fn ⊆ interior {x | χ₀ x = 1})
    (h : tsupport φ.fn ⊆ interior {x | χ x = 1}) :
    Tendsto (S.tested a χ₀ χ φ) atTop (𝓝 0) := by
  obtain ⟨ζ,η,_,_,_,hlim⟩ := S.tested_to_two_cubics a h₀ h
  simpa only [sub_zero, zero_add, sub_add_cancel] using hlim.add
    ((S.localized_small a ζ hp hen flat).sub (S.localized_small a η hp hen flat))

end Family
end VacuumTransport.Microlocal.VacuumSequence
