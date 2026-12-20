module

public import VacuumTransport.VacuumSequence.TileEnergy
public import VacuumTransport.HarmonicAnalysis.PrincipalLimit

/-!
# The flat system along good shrinking cubes

The centers may move. Only their limit determines the constant Lorentzian
matrix. The functions satisfying (M9), (M12) and (M19) are precisely the
localized physical waves, with no independent Fourier data.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => Rm m
local notation "J" => (Fin m × FI m)


namespace Tile

variable {tiles : ℕ → Tile m} {ν : ℕ → ℕ} {p : ℝ}

lemma regions_compact {c : E}
    (hc : Tendsto (fun n => (tiles n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (tiles n).radius) atTop (𝓝 0)) :
    ∃ K : Set E, IsCompact K ∧ ∀ n, (tiles n).region ⊆ K := by
  let a : Idx → E := fun t => t.elim c (fun n => (tiles n).center)
  let r : Idx → ℝ := fun t => t.elim 0 (fun n => (tiles n).radius)
  have ha := (OnePoint.continuous_iff_from_nat a).2 hc
  have hR := (OnePoint.continuous_iff_from_nat r).2 hr
  let f : Idx × E → E := fun t => a t.1 + r t.1 • t.2
  refine ⟨_, ((isCompact_univ (X := Idx)).prod (compact_box m 2)).image
    (show Continuous f by unfold f; fun_prop), fun n x hx => ?_⟩
  exact ⟨((n : Idx), (tiles n).res x), ⟨Set.mem_univ _, hx⟩, (tiles n).phys_res x⟩

variable [NeZero m] (S : Family m) (ζ : Cut m)

theorem M9_of_good {c : E} (hp : 3 < p)
    (hν : Tendsto ν atTop atTop)
    (hc : Tendsto (fun n => (tiles n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (tiles n).radius) atTop (𝓝 0))
    (hclose : ∀ n, (tiles n).Close S (ν n))
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (he : ∀ n, (tiles n).energy S (ν n) p ≤ L) :
    Nonempty (Mixed.M9Sequence p (Principal.frozen (S.g c))
      (fun n => (tiles n).B S (ν n) (S.g c)) (fun n => (tiles n).w ζ S (ν n))) := by
  obtain ⟨K,hK,hk⟩ := regions_compact hc hr
  obtain ⟨A,hA,ha⟩ := system_bounds S ζ (by linarith : 0 < p) hK
  obtain ⟨D,hD,hd⟩ := wave_bound S ζ
  obtain ⟨C,hC,hb⟩ := B_bounds S hK
  obtain ⟨ε,hε,hε0,hdiff⟩ := delta_uniform S hν hc hr
  obtain ⟨U,hU⟩ := hε.bddAbove_range
  have hεU (n : ℕ) : ε n ≤ U := hU (Set.mem_range_self n)
  have hu : 0 ≤ U := (hε0 0).trans (hεU 0)
  have hp' : 0 < p := by linarith
  let R := C * (U + 1)
  let M := (m : ℝ≥0∞) * (ENNReal.ofReal R * L ^ (1 / p)) +
    A * L ^ (1 / p) + A * L ^ (1 / (p / 2))
  have hm : M ≠ ⊤ := by
    have h₁ := ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / p) hL
    have h₂ := ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / (p / 2)) hL
    unfold M
    finiteness
  refine ⟨⟨box m 1, (compact_box _ _).measure_lt_top.ne, fun n => (tiles n).w_support ζ S (ν n),
    M, hm, fun n => ENNReal.ofReal (C * ε n), fun _ => ENNReal.ofReal_ne_top,
    ?_, fun n => ENNReal.ofReal (D * (tiles n).radius),
    fun n => hd _ _ (hclose n), ?_, fun n => ?_⟩⟩
  · simpa using ENNReal.tendsto_ofReal (hε.const_mul C)
  · simpa using ENNReal.tendsto_ofReal (hr.const_mul D)
  have hB (i j : J) (y : E) (hy : y ∈ box m 2) := hb (tiles n) (ν n) (S.g c) i j y (ε n)
    (hk n ((tiles n).phys_mem_region hy)) (hdiff n y hy i j)
  have hsys := ha (tiles n) (ν n) (hk n) (hclose n)
  refine ⟨(tiles n).B_symmetric _ _ _, ?_, ?_, ?_, ?_⟩
  · intro i j y
    by_cases hy : y ∈ box m 2
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB i j y hy).1
    · rw [((tiles n).B_zero S (ν n) (S.g c) i j hy).1, eNorm_zero]
      exact zero_le
  · intro i j
    refine ((tiles n).grad_energy S (ν n) _ (show 0 ≤ R by unfold R; positivity) hp'
      (fun a y hy => ((tiles n).B_zero S (ν n) (S.g c) i j hy).2 a) ?_).trans ?_
    · intro a y hy
      exact ((hB i j y hy).2 a).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (hεU n) (tiles n).small) hC) (S.weight_pos _ _).le)
    · exact (mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow (he n)
        (by positivity : 0 ≤ 1 / p)) _) _).trans (le_self_add.trans le_self_add)
  · intro P
    exact ((hsys P).1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (he n)
      (by positivity)) _)).trans (le_add_self.trans le_self_add)
  · intro P
    exact (((hsys P).2 _).trans (mul_le_mul_right (ENNReal.rpow_le_rpow (he n)
      (by positivity)) _)).trans le_add_self

/-- The projected Ricci multiplier is taken relative to the limiting Lorentz
metric of the moving charts. -/
theorem projected_Ricci_of_good {c : E} (hp : 3 < p)
    (hν : Tendsto ν atTop atTop)
    (hc : Tendsto (fun n => (tiles n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (tiles n).radius) atTop (𝓝 0))
    (hclose : ∀ n, (tiles n).Close S (ν n))
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (he : ∀ n, (tiles n).energy S (ν n) p ≤ L)
    (P : FI m) :
    Tendsto (fun n => eLpNorm
      (matInvOp (qRL_g (S.g c)) (lamArray ((tiles n).w ζ S (ν n))) P.1 P.2)
        3 volume) atTop (𝓝 0) := by
  obtain ⟨H⟩ := M9_of_good S ζ hp hν hc hr hclose hL he
  have hm2 : (m : ℝ) ≠ 2 := by
    have h : 4 ≤ (m : ℝ) := by exact_mod_cast S.dim
    linarith
  exact Principal.projected_ricci_of_M9 (S.g c) hm2 hp H
    (fun n => (tiles n).w_symmetric ζ S (ν n)) P

/-- Absolute band summation for every good tile and uniform vanishing in
the gap for the physical sequence. -/
theorem M19_of_good {c : E} (hp : 3 < p)
    (hν : Tendsto ν atTop atTop)
    (hc : Tendsto (fun n => (tiles n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (tiles n).radius) atTop (𝓝 0))
    (hclose : ∀ n, (tiles n).Close S (ν n))
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (he : ∀ n, (tiles n).energy S (ν n) p ≤ L)
    {d : E → ℂ} (hd : IsCS d) (hA : Mixed.Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hz : ∀ r : ℝ, 0 < r → ∀ ξ, ξ ≠ 0 → f (r • ξ) = f ξ) (P : FI m) :
    let w := fun n => (tiles n).w ζ S (ν n)
    let C := Principal.frozen (S.g c)
    (∀ n K k, Integrable (Mixed.mixedIntegrand hd a f C (w n) P K k)) ∧
    (∀ n K, 8 ≤ K → Summable (fun k => ‖Mixed.M19Band hd a f C (w n) P K k‖)) ∧
    TendstoUniformlyOn (fun n K => ∑' k : ℤ, Mixed.M19Band hd a f C (w n) P K k)
      (fun _ => 0) atTop (Set.Ici 8) := by
  obtain ⟨H⟩ := M9_of_good S ζ hp hν hc hr hclose hL he
  exact Mixed.M19 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hd hA ha hh ho hf hz hp H P

end Tile
end VacuumTransport.Microlocal.VacuumSequence
