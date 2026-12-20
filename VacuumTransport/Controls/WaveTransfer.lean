module

public import VacuumTransport.Controls.WaveEquation
public import VacuumTransport.HarmonicAnalysis.M10Assembly

/-!
# A separated limit which persists in the unseparated cubic
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

open Principal FlatCubic Microlocal.VacuumSequence

variable [NeZero m] (g : LorentzMetric m) (a : Angular m)
variable (hm : 4 ≤ m) {w : ℕ → FI m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}

/-- The same value at every sufficiently large fixed gap gives the
unseparated limit, assuming only (M12) and a uniform cubic bound. -/
theorem transfer_limit (hw : M12Sequence g w) {L : ℂ}
    (hl : ∀ K : ℤ, 8 ≤ K → Tendsto (fun r => finSum
      (leadingFamily g a (by omega : 3 ≤ m) K) (w r)) atTop (𝓝 L)) :
    Tendsto (fun r => Complex.I / 3 * finSum (m14 g a) (w r)) atTop (𝓝 (Complex.I * L)) := by
  obtain ⟨R,_,hR⟩ := BA1 g a hm hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have ht : Tendsto (fun k : ℕ => R * (2:ℝ) ^ (-(k:ℤ))) atTop (𝓝 0) := by
    simp only [zpow_neg,zpow_natCast]
    simpa using (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ)<2)).inv_tendsto_atTop.const_mul R
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 8).and (ht.eventually (gt_mem_nhds he))).exists
  have hK : (8:ℤ) ≤ k := by exact_mod_cast hk
  filter_upwards [hR k hK _ he, Metric.tendsto_nhds.mp ((hl k hK).const_mul Complex.I) _ he]
    with r hr h
  refine lt_of_le_of_lt (dist_triangle _ (Complex.I * finSum
    (leadingFamily g a (by omega : 3 ≤ m) k) (w r)) _) ?_
  rw [dist_eq_norm]
  change R * (2 : ℝ) ^ (-(k:ℤ)) < ε/3 at hk'
  linarith only [hr,h,hk']

theorem incompatible_forcing {p : ℝ} (hp : 3 < p)
    (hw : M12Sequence g w) {L : ℂ} (hne : L ≠ 0)
    (hl : ∀ K : ℤ, 8 ≤ K → Tendsto (fun r => finSum
      (leadingFamily g a (by omega : 3 ≤ m) K) (w r)) atTop (𝓝 L)) :
    ∀ D, IsEmpty (Mixed.M9Sequence p (frozen g) D w) := by
  intro D
  constructor
  intro hD
  exact mul_ne_zero Complex.I_ne_zero hne (tendsto_nhds_unique (transfer_limit g a hm hw hl)
    (contracted_tendsto g a hm hp hD hw.symm))

end Beats

end VacuumTransport
