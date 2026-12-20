module

public import VacuumTransport.VacuumSequence.GoodTiles
public import VacuumTransport.VacuumSequence.TimeChange

/-!
# A nonzero derivative through the complete shrinking-cube construction

Take the central cube in the grid of mesh `1 / (n + 1)` over the support
of the outer cutoff. The localized wave tends to zero uniformly, while the
time derivative at the center remains `-1` for every index.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Finset Real
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence.TimeChange

lemma amplitude (k : ℕ) (x : Rm 4) :
    matAbs (family.H k (coord 4 x)) = |sin (freq k * x 0) / freq k| := by
  change matAbs ((chart (metric k) - chart (fun _ => (minkowskiMetric : LorentzMetric 4))) (coord 4 x)) = _
  simp only [Pi.sub_apply, chart_pull, matAbs, Matrix.sub_apply, entry, minkowskiMetric_mat,
    bmat_eq_diagonal, Matrix.diagonal_apply]
  have h (a b : Ix) :
      |(if a = b then if a = 0 then -lapseSq k (x 0) else 1 else 0) -
      (if a = b then η a else 0)| =
      if a = 0 ∧ b = 0 then |sin (freq k * x 0) / freq k| else 0 := by
    by_cases he : a = b
    · subst b
      by_cases h₀ : a = 0
      · subst a
        simp only [ite_true, and_self, η_zero, lapseSq]
        rw [show -(1 + sin (freq k * x 0) / freq k) - -1 = -(sin (freq k * x 0) / freq k)
          by ring, abs_neg]
      · simp [h₀, η]
    · have : ¬(a = 0 ∧ b = 0) := fun h => he (h.1.trans h.2.symm)
      simp [he, this]
  simp_rw [h]
  simp [ite_and]

lemma weight_bound (k : ℕ) (x : Rm 4) : family.weight k x ≤ 2 := by
  change 1 + arrAbs (dgF (chart (metric k) - chart (fun _ => minkowskiMetric)) (coord 4 x)) ≤ _
  rw [gradient_size]
  linarith [abs_cos_le_one (freq k * x 0)]

theorem energy_bound {p : ℝ} (hp : 0 ≤ p) : family.EnergyBound p := by
  refine fun K hK => ⟨(2 : ℝ≥0∞) ^ p * volume K,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp (by finiteness))
      hK.measure_lt_top.ne, fun k => ?_⟩
  rw [← setLIntegral_const]
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp
  simpa using ENNReal.ofReal_le_ofReal (weight_bound k x)

def ν (n : ℕ) := (n + 1) ^ 2

def tile (n : ℕ) : Tile 4 where
  radius := 1 / (n + 1 : ℝ)
  pos := by positivity
  small := by rw [div_le_iff₀ (by positivity), one_mul]; linarith [Nat.cast_nonneg (α := ℝ) n]
  size := 2 * (n + 1)
  index := fun _ => 2 * (n + 1)
  mem := by
    rw [latBox, Fintype.mem_piFinset]
    exact fun _ => mem_range.mpr (by omega)

lemma center_zero (n : ℕ) : (tile n).center = 0 := by
  ext a
  simp [Tile.center, cellCenter, tile]

lemma close (n : ℕ) : (tile n).Close family (ν n) := by
  intro x _
  rw [amplitude, abs_div, abs_of_pos (freq_pos _)]
  refine (div_le_div_of_nonneg_right (abs_sin_le_one _) (freq_pos _).le).trans ?_
  change 1 / ((↑((n + 1)^2 : ℕ) : ℝ) + 2) ≤ (1 / ((n : ℝ) + 1)) ^ 2
  push_cast
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma tile_energy {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    (tile n).energy family (ν n) p ≤ (2 : ℝ≥0∞) ^ p * volume (box 4 2) := by
  rw [Tile.energy, ← setLIntegral_const]
  refine lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ hp
  simpa using ENNReal.ofReal_le_ofReal (weight_bound (ν n) ((tile n).phys y))

lemma h00 (k : ℕ) : family.H k (coord 4 0) 0 0 = 0 := by
  have h := Tile.entry_le (family.H k (coord 4 0)) 0 0
  rw [amplitude] at h
  simpa using h

lemma cut_origin (n : ℕ) : (tile n).ψ (outer 4) (coord 4 0) = 1 := by
  have h := (tile n).test_phys (outer 4) 0
  rw [Tile.phys, center_zero, smul_zero, zero_add, outer_one
    (show (0 : Rm 4) ∈ box 4 1 from fun a => by simp), mul_one] at h
  rw [Tile.ψ, pull, ContinuousLinearEquiv.symm_apply_apply]
  refine h.trans (prod_eq_one fun a _ => ?_)
  simp [CubicGrid.η, latTheta, CubicGrid.cubicWeight, CubicGrid.cubePair]

theorem localized_derivative (n : ℕ) :
    dj 0 ((tile n).w (outer 4) family (ν n) (0,0)) 0 = -1 := by
  rw [Tile.w_dj, Tile.field, Rescaling.wave_jet (tile n).pos
    (((tile n).smooth_ψ (outer 4)).of_le (by norm_num)) (family.regH (ν n)).two,
    ← Tile.coord_phys, Tile.phys, center_zero, smul_zero, zero_add, cut_origin,
    one_smul, Pi.add_apply, Matrix.add_apply]
  change Complex.ofReal (family.Y (ν n) 0 0 0 0 + _ ) = _
  rw [derivative_nonzero, Rescaling.cutJet, Matrix.smul_apply, smul_eq_mul, h00]
  simp

theorem M9_witness {p : ℝ} (hp : 3 < p) :
    Nonempty (Mixed.M9Sequence p (Principal.frozen (minkowskiMetric : LorentzMetric 4))
      (fun n => (tile n).B family (ν n) minkowskiMetric)
      (fun n => (tile n).w (outer 4) family (ν n))) ∧
    ∀ n, dj 0 ((tile n).w (outer 4) family (ν n) (0,0)) 0 = -1 := by
  have hν : Tendsto ν atTop atTop := tendsto_atTop_mono
    (fun n => by unfold ν id; nlinarith) tendsto_id
  have hc : Tendsto (fun n => (tile n).center) atTop (𝓝 0) := by
    simp only [center_zero]; exact tendsto_const_nhds
  have h0 : 0 ≤ p := by linarith
  exact ⟨Tile.M9_of_good family (outer 4) hp hν hc tendsto_one_div_add_atTop_nhds_zero_nat
    close (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h0 (by finiteness))
      (compact_box _ _).measure_lt_top.ne) (tile_energy h0), localized_derivative⟩

end VacuumTransport.Microlocal.VacuumSequence.TimeChange
