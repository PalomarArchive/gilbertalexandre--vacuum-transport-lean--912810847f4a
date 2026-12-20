module

public import VacuumTransport.VacuumSequence.Local

/-!
# A vacuum sequence with a nonvanishing first derivative

The time coefficient is `−1 − sin(N t)/N`, with `N = k + 2`, and the three
spatial coordinates are Cartesian. The metric is a time reparametrization of
Minkowski space. Ricci flatness is checked on the coordinate metric. This is
a gauge oscillation and makes no claim of nonzero physical stress.
-/

@[expose] public section

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.TimeChange

open MeasureTheory Filter Topology Real Finset Matrix
open scoped ContDiff

abbrev Ix := Fin 4
abbrev Pt := Ix → ℝ

def freq (k : ℕ) : ℝ := k + 2

lemma freq_pos (k : ℕ) : 0 < freq k := by unfold freq; positivity

def lapseSq (k : ℕ) (t : ℝ) : ℝ := 1 + sin (freq k * t) / freq k

lemma lapseSq_pos (k : ℕ) (t : ℝ) : 0 < lapseSq k t := by
  have hk := freq_pos k
  unfold lapseSq
  rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hk]
  unfold freq
  linarith [neg_one_le_sin (((k : ℝ) + 2) * t), Nat.cast_nonneg (α := ℝ) k]

def frame (k : ℕ) (t : ℝ) : Mat 4 :=
  diagonal (fun i => if i = 0 then √(lapseSq k t) else 1)

lemma frame_det (k : ℕ) (t : ℝ) : (frame k t).det ≠ 0 := by
  rw [frame, det_diagonal]
  simpa using (Real.sqrt_pos.mpr (lapseSq_pos k t)).ne'

def metric (k : ℕ) (x : Rm 4) : LorentzMetric 4 :=
  LorentzMetric.ofFrame (frame k (x 0)) (frame_det k (x 0))

lemma entry (k : ℕ) (x : Rm 4) (a b : Ix) :
    (metric k x).mat a b = if a = b then (if a = 0 then -lapseSq k (x 0) else 1) else 0 := by
  rw [(metric k x).mat_eq]
  change ((frame k (x 0))ᵀ * (bmat : Mat 4) * frame k (x 0) : Mat 4) a b = _
  rw [frame, bmat_eq_diagonal, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
    diagonal_apply]
  split_ifs with h h' <;> simp_all [η, ← sq, Real.sq_sqrt (lapseSq_pos k _).le]

lemma chart_entry (k : ℕ) (x : Pt) (a b : Ix) :
    chart (metric k) x a b =
      if a = b then (if a = 0 then -lapseSq k (x 0) else 1) else 0 :=
  entry k _ a b

lemma reg (k : ℕ) : Reg (chart (metric k)) := by
  intro a b
  simp only [chart_entry]
  by_cases hab : a = b
  · by_cases ha : a = 0
    · simp only [ite_eq_left hab, ite_eq_left ha]
      unfold Smooth lapseSq
      fun_prop
    · simp only [ite_eq_left hab, ite_eq_right ha]; exact contDiff_const
  · simp only [ite_eq_right hab]; exact contDiff_const

lemma lapse_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (lapseSq k) (cos (freq k * t)) t := by
  have h := ((((hasDerivAt_id' t).const_mul (freq k)).sin).div_const (freq k)).const_add 1
  have hn := (freq_pos k).ne'
  exact h.congr_deriv (by field_simp)

lemma gradient_entry (k : ℕ) (x : Pt) (i a b : Ix) :
    dgF (chart (metric k)) x i a b =
      if i = 0 ∧ a = 0 ∧ b = 0 then -cos (freq k * x 0) else 0 := by
  simp only [dgF, Matrix.of_apply, pdv, chart_entry, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  by_cases hi : i = 0
  · subst i
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        simp only [ite_true, true_and, mul_one]
        have h := ((lapse_deriv k (x 0 + 0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add (x 0))).neg
        simpa [Function.comp_def] using h.deriv
      · simp [Ne.symm hb, hb]
    · simp [ha]
  · simp [Ne.symm hi, hi]

private lemma inv_col (k : ℕ) (x : Pt) (a : Ix) :
    GF (chart (metric k)) x a 0 =
      if a = 0 then (-lapseSq k (x 0))⁻¹ else 0 := by
  have h := congrArg (fun A : Mat 4 => A a 0)
    (Matrix.nonsing_inv_mul (chart (metric k) x) (isUnit_iff_ne_zero.mpr (chart_det _ _)))
  have hn := neg_ne_zero.mpr (lapseSq_pos k (x 0)).ne'
  simp only [Matrix.mul_apply, chart_entry, Matrix.one_apply] at h
  rw [GF, ← mul_left_inj' hn]
  rw [ite_mul, inv_mul_cancel₀ hn, zero_mul]
  simpa using h

def gamma (k : ℕ) (t : ℝ) : ℝ :=
  (-lapseSq k t)⁻¹ * (-cos (freq k * t)) / 2

lemma connection_entry (k : ℕ) (x : Pt) (a b c : Ix) :
    ChrF (chart (metric k)) x a b c =
      if a = 0 ∧ b = 0 ∧ c = 0 then gamma k (x 0) else 0 := by
  rw [ChrF, ChrA, Finset.sum_eq_single (0 : Ix)]
  · rw [inv_col]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp [gradient_entry, ha, hb, hc, gamma]
  · intro i _ hi
    simp [gradient_entry, hi]
  · simp

/-- Only `Γ⁰₀₀` survives, with no spatial derivatives. The two derivative
terms and the two products in each Ricci component cancel separately. -/
theorem vacuum (k : ℕ) (x : Pt) (b c : Ix) : RicF (chart (metric k)) x b c = 0 := by
  rw [RicF, ← Finset.sum_sub_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hd : ∀ a : Ix, pdv a (fun y => ChrF (chart (metric k)) y a b c) x -
      pdv c (fun y => ChrF (chart (metric k)) y a a b) x = 0 := by
    intro a
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp [pdv, connection_entry, ha, hb, hc, Ne.symm]
  have hp : ∀ a d : Ix, ChrF (chart (metric k)) x a a d * ChrF (chart (metric k)) x d b c =
      ChrF (chart (metric k)) x a c d * ChrF (chart (metric k)) x d a b := by
    intro a d
    by_cases ha : a = 0 <;> by_cases hd : d = 0 <;>
      by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
      simp [connection_entry, ha, hd, hb, hc]
  simp only [hd, hp, sub_self, Finset.sum_const_zero, add_zero]

lemma background_reg : Reg (chart (fun _ => (minkowskiMetric : LorentzMetric 4))) :=
  fun _ _ => contDiff_const

lemma gradient_size (k : ℕ) (x : Rm 4) :
    arrAbs (dgF (chart (metric k) - chart (fun _ => minkowskiMetric)) (coord 4 x)) =
      |cos (freq k * x 0)| := by
  rw [(reg k).dg_sub background_reg]
  have h0 : dgF (chart (fun _ => (minkowskiMetric : LorentzMetric 4))) (coord 4 x) = 0 :=
    dgF_const _ _
  rw [h0, sub_zero]
  simp [arrAbs, gradient_entry, ite_and, coord, apply_ite abs]

theorem uniform (i j : Ix) (K : Set (Rm 4)) :
    TendstoUniformlyOn (fun k x => (metric k x).mat i j)
      (fun _ => (minkowskiMetric : LorentzMetric 4).mat i j) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun k => 1 / freq k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk x _
  rw [Real.dist_eq, entry, minkowskiMetric_mat, bmat_eq_diagonal, diagonal_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp only [ite_true, η_zero, lapseSq]
      rw [show -1 - -(1 + sin (freq k * x 0) / freq k) = sin (freq k * x 0) / freq k by ring,
        abs_div, abs_of_pos (freq_pos k)]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (abs_sin_le_one _) (freq_pos k).le) hk
    · simpa [hi, η] using hε
  · simpa [hij] using hε

/-- A uniform local estimate at every positive integer power, including 4 > 3. -/
theorem gradient_lp (K : Set (Rm 4)) (hK : IsCompact K) (p : ℕ) (k : ℕ) :
    (∫ x in K, (1 + arrAbs (dgF (chart (metric k) - chart (fun _ => minkowskiMetric))
      (coord 4 x))) ^ p) ≤ volume.real K * 2 ^ p := by
  simp_rw [gradient_size]
  have hc : Continuous (fun x : Rm 4 => (1 + |cos (freq k * x 0)|) ^ p) := by fun_prop
  calc
    _ ≤ ∫ _x in K, (2 : ℝ) ^ p :=
      integral_mono (hc.continuousOn.integrableOn_compact hK)
        (integrableOn_const hK.measure_lt_top.ne) (fun x => by
          exact pow_le_pow_left₀ (by positivity) (by linarith [abs_cos_le_one (freq k * x 0)]) _)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- The chartwise vacuum data used in (M6), (M8) and the shrinking-cell calculation. -/
def family : Family 4 where
  dim := le_rfl
  g := fun _ => minkowskiMetric
  G := metric
  reg := background_reg
  regG := reg
  vacuum := vacuum
  local_uniform := fun i j K _ => uniform i j K
  gradient := fun K hK => ⟨_, gradient_lp K hK 3⟩

theorem derivative_nonzero (k : ℕ) : family.Y k 0 0 0 0 = -1 := by
  change dgF (chart (metric k) - chart (fun _ => minkowskiMetric)) (coord 4 0) 0 0 0 = _
  rw [(reg k).dg_sub background_reg]
  have h0 : dgF (chart (fun _ => (minkowskiMetric : LorentzMetric 4))) (coord 4 0) = 0 :=
    dgF_const _ _
  rw [h0, sub_zero, gradient_entry]
  simp

end VacuumTransport.Microlocal.VacuumSequence.TimeChange
