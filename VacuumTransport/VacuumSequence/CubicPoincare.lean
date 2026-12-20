module

public import VacuumTransport.VacuumSequence.CubicSkew
public import VacuumTransport.VacuumSequence.Tile

/-!
# A scale-independent Poincaré inequality on the rescaled cube
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

local notation "E" => Rm m

open Mixed


/-- Translation three units along one coordinate exits the support from every
point of the unit cube. -/
lemma Cut.le_integral_diff (u : Cut m) (hu : tsupport u.fn ⊆ box m 1)
    (α : Fin m) (x : E) :
    ‖u x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 3, ‖u.diff α (x + t • ev α)‖ₑ := by
  by_cases hx : x ∈ tsupport u.fn
  swap
  · rw [image_eq_zero_of_notMem_tsupport hx, eNorm_zero]; exact zero_le
  have he : x + (3 : ℝ) • ev α ∉ tsupport u.fn := by
    intro hy
    have h1 := (abs_le.1 (hu hx α)).1
    have h2 := (abs_le.1 (hu hy α)).2
    simp [ev] at h2
    linarith
  have hd : ∀ t ∈ uIcc (0 : ℝ) 3, HasDerivAt (fun t : ℝ => u (x + t • ev α))
      (u.diff α (x + t • ev α)) t := by
    intro t _
    have ht : HasDerivAt (fun t : ℝ => x + t • ev α) (ev α) t := by
      simpa using ((hasDerivAt_id t).smul_const (ev α)).const_add x
    exact (u.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  have hi : IntervalIntegrable (fun t : ℝ => u.diff α (x + t • ev α)) volume 0 3 :=
    ((u.diff α).smooth.continuous.comp (by fun_prop :
      Continuous fun t : ℝ => x + t • ev α)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
    image_eq_zero_of_notMem_tsupport he, zero_smul, add_zero, zero_sub] at h
  rw [← eNorm_neg, ← h]
  exact eNorm_integral_le_lintegral_eNorm _

lemma eLpNorm_cube {u : E → ℝ} (hu : Continuous u) :
    eLpNorm u 3 volume ^ (3 : ℕ) = ∫⁻ x, ‖u x‖ₑ ^ (3 : ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hu.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma lintegral_three_factors {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) * ‖v x‖ₑ) ≤ eLpNorm u 3 volume ^ (2 : ℕ) * eLpNorm v 3 volume := by
  let f := fun x => v x * (u x * u x)
  have hfm : AEStronglyMeasurable f volume := (hv.mul (hu.mul hu)).aestronglyMeasurable
  have he : (fun x => ‖u x‖ₑ ^ (2 : ℕ) * ‖v x‖ₑ) = (fun x => ‖f x‖ₑ) := by
    funext x
    rw [show f x = v x * (u x * u x) from rfl, eNorm_mul, eNorm_mul, sq, mul_comm]
  rw [he, ← eLpNorm_one_eq_lintegral_eNorm hfm]
  have : ENNReal.HolderTriple 3 (ENNReal.ofReal (3 / 2)) 1 := by
    simpa using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num)
  rw [mul_comm, sq]
  exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 3) (q := ENNReal.ofReal (3 / 2))
    (φ := v) (f := fun x => u x * u x) (by norm_num : (0 : ℝ≥0∞) < 1)).trans
      (mul_le_mul_of_nonneg_left (real_product_holder u u) zero_le)

/-- Poincaré on the unit cube, with a constant independent of the field. -/
theorem Cut.poincare (u : Cut m) (hu : tsupport u.fn ⊆ box m 1) (α : Fin m) :
    sn 3 u.sch ≤ 3 * sn 3 (u.diff α).sch := by
  let v := u.diff α
  let H := fun (x : E) (t : ℝ) => ‖u x‖ₑ ^ (2 : ℕ) * ‖v (x + t • ev α)‖ₑ
  have hMeas : Measurable (Function.uncurry H) := by
    have hc : Continuous fun z : E × ℝ => v (z.1 + z.2 • ev α) :=
      v.smooth.continuous.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 + z.2 • ev α)
    exact (((u.smooth.continuous.comp continuous_fst).eNorm.measurable.pow_const 2).mul
      hc.eNorm.measurable)
  let U := eLpNorm u.fn 3 volume
  let V := eLpNorm v.fn 3 volume
  have ht (t : ℝ) : (∫⁻ x, H x t) ≤ U ^ 2 * V := by
    have hc : Continuous fun x => v (x + t • ev α) :=
      v.smooth.continuous.comp (continuous_id.add continuous_const)
    have h := lintegral_three_factors u.smooth.continuous hc
    have e : eLpNorm (fun x => v (x + t • ev α)) 3 volume = V :=
      eLpNorm_comp_measurePreserving v.smooth.continuous.aestronglyMeasurable
        (measurePreserving_add_right volume (t • ev α))
    rw [e] at h
    exact h
  have hcube : U * U ^ 2 ≤ (3 * V) * U ^ 2 := by
    calc
      U * U ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ (3 : ℕ) := by
        rw [← eLpNorm_cube u.smooth.continuous]
        change U * U ^ 2 = U ^ 3
        ring
      _ ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 3, H x t := by
        refine lintegral_mono fun x => ?_
        unfold H v
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), pow_succ]
        exact mul_le_mul_of_nonneg_left (u.le_integral_diff hu α x) zero_le
      _ = ∫⁻ t in Ioc (0 : ℝ) 3, ∫⁻ x, H x t := lintegral_lintegral_swap hMeas.aemeasurable
      _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 3, U ^ 2 * V := lintegral_mono ht
      _ = (3 * V) * U ^ 2 := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_ofNat]
        ring
  rw [Cut.sn_eq, Cut.sn_eq, ENNReal.ofReal_ofNat]
  change U ≤ 3 * V
  rcases eq_or_ne U 0 with h | h
  · rw [h]; exact zero_le
  have hf : U ≠ ⊤ := by
    have ht := (u.sch.memLp 3 volume).eLpNorm_ne_top
    unfold U
    rw [← ENNReal.ofReal_ofNat 3, ← Cut.sn_eq, sn, ENNReal.ofReal_ofNat]
    exact ht
  have hcancel := mul_le_mul_of_nonneg_right hcube (zero_le : 0 ≤ (U ^ 2)⁻¹)
  rwa [mul_assoc, mul_assoc (3 * V),
    ENNReal.mul_inv_cancel (pow_ne_zero _ h) (ENNReal.pow_ne_top hf), mul_one, mul_one] at hcancel

lemma Cut.diff_tsupport (u : Cut m) (α : Fin m) : tsupport (u.diff α).fn ⊆ tsupport u.fn := by
  intro x hx
  by_contra h
  have h0 := (notMem_tsupport_iff_eventuallyEq.1 h).fderiv (𝕜 := ℝ)
  refine absurd hx (notMem_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [h0] with y hy
  change fderiv ℝ u.fn y (ev α) = 0
  rw [hy]; simp

lemma Cut.diff_le_grad (u : Cut m) (p : ℝ) (α : Fin m) :
    sn p (u.diff α).sch ≤ grad p u.sch := by
  rw [Cut.diff_sch]
  exact Finset.single_le_sum (f := fun i => eLpNorm (⇑(dj i u.sch)) (ENNReal.ofReal p) volume)
    (fun _ _ => zero_le) (Finset.mem_univ α)

lemma Cut.mul_bound (u : Cut m) (hu : tsupport u.fn ⊆ box m 1)
    {g : E → ℝ} (hg : Smooth g) {K : ℝ≥0∞}
    (hk : ∀ x ∈ box m 1, ‖g x‖ₑ ≤ K) :
    sn 3 (u.mul hg).sch ≤ K * sn 3 u.sch := by
  rw [Cut.sn_eq, Cut.sn_eq]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (u.mul hg).smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖u x * g x‖ₑ ≤ _
  rw [eNorm_mul, mul_comm]
  rcases em (x ∈ tsupport u.fn) with hx | hx
  · exact mul_le_mul_of_nonneg_right (hk x (hu hx)) zero_le
  · rw [image_eq_zero_of_notMem_tsupport hx, eNorm_zero, mul_zero, mul_zero]

lemma Cut.grad_mul_bound (u : Cut m) (hu : tsupport u.fn ⊆ box m 1)
    {g : E → ℝ} (hg : Smooth g) {K : ℝ≥0∞}
    (hk : ∀ x ∈ box m 1, ‖g x‖ₑ ≤ K) (hd : ∀ α, ∀ x ∈ box m 1, ‖D α g x‖ₑ ≤ K) :
    grad 3 (u.mul hg).sch ≤ (m : ℝ≥0∞) * (4 * K * grad 3 u.sch) := by
  have hsum : (m : ℝ≥0∞) * (4 * K * grad 3 u.sch) =
      ∑ _ : Fin m, 4 * K * grad 3 u.sch := by simp
  rw [hsum, grad]
  refine Finset.sum_le_sum fun α _ => ?_
  have he : ((u.mul hg).diff α).fn =
      ((u.diff α).mul hg).fn + (u.mul (smooth_D hg α)).fn :=
    funext (D_mul u.smooth hg α)
  have h1 := (u.diff α).mul_bound ((u.diff_tsupport α).trans hu) hg hk
  have h2 := u.mul_bound hu (smooth_D hg α) (hd α)
  have h3 := (u.poincare hu α).trans (mul_le_mul_of_nonneg_left (u.diff_le_grad 3 α) zero_le)
  have h4 : sn 3 ((u.mul hg).diff α).sch ≤
      sn 3 ((u.diff α).mul hg).sch + sn 3 (u.mul (smooth_D hg α)).sch := by
    rw [Cut.sn_eq, he, Cut.sn_eq, Cut.sn_eq]
    exact eLpNorm_add_le (by norm_num)
  rw [← Cut.diff_sch]
  refine h4.trans ?_
  calc
    _ ≤ K * grad 3 u.sch + K * (3 * grad 3 u.sch) :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left (u.diff_le_grad 3 α) zero_le))
        (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le))
    _ = _ := by ring

end VacuumTransport.Microlocal.VacuumSequence
