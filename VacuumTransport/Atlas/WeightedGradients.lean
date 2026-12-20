module

public import VacuumTransport.Atlas.AngularTransfer

/-!
# Weighted gradients in the new chart

Moving the spatial cutoff across a Fourier multiplier is justified
by compactness of its commutator. Both component derivatives remain
those of the selected metric sequence.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable [NeZero m] {T : Transition m} {u v u' v' : ℕ → L2 m}

omit [NeZero m] in
lemma ip_symm (x y : L2 m) : ip x y = ip y x := by
  rw [ip, ip, ← inner_conj_symm (𝕜 := ℂ) x y, Complex.conj_re]

omit [NeZero m] in
lemma ip_left_asym (h : Bounded v) (he : AsymEq u u') :
    Tendsto (fun k => ip (u k) (v k) - ip (u' k) (v k)) atTop (𝓝 0) := by
  simp_rw [ip_symm (u _) (v _), ip_symm (u' _) (v _)]
  exact ip_asym h he

omit [NeZero m] in
lemma ip_congr_limit {L : ℝ} (h : Tendsto (fun k => ip (u k) (v k)) atTop (𝓝 L))
    (hb : Bounded u) (hc : Bounded v) (heu : AsymEq u' u) (hev : AsymEq v' v) :
    Tendsto (fun k => ip (u' k) (v' k)) atTop (𝓝 L) := by
  have hv' : Tendsto (fun k => ip (u k) (v' k)) atTop (𝓝 L) := by
    simpa using (ip_asym hb hev).add h
  obtain ⟨C,hC⟩ := hc
  simpa using (ip_left_asym (hev.bounded hC) heu).add hv'

namespace Test

variable (a b : Test T)

def C (y : Rm m) : ℂ := a y

omit [NeZero m] in
lemma continuous_C : Continuous a.C := continuous_ofReal_comp a.smooth.continuous

omit [NeZero m] in
lemma compact_C : HasCompactSupport a.C := hasCompactSupport_ofReal_comp a.compact

omit [NeZero m] in
lemma bdd : Bdd a.C := bdd_of_compactSupport a.continuous_C a.compact_C

def localize (f : 𝓢(Rm m, ℂ)) : 𝓢(Rm m, ℂ) :=
  (show HasCompactSupport (fun y => a.C y * f y) from
    a.compact_C.mul_right).toSchwartzMap ((smooth_C a.smooth).mul (f.smooth ⊤))

omit [NeZero m] in
lemma localize_apply (f : 𝓢(Rm m, ℂ)) (y : Rm m) :
    a.localize f y = (a y : ℂ) * f y := rfl

lemma localize_deriv (f : 𝓢(Rm m, ℂ)) (j : Fin m) :
    ((dS (a.localize f) j).toLp 2 : L2 m) =
      mulOp (a.diff j).C (f.toLp 2) + mulOp a.C ((dS f j).toLp 2) := by
  apply Lp.ext
  filter_upwards [(dS (a.localize f) j).coeFn_toLp 2 (volume : Measure (Rm m)),
    Lp.coeFn_add (mulOp (a.diff j).C (f.toLp 2)) (mulOp a.C ((dS f j).toLp 2)),
    coeFn_mulOp (a.diff j).bdd.memLp (f.toLp 2),
    coeFn_mulOp a.bdd.memLp ((dS f j).toLp 2),
    f.coeFn_toLp 2 (volume : Measure (Rm m)),
    (dS f j).coeFn_toLp 2 (volume : Measure (Rm m))] with y he ha hb hc hd hf
  rw [he, ha, Pi.add_apply, hb, hc, hd, hf, dS_apply, dS_apply]
  change fderiv ℝ (fun y => (a y : ℂ) * f y) y (ev j) = _
  have h := ((smooth_C a.smooth).differentiable (by simp) y).hasFDerivAt.fun_mul
    ((f.smooth ⊤).differentiable (by simp) y).hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, C, diff_apply, D_C a.smooth]
  ring

def pos (S : Source m) (P : FI m) (j : Fin m) (k : ℕ) : L2 m := mulOp a.C (S.grad P j k)

lemma pos_weak (S : Source m) (P : FI m) (j : Fin m) :
    WeaklyNull (a.pos S P j) :=
  (S.grad_weak P j).map (mulOp a.C)

lemma pos_localization (S : Source m) (P : FI m) (j : Fin m) :
    AsymEq (fun k => ((dS (a.localize (S.field P k)) j).toLp 2 : L2 m)) (a.pos S P j) := by
  have h : Tendsto (fun k => mulOp (a.diff j).C ((S.field P k).toLp 2)) atTop (𝓝 0) := by
    simpa using! (mulOp (a.diff j).C).continuous.continuousAt.tendsto.comp (S.vanishes P)
  unfold AsymEq
  simp only [a.localize_deriv, pos, Source.grad, add_sub_cancel_right]
  exact tendsto_norm_zero.comp h

lemma commute (S : Source m) (P : FI m) (j : Fin m) {s : Rm m → ℝ} (hs : Continuous s) :
    AsymEq (fun k => ang s (a.pos S P j k))
      (fun k => mulOp a.C (ang s (S.grad P j k))) := by
  have h := isCC_fmult_mulOp_comm (continuous_ofReal_comp hs) a.continuous_C a.compact_C
    _ (S.grad_weak P j)
  exact tendsto_norm_zero.comp h

omit [NeZero m] in
lemma ip_pos (x y : L2 m) :
    ip (mulOp a.C x) (mulOp b.C y) =
      ip x (mulOp (fun t => (↑(a t * b t) : ℂ)) y) := by
  have he : mulOp (fun t => (↑(a t * b t) : ℂ)) = mulOp a.C ∘L mulOp b.C := by
    simp only [Complex.ofReal_mul]
    exact mulOp_mul a.bdd b.bdd
  rw [he, ip, ip, ContinuousLinearMap.comp_apply]
  exact congrArg Complex.re (inner_mulOp_real_swap (g := a.fn) a.bdd x (mulOp b.C y)).symm

theorem pos_limit (S : Source m) (P Q : FI m) (i j : Fin m) {s : Rm m → ℝ}
    (hs : Continuous s) :
    Tendsto (fun k => ip (ang s (a.pos S P i k)) (b.pos S Q j k)) atTop
      (𝓝 (∫ z, a z.1 * b z.1 * (s z.2 * lane i z.2 * lane j z.2) * S.D P Q z ∂S.τ)) := by
  have h₁ := ip_left_asym (show Bounded (b.pos S Q j) from (b.pos_weak S Q j).1)
    (a.commute S P i hs)
  have h₂ : Tendsto (fun k => ip (mulOp a.C (ang s (S.grad P i k))) (b.pos S Q j k)) atTop
      (𝓝 (∫ z, a z.1 * b z.1 * (s z.2 * lane i z.2 * lane j z.2) * S.D P Q z ∂S.τ)) := by
    simp only [pos, ip_pos]
    exact S.grad_limit P Q i j (a.smooth.continuous.mul b.smooth.continuous)
      a.compact.mul_right hs
  simpa using h₁.add h₂

lemma int_test (S : Source m) (P Q : FI m) {s : Rm m → ℝ} (hs : Continuous s) :
    Integrable (fun z : Xs m => a z.1 * b z.1 * s z.2 * S.D P Q z) S.τ := by
  refine S.int_mul P Q ?_ ?_
  · exact ((a.smooth.continuous.mul b.smooth.continuous).comp continuous_fst).mul
      (hs.comp (continuous_subtype_val.comp continuous_snd))
  · refine .of_support_subset_isCompact
      (a.compact.isCompact.prod (isCompact_univ (X := Sph m))) (fun z hz => ⟨?_, mem_univ _⟩)
    exact subset_tsupport a.fn (fun hx => hz (by simp [hx]))

theorem sample_limit (S : Source m) (P Q : FI m) {s : Rm m → ℝ} (hs : Continuous s) :
    Tendsto (fun k => ∑ i, ip (ang s (a.pos S P i k)) (b.pos S Q i k)) atTop
      (𝓝 (∫ z, a z.1 * b z.1 * s z.2 * S.D P Q z ∂S.τ)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ => a.pos_limit b S P Q i i hs
  have he (z : Xs m) : ∑ i : Fin m, lane i z.2 * lane i z.2 = 1 := by
    simpa only [sq, cv, lane] using sum_sq_cv z
  rw [← integral_finsetSum _ (fun i _ => a.int_test b S P Q
    (s := fun w => s w * lane i w * lane i w) ((hs.mul (lane_cont i)).mul (lane_cont i)))] at h
  simpa only [← Finset.sum_mul, mul_assoc (s _), ← Finset.mul_sum,
    he, mul_one] using h

end Test

end Transition

end VacuumTransport.Atlas
