module

public import VacuumTransport.Atlas.Coordinates

/-!
# Spatial weights for local changes of variables

A position cutoff in the new chart becomes a half-density in the
old chart. Its support stays in a compact subset of the overlap.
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

variable (T : Transition m)

/-- Real compactly supported test contained in the domain of the chart change. -/
structure Test (T : Transition m) extends Cut m where
  sub : tsupport fn ⊆ T.e.source

instance : CoeFun (Test T) (fun _ => Rm m → ℝ) := ⟨fun a => a.fn⟩

lemma det_continuous : ContinuousOn (fun y => (T.J y).det) T.e.source := by
  simp_rw [T.J_det]
  exact ContinuousLinearMap.continuous_det.comp_continuousOn
    (T.smooth.fderiv_of_isOpen T.e.open_source (by simp : (∞ : ℕ∞ω) + 1 ≤ _)).continuousOn

lemma jacobian_mul {x : Rm m} (hx : x ∈ T.e.target) :
    |(T.symm.J x).det| * |(T.J (T.e.symm x)).det| = 1 := by
  have h := T.det_symm_mul (T.e.map_target hx)
  rw [T.e.right_inv hx] at h
  rw [← abs_mul, T.symm.J_det]
  exact (congrArg abs h).trans abs_one

lemma supported_continuous {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Zero F] {K U : Set E} (hK : IsClosed K) (hU : IsOpen U)
    (h : K ⊆ U) {f : E → F} (hc : ContinuousOn f U)
    (hs : Function.support f ⊆ K) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ K
  · exact hc.continuousAt (hU.mem_nhds (h hx))
  exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp
    (fun hy => hx (closure_minimal hs hK hy))).symm

namespace Test
variable {T : Transition m} (a : Test T)

lemma outside {y : Rm m} (hy : y ∉ T.e.source) : a y = 0 :=
  Cut.zero (fun h => hy (a.sub h))

def diff (j : Fin m) : Test T :=
  ⟨a.toCut.diff j, (a.toCut.diff_tsupport j).trans a.sub⟩

lemma diff_apply (j : Fin m) (y : Rm m) : a.diff j y = D j a y := rfl

lemma smooth_mul {f : Rm m → ℝ} (hf : ContDiffOn ℝ ∞ f T.e.source) :
    Smooth (fun y => a y * f y) := by
  rw [Smooth, contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport a.fn
  · exact a.smooth.contDiffAt.mul (hf.contDiffAt (T.e.open_source.mem_nhds (a.sub hy)))
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
  rw [hz, Pi.zero_apply, zero_mul]

def mul {f : Rm m → ℝ} (hf : ContDiffOn ℝ ∞ f T.e.source) : Test T :=
  ⟨⟨fun y => a y * f y, a.smooth_mul hf, a.compact.mul_right⟩, tsupport_mul_subset_left.trans a.sub⟩

lemma mul_apply {f : Rm m → ℝ} (hf : ContDiffOn ℝ ∞ f T.e.source) (y : Rm m) :
    a.mul hf y = a y * f y := rfl

def K := T.e '' tsupport a.fn

lemma K_compact : IsCompact a.K :=
  a.compact.isCompact.image_of_continuousOn (T.e.continuousOn.mono a.sub)

lemma K_sub : a.K ⊆ T.e.target :=
  image_subset_iff.mpr fun _ hy => T.e.map_source (a.sub hy)

/-- The spatial amplitude in the old chart, with the square root of the
inverse Jacobian determinant. -/
def weight (x : Rm m) : ℝ :=
  T.e.target.indicator (fun q => a (T.e.symm q) * Real.sqrt |(T.symm.J q).det|) x

lemma weight_of_mem {x : Rm m} (hx : x ∈ T.e.target) :
    a.weight x = a (T.e.symm x) * Real.sqrt |(T.symm.J x).det| :=
  indicator_of_mem hx _

lemma weight_of_notMem {x : Rm m} (hx : x ∉ T.e.target) : a.weight x = 0 :=
  indicator_of_notMem hx _

lemma weight_supp : Function.support a.weight ⊆ a.K := by
  intro x hx
  by_cases h : x ∈ T.e.target
  · refine ⟨T.e.symm x, subset_tsupport a.fn ?_, T.e.right_inv h⟩
    intro hz
    exact hx (by rw [a.weight_of_mem h, hz, zero_mul])
  exact (hx (a.weight_of_notMem h)).elim

lemma weight_compact : HasCompactSupport a.weight :=
  HasCompactSupport.of_support_subset_isCompact a.K_compact a.weight_supp

lemma weight_continuous : Continuous a.weight :=
  supported_continuous a.K_compact.isClosed T.e.open_target a.K_sub
    (((a.smooth.continuous.comp_continuousOn T.e.continuousOn_symm).mul
      T.symm.det_continuous.abs.sqrt).congr fun _ h => a.weight_of_mem h) a.weight_supp

lemma weight_mul (b : Test T) {x : Rm m} (hx : x ∈ T.e.target) :
    a.weight x * b.weight x = |(T.symm.J x).det| * (a (T.e.symm x) * b (T.e.symm x)) := by
  rw [a.weight_of_mem hx, b.weight_of_mem hx, mul_mul_mul_comm,
    ← sq, Real.sq_sqrt (abs_nonneg _), mul_comm]

lemma weight_scale {f : Rm m → ℝ} (hf : ContDiffOn ℝ ∞ f T.e.source) (x : Rm m) :
    (a.mul hf).weight x = a.weight x * f (T.e.symm x) := by
  by_cases hx : x ∈ T.e.target
  · rw [(a.mul hf).weight_of_mem hx, a.weight_of_mem hx, a.mul_apply hf]
    ring
  rw [(a.mul hf).weight_of_notMem hx, a.weight_of_notMem hx, zero_mul]

variable {g f : Rm m → ℂ}

lemma smooth_complex_mul (hf : ContDiffOn ℝ ∞ f T.e.source) :
    Smooth (fun y => (a y : ℂ) * f y) := by
  rw [Smooth, contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport a.fn
  · exact (smooth_C a.smooth).contDiffAt.mul (hf.contDiffAt (T.e.open_source.mem_nhds (a.sub hy)))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
  rw [hz, Pi.zero_apply, Complex.ofReal_zero, zero_mul]

/-- Pull back a smooth function, multiplying by a compact test. -/
def pulled (hf : Smooth f) : 𝓢(Rm m, ℂ) :=
  (show HasCompactSupport (fun y => (a y : ℂ) * f (T.e y)) from
    (hasCompactSupport_ofReal_comp a.compact).mul_right).toSchwartzMap
      (a.smooth_complex_mul (hf.comp_contDiffOn T.smooth))

lemma pulled_apply (hf : Smooth f) (y : Rm m) :
    a.pulled hf y = (a y : ℂ) * f (T.e y) := rfl

def pair (b : Test T) (x : Rm m) : ℂ := (a.weight x * b.weight x : ℝ)

lemma pair_continuous (b : Test T) : Continuous (a.pair b) :=
  Complex.continuous_ofReal.comp (a.weight_continuous.mul b.weight_continuous)

lemma pair_compact (b : Test T) : HasCompactSupport (a.pair b) :=
  hasCompactSupport_ofReal_comp a.weight_compact.mul_right

/-- Hilbert-space change of variables for the cut-off pullback.
The free representatives `u` and `v` are only used in the old chart. -/
theorem inner_pulled (b : Test T) (hf : Smooth f) (hg : Smooth g) {u v : L2 m}
    (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] g) :
    inner ℂ ((a.pulled hf).toLp 2 : L2 m) ((b.pulled hg).toLp 2) =
      inner ℂ u (mulOp (a.pair b) v) := by
  let U (y : Rm m) := conj ((a y : ℂ) * f (T.e y)) * ((b y : ℂ) * g (T.e y))
  let V (x : Rm m) := conj (f x) * (a.pair b x * g x)
  have hU : ∀ y ∉ T.e.source, U y = 0 := fun y h => by simp [U, a.outside h]
  have hV : ∀ x ∉ T.e.target, V x = 0 := fun x h => by simp [V, pair, a.weight_of_notMem h]
  rw [inner_mulOp_right (bdd_of_compactSupport (a.pair_continuous b) (a.pair_compact b)).memLp,
    L2.inner_def]
  calc
    _ = ∫ y, U y := integral_congr_ae (by
      filter_upwards [(a.pulled hf).coeFn_toLp 2 (volume : Measure (Rm m)),
        (b.pulled hg).coeFn_toLp 2 (volume : Measure (Rm m))] with y hy hy'
      rw [hy, hy', RCLike.inner_apply, mul_comm]
      rfl)
    _ = ∫ x, V x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hU,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hV]
      have he := integral_target_eq_integral_abs_det_fderiv_smul volume (f := T.e.symm)
        (f' := fderiv ℝ T.e.symm) (fun _ h => T.symm.deriv h) U
      refine he.trans (setIntegral_congr_fun T.e.open_target.measurableSet ?_)
      intro x hx
      simp only [V, U, pair, T.e.right_inv hx, a.weight_mul b hx, T.symm.J_det]
      simp only [Transition.symm, Complex.real_smul,
        Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
      ring
    _ = _ := integral_congr_ae (by
      filter_upwards [hu, hv] with x hx hx'
      rw [hx, hx'])

theorem tendsto_pulled {F : ℕ → Rm m → ℂ} (hf : ∀ k, Smooth (F k)) {u : ℕ → L2 m}
    (hu : ∀ k, ⇑(u k) =ᵐ[volume] F k) (h0 : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k => ((a.pulled (hf k)).toLp 2 : L2 m)) atTop (𝓝 0) := by
  let M := mulOp (a.pair a)
  have hlim : Tendsto (fun k => inner ℂ (u k) (M (u k))) atTop (𝓝 0) := by
    simpa using h0.inner (𝕜 := ℂ) (M.continuous.continuousAt.tendsto.comp h0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (show Tendsto (fun k => Real.sqrt ‖inner ℂ (u k) (M (u k))‖) atTop (𝓝 0) from
    by simpa using hlim.norm.sqrt).congr'
  filter_upwards with k
  rw [show M = mulOp (a.pair a) from rfl,
    ← a.inner_pulled a (hf k) (hf k) (hu k) (hu k), inner_self_eq_norm_sq_to_K]
  simp

end Test

end Transition

end VacuumTransport.Atlas
