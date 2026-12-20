module

public import VacuumTransport.Atlas.Generated

/-!
# The curl relation after a nonlinear pullback

For an angular multiplier applied to a potential, multiplication by the
pulled covector is realized by differentiating the localized pullback.
The terms differentiating the cutoff vanish strongly. This yields the
antisymmetric first-order identity in the new Fourier variables.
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

lemma expand_ev (u : Rm m) : u = ∑ i, u i • ev i := by
  ext j
  simp [ev, Pi.single_apply]

lemma deriv_expand (L : Rm m →L[ℝ] ℂ) (u : Rm m) :
    L u = ∑ i, (u i : ℂ) * L (ev i) := by
  calc
    _ = L (∑ i, u i • ev i) := congrArg L (expand_ev u)
    _ = _ := by simp only [map_sum, map_smul, Complex.real_smul]

namespace Test
variable {T : Transition m} (a : Test T) {f : Rm m → ℂ}

lemma partial_smooth (hf : Smooth f) (i : Fin m) :
    Smooth (fun x => fderiv ℝ f x (ev i)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

variable [NeZero m]

lemma pulled_deriv (hf : Smooth f) (j : Fin m) :
    dS (a.pulled hf) j = (a.diff j).pulled hf +
      ∑ i, (a.mul (T.J_smooth i j)).pulled (partial_smooth hf i) := by
  ext y
  rw [dS_apply]
  simp only [add_apply, sum_apply, pulled_apply, mul_apply]
  by_cases hy : y ∈ T.e.source
  · have dg := ((smooth_C a.smooth).differentiable (by simp) y).hasFDerivAt
    have dh := ((hf.differentiable (by simp) (T.e y)).hasFDerivAt.comp y (T.deriv hy))
    change fderiv ℝ (fun y => (a y : ℂ) * (f ∘ T.e) y) y (ev j) = _
    rw [(dg.fun_mul dh).fderiv]
    simp only [add_apply, smul_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      D_C a.smooth, diff_apply, smul_eq_mul]
    rw [deriv_expand (fderiv ℝ f (T.e y)) (fderiv ℝ T.e y (ev j))]
    simp only [J, Complex.ofReal_mul, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  · have h0 : ⇑(a.pulled hf) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (fun h => hy (a.sub h))] with z hz
      rw [pulled_apply, hz, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
    rw [h0.fderiv_eq]
    simp [a.outside hy, (a.diff j).outside hy]

lemma pulled_L2 (hf : Smooth f) (j : Fin m) :
    ((dS (a.pulled hf) j).toLp 2 : L2 m) =
      ((a.diff j).pulled hf).toLp 2 volume +
      ∑ i, ((a.mul (T.J_smooth i j)).pulled (partial_smooth hf i)).toLp 2 volume := by
  have h := congrArg (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Rm m))) (a.pulled_deriv hf j)
  simpa only [map_add, map_sum, SchwartzMap.toLpCLM_apply] using h

end Test

variable [NeZero m] {T : Transition m} {S : Source m}
  {F G : Xs m → ℝ} {u v : ℕ → L2 m} {P : FI m}

def gradAtom (S : Source m) (P : FI m) (a : Test T)
    {s : Rm m → ℝ} (hs : Continuous s) (j : Fin m) (k : ℕ) : L2 m :=
  ∑ i, ((a.mul (T.J_smooth i j)).pulled
    (Test.partial_smooth (angularField_smooth hs (S.field P k)) i)).toLp 2

lemma gradAtom_generated (S : Source m) (P : FI m) (a : Test T)
    {s : Rm m → ℝ} (hs : Continuous s) (j : Fin m) :
    T.Generated S P (fun z => a.weight z.1 * s z.2 * T.A z j)
      (gradAtom S P a hs j) := by
  let f (i : Fin m) (z : Xs m) := (a.mul (T.J_smooth i j)).weight z.1 * (s z.2 * lane i z.2)
  let w (i : Fin m) (k : ℕ) : L2 m := ((a.mul (T.J_smooth i j)).pulled
    (Test.partial_smooth (angularField_smooth hs (S.field P k)) i)).toLp 2
  have h : ∀ i, T.Generated S P (f i) (w i) := by
    intro i
    refine .atom (a.mul (T.J_smooth i j)) (s := fun x => s x * lane i x)
      (hs.mul (lane_cont i))
      (fun k => Test.partial_smooth (angularField_smooth hs (S.field P k)) i) ?_
    intro k
    rw [ang_mul hs (lane_cont i), ContinuousLinearMap.comp_apply]
    change ⇑(ang s (R i (S.u P k))) =ᵐ[volume] _
    rw [← S.grad_eq P i k]
    exact (angularField_ae hs (dS (S.field P k) i)).trans (Eventually.of_forall fun x =>
      (angularField_deriv hs (S.field P k) i x).symm)
  refine (Generated.sum Finset.univ h).congr ?_
  intro z
  simp only [f, Test.weight_scale, A_apply, lane, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma gradAtom_asym (S : Source m) (P : FI m) (a : Test T)
    {s : Rm m → ℝ} (hs : Continuous s) (j : Fin m) :
    AsymEq (fun k => ((dS (a.pulled (angularField_smooth hs (S.field P k))) j).toLp 2 : L2 m))
      (gradAtom S P a hs j) := by
  have h0 : Tendsto (fun k => ang s ((S.field P k).toLp 2)) atTop (𝓝 0) := by
    simpa using! (ang s).continuous.continuousAt.tendsto.comp (S.vanishes P)
  have h := (a.diff j).tendsto_pulled
    (fun k => angularField_smooth hs (S.field P k))
    (fun k => angularField_ae hs (S.field P k)) h0
  unfold AsymEq
  simp only [Test.pulled_L2, gradAtom, add_sub_cancel_right]
  exact tendsto_norm_zero.comp h

lemma gradAtom_curl (S : Source m) (P : FI m) (a : Test T)
    {s : Rm m → ℝ} (hs : Continuous s) (i j : Fin m) :
    AsymEq (fun k => R i (gradAtom S P a hs j k))
      (fun k => R j (gradAtom S P a hs i k)) := by
  refine ((gradAtom_asym S P a hs j).symm.map (R i)).trans ?_
  refine AsymEq.trans ?_ ((gradAtom_asym S P a hs i).map (R j))
  exact .of_eq fun _ => fmult_dS_symm _ j i

/-- Multiplication by all components of the transformed covector can
be realized simultaneously. Their angular curl in the new variables
vanishes in L² norm along the sequence. -/
theorem Generated.curl (h : T.Generated S P F u) :
    ∃ w : Fin m → ℕ → L2 m,
      (∀ j, T.Generated S P (fun z => F z * T.A z j) (w j)) ∧
      ∀ i j, AsymEq (fun k => R i (w j k)) (fun k => R j (w i k)) := by
  induction h with
  | zero =>
    refine ⟨fun _ _ => 0, fun j => ?_, fun i j => .of_eq (fun k => by simp)⟩
    simp only [zero_mul]
    exact .zero
  | @atom a s hs =>
    exact ⟨gradAtom S P a hs, gradAtom_generated S P a hs, gradAtom_curl S P a hs⟩
  | add _ _ hx hy =>
    obtain ⟨x, hx, cx⟩ := hx
    obtain ⟨y, hy, cy⟩ := hy
    refine ⟨fun i k => x i k + y i k, fun j =>
      ((hx j).add (hy j)).congr (fun z => (add_mul _ _ _).symm), fun i j => ?_⟩
    simp only [map_add]
    exact (cx i j).add (cy i j)
  | scale c _ hx =>
    obtain ⟨x, hx, cx⟩ := hx
    refine ⟨fun i k => (c : ℂ) • x i k, fun j =>
      ((hx j).scale c).congr (fun z => (mul_assoc _ _ _).symm), fun i j => ?_⟩
    simp only [map_smul]
    exact (cx i j).smul _

lemma Generated.curl_swap {v w : ℕ → L2 m} (h : T.Generated S P F u)
    (i j : Fin m) (hi : T.Generated S P (fun z => F z * T.A z i) v)
    (hj : T.Generated S P (fun z => F z * T.A z j) w) :
    AsymEq (fun k => R i (w k)) (fun k => R j (v k)) := by
  obtain ⟨q, hq, hcurl⟩ := h.curl
  exact ((hj.eqv (hq j)).map (R i)).trans
    ((hcurl i j).trans (((hq i).eqv hi).map (R j)))

/-- A pair of Riesz factors in the new chart is transferred to the
normalized quadratic symbol, with the squared length of the
transformed covector still on the input side. -/
theorem Generated.quadratic (h : T.Generated S P F u) (i j : Fin m) :
    ∃ v w, T.Generated S P (fun z => F z * T.r z) v ∧
      T.Generated S P (fun z => F z * (T.A z i * T.A z j)) w ∧
      AsymEq (fun k => R i (R j (v k))) w := by
  obtain ⟨q,hq,_⟩ := h.curl
  choose d hd hcurl using fun l => (hq l).curl
  refine ⟨fun k => ∑ l, d l l k, d j i, ?_, ?_, ?_⟩
  · refine (Generated.sum Finset.univ (fun l => hd l l)).congr fun z => ?_
    simp only [T.r_eq, Finset.mul_sum, mul_assoc]
  · exact (hd j i).congr fun z => by ring
  · have H (l : Fin m) : AsymEq (fun k => R i (R j (d l l k)))
        (fun k => R l (R l (d j i k))) := by
      refine (((hq l).curl_swap j l (hd l j) (hd l l)).map (R i)).trans ?_
      refine AsymEq.trans (AsymEq.of_eq fun k =>
        ang_comm (lane_cont i) (lane_cont l) (d l j k)) ?_
      exact ((hq j).curl_swap i l (hd j i) ((hd l j).congr fun z => by ring)).map (R l)
    simp only [map_sum]
    simpa only [sum_R] using AsymEq.sum Finset.univ (fun l _ => H l)

end Transition

end VacuumTransport.Atlas
