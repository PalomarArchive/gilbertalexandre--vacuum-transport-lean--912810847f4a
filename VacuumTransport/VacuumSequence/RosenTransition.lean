module

public import VacuumTransport.VacuumSequence.RosenMeasure

/-!
# A nonlinear transition to the entire coordinate space

The increasing reparametrization `arctan(4x)/4` on each axis maps
the whole space to a cube compactly contained in the Rosen chart.
Its derivative is the identity at the origin and varies away from it.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


open Compression Atlas

def axis (x : ℝ) := arctan (4*x) / 4

lemma axis_deriv (x : ℝ) : deriv axis x = 1 / (1 + (4*x)^2) := by
  have h := (((hasDerivAt_id' x).const_mul (4 : ℝ)).arctan).div_const 4
  unfold axis
  rw [h.deriv]
  ring

def axes : Axes 4 where
  fn _ := axis
  smooth _ := (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _
  positive _ x := by rw [axis_deriv]; positivity

def cube : Set E := ⋂ i : Ix, {x | 4 * x i ∈ Ioo (-(π/2)) (π/2)}

lemma cube_mem {x : E} : x ∈ cube ↔ ∀ i : Ix, 4 * x i ∈ Ioo (-(π/2)) (π/2) :=
  mem_iInter

lemma cube_open : IsOpen cube := by
  refine isOpen_iInter_of_finite fun i => ?_
  exact isOpen_Ioo.preimage (show Continuous (fun x : E => 4 * x i) by fun_prop)

lemma cube_zero : (0 : E) ∈ cube := by
  refine cube_mem.mpr fun i => ?_
  simp [Real.pi_pos]

lemma axes_apply (x : E) (i : Ix) : axes.point x i = arctan (4*x i) / 4 := rfl

lemma axes_cube (x : E) : axes.point x ∈ cube := by
  refine cube_mem.mpr fun i => ?_
  rw [axes_apply, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact arctan_mem_Ioo _

def expand (x : E) : E := (coord 4).symm fun i => tan (4*x i) / 4

lemma expand_apply (x : E) (i : Ix) : expand x i = tan (4*x i) / 4 := rfl

lemma expand_smooth : ContDiffOn ℝ ∞ expand cube := by
  apply (coord 4).symm.contDiff.comp_contDiffOn
  refine contDiffOn_pi.mpr fun i x hx => ?_
  have hi := cube_mem.mp hx i
  have ht : ContDiffAt ℝ ∞ tan (4 * x i) :=
    Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo hi).ne'
  exact ((ht.comp x (show ContDiffAt ℝ ∞ (fun y : E => 4 * y i) x by fun_prop)).div_const
    (4 : ℝ)).contDiffWithinAt

lemma expand_axes (x : E) : expand (axes.point x) = x := by
  ext i
  rw [expand_apply, axes_apply]
  field_simp
  rw [Real.tan_arctan]

lemma axes_expand {x : E} (hx : x ∈ cube) : axes.point (expand x) = x := by
  ext i
  have hi := cube_mem.mp hx i
  rw [axes_apply,expand_apply]
  field_simp
  rw [Real.arctan_tan hi.1 hi.2]

def change : Transition 4 where
  e := {
    toFun := axes.point
    invFun := expand
    source := univ
    target := cube
    map_source' := fun x _ => axes_cube x
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => expand_axes x
    right_inv' := fun _ h => axes_expand h
    open_source := isOpen_univ
    open_target := cube_open
    continuousOn_toFun := axes.point_smooth.continuous.continuousOn
    continuousOn_invFun := expand_smooth.continuousOn }
  smooth := axes.point_smooth.contDiffOn
  smoothInv := expand_smooth

lemma change_J (x : E) : change.J x = axes.jac (coord 4 x) := by
  have hd := ((coord 4).symm.hasFDerivAt.comp x
    ((axes.map_smooth.differentiable (by simp) (coord 4 x)).hasFDerivAt.comp x
      (coord 4).hasFDerivAt)).fderiv
  ext i j
  change fderiv ℝ ((coord 4).symm ∘ axes.map ∘ coord 4) x (ev j) i = _
  rw [hd]
  change fderiv ℝ axes.map (coord 4 x) (coord 4 (ev j)) i = _
  rw [axes.map_deriv_apply,Axes.jac,Matrix.diagonal_apply]
  simp [coord,ev,PiLp.single_apply]

lemma slope (x : E) (i : Ix) : axes.slope i (coord 4 x) = 1 / (1 + (4*x i)^2) :=
  axis_deriv _

lemma change_J_zero : change.J 0 = 1 := by
  rw [change_J,Axes.jac]
  ext i j
  rw [Matrix.diagonal_apply,slope]
  simp [Matrix.one_apply]

def closedCube : Set E :=
  (coord 4).symm '' closedBall (0 : Pt) (π/8)

lemma closedCube_compact : IsCompact closedCube :=
  (isCompact_closedBall _ _).image (coord 4).symm.continuous

lemma cube_subset : cube ⊆ closedCube := by
  intro x hx
  refine ⟨coord 4 x, ?_, (coord 4).symm_apply_apply _⟩
  rw [mem_closedBall,dist_pi_le_iff (by positivity : 0 ≤ π/8)]
  intro i
  have h := cube_mem.mp hx i
  rw [Real.dist_eq, Pi.zero_apply,sub_zero]
  change |x i| ≤ π/8
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

lemma closedCube_subset : closedCube ⊆ dom := by
  rintro _ ⟨x,hx,rfl⟩
  change 0 < cos (phase (coord 4 ((coord 4).symm x)))
  rw [ContinuousLinearEquiv.apply_symm_apply, phase]
  rw [mem_closedBall,dist_pi_le_iff (by positivity : 0 ≤ π/8)] at hx
  have hv (i : Ix) : |x i| ≤ π/8 := by simpa [Real.dist_eq] using hx i
  have h₀ := abs_le.mp (hv 0)
  have h₁ := abs_le.mp (hv 1)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩

lemma axes_dom (x : E) : axes.point x ∈ dom :=
  closedCube_subset (cube_subset (axes_cube x))

end VacuumTransport.Microlocal.VacuumSequence.Rosen
