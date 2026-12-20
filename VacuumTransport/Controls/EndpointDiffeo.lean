module

public import VacuumTransport.VacuumSequence.Local

/-!
# Small spatial displacements are smooth diffeomorphisms

A uniform slope bound makes the inverse equation a contraction. At each
point the derivative is invertible, so the inverse is smooth.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

def Small (u : Cut m) : Prop :=
  ∀ x, ‖fderiv ℝ u.fn x‖ ≤ 1 / 2

def shift (a : Fin m) (u : Cut m) (x : E) := x + u x • ev a

lemma shift_smooth (a : Fin m) (u : Cut m) : ContDiff ℝ ∞ (shift a u) :=
  contDiff_id.add (u.smooth.smul contDiff_const)

lemma shift_deriv (a : Fin m) (u : Cut m) (x v : E) :
    fderiv ℝ (shift a u) x v = v + fderiv ℝ u.fn x v • ev a := by
  have hu := (u.smooth.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (fun z => id z + u z • ev a) x v = _
  rw [((hasFDerivAt_id (𝕜 := ℝ) x).fun_add (hu.smul_const (ev a))).fderiv]
  rfl

lemma unit_ev (a : Fin m) : ‖ev a‖ = 1 := by simp [ev]

variable {u : Cut m}

lemma Small.slope (h : Small u) (x : E) (i : Fin m) : |D i u x| ≤ 1 / 2 := by
  simpa only [D,Real.norm_eq_abs,unit_ev,mul_one]
    using ((fderiv ℝ u.fn x).le_opNorm (ev i)).trans
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

lemma Small.positive (h : Small u) (x : E) (i : Fin m) : 0 < 1 + D i u x := by
  linarith [(abs_le.mp (h.slope x i)).1]

lemma Small.deriv_injective (h : Small u) (a : Fin m) (x : E) :
    Function.Injective (fderiv ℝ (shift a u) x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [shift_deriv] at hv
  have e := congrArg norm (eq_neg_of_add_eq_zero_left hv)
  simp only [norm_neg,norm_smul,unit_ev,mul_one] at e
  have hle := ((fderiv ℝ u.fn x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
  exact norm_le_zero_iff.mp (by linarith)

lemma Small.contraction (h : Small u) (a : Fin m) (y : E) :
    ContractingWith (1/2 : ℝ≥0) (fun x => y - u x • ev a) := by
  have hL : LipschitzWith (1/2 : ℝ≥0) u.fn := by
    apply lipschitzWith_of_nnNorm_fderiv_le (u.smooth.differentiable (by simp))
    intro x
    exact_mod_cast h x
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  rw [dist_sub_left,dist_eq_norm,← sub_smul,norm_smul]
  simpa only [unit_ev,mul_one,dist_eq_norm] using hL.dist_le_mul x z

theorem Small.bijective (h : Small u) (a : Fin m) :
    Function.Bijective (shift a u) := by
  have hf (x : E) : Function.IsFixedPt (fun z => shift a u x - u z • ev a) x :=
    add_sub_cancel_right _ _
  constructor
  · intro x y he
    have hx := hf x
    rw [he] at hx
    exact ((h.contraction a _).fixedPoint_unique hx).trans
      ((h.contraction a _).fixedPoint_unique (hf y)).symm
  · intro y
    have hc := h.contraction a y
    let x := hc.fixedPoint _
    have hx : y - u x • ev a = x := hc.fixedPoint_isFixedPt
    exact ⟨x,(sub_eq_iff_eq_add.mp hx).symm⟩

theorem Small.smooth_inverse (h : Small u) (a : Fin m) :
    ∃ Ψ : E → E, ContDiff ℝ ∞ Ψ ∧ Function.LeftInverse Ψ (shift a u) ∧
      Function.RightInverse Ψ (shift a u) := by
  let Φ := Equiv.ofBijective (shift a u) (h.bijective a)
  refine ⟨Φ.symm,?_,Φ.symm_apply_apply,Φ.apply_symm_apply⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := (h.bijective a).surjective y
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (shift a u) x).toLinearMap
    (h.deriv_injective a x)).toContinuousLinearEquiv
  have hs := (shift_smooth a u).contDiffAt (x := x)
  have hd : HasFDerivAt (shift a u) (L : E →L[ℝ] E) x :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  exact (hs.to_localInverse hd (by simp)).congr_of_eventuallyEq
    ((hs.hasStrictFDerivAt hd (by simp)).localInverse_unique (g := Φ.symm)
      (Eventually.of_forall Φ.symm_apply_apply))

def axis (a i : Fin m) : ℝ := if i = a then 1 else 0

lemma ev_apply (a i : Fin m) : ev a i = axis a i := by
  simp [ev,axis,eq_comm]

def frame (a : Fin m) (u : Cut m) (x : E) : Mat m :=
  Matrix.of fun i j => fderiv ℝ (shift a u) x (ev j) i

lemma frame_apply (a : Fin m) (u : Cut m) (x : E) (i j : Fin m) :
    frame a u x i j = (1 : Mat m) i j + D j u x * axis a i := by
  rw [frame, Matrix.of_apply,shift_deriv,PiLp.add_apply,PiLp.smul_apply,
    ev_apply,ev_apply,Matrix.one_apply]
  rfl

theorem frame_det (a : Fin m) (u : Cut m) (x : E) :
    (frame a u x).det = 1 + D a u x := by
  let v := fun i => D i u x
  have h : frame a u x =
      1 + Matrix.replicateCol Unit (Pi.single a (1:ℝ)) * Matrix.replicateRow Unit v := by
    ext i j
    simp [frame_apply,Matrix.mul_apply,v,Pi.single_apply,axis,mul_comm]
  rw [h,Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct_single,mul_one]

end VacuumTransport.Endpoint
