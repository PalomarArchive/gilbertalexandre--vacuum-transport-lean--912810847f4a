module

public import VacuumTransport.Atlas.Coordinates

/-!
# Composition of smooth chart transitions and their cotangent lifts

The maps are defined on open sets. All identities involving the
derivative of the inverse are asserted only on the relevant overlap.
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

variable (T U : Transition m)

/-- If `T` has coordinates `y ↦ x` and `U` has coordinates `w ↦ y`,
then `T.comp U` has coordinates `w ↦ x` on the common open domain. -/
def comp : Transition m where
  e := U.e.trans T.e
  smooth := T.smooth.comp (U.smooth.mono fun _ h => h.1) fun _ h => h.2
  smoothInv := U.smoothInv.comp (T.smoothInv.mono fun _ h => h.1) fun _ h => h.2

lemma comp_source {y : Rm m} :
    y ∈ (T.comp U).e.source ↔ y ∈ U.e.source ∧ U.e y ∈ T.e.source := Iff.rfl

lemma comp_target {x : Rm m} :
    x ∈ (T.comp U).e.target ↔ x ∈ T.e.target ∧ T.e.symm x ∈ U.e.target := Iff.rfl


private abbrev B (m : ℕ) := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis

private lemma J_eq (y : Rm m) :
    T.J y = LinearMap.toMatrix (B m) (B m) (fderiv ℝ T.e y).toLinearMap := by
  ext i j
  simp only [B, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]
  rfl

lemma comp_J {w : Rm m} (h : w ∈ (T.comp U).e.source) :
    (T.comp U).J w = T.J (U.e w) * U.J w := by
  have hd : fderiv ℝ (T.comp U).e w =
      (fderiv ℝ T.e (U.e w)).comp (fderiv ℝ U.e w) :=
    ((T.deriv h.2).comp w (U.deriv h.1)).fderiv
  rw [J_eq, J_eq, J_eq, hd]
  exact LinearMap.toMatrix_comp (B m) (B m) (B m) _ _

lemma symm_J_mul {y : Rm m} (h : y ∈ T.e.source) :
    T.symm.J (T.e y) * T.J y = 1 := by
  rw [J_eq, J_eq, ← LinearMap.toMatrix_comp]
  change LinearMap.toMatrix (B m) (B m)
    ((fderiv ℝ T.e.symm (T.e y)).comp (fderiv ℝ T.e y)).toLinearMap = 1
  rw [T.deriv_symm h]
  exact LinearMap.toMatrix_id _

lemma J_mul_symm {x : Rm m} (h : x ∈ T.e.target) :
    T.J (T.e.symm x) * T.symm.J x = 1 :=
  T.symm.symm_J_mul h

/-- The linear cotangent pullback before imposing unit norm. -/
def fiber (x ξ : Rm m) : Rm m :=
  (coord m).symm ((T.J (T.e.symm x))ᵀ *ᵥ coord m ξ)

lemma A_eq_fiber (z : Xs m) : T.A z = T.fiber z.1 z.2 := rfl

lemma fiber_smul (x ξ : Rm m) (t : ℝ) :
    T.fiber x (t • ξ) = t • T.fiber x ξ := by
  simp only [fiber, map_smul, Matrix.mulVec_smul]

lemma fiber_symm {x : Rm m} (h : x ∈ T.e.target) (ξ : Rm m) :
    T.symm.fiber (T.e.symm x) (T.fiber x ξ) = ξ := by
  have he : T.symm.e.symm (T.e.symm x) = x := T.e.right_inv h
  rw [fiber, fiber, he, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, T.J_mul_symm h, Matrix.transpose_one, Matrix.one_mulVec,
    ContinuousLinearEquiv.symm_apply_apply]

lemma fiber_ne {x : Rm m} (h : x ∈ T.e.target) {ξ : Rm m} (hξ : ξ ≠ 0) :
    T.fiber x ξ ≠ 0 := by
  intro he
  apply hξ
  rw [← T.fiber_symm h ξ, he]
  simp [fiber]

lemma comp_fiber {x : Rm m} (h : x ∈ (T.comp U).e.target) (ξ : Rm m) :
    (T.comp U).fiber x ξ = U.fiber (T.e.symm x) (T.fiber x ξ) := by
  rw [fiber, T.comp_J U ((T.comp U).e.map_target h), Matrix.transpose_mul,
    fiber, fiber, ContinuousLinearEquiv.apply_symm_apply, ← Matrix.mulVec_mulVec]
  change (coord m).symm (_ *ᵥ (T.J (U.e (U.e.symm (T.e.symm x))))ᵀ *ᵥ _) = _
  rw [U.e.right_inv h.2]
  rfl

/-- The full cotangent transfer from old to new coordinates. -/
def lift (z : Rm m × Rm m) : Rm m × Rm m :=
  (T.e.symm z.1, T.fiber z.1 z.2)

theorem comp_lift {z : Rm m × Rm m} (h : z.1 ∈ (T.comp U).e.target) :
    (T.comp U).lift z = U.lift (T.lift z) := by
  simp only [lift, T.comp_fiber U h]
  rfl

theorem symm_lift {z : Rm m × Rm m} (h : z.1 ∈ T.e.target) :
    T.symm.lift (T.lift z) = z :=
  Prod.ext (T.e.right_inv h) (T.fiber_symm h _)

end Transition

end VacuumTransport.Atlas
