module

public import VacuumTransport.VacuumSequence.ChartDefect

/-!
# Smooth cotangent transitions on Euclidean chart domains

The Jacobian maps tangent vectors from the new chart to the old one.
Its transpose pulls old covectors into the new chart. All derivatives are
local, so neither chart map needs a global smooth extension.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

/-- A smooth fixed transition from the new chart to the old chart. -/
structure Transition (m : ℕ) where
  e : OpenPartialHomeomorph (Rm m) (Rm m)
  smooth : ContDiffOn ℝ ∞ e e.source
  smoothInv : ContDiffOn ℝ ∞ e.symm e.target

namespace Transition

variable (T : Transition m)

def symm : Transition m := ⟨T.e.symm, T.smoothInv, T.smooth⟩

lemma deriv {y : Rm m} (hy : y ∈ T.e.source) :
    HasFDerivAt T.e (fderiv ℝ T.e y) y :=
  ((T.smooth.contDiffAt (T.e.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

lemma deriv_symm {y : Rm m} (hy : y ∈ T.e.source) :
    (fderiv ℝ T.e.symm (T.e y)).comp (fderiv ℝ T.e y) = ContinuousLinearMap.id ℝ _ := by
  have hid : T.e.symm ∘ T.e =ᶠ[𝓝 y] id :=
    (T.e.open_source.eventually_mem hy).mono fun _ h => T.e.left_inv h
  have hc := (T.symm.deriv (T.e.map_source hy)).comp y (T.deriv hy)
  exact hc.fderiv.symm.trans (hid.fderiv_eq.trans fderiv_id)

def J (y : Rm m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (fderiv ℝ T.e y (ev j)) i

lemma J_smooth (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y => T.J y i j) T.e.source :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
    ((T.smooth.fderiv_of_isOpen T.e.open_source (by simp : (∞ : ℕ∞ω) + 1 ≤ _)).clm_apply
      contDiffOn_const)

lemma J_det (y : Rm m) : (T.J y).det = (fderiv ℝ T.e y).det := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have he : T.J y = LinearMap.toMatrix b b (fderiv ℝ T.e y).toLinearMap := by
    ext i j
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  rw [he, LinearMap.det_toMatrix]

lemma det_symm_mul {y : Rm m} (hy : y ∈ T.e.source) :
    (fderiv ℝ T.e.symm (T.e y)).det * (T.J y).det = 1 := by
  rw [T.J_det]
  change LinearMap.det (fderiv ℝ T.e.symm (T.e y)).toLinearMap *
    LinearMap.det (fderiv ℝ T.e y).toLinearMap = 1
  rw [← LinearMap.det_comp]
  change LinearMap.det ((fderiv ℝ T.e.symm (T.e y)).comp
    (fderiv ℝ T.e y)).toLinearMap = 1
  rw [T.deriv_symm hy]
  exact LinearMap.det_id

lemma det_ne {y : Rm m} (hy : y ∈ T.e.source) : (T.J y).det ≠ 0 :=
  fun he => by
    have h := T.det_symm_mul hy
    rw [he, mul_zero] at h
    exact zero_ne_one h

lemma isUnit {y : Rm m} (hy : y ∈ T.e.source) : IsUnit (T.J y) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (T.det_ne hy))

/-- The new covector at `θ⁻¹ x`, before normalizing back to the sphere. -/
def A (z : Xs m) : Rm m :=
  (coord m).symm ((T.J (T.e.symm z.1))ᵀ *ᵥ cv (z.2 : Rm m))

lemma A_apply (z : Xs m) (j : Fin m) :
    T.A z j = ∑ i, T.J (T.e.symm z.1) i j * ((z.2 : Rm m) i) := rfl

lemma A_ne {z : Xs m} (h : z.1 ∈ T.e.target) : T.A z ≠ 0 := by
  have hu : IsUnit (T.J (T.e.symm z.1))ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (T.det_ne (T.e.map_target h))
  intro he
  have hz : (T.J (T.e.symm z.1))ᵀ *ᵥ cv (z.2 : Rm m) = (T.J (T.e.symm z.1))ᵀ *ᵥ 0 := by
    rw [Matrix.mulVec_zero]
    exact (coord m).symm.injective (he.trans (map_zero _).symm)
  have hv : (z.2 : Rm m) = 0 := (coord m).injective
    ((Matrix.mulVec_injective_of_isUnit hu hz).trans (map_zero _).symm)
  exact (ne_of_mem_sphere z.2.property one_ne_zero) hv

lemma A_continuous :
    ContinuousOn T.A (Prod.fst ⁻¹' T.e.target) := by
  apply (coord m).symm.continuous.comp_continuousOn
  refine continuousOn_pi.mpr fun j => ?_
  change ContinuousOn (fun z : Xs m => ∑ i, T.J (T.e.symm z.1) i j * (z.2 : Rm m) i) _
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((((T.J_smooth i j).continuousOn.comp T.e.continuousOn_symm T.e.symm.mapsTo).comp
    continuous_fst.continuousOn (mapsTo_preimage _ _)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn))

def r (z : Xs m) : ℝ := ‖T.A z‖ ^ 2

lemma r_eq (z : Xs m) : T.r z = ∑ i, T.A z i * T.A z i := by
  rw [r, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]

lemma r_pos {z : Xs m} (h : z.1 ∈ T.e.target) : 0 < T.r z :=
  sq_pos_of_pos (norm_pos_iff.mpr (T.A_ne h))

lemma r_continuous : ContinuousOn T.r (Prod.fst ⁻¹' T.e.target) :=
  T.A_continuous.norm.pow 2

/-- The normalized direction on the new cosphere. -/
def n (z : Xs m) : Rm m := ‖T.A z‖⁻¹ • T.A z

lemma n_continuous : ContinuousOn T.n (Prod.fst ⁻¹' T.e.target) :=
  (T.A_continuous.norm.inv₀ fun _ h => norm_ne_zero_iff.mpr (T.A_ne h)).smul T.A_continuous

lemma n_mem {z : Xs m} (h : z.1 ∈ T.e.target) : T.n z ∈ sphere (0 : Rm m) 1 :=
  normalize_mem_sphere (T.A_ne h)

lemma n_mul {z : Xs m} (h : z.1 ∈ T.e.target) (i j : Fin m) :
    T.n z i * T.n z j * T.r z = T.A z i * T.A z j := by
  have hn := norm_ne_zero_iff.mpr (T.A_ne h)
  simp only [n, PiLp.smul_apply, smul_eq_mul, r]
  field_simp

/-- Normalized cotangent map on the overlap. Outside the overlap it
acts by the identity. -/
def move (z : Xs m) : Xs m := by
  classical
  exact if h : z.1 ∈ T.e.target then (T.e.symm z.1, ⟨T.n z, T.n_mem h⟩) else z

lemma move_eq {z : Xs m} (h : z.1 ∈ T.e.target) :
    T.move z = (T.e.symm z.1, ⟨T.n z, T.n_mem h⟩) := by
  simp [move, h]

lemma move_continuous : ContinuousOn T.move (Prod.fst ⁻¹' T.e.target) := by
  have hx : ContinuousOn (fun z => (T.move z).1) (Prod.fst ⁻¹' T.e.target) :=
    (T.e.continuousOn_symm.comp continuous_fst.continuousOn
      (mapsTo_preimage _ _)).congr fun z h => by rw [T.move_eq h]; rfl
  have hn : ContinuousOn (fun z => (T.move z).2) (Prod.fst ⁻¹' T.e.target) := by
    rw [IsInducing.continuousOn_iff IsInducing.subtypeVal]
    exact T.n_continuous.congr fun z h => by simp [T.move_eq h]
  exact hx.prodMk hn

end Transition

end VacuumTransport.Atlas
