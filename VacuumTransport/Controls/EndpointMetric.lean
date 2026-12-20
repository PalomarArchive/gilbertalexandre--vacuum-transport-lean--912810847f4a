module

public import VacuumTransport.Controls.EndpointDiffeo
public import VacuumTransport.VacuumSequence.Variation

/-!
# A flat Lorentz metric obtained by a spatial shift

Expand the pullback of Minkowski space in the same coordinate array
used for the vacuum equation and compute its first derivatives.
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

variable [NeZero m] {a : Fin m} {u : Cut m}

def metric (a : Fin m) (u : Cut m) (h : Small u) (x : E) : LorentzMetric m :=
  LorentzMetric.ofFrame (frame a u x) (by rw [frame_det]; exact (h.positive x a).ne')

lemma metric_mat (a : Fin m) {u : Cut m} (h : Small u) (x : E) :
    (metric a u h x).mat = (frame a u x)ᵀ * bmat * frame a u x := rfl

lemma metric_frame (a : Fin m) {u : Cut m} (h : Small u) (x : E) :
    (metric a u h x).frame = frame a u x := rfl

lemma row_product (ha : a ≠ 0) (h : Small u) (x : E) (i j : Fin m) :
    (metric a u h x).mat i j =
      η i * frame a u x i j + D i u x * frame a u x a j := by
  rw [metric_mat,bmat_eq_diagonal,Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  conv_lhs =>
    enter [2,k,1,1]
    rw [frame_apply]
  simp [Matrix.one_apply,axis,add_mul,Finset.sum_add_distrib,η_ne_zero ha]

lemma metric_apply (ha : a ≠ 0) (h : Small u) (x : E) (i j : Fin m) :
    (metric a u h x).mat i j = bmat i j + axis a i * D j u x +
      axis a j * D i u x + D i u x * D j u x := by
  rw [row_product ha,frame_apply,frame_apply]
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [hi,hj,axis,bmat,Matrix.one_apply,η_ne_zero ha,eq_comm,
      mul_ite] <;> grind

lemma metric_diagonal (ha : a ≠ 0) (h : Small u) (x : E) :
    (metric a u h x).mat a a - bmat a a = 2 * D a u x + (D a u x)^2 := by
  rw [metric_apply ha]
  simp only [axis,↓reduceIte]
  ring

def row (a : Fin m) (u : Cut m) (i : Fin m) (x : E) := axis a i + D i u x

lemma metric_row (ha : a ≠ 0) (h : Small u) (x : E) (i j : Fin m) :
    (metric a u h x).mat i j =
      bmat i j - axis a i * axis a j + row a u i x * row a u j x := by
  rw [metric_apply ha]
  unfold row
  ring

lemma metric_last (ha : a ≠ 0) (h : Small u) (x : E) (i : Fin m) :
    (metric a u h x).mat i a = row a u i x * row a u a x := by
  rw [metric_row ha]
  by_cases hi : i = a
  · simp [hi,axis,bmat,η_ne_zero ha]
  simp [axis,bmat,hi]

omit [NeZero m] in
lemma row_smooth (a : Fin m) (u : Cut m) (i : Fin m) : Smooth (row a u i) :=
  contDiff_const.add (smooth_D u.smooth i)

lemma metric_smooth (ha : a ≠ 0) (h : Small u) (i j : Fin m) :
    Smooth (fun x => (metric a u h x).mat i j) := by
  simp_rw [metric_row ha h]
  exact contDiff_const.add ((row_smooth _ _ _).mul (row_smooth _ _ _))

lemma metric_reg (ha : a ≠ 0) (h : Small u) : Reg (chart (metric a u h)) :=
  fun i j => (metric_smooth ha h i j).comp (coord m).symm.contDiff

omit [NeZero m] in
lemma row_positive (h : Small u) (a : Fin m) (x : E) : 0 < row a u a x := by
  simpa [row,axis] using h.positive x a

section
omit [NeZero m]

lemma D2_fderiv {f : E → ℝ} (hf : Smooth f) (i j : Fin m) (x : E) :
    D i (D j f) x = fderiv ℝ (fderiv ℝ f) x (ev i) (ev j) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

lemma D2_symm {f : E → ℝ} (hf : Smooth f) (i j : Fin m) (x : E) :
    D i (D j f) x = D j (D i f) x := by
  rw [D2_fderiv hf,D2_fderiv hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

lemma D_row (a i j : Fin m) (u : Cut m) (x : E) :
    D i (row a u j) x = D i (D j u) x := by
  unfold row
  rw [D_add contDiff_const (smooth_D u.smooth _)]
  simp [D]

end

lemma metric_gradient (ha : a ≠ 0) (h : Small u) (k : Fin m) (x : E) (i j : Fin m) :
    dgF (chart (metric a u h)) (coord m x) k i j =
      D k (D i u) x * row a u j x + row a u i x * D k (D j u) x := by
  change pdv k (fun z => (metric a u h ((coord m).symm z)).mat i j) _ = _
  rw [D_coord_symm (metric_smooth ha h i j)]
  simp_rw [metric_row ha h]
  rw [D_add contDiff_const ((row_smooth _ _ _).mul (row_smooth _ _ _)),
    D_mul (row_smooth _ _ _) (row_smooth _ _ _),D_row,D_row]
  simp [D]

lemma metric_lowered (ha : a ≠ 0) (h : Small u) (x : E) (b c i : Fin m) :
    let A := dgF (chart (metric a u h)) (coord m x)
    A b i c + A c i b - A i b c = 2 * row a u i x * D b (D c u) x := by
  simp only [metric_gradient ha h]
  rw [D2_symm u.smooth c b,D2_symm u.smooth i b,D2_symm u.smooth i c]
  ring

end VacuumTransport.Endpoint
