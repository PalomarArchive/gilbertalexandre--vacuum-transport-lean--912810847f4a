module

public import VacuumTransport.Controls.EndpointMetric

/-!
# Christoffel symbols of a rank-one coordinate perturbation

The only nonzero output direction of the connection is the shifted
axis. Its scalar factor is the Hessian divided by the Jacobian.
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

lemma raise_row (ha : a ≠ 0) (h : Small u) (x : E) (i : Fin m) :
    ∑ k, GF (chart (metric a u h)) (coord m x) i k * row a u k x =
      axis a i / row a u a x := by
  have hinv := Matrix.nonsing_inv_mul (metric a u h x).mat
    (isUnit_iff_ne_zero.mpr (metric a u h x).det_mat_neg.ne)
  rw [eq_div_iff (row_positive h a x).ne',Finset.sum_mul]
  have e := congrArg (fun M : Mat m => M i a) hinv
  simp only [Matrix.mul_apply,Matrix.one_apply,metric_last ha h,← mul_assoc] at e
  simpa only [GF,chart_pull,axis] using e

def connection (a : Fin m) (u : Cut m) (b c : Fin m) (x : E) :=
  D b (D c u) x / row a u a x

theorem metric_connection (ha : a ≠ 0) (h : Small u) (x : E) (i b c : Fin m) :
    ChrF (chart (metric a u h)) (coord m x) i b c =
      axis a i * connection a u b c x := by
  unfold ChrF ChrA connection
  rw [show axis a i * (D b (D c u) x / row a u a x) =
    axis a i / row a u a x * D b (D c u) x by ring,
    ← raise_row ha h x i,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by
    rw [metric_lowered ha h]
    ring

omit [NeZero m] in
lemma connection_smooth (a b c : Fin m) (h : Small u) :
    Smooth (connection a u b c) :=
  (smooth_D (smooth_D u.smooth c) b).div (row_smooth _ _ _)
    (fun x => (row_positive h a x).ne')

omit [NeZero m] in
lemma connection_deriv (a b c j : Fin m) (h : Small u) (x : E) :
    D j (connection a u b c) x + connection a u j a x * connection a u b c x =
      D j (D b (D c u)) x / row a u a x := by
  have e : (fun z => row a u a z * connection a u b c z) = D b (D c u) :=
    funext fun z => mul_div_cancel₀ _ (row_positive h a z).ne'
  have he := congrArg (fun f : E → ℝ => D j f x) e
  simp only [D_mul (row_smooth _ _ _) (connection_smooth _ _ _ h),D_row] at he
  rw [← he,show connection a u j a x = D j (D a u) x / row a u a x from rfl]
  have h0 := (row_positive h a x).ne'
  field_simp
  ring

lemma metric_connection_deriv (ha : a ≠ 0) (h : Small u) (x : E) (i b c j : Fin m) :
    pdv j (fun z => ChrF (chart (metric a u h)) z i b c) (coord m x) =
      axis a i * D j (connection a u b c) x := by
  have e : (fun z => ChrF (chart (metric a u h)) z i b c) =
      fun z => axis a i * connection a u b c ((coord m).symm z) := by
    funext z
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using metric_connection ha h ((coord m).symm z) i b c
  rw [e,D_coord_symm (contDiff_const.mul (connection_smooth a b c h)),D_const_mul
    (connection_smooth a b c h)]

def curvatureTerm (g : Field m) (x : Fin m → ℝ) (i j b c : Fin m) :=
  pdv j (fun z => ChrF g z i b c) x + ∑ d, ChrF g x i j d * ChrF g x d b c

lemma curvature_term (ha : a ≠ 0) (h : Small u) (x : E) (i j b c : Fin m) :
    curvatureTerm (chart (metric a u h)) (coord m x) i j b c =
      axis a i * (D j (D b (D c u)) x / row a u a x) := by
  rw [curvatureTerm,metric_connection_deriv ha h,← connection_deriv a b c j h,
    Finset.sum_eq_single a]
  · rw [metric_connection ha h,metric_connection ha h,show axis a a = 1 by simp [axis]]
    ring
  · intro d _ hd
    rw [metric_connection ha h x d,show axis a d = 0 by simp [axis,hd]]
    ring
  · simp

theorem curvature_flat (ha : a ≠ 0) (h : Small u) (x : E) (i j b c : Fin m) :
    curvatureTerm (chart (metric a u h)) (coord m x) i j b c =
      curvatureTerm (chart (metric a u h)) (coord m x) i c j b := by
  rw [curvature_term ha h,curvature_term ha h,
    show D b (D c u) = D c (D b u) from funext (D2_symm u.smooth b c),
    D2_symm (smooth_D u.smooth b) j c]

theorem vacuum (ha : a ≠ 0) (h : Small u) (x : Fin m → ℝ) (b c : Fin m) :
    RicF (chart (metric a u h)) x b c = 0 := by
  obtain ⟨y,rfl⟩ := (coord m).surjective x
  have e := congrArg (fun f : Fin m → ℝ => ∑ i, f i)
    (funext fun i => curvature_flat ha h y i i b c)
  simp only [curvatureTerm,Finset.sum_add_distrib] at e
  unfold RicF
  linarith

end VacuumTransport.Endpoint
