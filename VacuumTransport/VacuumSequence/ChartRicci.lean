module

public import VacuumTransport.VacuumSequence.ChartConnection

/-!
# Ricci tensor under independent coordinate reparametrizations

We contract the transformed connection twice. Terms involving one
logarithmic derivative cancel against derivatives of the tensorial
factor. Terms involving two such factors and terms involving derivatives
of the drift cancel separately under antisymmetrization.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence
namespace Compression

variable {m : ℕ}
local notation "V" => (Fin m → ℝ)
local notation "E" => Rm m


namespace Axes

variable (A : Axes m)
variable {g : Field m} {x : Fin m → ℝ}

private lemma sum_drift_left (x : V) (a i : Fin m) (f : V) :
    ∑ d, A.drift a i d x * f d =
      (if a = i then A.tilt i x else 0) * f a := by
  by_cases h : a = i
  · subst i
    simp [drift, ite_mul]
  · simp [drift, h]

private lemma sum_drift_right (x : V) (j k : Fin m) (f : V) :
    ∑ d, f d * A.drift d j k x =
      (if j = k then A.tilt j x else 0) * f j := by
  by_cases h : j = k
  · subst k
    simp [drift, mul_ite, mul_comm]
  · simp [drift, h]

private lemma product_factors (x : V) (a i d j k : Fin m) :
    A.factor a i d x * A.factor d j k x = A.slope i x * A.factor a j k x := by
  have hd := A.slope_ne d x
  have ha := A.slope_ne a x
  unfold factor pair
  field_simp

lemma pull_connection_product (hg : RegAt g (A.map x)) (hs : IsSymmM (g (A.map x)))
    (hd : (g (A.map x)).det ≠ 0) (a i j k : Fin m) :
    ∑ d, ChrF (A.pull g) x a i d * ChrF (A.pull g) x d j k =
      A.slope i x * A.factor a j k x *
        (∑ d, ChrF g (A.map x) a i d * ChrF g (A.map x) d j k) +
      (if j = k then A.tilt j x else 0) * (A.factor a i j x * ChrF g (A.map x) a i j) +
      (if a = i then A.tilt i x else 0) *
        (A.factor a j k x * ChrF g (A.map x) a j k + A.drift a j k x) := by
  let f := fun d => A.factor a i d x * ChrF g (A.map x) a i d
  let t := fun d => A.factor d j k x * ChrF g (A.map x) d j k
  have he (d : Fin m) :
      ChrF (A.pull g) x a i d * ChrF (A.pull g) x d j k =
        A.slope i x * A.factor a j k x *
          (ChrF g (A.map x) a i d * ChrF g (A.map x) d j k) +
        f d * A.drift d j k x + A.drift a i d x * (t d + A.drift d j k x) := by
    rw [A.pull_connection hg hs hd, A.pull_connection hg hs hd, ← A.product_factors x a i d j k]
    unfold f t
    ring
  simp only [he, Finset.sum_add_distrib]
  rw [A.sum_drift_left, A.sum_drift_right, ← Finset.mul_sum]

private lemma factor_scaled (x : V) (a b c : Fin m) :
    A.slope a x * A.factor a b c x = A.pair b c x :=
  mul_div_cancel₀ _ (A.slope_ne a x)

private lemma factor_trace (x : V) (a b : Fin m) :
    A.factor a a b x = A.slope b x := by
  rw [factor, pair, mul_div_cancel_left₀ _ (A.slope_ne a x)]

private lemma drift_deriv_cancel (x : V) (a b c : Fin m) :
    pdv a (A.drift a b c) x = pdv c (A.drift a a b) x := by
  rw [A.pdv_drift, A.pdv_drift]
  by_cases h : a = b
  · subst b; simp [eq_comm]
  · simp [h]

private lemma drift_square_cancel (x : V) (a b c : Fin m) :
    (if a = c then A.tilt c x else 0) * A.drift a a b x = A.tilt a x * A.drift a b c x := by
  by_cases h : a = b
  · subst b; by_cases h' : a = c <;> simp [h', drift]
  · simp [drift, h]

private lemma weighted_symm (hs : ∀ y, IsSymmM (g y)) (x : V) (a b c : Fin m) :
    A.factor a c b x * ChrF g (A.map x) a c b =
      A.factor a b c x * ChrF g (A.map x) a b c := by
  have hf : A.factor a c b x = A.factor a b c x := by
    rw [factor, factor, pair, pair, mul_comm]
  rw [hf]
  congr 1
  unfold ChrF ChrA
  exact Finset.sum_congr rfl fun e _ => by rw [add_comm, isSymm_dgF hs _ e c b]

private lemma correction_left (hs : ∀ y, IsSymmM (g y)) (x : V) (a b c : Fin m) :
    (if a = b then A.tilt a x else 0) * (A.factor a c a x * ChrF g (A.map x) a c a) =
    (if a = b then A.tilt b x else 0) * (A.factor a b c x * ChrF g (A.map x) a b c) := by
  by_cases h : a = b
  · subst b; rw [A.weighted_symm hs x a a c]
  · simp [h]

private lemma correction_right (hs : ∀ y, IsSymmM (g y)) (x : V) (a b c : Fin m) :
    (if a = c then A.tilt c x else 0) * (A.factor a a b x * ChrF g (A.map x) a a b) =
    (if a = c then A.tilt c x else 0) * (A.factor a b c x * ChrF g (A.map x) a b c) := by
  by_cases h : a = c
  · subst c; rw [A.weighted_symm hs x a b a]
  · simp [h]

/-- A single upper-index contraction contributing to the Ricci tensor. -/
def ricciRow (g : Field m) (x : V) (a b c : Fin m) :=
  pdv a (fun y => ChrF g y a b c) x - pdv c (fun y => ChrF g y a a b) x +
    (∑ d, ChrF g x a a d * ChrF g x d b c) -
    (∑ d, ChrF g x a c d * ChrF g x d a b)

lemma ricci_sum (g : Field m) (x : V) (b c : Fin m) :
    RicF g x b c = ∑ a, ricciRow g x a b c := by
  simp only [ricciRow, RicF, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma pull_ricci_row (hg : ∀ x, RegAt g (A.map x)) (hs : ∀ y, IsSymmM (g y))
    (hd : ∀ y, (g y).det ≠ 0) (x : V) (a b c : Fin m) :
    ricciRow (A.pull g) x a b c = A.pair b c x * ricciRow g (A.map x) a b c := by
  unfold ricciRow
  rw [A.pull_connection_pdv hg hs hd, A.pull_connection_pdv hg hs hd,
    A.pull_connection_product (hg x) (hs _) (hd _),
    A.pull_connection_product (hg x) (hs _) (hd _),
    A.drift_deriv_cancel,
    mul_add (if a = c then A.tilt c x else 0) _ _,
    A.drift_square_cancel, A.correction_left hs, A.correction_right hs,
    ite_eq_left (Eq.refl a), show (if c = b then A.tilt b x else 0) =
      (if b = c then A.tilt b x else 0) from if_congr eq_comm rfl rfl,
    A.factor_trace]
  rw [← A.factor_scaled x a b c]
  have hpair : A.slope c x * A.slope b x = A.slope a x * A.factor a b c x := by
    rw [A.factor_scaled, pair, mul_comm]
  rw [hpair]
  linear_combination -pdv c (fun y => ChrF g y a a b) (A.map x) * hpair

/-- Coordinate covariance of the actual Ricci tensor for independent
smooth increasing changes on the axes. -/
theorem pull_ricci (hg : ∀ x, RegAt g (A.map x)) (hs : ∀ y, IsSymmM (g y))
    (hd : ∀ y, (g y).det ≠ 0) (x : V) (i j : Fin m) :
    RicF (A.pull g) x i j = A.pair i j x * RicF g (A.map x) i j := by
  simp only [ricci_sum, A.pull_ricci_row hg hs hd, Finset.mul_sum]

end Axes

end Compression
end VacuumTransport.Microlocal.VacuumSequence
