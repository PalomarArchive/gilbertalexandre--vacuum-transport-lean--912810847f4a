module

public import VacuumTransport.VacuumSequence.RescaledCubic
public import VacuumTransport.VacuumSequence.TileSystem

/-!
# Exact change of variables for a degree-one multiplier and the localized cubic
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

local notation "E" => Rm m

namespace Tile

variable (T : Tile m)

lemma integral_dilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    (∫ x, f x) = T.radius ^ m • ∫ y, f (T.radius • y) := by
  rw [Measure.integral_comp_smul (volume : Measure E) f T.radius, finrank_euclideanSpace_fin,
    abs_of_pos (by exact inv_pos.mpr (pow_pos T.pos _)), smul_inv_smul₀ (pow_ne_zero _ T.pos.ne')]

lemma integral_phys {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    (∫ x, f x) = T.radius ^ m • ∫ y, f (T.phys y) := by
  exact (integral_add_left_eq_self f T.center).symm.trans
    (T.integral_dilate fun x => f (T.center + x))

lemma fourier_phys {f w : E → ℂ} {s : ℝ} (hw : ∀ y, f (T.phys y) = s * w y) (ξ : E) :
    𝓕 f ξ = (T.radius ^ m : ℝ) *
      ((s : ℂ) * (𝐞 (-⟪T.center, ξ⟫) : ℂ)) * 𝓕 w (T.radius • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, T.integral_phys, Complex.real_smul]
  simp only [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hw y]
  simp only [phys, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    neg_add, AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul, smul_eq_mul]
  ring

lemma opA_phys {a : E → ℝ} (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {f w : E → ℂ} {s : ℝ} (hw : ∀ y, f (T.phys y) = s * w y) (y : E) :
    (T.radius : ℂ) * opA a f (T.phys y) = (s : ℂ) * opA a w y := by
  simp only [opA, symbolOp, Real.fourierInv_eq]
  conv_rhs => rw [T.integral_dilate, Complex.real_smul]
  simp only [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [T.fourier_phys hw, hh _ T.pos]
  have hchar : (𝐞 ⟪ξ, T.phys y⟫ : ℂ) * (𝐞 (-⟪T.center, ξ⟫) : ℂ) =
      (𝐞 ⟪T.radius • ξ, y⟫ : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, phys, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_comm T.center ξ,
      add_comm, neg_add_cancel_left]
  simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]
  rw [← hchar]
  ring

/-- Exact degree-one covariance, with the physical Fourier normalization. -/
lemma A_phys {a : E → ℝ} (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {f w : Cut m} {s : ℝ} (hw : ∀ y, f (T.phys y) = s * w y) (y : E) :
    T.radius * f.A a (T.phys y) = s * w.A a y := by
  have hh' (r : ℝ) (hr : 0 < r) (ξ) : a ((2 * Real.pi) • (r • ξ)) =
      r * a ((2 * Real.pi) • ξ) := by rw [smul_comm, hh _ hr]
  have he := T.opA_phys (a := fun ξ => a ((2 * Real.pi) • ξ)) hh'
    (f := f.sch) (w := w.sch) (s := s) (fun z => by simp only [Cut.sch_apply, hw,
      Complex.ofReal_mul]) y
  simpa only [Complex.re_ofReal_mul, Cut.A, physicalA] using congrArg Complex.re he

lemma diff_phys {f w : Cut m} (hw : ∀ y, f (T.phys y) = T.radius * w y)
    (α : Fin m) (y : E) : f.diff α (T.phys y) = w.diff α y := by
  have he : f.fn ∘ T.phys = fun z => T.radius * w z := funext hw
  apply mul_left_cancel₀ T.pos.ne'
  change T.radius * D α f (T.phys y) = T.radius * D α w y
  rw [← Cubic.D_phys T f.smooth, he, D_mul contDiff_const w.smooth,
    Cubic.D_constant, zero_mul, zero_add]

lemma A_diff_phys {a : E → ℝ} (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {f w : Cut m} (hw : ∀ y, f (T.phys y) = T.radius * w y)
    (α : Fin m) (y : E) : T.radius * (f.diff α).A a (T.phys y) = (w.diff α).A a y := by
  simpa only [one_mul] using T.A_phys hh (f := f.diff α) (w := w.diff α) (s := 1)
    (fun z => (T.diff_phys hw α z).trans (one_mul _).symm) y

/-- The inverse wave amplitude cancels the extra derivative in the second
term. Both slots are then evaluated at the same physical point. -/
lemma cubicDensity_phys {a : E → ℝ} (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (g : E → Mat m) {f w : FI m → Cut m}
    (hw : ∀ P y, f P (T.phys y) = T.radius * w P y) (y : E) :
    cubicDensity g a f (T.phys y) = cubicDensity (g ∘ T.phys) a w y := by
  have hA (P : FI m) : (f P).A a (T.phys y) = (w P).A a y :=
    mul_left_cancel₀ T.pos.ne' (T.A_phys hh (hw P) y)
  have hG : gradAt f (T.phys y) = gradAt w y := by
    funext α i j
    exact T.diff_phys (hw (i,j)) α y
  have hW : wAt f (T.phys y) = T.radius • wAt w y := by
    ext i j
    exact hw (i,j) y
  let Y : Arr m := fun α i j => ((f (i,j)).diff α).A a (T.phys y)
  have hD : (fun α i j => ((w (i,j)).diff α).A a y) = T.radius • Y := by
    funext α i j
    exact (T.A_diff_phys hh (hw (i,j)) α y).symm
  simp only [cubicDensity, Function.comp_apply, hA, hG, hW, hD]
  exact congrArg (fun t : ℝ =>
    dCform (g (T.phys y)) (fun i j => (w (i,j)).A a y) (gradAt w y) (gradAt w y) + 2 * t)
    ((dCform_smul_dir (g (T.phys y)) (wAt w y) T.radius (gradAt w y) Y).trans
      (dCform_smul_right _ _ _ _ _).symm)

lemma cubic_phys {a : E → ℝ} (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (g : E → Mat m) {f w : FI m → Cut m}
    (hw : ∀ P y, f P (T.phys y) = T.radius * w P y) :
    cubic g a f = T.radius ^ m * cubic (g ∘ T.phys) a w := by
  rw [cubic, cubic, T.integral_phys, smul_eq_mul]
  simp only [T.cubicDensity_phys hh g hw]

variable [NeZero m] (ζ : Cut m) (S : Family m) (k : ℕ)

lemma component_support (P : FI m) : tsupport (T.component ζ S k P).fn ⊆ box m 1 := by
  refine closure_minimal ?_ (compact_box _ _).isClosed
  intro y hy
  by_contra he
  exact hy (T.field_zero ζ S k P he)

lemma comp_phys (P : FI m) (y : E) :
    S.comp (T.test ζ) k P (T.phys y) = T.radius * T.component ζ S k P y := by
  change T.test ζ (T.phys y) * S.H k (coord m (T.phys y)) P.1 P.2 =
    T.radius * T.field ζ S k (coord m y) P.1 P.2
  rw [T.test_phys, T.field_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ T.pos.ne', one_mul]

/-- The unscaled cubic of the actual localized metric difference, with the
Jacobian of the tile. -/
theorem cubic_component {a : E → ℝ} (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (g : E → Mat m) :
    cubic g a (S.comp (T.test ζ) k) = T.radius ^ m *
      cubic (g ∘ T.phys) a (T.component ζ S k) :=
  T.cubic_phys hh g (T.comp_phys ζ S k)

end Tile

end VacuumTransport.Microlocal.VacuumSequence
