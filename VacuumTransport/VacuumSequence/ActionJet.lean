module

public import VacuumTransport.VacuumSequence.TensorVariation

/-!
# The second derivative of the action on the first jet

The independent coordinates are metric entries and their first
derivatives. The Hessian is the genuine second Fréchet derivative of
the coordinate action density, on the open set of nonsingular metrics.
Its two derivative slots and the mixed terms are identified explicitly.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

abbrev Jet (m : ℕ) :=
  (Fin m → Fin m → ℝ) × (Fin m → Fin m → Fin m → ℝ)

namespace Jet

def pack (B : Mat m) (Y : Arr m) : Jet m := (toArr B, fun r => toArr (Y r))

def val (u : Jet m) : Mat m := Matrix.of u.1

def grad (u : Jet m) : Arr m := fun r => Matrix.of (u.2 r)

def valid (u : Jet m) := (val u).det ≠ 0

def energy (u : Jet m) := Cform (val u) (grad u) (grad u) / 2

def first (u v : Jet m) := fderiv ℝ energy u v

def second (u v w : Jet m) := fderiv ℝ (fderiv ℝ energy) u v w

lemma add_pack (B C : Mat m) (Y Z : Arr m) :
    pack B Y + pack C Z = pack (B+C) (Y+Z) := rfl

lemma smul_pack (B : Mat m) (Y : Arr m) (t : ℝ) :
    t • pack B Y = pack (t • B) (t • Y) := rfl

lemma val_pack (B : Mat m) (Y : Arr m) : val (pack B Y) = B := rfl

lemma grad_pack (B : Mat m) (Y : Arr m) : grad (pack B Y) = Y := rfl

lemma pack_val (u : Jet m) : pack (val u) (grad u) = u := rfl

lemma split_pack (B : Mat m) (Y : Arr m) :
    pack B Y = pack B 0 + pack 0 Y := by
  rw [add_pack, add_zero, zero_add]

lemma isOpen_valid : IsOpen {u : Jet m | valid u} :=
  isOpen_ne_fun ((contDiff_detArr (n := 0)).continuous.comp continuous_fst) continuous_const

lemma smooth_entry_at {u : Jet m} (hu : valid u) (I J : Slot m) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => entry (val v) I J) u := by
  let g : Jet m → Fin m → Fin m → ℝ := fun v => v.1 - u.1
  have hg : Smooth g := contDiff_fst.sub contDiff_const
  have hG : ∀ i j, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun v => (val v)⁻¹ i j) u := by
    intro i j
    have h := contDiffAt_inv_entry hu (n := (⊤ : ℕ∞)) i j
    have hz : g u = 0 := sub_self _
    rw [← hz] at h
    have h' := h.comp u hg.contDiffAt
    have he : ∀ v, val u + Matrix.of (g v) = val v := by
      intro v
      change val u + (val v - val u) = val v
      abel
    simpa only [Function.comp_def, he] using h'
  have hd : Smooth (fun v : Jet m => (val v).det) := contDiff_detArr.comp contDiff_fst
  have ha := (contDiffAt_abs hu (n := ⊤)).comp u hd.contDiffAt
  exact (ha.sqrt (abs_pos.mpr hu).ne').mul
    ((contDiffAt_Q2 hG (basisArr I) (basisArr J)).add
      (contDiffAt_Q2 hG (basisArr J) (basisArr I)))

lemma smooth_at {u : Jet m} (hu : valid u) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) energy u := by
  have hp : ∀ I : Slot m, Smooth fun v : Jet m => pick (grad v) I := by
    intro I
    change Smooth (fun v : Jet m => v.2 I.2 I.1.1 I.1.2)
    unfold Smooth
    fun_prop
  unfold energy
  simp_rw [entry_sum]
  exact (ContDiffAt.sum fun I _ => ContDiffAt.sum fun J _ =>
    (smooth_entry_at hu I J).mul ((hp I).contDiffAt.mul (hp J).contDiffAt)).div_const 2

lemma second_symm {u : Jet m} (hu : valid u) (v w : Jet m) :
    second u v w = second u w v :=
  (smooth_at hu).isSymmSndFDerivAt (by simp) v w

lemma second_add (u v v' w : Jet m) :
    second u (v + v') w = second u v w + second u v' w := by
  simp only [second, map_add, add_apply]

lemma second_add_right (u v w w' : Jet m) :
    second u v (w + w') = second u v w + second u v w' := map_add _ _ _

lemma second_smul (u v w : Jet m) (t : ℝ) :
    second u (t • v) w = t * second u v w := by
  simp only [second, map_smul, smul_apply, smul_eq_mul]

lemma second_smul_right (u v w : Jet m) (t : ℝ) :
    second u v (t • w) = t * second u v w := map_smul _ _ _


lemma line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hv : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact hv.comp_hasDerivAt _ hd

lemma first_line {u : Jet m} (hu : valid u) (v : Jet m) :
    HasDerivAt (fun t : ℝ => energy (u + t • v)) (first u v) 0 :=
  line ((smooth_at hu).differentiableAt (by simp)) v

lemma second_line {u : Jet m} (hu : valid u) (v w : Jet m) :
    HasDerivAt (fun t : ℝ => first (u + t • v) w) (second u v w) 0 := by
  have h := line (((smooth_at hu).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)) v
  simpa only [first, second, map_zero, add_zero] using
    h.clm_apply (hasDerivAt_const (0 : ℝ) w)


variable {B : Mat m} (hB : B.det ≠ 0) (X : Arr m)
include hB

lemma first_value (V : Mat m) :
    first (pack B X) (pack V 0) = dCform B V X X / 2 := by
  have h := first_line (u := pack B X) hB (pack V 0)
  simp only [energy, smul_pack, add_pack, val_pack, grad_pack, smul_zero, add_zero] at h
  exact h.unique ((hasDerivAt_Cform_line hB V X X).div_const 2)

lemma first_grad (Y : Arr m) :
    first (pack B X) (pack 0 Y) = Cform B X Y := by
  have h := first_line (u := pack B X) hB (pack 0 Y)
  simp only [energy, smul_pack, add_pack, val_pack, grad_pack, smul_zero, add_zero,
    Cform_add_left, Cform_add_right, Cform_smul_left, Cform_smul_right] at h
  have ht := hasDerivAt_id' (0 : ℝ)
  have hc := hasDerivAt_const (0 : ℝ) (Cform B X X)
  have h' := ((hc.fun_add (ht.mul_const (Cform B Y X))).fun_add
    (ht.fun_mul ((hasDerivAt_const (0 : ℝ) (Cform B X Y)).fun_add
      (ht.mul_const (Cform B Y Y))))).div_const 2
  refine h.unique (h'.congr_deriv ?_)
  rw [Cform_comm B Y X]
  ring

theorem first_eq (V : Mat m) (Y : Arr m) :
    first (pack B X) (pack V Y) = dCform B V X X / 2 + Cform B X Y := by
  rw [← first_value hB X V, ← first_grad hB X Y, split_pack V Y, first, first, first, map_add]

lemma second_grad (V : Mat m) (Y Z : Arr m) :
    second (pack B X) (pack V Y) (pack 0 Z) = dCform B V X Z + Cform B Y Z := by
  have h := second_line (u := pack B X) hB (pack V Y) (pack 0 Z)
  have hd := (hasDerivAt_Cform_line hB V X Z).fun_add
    ((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_Cform_line hB V Y Z))
  have ht : ∀ᶠ t : ℝ in 𝓝 0, (B + t • V).det ≠ 0 := by
    have hc : Continuous fun t : ℝ => (B + t • V).det :=
      (contDiff_detArr (n := 0)).continuous.comp
        (continuous_const (y := toArr B) |>.add (continuous_id.smul (continuous_const (y := toArr V))))
    exact hc.continuousAt.eventually_ne (by simpa using hB)
  refine h.unique ((hd.congr_of_eventuallyEq ?_).congr_deriv ?_)
  · filter_upwards [ht] with t h0
    simp only [smul_pack, add_pack, first_grad h0, Cform_add_left, Cform_smul_left]
  · simp only [zero_smul, add_zero, one_mul, zero_mul]

theorem second_eq (V W : Mat m) (Y Z : Arr m) :
    second (pack B X) (pack V Y) (pack W Z) =
      second (pack B X) (pack V 0) (pack W 0) +
      (dCform B W X Y + dCform B V X Z) + Cform B Y Z := by
  rw [split_pack W Z, second_add_right, second_grad hB, split_pack V Y, second_add,
    second_symm (u := pack B X) hB (pack 0 Y), second_grad hB, Cform_zero_left]
  ring

end Jet

end VacuumTransport.Microlocal.VacuumSequence
