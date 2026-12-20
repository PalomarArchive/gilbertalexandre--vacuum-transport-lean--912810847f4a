module

public import VacuumTransport.VacuumSequence.CommutatorEstimate
public import VacuumTransport.VacuumSequence.Remainders

/-!
# Principal part of the localized skew probe

The identity `[A,c]χ = [A,cχ] − c[A,χ]` keeps the differentiated
input untouched. It avoids commuting an order-zero operator past a
cutoff a second time. The finite-frequency Taylor estimate applies
directly to both terms.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

lemma Cut.l2norm (u : Cut m) : ‖(u.sch.toLp 2 : L2 m)‖ = (eLpNorm u.fn 2 volume).toReal := by
  rw [SchwartzMap.norm_toLp]
  congr 1
  refine le_antisymm (eLpNorm_mono u.sch.continuous.aestronglyMeasurable ?_)
    (eLpNorm_mono u.smooth.continuous.aestronglyMeasurable ?_)
  · intro x; rw [Cut.sch_apply, Complex.norm_real]
  · intro x; rw [Cut.sch_apply, Complex.norm_real]

variable {u v : ℕ → Cut m} [NeZero m]

lemma Controlled.weighted_residue (hv : Controlled v) (hu : LBound p3 (fun k => (u k).fn))
    (a : Angular m) (b c : Cut m) (j : Fin m) :
    Remainder fun k x => u k x * b x * a.resid c ((v k).diff j) x := by
  have : ENNReal.HolderTriple p3 p6 2 := by
    simpa [p3,p6] using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 2) (by norm_num)
  obtain ⟨B,hB,hb⟩ := hu.mul (r := 2) (LBound.cut b p6)
  obtain ⟨C,hC,h⟩ := a.resid_bound c
  refine ⟨fun k => ((u k).mul b.smooth).left (a.resid_cont c _), ?_⟩
  have hv0 := (hv.small (by norm_num : (0 : ℝ≥0∞) < 2)).zero
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv0).mul_const B.toReal
  have ht' := ht.const_mul C
  simp only [ENNReal.toReal_zero, zero_mul, mul_zero, Function.comp_def] at ht'
  refine squeeze_zero_norm (fun k => ?_) ht'
  rw [Real.norm_eq_abs]
  refine (h ((u k).mul b.smooth) (v k) j).trans ?_
  rw [Cut.l2norm, Cut.l2norm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB (hb k)) ENNReal.toReal_nonneg) hC

namespace Angular

variable (a : Angular m)

omit [NeZero m] in
lemma comm_cut (c b v : Cut m) (x : Rm m) :
    Cut.comm a c (b.mul v.smooth) x =
      a.resid (c.mul b.smooth) v x - c x * a.resid b v x +
        b x * ∑ r, D r c x * a.zeroth r v x := by
  have he : c.mul (b.mul v.smooth).smooth = (c.mul b.smooth).mul v.smooth :=
    Cut.ext_fn fun y => (mul_assoc (c y) (b y) (v y)).symm
  have h : (∑ r, D r (c.mul b.smooth) x * a.zeroth r v x) =
      b x * (∑ r, D r c x * a.zeroth r v x) + c x * ∑ r, D r b x * a.zeroth r v x := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    change D r (fun y => c y * b y) x * _ = _
    rw [D_mul c.smooth b.smooth]
    ring
  rw [resid, resid, h]
  unfold Cut.comm
  rw [he]
  have hx : c.mul b.smooth x = c x * b x := rfl
  rw [hx]
  ring

end Angular


lemma Controlled.skew_principal (hv : Controlled v) (hu : LBound p3 (fun k => (u k).fn))
    (a : Angular m) (χ φ c : Cut m) (j : Fin m) :
    Remainder fun k x => u k x *
      (skew a χ φ (c.mul ((v k).diff j).smooth) x - c x * skew a χ φ ((v k).diff j) x -
        χ x * φ x * ∑ r, D r c x * a.zeroth r ((v k).diff j) x) := by
  have hr := fun b d : Cut m => (hv.weighted_residue hu a b (c.mul d.smooth) j).sub
    (hv.weighted_residue hu a (b.mul c.smooth) d j)
  refine (((hr φ χ).add (hr χ φ)).scale (1/2)).congr fun k x => ?_
  rw [skew_mul, a.comm_cut c χ, a.comm_cut c φ]
  have hbc : ∀ b : Cut m, b.mul c.smooth x = b x * c x := fun _ => rfl
  rw [hbc, hbc]
  ring

lemma Controlled.derivative_remainder (hv : Controlled v)
    (hu : LBound p3 (fun k => (u k).fn)) (a : Angular m) (χ φ c : Cut m) (j : Fin m) :
    Remainder fun k x => c x * u k x *
      (D j (skew a χ φ (v k)) x - skew a χ φ ((v k).diff j) x -
        D j (χ.mul φ.smooth) x * (v k).A a x) :=
  (((LBound.cut c p3).mul (r := dual3) hu).mul_null (r := 1)
    (hv.derivative_principal a χ φ j)).rem

end VacuumTransport.Microlocal.VacuumSequence
