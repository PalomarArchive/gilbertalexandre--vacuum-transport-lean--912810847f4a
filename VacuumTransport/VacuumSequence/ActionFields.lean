module

public import VacuumTransport.VacuumSequence.ActionJet

/-!
# Jet fields and the Hessian density

The first jet of a compactly supported variation is built from its
actual coordinate derivatives. These fields give compact densities for
the first and second variations without requiring a compact background.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

namespace Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_pack {B : E → Mat m} {Y : E → Arr m}
    (hB : ∀ i j, Smooth fun x => B x i j) (hY : ∀ r i j, Smooth fun x => Y x r i j) :
    Smooth fun x => pack (B x) (Y x) :=
  (contDiff_pi.2 (fun i => contDiff_pi.2 (fun j => hB i j))).prodMk
    (contDiff_pi.2 (fun r => contDiff_pi.2 (fun i => contDiff_pi.2 (fun j => hY r i j))))

variable {u v w : E → Jet m} (hu : Smooth u) (hv : Smooth v) (hw : Smooth w)
    (h : ∀ x, valid (u x))
include hu h

lemma smooth_energy : Smooth fun x => energy (u x) :=
  contDiff_iff_contDiffAt.mpr fun x => (smooth_at (h x)).comp x hu.contDiffAt

include hv

lemma smooth_first : Smooth fun x => first (u x) (v x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (((smooth_at (h x)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp x hu.contDiffAt).clm_apply
    hv.contDiffAt

include hw

lemma smooth_second : Smooth fun x => second (u x) (v x) (w x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hd := (smooth_at (h x)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ((((hd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp x hu.contDiffAt).clm_apply
    hv.contDiffAt).clm_apply hw.contDiffAt)

end Jet

variable [NeZero m]

abbrev baseJet (g : Rm m → LorentzMetric m) (x : Rm m) :=
  Jet.pack (g x).mat (dgF (chart g) (coord m x))

abbrev testJet (w : FI m → Cut m) (x : Rm m) :=
  Jet.pack (wAt w x) (gradAt w x)

lemma base_valid (g : Rm m → LorentzMetric m) (x : Rm m) :
    Jet.valid (baseJet g x) := (g x).det_mat_neg.ne

omit [NeZero m] in
lemma smooth_testJet (w : FI m → Cut m) : Smooth (testJet w) :=
  Jet.smooth_pack (smooth_value w) (smooth_grad w)

omit [NeZero m] in
lemma testJet_zero (w : FI m → Cut m) {x : Rm m}
    (hx : x ∉ ⋃ P, tsupport (w P).fn) : testJet w x = 0 := by
  rw [testJet, compact_value w hx, compact_grad w hx]
  rfl

omit [NeZero m] in
lemma compact_testJet (w : FI m → Cut m) : HasCompactSupport (testJet w) :=
  HasCompactSupport.intro (isCompact_iUnion fun P => (w P).compact)
    fun _ hx => testJet_zero w hx

def hessian (g : Rm m → LorentzMetric m) (w t : FI m → Cut m) (x : Rm m) :=
  Jet.second (baseJet g x) (testJet w x) (testJet t x)

lemma hessian_symm (g : Rm m → LorentzMetric m) (w t : FI m → Cut m) :
    hessian g w t = hessian g t w :=
  funext fun x => Jet.second_symm (base_valid g x) _ _

lemma hessian_expansion (g : Rm m → LorentzMetric m) (w t : FI m → Cut m) (x : Rm m) :
    hessian g w t x =
      Jet.second (baseJet g x) (Jet.pack (wAt w x) 0) (Jet.pack (wAt t x) 0) +
      (dCform (g x).mat (wAt t x) (dgF (chart g) (coord m x)) (gradAt w x) +
      dCform (g x).mat (wAt w x) (dgF (chart g) (coord m x)) (gradAt t x)) +
      Cform (g x).mat (gradAt w x) (gradAt t x) :=
  Jet.second_eq (g x).det_mat_neg.ne _ _ _ _ _

variable {g : Rm m → LorentzMetric m} (hg : Reg (chart g))
include hg

lemma smooth_baseJet : Smooth (baseJet g) := by
  refine Jet.smooth_pack (fun i j => ?_) (fun r i j => (hg.dg r i j).comp (coord m).contDiff)
  simpa only [chart_pull] using hg.pull i j

lemma hessian_integrable (w t : FI m → Cut m) : Integrable (hessian g w t) := by
  have hs := Jet.smooth_second (smooth_baseJet hg) (smooth_testJet w) (smooth_testJet t)
    (base_valid g)
  refine hs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_iUnion fun P => (t P).compact) (fun x hx => ?_))
  rw [testJet_zero t hx, Jet.second, map_zero]

end VacuumTransport.Microlocal.VacuumSequence
