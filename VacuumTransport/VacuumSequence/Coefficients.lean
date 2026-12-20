module

public import VacuumTransport.VacuumSequence.Array

/-!
# Smooth coefficient tensors and uniform convergence

The frame in a Lorentzian factorization need not vary continuously. The proofs use
only the metric entries, their determinant and the genuine inverse matrix.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

open Finset

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → Mat m} (hA : ∀ i j, Smooth fun x => A x i j) (hne : ∀ x, (A x).det ≠ 0)

include hA hne

lemma smooth_inv_elem (i j : Fin m) : Smooth fun x => (A x)⁻¹ i j := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  let f := fun y => toArr (A y) - toArr (A x)
  have hf : Smooth f :=
    (contDiff_pi.2 fun u => contDiff_pi.2 fun v => hA u v).sub contDiff_const
  have h := contDiffAt_inv_entry (hne x) (n := ∞) i j
  have hx : f x = 0 := sub_self _
  rw [← hx] at h
  have h' := h.comp x hf.contDiffAt
  have he : ∀ y, A x + Matrix.of (f y) = A y := fun y => by
    change A x + (A y - A x) = A y
    abel
  simpa only [Function.comp_def, he] using h'

lemma smooth_density : Smooth fun x => Real.sqrt |(A x).det| := by
  have h : Smooth fun x => (A x).det :=
    contDiff_detArr.comp (f := fun x => toArr (A x))
      (contDiff_pi.2 fun i => contDiff_pi.2 fun j => hA i j)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have habs := (contDiffAt_abs (hne x) (n := ⊤)).comp x h.contDiffAt
  exact habs.sqrt (abs_pos.mpr (hne x)).ne'

lemma smooth_C_entry (U V : Arr m) : Smooth (fun x => Cform (A x) U V) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hG := fun i j => (smooth_inv_elem hA hne i j).contDiffAt (x := x)
  exact (smooth_density hA hne).contDiffAt.mul
    ((contDiffAt_Q2 hG U V).add (contDiffAt_Q2 hG V U))

lemma smooth_dC_entry (H : Mat m) (U V : Arr m) : Smooth (fun x => dCform (A x) H U V) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hG := fun i j => (smooth_inv_elem hA hne i j).contDiffAt (x := x)
  have hj := (smooth_density hA hne).contDiffAt (x := x)
  have hGH : ∀ a c, ContDiffAt ℝ ∞ (fun y => ((A y)⁻¹ * H) a c) x := fun a c => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun i _ => (hG a i).mul contDiffAt_const
  have hW : ∀ a c, ContDiffAt ℝ ∞ (fun y => (-((A y)⁻¹ * H * (A y)⁻¹)) a c) x := fun a c => by
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    exact (ContDiffAt.sum fun i _ => (hGH a i).mul (hG i c)).neg
  have htr : ContDiffAt ℝ ∞ (fun y => ((A y)⁻¹ * H).trace) x := by
    simp only [Matrix.trace, Matrix.diag]
    exact ContDiffAt.sum fun a _ => hGH a a
  have hv : ∀ X Y, ContDiffAt ℝ ∞
      (fun y => Q2var (A y)⁻¹ (-((A y)⁻¹ * H * (A y)⁻¹)) X Y) x := fun X Y =>
    ((contDiffAt_Q2tri hW hG hG X Y).add (contDiffAt_Q2tri hG hW hG X Y)).add
      (contDiffAt_Q2tri hG hG hW X Y)
  exact (((hj.div_const 2).mul htr).mul ((contDiffAt_Q2 hG U V).add (contDiffAt_Q2 hG V U))).add
    (hj.mul ((hv U V).add (hv V U)))

lemma smooth_Cform {U V : E → Arr m} (hU : ∀ a i j, Smooth fun x => U x a i j)
    (hV : ∀ a i j, Smooth fun x => V x a i j) :
    Smooth (fun x => Cform (A x) (U x) (V x)) := by
  conv => arg -1; ext x; rw [Cform_sum]
  exact ContDiff.sum fun P _ => ContDiff.sum fun a _ => ContDiff.sum fun Q _ =>
    ContDiff.sum fun b _ => (hU a P.1 P.2).mul
      ((hV b Q.1 Q.2).mul (smooth_C_entry hA hne _ _))

lemma smooth_dCform {H : E → Mat m} (hH : ∀ i j, Smooth fun x => H x i j)
    {U V : E → Arr m} (hU : ∀ a i j, Smooth fun x => U x a i j)
    (hV : ∀ a i j, Smooth fun x => V x a i j) :
    Smooth (fun x => dCform (A x) (H x) (U x) (V x)) := by
  conv => arg -1; ext x; rw [dCform_sum]
  refine ContDiff.sum fun P _ => ContDiff.sum fun a _ => ContDiff.sum fun Q _ =>
    ContDiff.sum fun b _ => (hU a P.1 P.2).mul ((hV b Q.1 Q.2).mul ?_)
  conv => arg -1; ext x; rw [dC_dir_sum]
  exact ContDiff.sum fun T _ => (hH T.1 T.2).mul (smooth_dC_entry hA hne _ _ _)

end Smoothness

variable [NeZero m]

lemma smooth_symCoefB {b : Rm m → LorentzMetric m}
    (hb : ∀ i j, Smooth fun x => (b x).mat i j) (a c : Fin m) (P Q : FI m) :
    Smooth fun x => symCoefB (b x) a c P Q := by
  have h := smooth_C_entry hb (fun x => (b x).det_mat_neg.ne)
    (rankOne (Pi.single a 1) (symPart (Eu P))) (rankOne (Pi.single c 1) (symPart (Eu Q)))
  simpa only [Cform, mat_inv_eq, ← LorentzMetric.jb_eq_sqrt, Qpol_rankOne
    (LorentzMetric.inv_symM _) _ _ _ (symPart_isSymm _) (symPart_isSymm _), symCoefB] using h

namespace Family

variable (S : Family m)

lemma continuous_C_entry (U V : Arr m) :
    Continuous fun t : Idx × Rm m => Cform (S.b t.1 t.2).mat U V := by
  have h : Continuous fun t : Idx × Rm m => toArr (S.b t.1 t.2).mat :=
    continuous_pi fun i => continuous_pi fun j => S.continuous_b_elem i j
  exact continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_Cform_entry U V (toArr (S.b t.1 t.2).mat) (S.b _ _).det_mat_neg.ne).comp
      (f := fun t : Idx × Rm m => toArr (S.b t.1 t.2).mat) (h.continuousAt (x := t))

lemma continuous_dC_entry (H : Mat m) (U V : Arr m) :
    Continuous fun t : Idx × Rm m => dCform (S.b t.1 t.2).mat H U V := by
  have h : Continuous fun t : Idx × Rm m => toArr (S.b t.1 t.2).mat :=
    continuous_pi fun i => continuous_pi fun j => S.continuous_b_elem i j
  exact continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_dCform_entry H U V (toArr (S.b t.1 t.2).mat) (S.b _ _).det_mat_neg.ne).comp
      (f := fun t : Idx × Rm m => toArr (S.b t.1 t.2).mat) (h.continuousAt (x := t))

lemma continuous_symCoefB (a c : Fin m) (P Q : FI m) :
    Continuous fun t : Idx × Rm m => symCoefB (S.b t.1 t.2) a c P Q := by
  have h := S.continuous_C_entry (rankOne (Pi.single a 1) (symPart (Eu P)))
    (rankOne (Pi.single c 1) (symPart (Eu Q)))
  simpa only [Cform, mat_inv_eq, ← LorentzMetric.jb_eq_sqrt, Qpol_rankOne
    (LorentzMetric.inv_symM _) _ _ _ (symPart_isSymm _) (symPart_isSymm _), symCoefB] using h

lemma continuous_dB {v : Rm m → Mat m} (hv : Continuous v) (a c : Fin m) (P Q : FI m) :
    Continuous fun x => dB (S.g x) (v x) a c P Q := by
  have hG := S.continuous_g_inv
  have hj := S.continuous_g_j
  simp only [dB, dBformI, dBcoreI, BcoreI, BcoreVarI, ipb2I, bdotI, contrI, ipbI, trbI]
  fun_prop

lemma small_C_entry {K : Set (Rm m)} (hK : IsCompact K) (U V : Arr m) :
    S.Small K 0 (fun k x => Cform (S.G k x).mat U V - Cform (S.g x).mat U V) :=
  S.small_of_joint hK (f := fun j x => Cform (S.b j x).mat U V - Cform (S.g x).mat U V)
    ((S.continuous_C_entry U V).sub ((smooth_C_entry S.smooth_g
      (fun x => (S.g x).det_mat_neg.ne) U V).continuous.comp continuous_snd)) (by simp [b_lim])

lemma small_dC_entry {K : Set (Rm m)} (hK : IsCompact K) (Z : Mat m) (U V : Arr m) :
    S.Small K 0 (fun k x => dCform (S.G k x).mat Z U V - dCform (S.g x).mat Z U V) :=
  S.small_of_joint hK (f := fun j x => dCform (S.b j x).mat Z U V - dCform (S.g x).mat Z U V)
    ((S.continuous_dC_entry Z U V).sub ((smooth_dC_entry S.smooth_g
      (fun x => (S.g x).det_mat_neg.ne) Z U V).continuous.comp continuous_snd)) (by simp [b_lim])

end Family

end VacuumTransport.Microlocal.VacuumSequence
