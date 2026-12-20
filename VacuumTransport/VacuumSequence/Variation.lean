module

public import VacuumTransport.VacuumSequence.Estimates

/-!
# Symmetric coordinate first variation

The Euler–Lagrange equation is paired against a scalar test times each
symmetric matrix unit. All integrals are ordinary integrals of compactly
supported continuous functions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

lemma D_add {f g : Rm m → ℝ} (hf : Smooth f) (hg : Smooth g) (a : Fin m) (x : Rm m) :
    D a (fun y => f y + g y) x = D a f x + D a g x := by
  rw [D, (hf.differentiable (by simp) x).hasFDerivAt.fun_add
    (hg.differentiable (by simp) x).hasFDerivAt |>.fderiv]
  rfl

lemma D_const_mul {f : Rm m → ℝ} (hf : Smooth f) (r : ℝ) (a : Fin m) (x : Rm m) :
    D a (fun y => r * f y) x = r * D a f x := by
  rw [D_mul contDiff_const hf]
  simp [D]

lemma D_sum {ι : Type*} [Fintype ι] {f : ι → Rm m → ℝ} (hf : ∀ i, Smooth (f i))
    (a : Fin m) (x : Rm m) :
    D a (fun y => ∑ i, f i y) x = ∑ i, D a (f i) x := by
  rw [D, (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hf i).differentiable (by simp) x).hasFDerivAt).fderiv]
  exact sum_apply _ _ _

variable [NeZero m]

def testArr (a : Fin m) (P : FI m) := rankOne (Pi.single a 1) (symPart (Eu P))

/-- The symmetric coordinate flux, also applicable with a perturbation in
place of the full field. -/
def flux (g : Rm m → LorentzMetric m) (F : Field m) (a : Fin m) (P : FI m) (x : Rm m) :=
  Cform (g x).mat (testArr a P) (dgF F (coord m x))

def reaction (g : Rm m → LorentzMetric m) (P : FI m) (x : Rm m) :=
  dCform (g x).mat (symPart (Eu P)) (dgF (chart g) (coord m x))
    (dgF (chart g) (coord m x)) / 2

/-- Densitized contravariant Einstein tensor paired with a symmetric matrix unit. -/
def einstein (g : Rm m → LorentzMetric m) (P : FI m) (x : Rm m) :=
  jF (chart g) (coord m x) * (EinUpF (chart g) (coord m x) P.1 P.2 +
    EinUpF (chart g) (coord m x) P.2 P.1) / 2

variable {g : Rm m → LorentzMetric m} {F : Field m}

lemma smooth_ord_flux (hg : Reg (chart g)) (hF : Reg F) (a : Fin m) (P : FI m) :
    Smooth (coordFlux (chart g) F a P) :=
  smooth_Cform (U := fun _ => unitArr a P.1 P.2) hg (chart_det g)
    (fun _ _ _ => contDiff_const) hF.dg

lemma flux_eq (g : Rm m → LorentzMetric m) (F : Field m) (a : Fin m) (P : FI m)
    (x : Rm m) :
    flux g F a P x = (1 / 2 : ℝ) * (coordFlux (chart g) F a P (coord m x) +
      coordFlux (chart g) F a P.swap (coord m x)) := by
  rw [flux, testArr, rankOne_symEu, Cform_smul_left, Cform_add_left]
  simp only [coordFlux, chart_pull, Prod.fst_swap, Prod.snd_swap]

lemma smooth_flux (hg : Reg (chart g)) (hF : Reg F) (a : Fin m) (P : FI m) :
    Smooth (flux g F a P) := by
  rw [show flux g F a P = _ from funext (flux_eq g F a P)]
  exact contDiff_const.mul (((smooth_ord_flux hg hF a P).add
    (smooth_ord_flux hg hF a P.swap)).comp (coord m).contDiff)

lemma div_flux (hg : Reg (chart g)) (hF : Reg F) (P : FI m) (x : Rm m) :
    ∑ a, D a (flux g F a P) x = (coordDiv (chart g) F P (coord m x) +
      coordDiv (chart g) F P.swap (coord m x)) / 2 := by
  rw [coordDiv, coordDiv, ← Finset.sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  have h1 := (smooth_ord_flux hg hF a P).comp (coord m).contDiff
  have h2 := (smooth_ord_flux hg hF a P.swap).comp (coord m).contDiff
  simp only [Function.comp_def] at h1 h2
  rw [show flux g F a P = _ from funext (flux_eq g F a P),
    D_const_mul (h1.add h2), D_add h1 h2, D_coord (smooth_ord_flux hg hF a P),
    D_coord (smooth_ord_flux hg hF a P.swap)]
  ring

lemma smooth_reaction (hg : Reg (chart g)) (P : FI m) : Smooth (reaction g P) := by
  have hr := (smooth_dCform (H := fun _ => symPart (Eu P)) hg (chart_det g)
    (fun _ _ => contDiff_const) hg.dg hg.dg).comp (coord m).contDiff
  simp only [Function.comp_def, chart_pull] at hr
  exact hr.div_const _

lemma first_variation (hg : Reg (chart g)) (P : FI m) (x : Rm m) :
    reaction g P x - ∑ a, D a (flux g (chart g) a P) x = -einstein g P x := by
  have he := coordEL_symm_eq_neg_einstein hg.two (chart_symm g)
    (chart_det g (coord m x)) P.1 P.2
  rw [div_flux hg hg, reaction, SymGaugeFreeData.symPart_Eu, dCform_smul_dir,
    dCform_add_dir, einstein]
  simp only [coordEL, chart_pull] at he
  simp only [Prod.swap, Eu]
  linarith

lemma smooth_einstein (hg : Reg (chart g)) (P : FI m) : Smooth (einstein g P) := by
  have e : einstein g P = fun x =>
      ∑ a, D a (flux g (chart g) a P) x - reaction g P x := funext fun x => by
    linarith [first_variation hg P x]
  rw [e]
  exact (ContDiff.sum (fun a _ => smooth_D (smooth_flux hg hg a P) a)).sub (smooth_reaction hg P)

lemma einstein_vacuum (S : Family m) (k : ℕ) (P : FI m) (x : Rm m) :
    einstein (S.G k) P x = 0 := by
  simp [einstein, EinUpF, EinF, scalF, S.vacuum k]

lemma integrated_variation (hg : Reg (chart g)) (P : FI m) (χ : Cut m) :
    (∫ x, χ x * reaction g P x) +
      ∑ a, ∫ x, D a χ x * flux g (chart g) a P x =
        -(∫ x, χ x * einstein g P x) := by
  have h : ∀ a, Integrable fun x => χ x * D a (flux g (chart g) a P) x :=
    fun a => χ.left (smooth_D (smooth_flux hg hg a P) a).continuous
  have h1 : (∫ x, χ x * reaction g P x) -
      ∑ a, ∫ x, χ x * D a (flux g (chart g) a P) x =
        -(∫ x, χ x * einstein g P x) := by
    rw [← integral_finsetSum _ (fun a _ => h a), ← integral_sub
      (χ.left (smooth_reaction hg P).continuous) (integrable_finsetSum _ (fun a _ => h a)),
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum, ← mul_sub, first_variation hg, mul_neg]
  simp_rw [χ.ibp (smooth_flux hg hg _ P), Finset.sum_neg_distrib, sub_neg_eq_add] at h1
  exact h1
end VacuumTransport.Microlocal.VacuumSequence
