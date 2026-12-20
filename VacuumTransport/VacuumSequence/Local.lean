module

public import VacuumTransport.AntipodalAndEL

/-!
# Local vacuum sequences

The vacuum equation is imposed on the original metrics. Only the difference is cut off
for the global Fourier transform. The local cubic integral bound is the weaker consequence
of the manuscript's local uniform derivative bound with exponent greater than three.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

abbrev Smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

/-- Compactly supported real test, with no restriction on its sign. -/
structure Cut (m : ℕ) where
  fn : Rm m → ℝ
  smooth : Smooth fn
  compact : HasCompactSupport fn

instance : CoeFun (Cut m) (fun _ => Rm m → ℝ) := ⟨Cut.fn⟩

abbrev coord (m : ℕ) := EuclideanSpace.equiv (Fin m) ℝ

def D (a : Fin m) (f : Rm m → ℝ) (x : Rm m) := fderiv ℝ f x (ev a)

lemma smooth_D {f : Rm m → ℝ} (hf : Smooth f) (a : Fin m) : Smooth (D a f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma support_D {f : Rm m → ℝ} (hf : HasCompactSupport f) (a : Fin m) :
    HasCompactSupport (D a f) := hf.fderiv_apply ℝ _

lemma D_mul {f g : Rm m → ℝ} (hf : Smooth f) (hg : Smooth g) (a : Fin m) (x : Rm m) :
    D a (fun y => f y * g y) x = D a f x * g x + f x * D a g x := by
  rw [D, (hf.differentiable (by simp) x).hasFDerivAt.fun_mul
    (hg.differentiable (by simp) x).hasFDerivAt |>.fderiv]
  simp only [add_apply, smul_apply, D, smul_eq_mul]
  ring

lemma D_sub {f g : Rm m → ℝ} (hf : Smooth f) (hg : Smooth g) (a : Fin m) (x : Rm m) :
    D a (fun y => f y - g y) x = D a f x - D a g x := by
  rw [D, (hf.differentiable (by simp) x).hasFDerivAt.fun_sub
    (hg.differentiable (by simp) x).hasFDerivAt |>.fderiv]
  rfl

lemma D_coord {f : (Fin m → ℝ) → ℝ} (hf : Smooth f) (a : Fin m) (x : Rm m) :
    D a (fun y => f (coord m y)) x = pdv a f (coord m x) := by
  have h := hf.differentiable (by simp) (coord m x)
  rw [pdv_eq_fderiv h, D]
  change fderiv ℝ (f ∘ coord m) x (ev a) = _
  rw [(h.hasFDerivAt.comp x (coord m).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  congr 1

lemma D_coord_symm {f : Rm m → ℝ} (hf : Smooth f) (a : Fin m) (x : Rm m) :
    pdv a (fun y => f ((coord m).symm y)) (coord m x) = D a f x := by
  have H : Smooth (fun y => f ((coord m).symm y)) := hf.comp (coord m).symm.contDiff
  rw [← D_coord H]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

lemma D_C {f : Rm m → ℝ} (hf : Smooth f) (a : Fin m) (x : Rm m) :
    fderiv ℝ (fun y => (f y : ℂ)) x (ev a) = (D a f x : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x (ev a) = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

lemma smooth_C {f : Rm m → ℝ} (hf : Smooth f) : Smooth (fun y => (f y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

def Cut.sch (χ : Cut m) : 𝓢(Rm m, ℂ) :=
  (hasCompactSupport_ofReal_comp χ.compact).toSchwartzMap (smooth_C χ.smooth)

lemma Cut.sch_apply (χ : Cut m) (x : Rm m) : χ.sch x = (χ x : ℂ) := rfl

lemma Cut.dS_apply (χ : Cut m) (a : Fin m) (x : Rm m) :
    dS χ.sch a x = (D a χ x : ℂ) := D_C χ.smooth a x

def Cut.diff (χ : Cut m) (a : Fin m) : Cut m :=
  ⟨D a χ, smooth_D χ.smooth a, support_D χ.compact a⟩

def Cut.mul (χ : Cut m) {g : Rm m → ℝ} (hg : Smooth g) : Cut m :=
  ⟨fun x => χ x * g x, χ.smooth.mul hg, χ.compact.mul_right⟩

abbrev Field (m : ℕ) := (Fin m → ℝ) → Mat m

def Reg (g : Field m) := ∀ a b, Smooth (fun y => g y a b)

lemma Reg.two {g : Field m} (hg : Reg g) : ∀ a b, ContDiff ℝ 2 (fun y => g y a b) :=
  fun a b => (hg a b).of_le (by norm_num)

lemma Reg.pull {g : Field m} (hg : Reg g) (i j : Fin m) :
    Smooth (fun y => g (coord m y) i j) := (hg i j).comp (coord m).contDiff

lemma smooth_pdv {f : (Fin m → ℝ) → ℝ} (hf : Smooth f) (a : Fin m) : Smooth (pdv a f) := by
  rw [show pdv a f = fun y => fderiv ℝ f y (Pi.single a 1) from
    funext fun y => pdv_eq_fderiv (hf.differentiable (by simp) y) a]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma Reg.dg {g : Field m} (hg : Reg g) (a i j : Fin m) :
    Smooth (fun y => dgF g y a i j) := smooth_pdv (hg i j) a

lemma Reg.ddg {g : Field m} (hg : Reg g) (a b i j : Fin m) :
    Smooth (fun y => ddgF g y a b i j) := smooth_pdv (hg.dg b i j) a

lemma Reg.sub {g h : Field m} (hg : Reg g) (hh : Reg h) : Reg (g - h) :=
  fun a b => (hg a b).sub (hh a b)

lemma Reg.dg_sub {g h : Field m} (hg : Reg g) (hh : Reg h) (x : Fin m → ℝ) :
    dgF (g - h) x = dgF g x - dgF h x := by
  ext a i j
  simp only [dgF, Pi.sub_apply, Matrix.of_apply, Matrix.sub_apply]
  rw [pdv_eq_fderiv (((hg i j).sub (hh i j)).differentiable (by simp) x),
    pdv_eq_fderiv ((hg i j).differentiable (by simp) x),
    pdv_eq_fderiv ((hh i j).differentiable (by simp) x),
    (((hg i j).differentiable (by simp) x).hasFDerivAt.fun_sub
      ((hh i j).differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

variable [NeZero m]

abbrev chart (g : Rm m → LorentzMetric m) : Field m := fun y => (g ((coord m).symm y)).mat

lemma chart_pull (g : Rm m → LorentzMetric m) (x : Rm m) : chart g (coord m x) = (g x).mat := by
  simp [chart]

lemma chart_symm (g : Rm m → LorentzMetric m) (x : Fin m → ℝ) : IsSymmM (chart g x) :=
  (g _).symm

lemma chart_det (g : Rm m → LorentzMetric m) (x : Fin m → ℝ) : (chart g x).det ≠ 0 :=
  (g _).det_mat_neg.ne

/-- Vacuum metrics on a chart, with local uniform convergence and an integral derivative bound.
Neither the limiting metric nor the cut-off sequence is assumed to solve the vacuum equation. -/
structure Family (m : ℕ) [NeZero m] where
  dim : 4 ≤ m
  g : Rm m → LorentzMetric m
  G : ℕ → Rm m → LorentzMetric m
  reg : Reg (chart g)
  regG : ∀ k, Reg (chart (G k))
  vacuum : ∀ k x i j, RicF (chart (G k)) x i j = 0
  local_uniform : ∀ i j (K : Set (Rm m)), IsCompact K →
    TendstoUniformlyOn (fun k x => (G k x).mat i j) (fun x => (g x).mat i j) atTop K
  gradient : ∀ K : Set (Rm m), IsCompact K → ∃ M : ℝ, ∀ k,
    (∫ x in K, (1 + arrAbs (dgF (chart (G k) - chart g) (coord m x))) ^ 3) ≤ M

namespace Family

variable (S : Family m)

abbrev H (k : ℕ) : Field m := chart (S.G k) - chart S.g

abbrev X (x : Rm m) : Arr m := dgF (chart S.g) (coord m x)

abbrev Y (k : ℕ) (x : Rm m) : Arr m := dgF (S.H k) (coord m x)

lemma regH (k : ℕ) : Reg (S.H k) := (S.regG k).sub S.reg

lemma H_symm (k : ℕ) (x : Fin m → ℝ) : IsSymmM (S.H k x) := fun i j => by
  simp only [H, Pi.sub_apply, Matrix.sub_apply, chart_symm (S.G k) x i j,
    chart_symm S.g x i j]

lemma Y_symm (k : ℕ) (x : Rm m) (a : Fin m) : IsSymmM (S.Y k x a) :=
  isSymm_dgF (S.H_symm k) _ _

lemma Y_add_X (k : ℕ) (x : Rm m) :
    S.X x + S.Y k x = dgF (chart (S.G k)) (coord m x) := by
  rw [X, Y, H, (S.regG k).dg_sub S.reg, add_sub_cancel]

lemma smooth_X (a i j : Fin m) : Smooth fun x => S.X x a i j :=
  (S.reg.dg a i j).comp (coord m).contDiff

lemma smooth_Y (k : ℕ) (a i j : Fin m) : Smooth fun x => S.Y k x a i j :=
  ((S.regH k).dg a i j).comp (coord m).contDiff

lemma smooth_g (i j : Fin m) : Smooth (fun x => (S.g x).mat i j) := by
  simpa only [chart_pull] using S.reg.pull i j

lemma smooth_G (k : ℕ) (i j : Fin m) : Smooth (fun x => (S.G k x).mat i j) := by
  simpa only [chart_pull] using (S.regG k).pull i j

def comp (χ : Cut m) (k : ℕ) (P : FI m) : Cut m :=
  χ.mul ((S.regH k).pull P.1 P.2)

/-- The actual localized metric difference as a real-valued Schwartz field. -/
def h (χ : Cut m) (k : ℕ) (P : FI m) := (S.comp χ k P).sch

lemma h_apply (χ : Cut m) (k : ℕ) (P : FI m) (x : Rm m) :
    S.h χ k P x = ((χ x * S.H k (coord m x) P.1 P.2 : ℝ) : ℂ) := rfl

lemma h_real (χ : Cut m) (k : ℕ) (P : FI m) (x : Rm m) : (S.h χ k P x).im = 0 := rfl

lemma h_symm (χ : Cut m) (k : ℕ) (i j : Fin m) : S.h χ k (i, j) = S.h χ k (j, i) := by
  ext x
  rw [h_apply, h_apply, S.H_symm k (coord m x) i j]

lemma comp_diff (χ : Cut m) (k : ℕ) (P : FI m) (a : Fin m) (x : Rm m) :
    D a (S.comp χ k P) x =
      D a χ x * S.H k (coord m x) P.1 P.2 + χ x * S.Y k x a P.1 P.2 := by
  change D a (fun y => χ y * S.H k (coord m y) P.1 P.2) x = _
  rw [D_mul χ.smooth ((S.regH k).pull P.1 P.2), D_coord ((S.regH k) P.1 P.2)]
  rfl

lemma h_diff (χ : Cut m) (k : ℕ) (P : FI m) (a : Fin m) (x : Rm m) :
    dS (S.h χ k P) a x =
      ((D a χ x * S.H k (coord m x) P.1 P.2 + χ x * S.Y k x a P.1 P.2 : ℝ) : ℂ) :=
  ((S.comp χ k P).dS_apply _ _).trans (congrArg Complex.ofReal (S.comp_diff χ k P a x))

end Family

end VacuumTransport.Microlocal.VacuumSequence
