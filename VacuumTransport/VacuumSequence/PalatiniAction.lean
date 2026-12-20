module

public import VacuumTransport.VacuumSequence.IntegratedAction

/-!
# Einstein–Hilbert interpretation of the compact variation

The jet along the varied field is its actual coordinate jet. The
difference of the Palatini currents has compact support, so the
integrated divergence term vanishes. This identifies the integrated
variation with the derivative of the scalar-curvature action change.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable {f : Field m}

lemma smooth_current (hf : Reg f) (hn : ∀ y, (f y).det ≠ 0) (a : Fin m) :
    Smooth fun y => jWF f y a := by
  have hG : ∀ i j, Smooth fun y => GF f y i j := smooth_inv_elem hf hn
  have hC : ∀ c i d, Smooth fun y => ChrA (GF f y) (dgF f y) c i d := by
    intro c i d
    exact ContDiff.sum fun e _ => ((hG c e).mul
      (((hf.dg i e d).add (hf.dg d e i)).sub (hf.dg e i d))).div_const 2
  exact (smooth_density hf hn).mul
    ((ContDiff.sum fun b _ => ContDiff.sum fun c _ => (hG b c).mul (hC a b c)).sub
      (ContDiff.sum fun b _ => (hG a b).mul (ContDiff.sum fun c _ => hC c b c)))

lemma Cut.integral_derivative (u : Cut m) (a : Fin m) :
    (∫ x, D a u x) = 0 := by
  have h := u.ibp (contDiff_const (c := (1 : ℝ))) a
  simpa [D] using h.symm

variable [NeZero m]

def variedChart (g : Rm m → LorentzMetric m) (w : FI m → Cut m) (t : ℝ) : Field m :=
  fun y => chart g y + t • wAt w ((coord m).symm y)

def scalarChangeDensity (g : Rm m → LorentzMetric m) (w : FI m → Cut m) (t : ℝ)
    (x : Rm m) :=
  scalDensF (variedChart g w t) (coord m x) - scalDensF (chart g) (coord m x)

def scalarChange (g : Rm m → LorentzMetric m) (w : FI m → Cut m) (t : ℝ) :=
  ∫ x, scalarChangeDensity g w t x

variable {g : Rm m → LorentzMetric m} (hg : Reg (chart g)) (w : FI m → Cut m)

lemma variedChart_sym {w : FI m → Cut m} (hw : SymTest w) (t : ℝ) (y : Fin m → ℝ) :
    IsSymmM (variedChart g w t y) := by
  intro i j
  simp only [variedChart, chart, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    (g _).symm i j, hw.value _ i j]

lemma variedChart_val (t : ℝ) (x : Rm m) :
    variedChart g w t (coord m x) = Jet.val (varied g w t x) := by
  simp only [variedChart, chart_pull, ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma variedChart_nonzero {t : ℝ} (hn : ∀ x, Jet.valid (varied g w t x)) (y : Fin m → ℝ) :
    (variedChart g w t y).det ≠ 0 := by
  obtain ⟨x,rfl⟩ := (coord m).surjective y
  rw [variedChart_val]
  exact hn x

include hg

lemma variedChart_reg (t : ℝ) : Reg (variedChart g w t) := by
  intro i j
  exact (hg i j).add (contDiff_const.mul ((smooth_value w i j).comp (coord m).symm.contDiff))

lemma variedChart_grad (t : ℝ) (x : Rm m) :
    dgF (variedChart g w t) (coord m x) = Jet.grad (varied g w t x) := by
  funext a i j
  have hs : Smooth fun z => (g z).mat i j := by simpa only [chart_pull] using hg.pull i j
  change pdv a (fun y => (g ((coord m).symm y)).mat i j +
      t * wAt w ((coord m).symm y) i j) (coord m x) =
    pdv a (fun y => (g ((coord m).symm y)).mat i j) (coord m x) + t * D a (w (i,j)) x
  rw [D_coord_symm (hs.add (contDiff_const.mul (smooth_value w i j))), D_coord_symm hs,
    D_add hs (contDiff_const.mul (smooth_value w i j)), D_const_mul (smooth_value w i j)]
  rfl


def currentDelta {t : ℝ} (hn : ∀ x, Jet.valid (varied g w t x)) (a : Fin m) : Cut m :=
  let h₁ := smooth_current (variedChart_reg hg w t) (variedChart_nonzero w hn) a
  let h₂ := smooth_current hg (chart_det g) a
  ⟨fun x => jWF (variedChart g w t) (coord m x) a - jWF (chart g) (coord m x) a,
    (h₁.sub h₂).comp (coord m).contDiff,
    HasCompactSupport.intro (isCompact_iUnion fun P => (w P).compact) fun x hx => by
      have he : varied g w t x = baseJet g x := by
        rw [varied, testJet_zero w hx, smul_zero, add_zero]
      simp only [jWF, jF, GF, variedChart_val, variedChart_grad hg w t, he,
        baseJet, Jet.val_pack, Jet.grad_pack, chart_pull, sub_self]⟩

lemma currentDelta_div {t : ℝ} (hn : ∀ x, Jet.valid (varied g w t x)) (x : Rm m) :
    divF (variedChart g w t) (coord m x) - divF (chart g) (coord m x) =
      ∑ a, D a (currentDelta hg w hn a) x := by
  rw [divF, divF, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h₁ := smooth_current (variedChart_reg hg w t) (variedChart_nonzero w hn) a
  have h₂ := smooth_current hg (chart_det g) a
  change _ = D a (fun x => jWF (variedChart g w t) (coord m x) a -
    jWF (chart g) (coord m x) a) x
  rw [← D_coord h₁, ← D_coord h₂]
  exact (D_sub (h₁.comp (coord m).contDiff) (h₂.comp (coord m).contDiff) a x).symm

lemma palatini_delta {w : FI m → Cut m} (hw : SymTest w)
    {t : ℝ} (hn : ∀ x, Jet.valid (varied g w t x)) (x : Rm m) :
    scalarChangeDensity g w t x =
      (Jet.energy (varied g w t x) - Jet.energy (baseJet g x)) +
        ∑ a, D a (currentDelta hg w hn a) x := by
  rw [scalarChangeDensity, einsteinHilbert_palatini (variedChart g w t) (variedChart_reg hg w t).two
    (variedChart_sym hw t) (variedChart_nonzero w hn _),
    einsteinHilbert_palatini (chart g) hg.two (fun _ => (g _).symm) (chart_det g _),
    ← currentDelta_div hg w hn]
  simp only [GF, jF, variedChart_val, variedChart_grad hg w t, Qdens_eq_half_Cform,
    Jet.energy, baseJet, Jet.val_pack, Jet.grad_pack, chart_pull]
  ring


lemma palatini_integral {w : FI m → Cut m} (hw : SymTest w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (scalarChangeDensity g w t) ∧
      scalarChange g w t = actionChange g w t := by
  obtain ⟨δ,hδ,hd⟩ := varied_valid hg w
  filter_upwards [closedBall_mem_nhds _ hδ, (first_change_deriv hg w).1] with t ht hi
  have hn := hd t ht
  have hD : ∀ a, Integrable (fun x => D a (currentDelta hg w hn a) x) := fun a =>
    ((currentDelta hg w hn a).diff a).smooth.continuous.integrable_of_hasCompactSupport
      ((currentDelta hg w hn a).diff a).compact
  have hu := integrable_finsetSum univ (fun a _ => hD a)
  unfold scalarChange
  rw [show scalarChangeDensity g w t = _ from funext (palatini_delta hg hw hn)]
  refine ⟨hi.add hu, ?_⟩
  rw [integral_add hi hu, integral_finsetSum univ (fun a _ => hD a)]
  simp only [Cut.integral_derivative, sum_const_zero, add_zero, actionChange]

theorem scalarChange_deriv {w : FI m → Cut m} (hw : SymTest w) :
    HasDerivAt (scalarChange g w) (∫ x, firstDensity g w x) 0 :=
  (first_change_deriv hg w).2.2.congr_of_eventuallyEq
    ((palatini_integral hg hw).mono fun _ h => h.2)

omit hg in
theorem Family.scalarChange_vacuum (S : Family m) (k : ℕ)
    {w : FI m → Cut m} (hw : SymTest w) :
    HasDerivAt (scalarChange (S.G k) w) 0 0 := by
  have h := scalarChange_deriv (S.regG k) hw
  rwa [S.vacuum_test k hw] at h

end VacuumTransport.Microlocal.VacuumSequence
