module

public import VacuumTransport.VacuumSequence.AngularTaylor
public import VacuumTransport.VacuumSequence.CubicSkew
public import VacuumTransport.HarmonicAnalysis.TriPermutation

/-!
# Fourier pairing for the real probe and its derivative

The compact coefficient occupies the first frequency slot. This keeps
the Taylor remainder in a fixed pair of integration variables when the
skew operator changes sides.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

def triple (c y : Cut m) (G : Rm m → ℂ) (p : Rm m × Rm m) :=
  𝓕 c.sch p.1 * G p.2 * 𝓕 y.sch (-(p.1 + p.2))

lemma triple_integrable (c y : Cut m) {G : Rm m → ℂ} (hg : Integrable G) :
    Integrable (triple c y G) := by
  have h1 : Integrable (fun p : Rm m × Rm m => 𝓕 c.sch p.1 * G p.2) :=
    Integrable.mul_prod (𝓕 c.sch).integrable hg
  have h2 : Continuous fun p : Rm m × Rm m => 𝓕 y.sch (-(p.1 + p.2)) :=
    (𝓕 y.sch).continuous.comp (continuous_fst.add continuous_snd).neg
  refine h1.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 (𝓕 y.sch)) h2.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  exact (𝓕 y.sch).norm_le_seminorm ℝ _

lemma triple_formula (c y : Cut m) {G : Rm m → ℂ} (hg : Integrable G) :
    (∫ x, y x * c x * (𝓕⁻ G x).re) = (∫ p, triple c y G p).re := by
  have hL : Continuous fun p : Rm m × Rm m => (-innerₗ (Rm m)) p.1 p.2 :=
    (innerSL ℝ).continuous₂.neg
  have hflip : (-innerₗ (Rm m)).flip = -innerₗ (Rm m) := by
    ext x z
    exact congrArg Neg.neg (real_inner_comm x z)
  let u := y.mul c.smooth
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume)
    Real.continuous_fourierChar hL u.sch.integrable hg
  rw [hflip] at h
  change (∫ ξ, 𝓕⁻ (⇑u.sch) ξ * G ξ) = ∫ x, u.sch x * 𝓕⁻ G x at h
  have htri : (∫ p, triple c y G p) = ∫ ξ, 𝓕⁻ (⇑u.sch) ξ * G ξ := by
    refine (integral_prod_symm _ (triple_integrable c y hg)).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change (∫ η, triple c y G (η,ξ)) = 𝓕⁻ (⇑(y.mul c.smooth).sch) ξ * G ξ
    rw [Real.fourierInv_eq_fourier_neg, Cut.mul_sch, fourier_smul2_eq, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [show -ξ - η = -(η + ξ) by abel, triple, SchwartzMap.fourier_coe]
    ring
  have hi : Integrable (fun x => u.sch x * 𝓕⁻ G x) :=
    (u.sch.continuous.mul (continuous_fourierInv_of_integrable hg)).integrable_of_hasCompactSupport
      (hasCompactSupport_ofReal_comp u.compact).mul_right
  rw [htri, h, ← RCLike.re_to_complex, ← integral_re hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [RCLike.re_to_complex, Cut.sch_apply, u, Cut.mul]

namespace Angular

variable (a : Angular m)

/-- Real part of the order-zero operator with symbol `∂ᵣa`. -/
def zeroth (r : Fin m) (v : Cut m) (x : Rm m) :=
  (symbolOp (homExt (a.omega r)) v.sch x).re

def zerothDensity (r : Fin m) (v : Cut m) (ξ : Rm m) :=
  homExt (a.omega r) ξ * 𝓕 v.sch ξ

lemma zeroth_int (r : Fin m) (v : Cut m) :
    Integrable (a.zerothDensity r v) :=
  (bdd_homExt (a.omega_cont r)).integrable_mul (𝓕 v.sch).integrable

lemma zeroth_cont (r : Fin m) (v : Cut m) : Continuous (a.zeroth r v) :=
  Complex.continuous_re.comp (continuous_fourierInv_of_integrable (a.zeroth_int r v))

lemma pair_zeroth (r : Fin m) (u v c : Cut m) :
    (∫ x, u x * c x * a.zeroth r v x) =
      (sf (u.sch.toLp 2) (v.sch.toLp 2) (fun x => (c x : ℂ)) (a.omega r)).re := by
  have hb := bdd_of_compactSupport (continuous_ofReal_comp c.smooth.continuous)
    (hasCompactSupport_ofReal_comp c.compact)
  have hc := continuous_fourierInv_of_integrable (a.zeroth_int r v)
  have hi : Integrable (fun x => u.sch x * c.sch x * 𝓕⁻ (a.zerothDensity r v) x) :=
    ((u.sch.continuous.mul c.sch.continuous).mul hc).integrable_of_hasCompactSupport
      (hasCompactSupport_ofReal_comp u.compact).mul_right.mul_right
  have he : sf (u.sch.toLp 2) (v.sch.toLp 2) (fun x => (c x : ℂ)) (a.omega r) =
      ∫ x, u.sch x * c.sch x * 𝓕⁻ (a.zerothDensity r v) x := by
    rw [sf, inner_mulOp_right hb.memLp]
    refine integral_congr_ae ?_
    filter_upwards [u.sch.coeFn_toLp 2 (volume : Measure (Rm m)),
      fmult_eq_symbolOp (bdd_homExt (a.omega_cont r)) v.sch] with x hu hv
    simp only [hu, hv, Cut.sch_apply, Complex.conj_ofReal]
    change _ = (u x : ℂ) * (c x : ℂ) * symbolOp (homExt (a.omega r)) v.sch x
    ring
  rw [he, ← RCLike.re_to_complex, ← integral_re hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Cut.sch_apply, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, zero_mul, mul_zero, add_zero, sub_zero]
  rfl


lemma mult_eq (ξ : Rm m) : a.mult ξ = (2 * Real.pi * Complex.I) * a ξ := by
  rw [mult, a.hom _ (by positivity : 0 < 2 * Real.pi)]
  push_cast
  ring

lemma mult_odd (ξ : Rm m) : a.mult (-ξ) = -a.mult ξ := by
  rw [a.mult_eq, a.mult_eq, a.odd, Complex.ofReal_neg, mul_neg]

lemma mult_zero : a.mult 0 = 0 := by
  rw [a.mult_eq, ← a.euler 0, map_zero, Complex.ofReal_zero, mul_zero]

lemma mult_coord (ξ : Rm m) :
    a.mult ξ = ∑ r, homExt (a.omega r) ξ * (2 * Real.pi * Complex.I * (ξ r : ℂ)) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, a.mult_zero, homExt_zero, zero_mul, sum_const_zero]
  rw [a.mult_eq, ← a.euler ξ, a.d_coord, Complex.ofReal_sum, mul_sum]
  exact sum_congr rfl fun r _ => by rw [a.omega_eq _ hξ, Complex.ofReal_mul]; ring

lemma div_density [NeZero m] (v : Cut m) :
    a.density v = fun ξ => ∑ r, a.zerothDensity r (v.diff r) ξ := by
  funext ξ
  rw [density, a.mult_coord, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [zerothDensity, Cut.diff_sch]
  change _ = homExt (a.omega r) ξ * 𝓕 (dS v.sch r) ξ
  rw [fourier_dS, mul_assoc _ _ (𝓕 v.sch ξ)]

lemma divergence [NeZero m] (v : Cut m) (x : Rm m) :
    v.A a x = ∑ r, a.zeroth r (v.diff r) x := by
  change (physicalA a v.sch x).re =
    ∑ r, (𝓕⁻ (a.zerothDensity r (v.diff r)) x).re
  rw [a.A_eq, a.div_density,
    fourierInv_finsetSum _ _ (fun r _ => a.zeroth_int r (v.diff r)), Complex.re_sum]

end Angular

end VacuumTransport.Microlocal.VacuumSequence
