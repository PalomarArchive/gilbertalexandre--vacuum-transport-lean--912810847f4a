module

public import VacuumTransport.VacuumSequence.FourierTriple

/-!
# The symbol of the commutator with a smooth coefficient

Skewness moves the probe to the other differentiated input. On the
zero-sum Fourier plane, this gives the exact difference of the two
symbol values. Subtracting the angular derivative gives a quadratic
remainder in the frequency of the coefficient.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

namespace Angular

variable (a : Angular m)

def resid (c v : Cut m) (x : Rm m) :=
  Cut.comm a c v x - ∑ r, D r c x * a.zeroth r v x

lemma resid_cont (c v : Cut m) : Continuous (a.resid c v) :=
  (Cut.continuous_comm a.smooth a.hom c v).sub (continuous_finsetSum _ fun r _ =>
    ((c.diff r).smooth.continuous.mul (a.zeroth_cont r v)))

def errDensity (c u v : Cut m) (p : Rm m × Rm m) :=
  -(triple c u (a.density v) p + triple c v (a.density u) (highSlotEquiv p)) -
    ∑ r, triple (c.diff r) u (a.zerothDensity r v) p

lemma int_flip (c u v : Cut m) :
    Integrable (fun p => triple c v (a.density u) (highSlotEquiv p)) := by
  have h := triple_integrable c v (a.density_int u)
  exact (highSlot_measurePreserving.integrable_comp h.1).2 h

lemma int_err (c u v : Cut m) : Integrable (a.errDensity c u v) :=
  ((triple_integrable c u (a.density_int v)).add (a.int_flip c u v)).neg.sub
    (integrable_finsetSum _ fun r _ =>
      triple_integrable (c.diff r) u (a.zeroth_int r v))

lemma comm_fourier (c u v : Cut m) :
    (∫ x, u x * Cut.comm a c v x) = -((∫ p, triple c u (a.density v) p).re +
      (∫ p, triple c v (a.density u) (highSlotEquiv p)).re) := by
  have he : (fun x => c x * (u x * v.A a x + v x * u.A a x)) =
      fun x => u x * c x * v.A a x + v x * c x * u.A a x := by
    funext x
    ring
  have h := Cut.paired_identity a.smooth a.hom a.odd c u v
  have hp := fun y z : Cut m =>
    show Integrable (fun x => y x * c x * z.A a x) volume from
      (y.mul c.smooth).left (z.smooth_A a).continuous
  rw [he, integral_add (hp u v) (hp v u)] at h
  have hflip := highSlot_measurePreserving.integral_comp' (triple c v (a.density u))
  rw [hflip, ← triple_formula c u (a.density_int v), ← triple_formula c v (a.density_int u)]
  exact neg_eq_iff_eq_neg.mp h.symm


lemma resid_fourier (c u v : Cut m) :
    (∫ x, u x * a.resid c v x) = (∫ p, a.errDensity c u v p).re := by
  have hi : ∀ r, Integrable fun x => u x * (D r c x * a.zeroth r v x) :=
    fun r => u.left ((c.diff r).smooth.continuous.mul (a.zeroth_cont r v))
  have h₁ := triple_integrable c u (a.density_int v)
  have hm : Integrable (fun p => -(triple c u (a.density v) p +
      triple c v (a.density u) (highSlotEquiv p))) := (h₁.add (a.int_flip c u v)).neg
  have h₂ := fun r => triple_integrable (c.diff r) u (a.zeroth_int r v)
  simp only [resid, mul_sub, mul_sum, errDensity]
  rw [integral_sub (u.left (Cut.continuous_comm a.smooth a.hom c v))
      (integrable_finsetSum _ (fun r _ => hi r)),
    integral_sub hm (integrable_finsetSum _ fun r _ => h₂ r),
    integral_neg, integral_add h₁ (a.int_flip c u v), integral_finsetSum _ (fun r _ => hi r),
    integral_finsetSum _ (fun r _ => h₂ r), Complex.sub_re, Complex.neg_re, Complex.add_re,
    Complex.re_sum, a.comm_fourier]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [← triple_formula (c.diff r) u (a.zeroth_int r v)]
  exact integral_congr_ae (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)

def errSymbol (η ξ : Rm m) :=
  a.mult (η + ξ) - a.mult ξ -
    ∑ r, (2 * Real.pi * Complex.I * (η r : ℂ)) * homExt (a.omega r) ξ

lemma errDensity_eq [NeZero m] (c u v : Cut m) (p : Rm m × Rm m) :
    a.errDensity c u v p = a.errSymbol p.1 p.2 * triple c u (fun ξ => 𝓕 v.sch ξ) p := by
  have hd : ∀ r, 𝓕 (c.diff r).sch p.1 =
      (2 * Real.pi * Complex.I * (p.1 r : ℂ)) * 𝓕 c.sch p.1 := by
    intro r
    rw [Cut.diff_sch]
    exact fourier_dS _ _ _
  change -(triple c u (a.density v) p +
    triple c v (a.density u) (p.1,-(p.1+p.2))) - _ = _
  simp only [triple, errSymbol, highSlot_involutive, zerothDensity, density, hd,
    a.mult_odd, sub_mul, sum_mul]
  congr 1
  · ring
  · exact sum_congr rfl fun r _ => by ring


lemma errSymbol_eq (η : Rm m) {ξ : Rm m} (hξ : ξ ≠ 0) :
    a.errSymbol η ξ = (2 * Real.pi * Complex.I) *
      ((a (ξ + η) - a ξ - fderiv ℝ a.fn ξ η : ℝ) : ℂ) := by
  rw [errSymbol, add_comm η ξ, a.mult_eq, a.mult_eq, a.d_coord]
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_sub, mul_sum, a.omega_eq _ hξ, mul_assoc]

lemma errSymbol_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ξ : Rm m, ‖a.errSymbol η ξ‖ * ‖ξ‖ ≤ C * ‖η‖ ^ 2 := by
  obtain ⟨B,hB,h⟩ := a.quadratic
  let K := ‖2 * (Real.pi : ℂ) * Complex.I‖
  have hK : 0 ≤ K := norm_nonneg _
  refine ⟨K * B, mul_nonneg hK hB, fun η ξ => ?_⟩
  by_cases hξ : ξ = 0
  · rw [hξ, norm_zero, mul_zero]
    positivity
  rw [a.errSymbol_eq _ hξ, norm_mul, Complex.norm_real, mul_assoc K B, mul_assoc _ _ ‖ξ‖]
  exact mul_le_mul_of_nonneg_left (h ξ η) hK

end Angular

end VacuumTransport.Microlocal.VacuumSequence
