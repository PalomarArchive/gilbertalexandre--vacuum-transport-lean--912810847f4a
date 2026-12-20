module

public import VacuumTransport.HarmonicAnalysis.M10Density
public import VacuumTransport.HarmonicAnalysis.MixedFourier
public import VacuumTransport.HarmonicAnalysis.TriPermutation
public import VacuumTransport.VacuumSequence.Components
public import VacuumTransport.AntipodalAndEL

/-!
# The three placements of the angular operator in the cubic

The Fourier integrals are evaluated before dividing by any frequencies.
In particular this identity uses the real odd multiplier on actual cutoffs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric FourierTransform
open scoped ComplexConjugate SchwartzMap Matrix
namespace VacuumTransport.FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence
variable {m : ℕ}
local notation "E" => Rm m

/-- Oddness makes the imaginary symbol preserve real-valued fields. -/
lemma A_real (a : Angular m) (u : Cut m) (x : E) :
    (u.A a x : ℂ) = 𝓕⁻ (a.density u) x := by
  rw [Cut.A, a.A_eq, ← Complex.conj_eq_iff_re, Real.fourierInv_eq_fourier_neg,
    ← fourier_conj_eq]
  have h : ∀ ξ, conj (a.density u ξ) = a.density u (-ξ) := by
    intro ξ
    simp only [Angular.density, Angular.mult, smul_neg, a.odd, Complex.ofReal_neg,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_neg,
      fourier_conj_antipode u.sch (fun y => by rw [Cut.sch_apply]; rfl)]
  simp_rw [h]
  rw [Real.fourier_eq, Real.fourier_eq]
  conv_lhs => rw [← integral_neg_eq_self]
  simp only [neg_neg, inner_neg_left, inner_neg_right]

def rPlane : (E × E) ≃ᵐ (E × E) := MeasurableEquiv.prodComm.trans highSlotEquiv

lemma rPlane_apply (p : E × E) : rPlane p = (p.2, third p) := by
  change (p.2, -(p.2 + p.1)) = _
  rw [add_comm]
  rfl

lemma rPlane_preserving : MeasurePreserving (rPlane (m := m)) :=
  highSlot_measurePreserving.comp Measure.measurePreserving_swap

def onePos (a : Angular m) (u v w : Cut m) (x : E) :=
  u.A a x * (v x * w x)

def oneFreq (a : Angular m) (u v w : Cut m) (p : E × E) : ℂ :=
  a.density u p.1 * 𝓕 v.sch p.2 * 𝓕 w.sch (third p)

lemma onePos_integrable (a : Angular m) (u v w : Cut m) :
    Integrable (onePos a u v w) :=
  ((u.smooth_A a).continuous.mul (v.smooth.continuous.mul w.smooth.continuous)).integrable_of_hasCompactSupport
    (v.compact.mul_right.mul_left)

lemma oneFreq_integrable (a : Angular m) (u v w : Cut m) :
    Integrable (oneFreq a u v w) := by
  unfold oneFreq
  simpa only [← SchwartzMap.fourier_coe, third] using
    Mixed.integrable_triple_schwartz (a.density_int u) v.sch w.sch

lemma one_integral (a : Angular m) (u v w : Cut m) :
    ((∫ x, onePos a u v w x : ℝ) : ℂ) = ∫ p, oneFreq a u v w p := by
  rw [← integral_complex_ofReal]
  simp only [onePos, Complex.ofReal_mul, A_real, ← Cut.sch_apply]
  simpa only [← SchwartzMap.fourier_coe, oneFreq, third] using
    Mixed.triple_product (a.density_int u) v.sch w.sch

def allPos (a : Angular m) (u v w : Cut m) (x : E) :=
  onePos a u v w x + onePos a v w u x + onePos a w u v x

def allFreq (a : Angular m) (u v w : Cut m) (p : E × E) :=
  oneFreq a u v w p + oneFreq a v w u (rPlane p) + oneFreq a w u v (rPlane (rPlane p))

lemma allPos_integrable (a : Angular m) (u v w : Cut m) : Integrable (allPos a u v w) :=
  ((onePos_integrable a u v w).add (onePos_integrable a v w u)).add (onePos_integrable a w u v)

lemma allFreq_integrable (a : Angular m) (u v w : Cut m) : Integrable (allFreq a u v w) :=
  ((oneFreq_integrable a u v w).add
    (rPlane_preserving.integrable_comp_of_integrable (oneFreq_integrable a v w u))).add
    (rPlane_preserving.integrable_comp_of_integrable
      (rPlane_preserving.integrable_comp_of_integrable (oneFreq_integrable a w u v)))

lemma all_integral (a : Angular m) (u v w : Cut m) :
    ((∫ x, allPos a u v w x : ℝ) : ℂ) = ∫ p, allFreq a u v w p := by
  have i₁ := onePos_integrable a u v w
  have i₂ := onePos_integrable a v w u
  have i₃ := onePos_integrable a w u v
  have j₁ := oneFreq_integrable a u v w
  have j₂ := rPlane_preserving.integrable_comp_of_integrable (oneFreq_integrable a v w u)
  have j₃ := rPlane_preserving.integrable_comp_of_integrable
    (rPlane_preserving.integrable_comp_of_integrable (oneFreq_integrable a w u v))
  unfold allPos allFreq
  rw [integral_add, integral_add i₁ i₂]
  · rw [integral_add, integral_add]
    · simp only [Complex.ofReal_add, one_integral]
      rw [rPlane_preserving.integral_comp' (oneFreq a v w u),
        rPlane_preserving.integral_comp' (fun p => oneFreq a w u v (rPlane p)),
        rPlane_preserving.integral_comp']
    · exact j₁
    · exact j₂
    · exact j₁.add j₂
    · exact j₃
  · exact i₁.add i₂
  · exact i₃


def undivided (a : Angular m) (u v w : Cut m) (p : E × E) :=
  -(Complex.I * (2 * Real.pi : ℂ)^3) *
    ((a p.1 + a p.2 + a (third p) : ℝ) : ℂ) *
    𝓕 u.sch p.1 * 𝓕 v.sch p.2 * 𝓕 w.sch (third p)

variable [NeZero m]

lemma diff_freq (u : Cut m) (r : Fin m) (ξ : E) :
    𝓕 (u.diff r).sch ξ = (2 * Real.pi * Complex.I) * (ξ r : ℂ) * 𝓕 u.sch ξ := by
  have he : (u.diff r).sch = dS u.sch r := by
    ext y; rw [Cut.dS_apply]; rfl
  rw [he, fourier_dS]

set_option maxHeartbeats 800000 in
lemma allFreq_eq (a : Angular m) (u v w : Cut m) (r s : Fin m) (p : E × E) :
    allFreq a u (v.diff r) (w.diff s) p =
      undivided a u v w p * (p.2 r : ℂ) * (third p s : ℂ) := by
  have hc : third (p.2, third p) = p.1 := by
    change -(p.2 + -(p.1 + p.2)) = p.1
    abel
  have hd : third (third p, p.1) = p.2 := by
    change -(-(p.1 + p.2) + p.1) = p.2
    abel
  simp only [allFreq, oneFreq, rPlane_apply, hc, hd, undivided, Angular.density, Angular.mult,
    a.hom _ (by positivity : 0 < 2 * Real.pi), diff_freq, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_ofNat]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, sq, Complex.I_mul_I, neg_one_mul]]
  ring

end VacuumTransport.FlatCubic
end
