module

public import VacuumTransport.Controls.EndpointConnection

/-!
# A dyadic beat in one spatial coordinate

Use cyclic Fourier frequencies `2^j v`, so the angular wavenumber in
the real sine and cosine is `2π 2^j`. The full pullback includes the
quadratic correction and derivatives of the cutoff. The separate leading
term keeps only derivatives landing on the trigonometric phases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


def N (j : ℕ) : ℝ := 2 * Real.pi * (2:ℝ)^j

def A (t : ℝ) : E := t • ev 2

def B : E := ev 1

def C (t : ℝ) : E := A t + B

def phase (j : ℕ) (v x : E) := N j * inner ℝ x v

def polar (v : E) (P : FI 4) :=
  Endpoint.axis 2 P.1 * v P.2 + Endpoint.axis 2 P.2 * v P.1

variable (χ : Cut 4) (t : ℝ) (j : ℕ) (P : FI 4) (x : E)

lemma smooth_phase (v : E) : Smooth (phase j v) :=
  contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)

def sines (t : ℝ) (j : ℕ) (x : E) :=
  Real.sin (phase j (A t) x) + Real.sin (phase j B x) + Real.sin (phase j (C t) x)

lemma smooth_sines : Smooth (sines t j) :=
  ((smooth_phase j _).sin.add (smooth_phase j _).sin).add (smooth_phase j _).sin

def displacement : Cut 4 :=
  ⟨fun x => (N j)⁻¹ ^ 2 * χ x * sines t j x,
   (contDiff_const.mul χ.smooth).mul (smooth_sines t j),
   χ.compact.mul_left.mul_right⟩

lemma displacement_apply :
    displacement χ t j x = (N j)⁻¹ ^ 2 * χ x * (Real.sin (phase j (A t) x) +
      Real.sin (phase j B x) + Real.sin (phase j (C t) x)) := rfl

def linear (u : Cut 4) (P : FI 4) : Cut 4 :=
  ⟨fun x => Endpoint.axis 2 P.1 * D P.2 u x + Endpoint.axis 2 P.2 * D P.1 u x,
    (contDiff_const.mul (smooth_D u.smooth _)).add (contDiff_const.mul (smooth_D u.smooth _)),
    (support_D u.compact _).mul_left.add (support_D u.compact _).mul_left⟩

def quadratic (u : Cut 4) (P : FI 4) : Cut 4 :=
  (u.diff P.1).mul (smooth_D u.smooth P.2)

def difference (u : Cut 4) (P : FI 4) : Cut 4 :=
  ⟨fun x => linear u P x + quadratic u P x,
   (linear u P).smooth.add (quadratic u P).smooth,
   (linear u P).compact.add (quadratic u P).compact⟩

def wave : 𝓢(E, ℂ) := (difference (displacement χ t j) P).sch

lemma wave_apply :
    wave χ t j P x = ((Endpoint.axis 2 P.1 * D P.2 (displacement χ t j) x +
      Endpoint.axis 2 P.2 * D P.1 (displacement χ t j) x +
      D P.1 (displacement χ t j) x * D P.2 (displacement χ t j) x : ℝ) : ℂ) := rfl

def tones (t : ℝ) (j : ℕ) (P : FI 4) (x : E) :=
  polar (A t) P * Real.cos (phase j (A t) x) +
  polar B P * Real.cos (phase j B x) +
  polar (C t) P * Real.cos (phase j (C t) x)

lemma smooth_tones : Smooth (tones t j P) :=
  ((contDiff_const.mul (smooth_phase j _).cos).add
    (contDiff_const.mul (smooth_phase j _).cos)).add
    (contDiff_const.mul (smooth_phase j _).cos)

def main : Cut 4 :=
  ⟨fun x => (N j)⁻¹ * χ x * tones t j P x,
   (contDiff_const.mul χ.smooth).mul (smooth_tones t j P),
   χ.compact.mul_left.mul_right⟩

def lead : 𝓢(E, ℂ) := (main χ t j P).sch

lemma lead_apply :
    lead χ t j P x = (((N j)⁻¹ * χ x *
      (polar (A t) P * Real.cos (phase j (A t) x) + polar B P * Real.cos (phase j B x) +
        polar (C t) P * Real.cos (phase j (C t) x)) : ℝ) : ℂ) := rfl

lemma N_lower : 1 ≤ N j := by
  have h : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) h

lemma N_pos : 0 < N j := zero_lt_one.trans_le (N_lower j)

lemma N_large : Tendsto N atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_mul_atTop
    (by positivity : (0:ℝ) < 2 * Real.pi)

lemma wave_metric (h : Endpoint.Small (displacement χ t j)) :
    wave χ t j P x =
      (((Endpoint.metric 2 (displacement χ t j) h x).mat P.1 P.2 -
        bmat P.1 P.2 : ℝ) : ℂ) := by
  rw [wave_apply,Endpoint.metric_apply (by decide)]
  congr 1
  ring

end VacuumTransport.Beats.Exchange
