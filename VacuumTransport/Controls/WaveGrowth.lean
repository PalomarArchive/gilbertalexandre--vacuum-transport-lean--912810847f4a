module

public import VacuumTransport.Controls.WavePair

/-!
# The actual forcing has a growing oscillatory component
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

open Principal FlatCubic Microlocal.VacuumSequence
open Control1 (s H e n)
namespace First

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "H₁" => Control1.H
local notation "H₂" => Control1.E

open Mode

def beat (r : ℕ) := low r • light + high r • fast

def L (r : ℕ) := 2 * Real.pi * low r

lemma L_pos (r : ℕ) : 0 < L r := mul_pos (by positivity) (low_pos r)

lemma L_large : Tendsto L atTop atTop :=
  low_large.const_mul_atTop (by positivity)

variable (χ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))

def osc (r : ℕ) (x : V) : ℂ :=
  χ x * (Real.cos (2 * Real.pi * inner ℝ x (beat r)) : ℂ)

lemma osc_eq (r : ℕ) (x : V) :
    osc χ r x = ((ewave (beat r) x + ewave (-beat r) x) / 2) * χ x := by
  rw [osc,exp_wave_neg,exp_wave]
  ring

lemma response_pair (r : ℕ) (x : V) :
    (∑ i, dominant χ i r x) = -(L r:ℂ) / 4 * osc χ r x := by
  have h1 : (Mode.c.tone light fast).p r = beat r := by
    simp [beat,Mode.tone,Mode.l,Mode.h,rapid]
  have h2 : (Mode.nc.tone light fast).p r = -beat r := by
    simp [beat,Mode.tone,Mode.l,Mode.h,rapid,add_comm]
  rw [pair,Carrier.wave_apply,Carrier.wave_apply,h1,h2,osc_eq]
  have hc : (Mode.c.tone light fast).r r = high r := rfl
  have hn : (Mode.nc.tone light fast).r r = high r := rfl
  rw [hc,hn,L]
  push_cast
  have hh : (high r:ℂ) ≠ 0 := by exact_mod_cast (high_pos r).ne'
  field_simp [hh]
  ring

def actual (r : ℕ) := Mixed.forcing (frozen minkowskiMetric) 0 (waves χ r) (1,2)

theorem forcing_expansion :
    Uniform (fun r x => actual χ r x - (-(L r:ℂ) / 4) * osc χ r x) := by
  simp only [← response_pair]
  exact remainder χ

lemma beat_large : Tendsto beat atTop (cocompact V) := by
  exact fast_escape high_large (rapid light fast).along
    (norm_ne_zero_iff.mp (by change ‖fast‖ ≠ 0; rw [norm_fast]; norm_num))

end First

end Beats

end VacuumTransport
