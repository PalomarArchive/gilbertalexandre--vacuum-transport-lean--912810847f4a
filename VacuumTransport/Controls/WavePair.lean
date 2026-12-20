module

public import VacuumTransport.Controls.WaveBeatForce

/-!
# Isolation of the shifted forcing pair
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

def intensity (i : Mode) (r : ℕ) :=
  (i.h:ℂ) * high r * ((i.l:ℂ) * low r) / 8

lemma mode_projection (i : Mode) (r : ℕ) :
    projection minkowskiMetric (Mode.pol (components H₁) (components H₂) i)
      (1,2) ((i.tone light fast).p r) = intensity i r := by
  rw [Mode.frequency,waveNumber,smul_smul,smul_smul]
  by_cases hi : i.h = 0
  · simp only [hi,Int.cast_zero,mul_zero,zero_smul,add_zero,intensity,zero_mul,zero_div]
    have hh := pure_slow (low r * (i.l:ℝ))
    convert congrArg (fun z : ℂ => (i.l:ℂ) * z / (2*Complex.I)) hh using 1
    · simp only [projection,Mode.pol,Mode.component,hi,ite_true, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun Q _ => by ring
    · simp
  have hh := shifted (high r * (i.h:ℝ)) (low r * (i.l:ℝ))
  convert congrArg (fun z : ℂ => z/2) hh using 1
  · simp only [projection,Mode.pol,Mode.component,hi,ite_false,Finset.sum_div]
    exact Finset.sum_congr rfl fun Q _ => by ring
  unfold intensity
  push_cast
  ring

variable (χ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))

def dominant (i : Mode) (r : ℕ) (x : V) :=
  mainTerm minkowskiMetric (1,2) (i.tone light fast) χ
    (Mode.pol (components H₁) (components H₂) i) r x

lemma pair (r : ℕ) (x : V) : (∑ i, dominant χ i r x) =
    -(2 * Real.pi:ℂ)^2 * (((high r:ℂ) * low r) / 8) *
      ((Mode.c.tone light fast).wave χ r x + (Mode.nc.tone light fast).wave χ r x) := by
  rw [Mode.sum_modes]
  simp only [dominant,mainTerm,mode_projection,intensity,Mode.l,Mode.h,Int.cast_neg,Int.cast_one,
    Int.cast_zero]
  ring

lemma remainder : Uniform (fun r x => Mixed.forcing (frozen minkowskiMetric) 0 (waves χ r) (1,2) x -
      ∑ i, dominant χ i r x) :=
  sum_remainder minkowskiMetric (1,2) χ (fun i : Mode => i.tone light fast)
    (Mode.pol (components H₁) (components H₂))

end First

end Beats

end VacuumTransport
