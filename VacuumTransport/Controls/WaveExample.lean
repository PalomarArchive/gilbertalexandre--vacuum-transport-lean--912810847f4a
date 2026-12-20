module

public import VacuumTransport.Controls.WavePolarization
public import VacuumTransport.Controls.WaveTransfer
public import VacuumTransport.HarmonicAnalysis.M15Witness
public import VacuumTransport.Counterexamples

/-!
# Compact three-wave data at two nonparallel Minkowski covectors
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

def light : V := WithLp.toLp 2 e
def fast : V := WithLp.toLp 2 n

lemma norm_light : ‖light‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  simp [light,e,Real.norm_eq_abs,Control1.s_sq]
  norm_num

lemma norm_fast : ‖fast‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  simp [fast,n,Real.norm_eq_abs,Control1.s_sq]
  norm_num

lemma sym_low : IsSymmM H₁ := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma sym_high : IsSymmM H₂ := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

def test : Angular 4 := CollarWitness.coordinateCubic 1

lemma flat_jet : fderiv ℝ test.fn fast = 0 :=
  CollarWitness.coordinateCubic_flat 1
    (norm_ne_zero_iff.mp (by rw [norm_fast]; norm_num)) rfl

lemma flat_jet_neg : fderiv ℝ test.fn (-fast) = 0 :=
  CollarWitness.coordinateCubic_flat 1
    (norm_ne_zero_iff.mp (by rw [norm_neg,norm_fast]; norm_num))
    (by simp [fast,n])

lemma test_value : test light = s ^ 3 := by
  rw [test,CollarWitness.coordinateCubic_apply 1
    (norm_ne_zero_iff.mp (by rw [norm_light]; norm_num)),norm_light,one_pow,div_one]
  rfl

variable (χ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))

def waves := Mode.tensor light fast χ (components H₁) (components H₂)

theorem m12 : M12Sequence minkowskiMetric (waves χ) := by
  refine Mode.tensor_m12 norm_light norm_fast χ _ _ _ (components_symm sym_low)
    (components_symm sym_high) (projection_kernel _ sym_low ?_) (projection_kernel _ sym_high ?_)
  · rw [Pop_g_minkowski]
    exact Control1.Pop_e_H
  · rw [Pop_g_minkowski]
    exact Control1.Pop_n_E

end First

end Beats

end VacuumTransport
