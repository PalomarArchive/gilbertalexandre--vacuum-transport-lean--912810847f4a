module

public import VacuumTransport.Controls.WaveProjection
public import VacuumTransport.CoordinateEinsteinM6M8

/-!
# Testing the principal equation and metric variation on actual symmetric tensors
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

open Principal
open scoped Matrix

def components (U : Mat m) (P : FI m) : ℂ := U P.1 P.2

lemma components_symm {U : Mat m} (hu : IsSymmM U) (i j : Fin m) :
    components U (i,j) = components U (j,i) := congrArg Complex.ofReal (hu i j)

variable [NeZero m] (g : LorentzMetric m)

lemma projection_kernel {U : Mat m} (hU : IsSymmM U) {x : E}
    (hp : Pop_g g (toCov x) U = 0) (P : FI m) :
    projection g (components U) P x = 0 := by
  have h := (isBilinArr_Pform g (toCov x)).symForm.expand_right (Eu P) U
  simp only [symForm,symPart_of_isSymm hU] at h
  have h0 : Pform_g g (toCov x) (unit P) U = 0 := by
    rw [Pform_g,PformI_symm g.jb _ g.inv_symM,← Pform_g,
      Pform_g_eq_frob g _ U (unit_symm P),hp]
    simp [frob]
  have hz := h.symm.trans h0
  unfold projection
  rw [← Complex.ofReal_zero,← hz, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun Q _ => by
    rw [Complex.ofReal_mul,mul_comm]
    rfl

lemma vary_components (A : FI m) (x : E) {U : Mat m} (hU : IsSymmM U) :
    (∑ B, ∑ C, components U B * components U C *
      (dMetricP_g g (unit A) (toCov x) (unit B) (unit C) : ℂ)) =
      dMetricP_g g (unit A) (toCov x) U U := by
  have h := (isBilinArr_dMetricP g (unit_symm A) (toCov x)).symForm.expand U U
  rw [symForm_of_isSymm _ hU hU] at h
  rw [h]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,components,symForm]
  rfl

end Beats

end VacuumTransport
