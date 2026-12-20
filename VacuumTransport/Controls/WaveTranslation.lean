module

public import VacuumTransport.Controls.WaveEnvelope
public import VacuumTransport.HarmonicAnalysis.M10Action

/-!
# Translation and domination on the trilinear frequency plane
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

open FlatCubic

variable (U V W : Carrier m) (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
  {σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ}


def shiftedProduct (σ : E → E → ℂ) (i : ℕ) (p : E × E) :=
  σ (p.1+U.p i) (p.2+V.p i) * lamDensity (U.wave χ i) (p.1+U.p i) *
    lamDensity (V.wave χ i) (p.2+V.p i) *
    lamDensity (W.wave χ i) (third (p + (U.p i,V.p i)))

local instance prodRight : (volume : Measure (E × E)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem act_translate (σ : E → E → ℂ) (i : ℕ) :
    act σ (U.wave χ i) (V.wave χ i) (W.wave χ i) =
      ∫ p, shiftedProduct U V W χ σ i p :=
  (integral_add_right_eq_self (μ := (volume : Measure (E × E)))
    (fun p => σ p.1 p.2 * lamDensity (U.wave χ i) p.1 * lamDensity (V.wave χ i) p.2 *
      lamDensity (W.wave χ i) (third p)) (U.p i,V.p i)).symm

lemma Carrier.bdd (T : Carrier m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, ‖lamDensity (T.wave χ i) x‖ ≤ M := by
  obtain ⟨G,h,hG⟩ := T.envelope χ
  obtain ⟨M,hM⟩ := h.bdd
  refine ⟨M,(h.nonneg 0).trans (hM 0),fun i x => ?_⟩
  simpa using (hG i (x-T.p i)).trans (hM _)

variable [NeZero m]

theorem act_limit (hσ : BoundedTri σ) {F : E × E → ℂ}
    (hp : ∀ p, Tendsto (fun i => shiftedProduct U V W χ σ i p) atTop (𝓝 (F p))) :
    Tendsto (fun i => act σ (U.wave χ i) (V.wave χ i) (W.wave χ i)) atTop
      (𝓝 (∫ p, F p)) := by
  simp_rw [act_translate]
  obtain ⟨P,hP,hu⟩ := U.envelope χ
  obtain ⟨Q,hQ,hv⟩ := V.envelope χ
  obtain ⟨M,hM,hw⟩ := W.bdd χ
  obtain ⟨B,hB⟩ := hσ
  have hb := hB.nonneg
  let G := fun p : E × E => B * P p.1 * Q p.2 * M
  have hi : Integrable G := by
    rw [Measure.volume_eq_prod]
    exact ((hP.integrable.const_mul B).mul_prod hQ.integrable).mul_const M
  refine tendsto_integral_of_dominated_convergence G (fun i => ?_) hi
    (fun i => ae_of_all _ fun p => ?_) (ae_of_all _ hp)
  · exact ((BoundedTri.integrable ⟨B,hB⟩ (U.wave χ i) (V.wave χ i)
      (W.wave χ i)).aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_right volume (U.p i,V.p i)))
  · have h₁ := hP.nonneg p.1
    have h₂ := hQ.nonneg p.2
    simp only [shiftedProduct,G,norm_mul]
    gcongr
    · exact hB.bound _ _
    · exact hu i _
    · exact hv i _
    · exact hw i _

end Beats

end VacuumTransport
