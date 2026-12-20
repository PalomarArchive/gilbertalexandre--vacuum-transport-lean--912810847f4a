module

public import VacuumTransport.Controls.WaveTranslation

/-!
# Off-resonant packet integrals and vanishing symbols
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

variable [NeZero m]

theorem escaping (hσ : BoundedTri σ)
    (hr : Tendsto (fun i => U.p i + V.p i + W.p i) atTop (cocompact E)) :
    Tendsto (fun i => act σ (U.wave χ i) (V.wave χ i) (W.wave χ i)) atTop (𝓝 0) := by
  suffices h : ∀ p, Tendsto (fun i => shiftedProduct U V W χ σ i p) atTop (𝓝 0) by
    simpa using act_limit U V W χ hσ (F := fun _ => 0) h
  intro p
  let z i := third p - (U.p i + V.p i + W.p i)
  have hz : Tendsto z atTop (cocompact E) :=
    (Homeomorph.subLeft (third p)).isClosedEmbedding.tendsto_cocompact.comp hr
  obtain ⟨G,hG,hw⟩ := W.envelope χ
  obtain ⟨M,hM,hu⟩ := U.bdd χ
  obtain ⟨N,hN,hv⟩ := V.bdd χ
  obtain ⟨B,hB⟩ := hσ
  have hb := hB.nonneg
  have hd : Tendsto (fun i => B*M*N*G (z i)) atTop (𝓝 0) := by
    simpa using (hG.decay.comp hz).const_mul (B*M*N)
  refine squeeze_zero_norm (fun i => ?_) hd
  have ht : third (p + (U.p i,V.p i)) = z i + W.p i := by
    simp only [z,third,Prod.fst_add,Prod.snd_add]
    abel
  simp only [shiftedProduct,ht,norm_mul]
  gcongr
  · exact hB.bound _ _
  · exact hu i _
  · exact hv i _
  · exact hw i _

theorem symbol_zero (hσ : BoundedTri σ)
    (hs : ∀ x y, Tendsto (fun i => σ (x + U.p i) (y + V.p i)) atTop (𝓝 0)) :
    Tendsto (fun i => act σ (U.wave χ i) (V.wave χ i) (W.wave χ i)) atTop (𝓝 0) := by
  suffices h : ∀ p, Tendsto (fun i => shiftedProduct U V W χ σ i p) atTop (𝓝 0) by
    simpa using act_limit U V W χ hσ (F := fun _ => 0) h
  intro p
  obtain ⟨M,hM,hu⟩ := U.bdd χ
  obtain ⟨N,hN,hv⟩ := V.bdd χ
  obtain ⟨B,hB,hw⟩ := W.bdd χ
  have hd : Tendsto (fun i => ‖σ (p.1+U.p i) (p.2+V.p i)‖ * M*N*B) atTop (𝓝 0) := by
    simpa using ((((hs p.1 p.2).norm.mul_const M).mul_const N).mul_const B)
  refine squeeze_zero_norm (fun i => ?_) hd
  simp only [shiftedProduct,norm_mul]
  gcongr
  · exact hu i _
  · exact hv i _
  · exact hw i _

end Beats

end VacuumTransport
