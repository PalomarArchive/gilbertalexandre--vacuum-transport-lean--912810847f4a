module

public import VacuumTransport.HarmonicAnalysis.DyadicPackets

/-!
# Relabelling a zero-sum Fourier pairing

Both transpositions act by measure-preserving equivalences on the two
integration variables. No radiality or evenness assumption is required.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- Exchange the two high inputs on the frequency plane. -/
def flipHigh (σ : E → E → ℂ) (ξ η : E) : ℂ := σ ξ (-(ξ+η))

lemma highSlot_involutive (ξ η : E) : -(ξ + -(ξ + η)) = η := by abel

def highSlotEquiv : (E × E) ≃ᵐ (E × E) where
  toFun p := (p.1, -(p.1+p.2))
  invFun p := (p.1, -(p.1+p.2))
  left_inv := fun p => by simp only [highSlot_involutive]
  right_inv := fun p => by simp only [highSlot_involutive]
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd).neg
  measurable_invFun := measurable_fst.prodMk (measurable_fst.add measurable_snd).neg

lemma highSlot_measurePreserving :
    MeasurePreserving (highSlotEquiv (m := m)) :=
  ((MeasurePreserving.id (volume : Measure E)).prod (Measure.measurePreserving_neg volume)).comp
    (measurePreserving_prod_add volume volume)

lemma TriSymbol.flipHigh {σ : E → E → ℂ} {A : ℝ} (hσ : TriSymbol σ A) :
    TriSymbol (flipHigh σ) A where
  meas := hσ.meas.comp highSlotEquiv.measurable
  bound := fun ξ η => hσ.bound ξ (-(ξ+η))

lemma TriSymbol.swap {σ : E → E → ℂ} {A : ℝ} (hσ : TriSymbol σ A) :
    TriSymbol (fun ξ η => σ η ξ) A where
  meas := hσ.meas.comp measurable_swap
  bound := fun ξ η => hσ.bound η ξ

lemma triForm_flipHigh (σ : E → E → ℂ) (f g h : E → ℂ) :
    triForm σ f g h = triForm (flipHigh σ) f h g := by
  rw [triForm_eq, triForm_eq, ← highSlot_measurePreserving.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change σ p.1 (-(p.1+p.2)) * triDens f g h (p.1, -(p.1+p.2)) = _
  simp only [triDens, flipHigh, highSlot_involutive]
  ring

lemma triForm_swap (σ : E → E → ℂ) (f g h : E → ℂ) :
    triForm σ f g h = triForm (fun ξ η => σ η ξ) g f h := by
  have hp : MeasurePreserving (Prod.swap : E × E → E × E) := Measure.measurePreserving_swap
  rw [triForm_eq, triForm_eq, ← hp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [triDens, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  ring

lemma triForm_diff {σ τ : E → E → ℂ} {A B : ℝ} (hσ : TriSymbol σ A) (hτ : TriSymbol τ B)
    (f g h : 𝓢(E, ℂ)) :
    triForm σ f g h - triForm τ f g h = triForm (fun ξ η => σ ξ η - τ ξ η) f g h := by
  rw [triForm_eq, triForm_eq, triForm_eq,
    ← integral_sub (hσ.integrable _ _ _) (hτ.integrable _ _ _)]
  simp only [sub_mul]

end VacuumTransport
end
