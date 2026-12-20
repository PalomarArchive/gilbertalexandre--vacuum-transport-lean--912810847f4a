module

public import VacuumTransport.HarmonicAnalysis.M10Vertex
public import VacuumTransport.HarmonicAnalysis.MixedFourier

/-!
# Integrability and rotations for the normalized cubic pairing

The Fourier factors are in `L¹ ∩ L² ∩ L∞`, so every bounded measurable
symbol used in a finite identity gives an integrable density. Completed
operators agree with these integrals on the actual normalized fields.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

/-- The bounded measurable symbols used on normalized Fourier data. -/
def BoundedTri (σ : E → E → ℂ) : Prop := ∃ A, TriSymbol σ A

namespace BoundedTri

variable {σ τ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ}

lemma add (hσ : BoundedTri σ) (hτ : BoundedTri τ) :
    BoundedTri (fun ξ η => σ ξ η + τ ξ η) := by
  obtain ⟨A,ha⟩ := hσ
  obtain ⟨B,hb⟩ := hτ
  exact ⟨A+B,ha.meas.add hb.meas, fun ξ η =>
    (norm_add_le _ _).trans (add_le_add (ha.bound ξ η) (hb.bound ξ η))⟩

lemma mul (hσ : BoundedTri σ) (hτ : BoundedTri τ) :
    BoundedTri (fun ξ η => σ ξ η * τ ξ η) := by
  obtain ⟨A,ha⟩ := hσ
  obtain ⟨B,hb⟩ := hτ
  exact ⟨A*B, ha.mul hb⟩

lemma sum {ι : Type*} {s : Finset ι} {σ : ι → E → E → ℂ}
    (hσ : ∀ i ∈ s, BoundedTri (σ i)) :
    BoundedTri (fun ξ η => ∑ i ∈ s, σ i ξ η) := by
  classical
  choose! A hA using hσ
  refine ⟨∑ i ∈ s, A i, Finset.measurable_sum _ (fun i hi => (hA i hi).meas), ?_⟩
  exact fun ξ η => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => (hA i hi).bound _ _))

lemma factors {a b c : E → ℂ} (ha : SlotSymbol a) (hb : SlotSymbol b) (hc : SlotSymbol c) :
    BoundedTri (triFactors a b c) := by
  obtain ⟨A,hA⟩ := ha.bdd
  obtain ⟨B,hB⟩ := hb.bdd
  obtain ⟨C,hC⟩ := hc.bdd
  exact ⟨_, triFactors_sym ha.meas hb.meas hc.meas hA hB hC⟩

lemma integrable [NeZero m] (hσ : BoundedTri σ) (f g h : S) :
    Integrable (fun p : E × E => σ p.1 p.2 * lamDensity f p.1 * lamDensity g p.2 *
      lamDensity h (third p)) := by
  obtain ⟨A,ha⟩ := hσ
  obtain ⟨B,hb⟩ := (lamDensity_fourierData h).bdd
  have hF := Mixed.integrable_triple (lamDensity_fourierData f).integrable
    (lamDensity_fourierData g).integrable (lamDensity_fourierData h).measurable hb
  have h' := hF.bdd_mul ha.meas.aestronglyMeasurable
    (Eventually.of_forall fun p : E × E => ha.bound p.1 p.2)
  simpa only [third,mul_assoc] using h'

lemma rot (hσ : BoundedTri σ) : BoundedTri (fun ξ η => σ η (third (ξ,η))) := by
  obtain ⟨A,hA⟩ := hσ
  refine ⟨A,⟨?_, fun _ _ => hA.bound _ _⟩⟩
  exact hA.meas.comp (measurable_snd.prodMk third_smooth.continuous.measurable)

lemma rot' (hσ : BoundedTri σ) : BoundedTri (fun ξ η => σ (third (ξ,η)) ξ) := by
  obtain ⟨A,hA⟩ := hσ
  refine ⟨A,⟨?_, fun _ _ => hA.bound _ _⟩⟩
  exact hA.meas.comp (third_smooth.continuous.measurable.prodMk measurable_fst)

end BoundedTri

/-- Rotation on the plane and on the physical input fields. -/
lemma act_rot (σ : E → E → ℂ) (f g h : S) :
    act (fun ξ η => σ η (third (ξ,η))) f g h = act σ g h f := by
  have hp : MeasurePreserving (Prod.swap : E × E → E × E) := Measure.measurePreserving_swap
  unfold act
  conv_rhs =>
    rw [← highSlot_measurePreserving.integral_comp',
      ← hp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change σ p.2 (third p) * lamDensity f p.1 * lamDensity g p.2 * lamDensity h (third p) =
    σ p.2 (third (p.2,p.1)) * lamDensity g p.2 * lamDensity h (third (p.2,p.1)) *
      lamDensity f (third (p.2,third (p.2,p.1)))
  rw [show third (p.2,p.1) = third p by simp [third,add_comm], third_rot]
  ring

lemma act_rot' (σ : E → E → ℂ) (f g h : S) :
    act (fun ξ η => σ (third (ξ,η)) ξ) f g h = act σ h f g := by
  rw [← act_rot σ g h f, ← act_rot _ f g h]
  congr 1
  funext ξ η
  rw [third_rot (ξ,η)]

variable [NeZero m]

lemma act_add {σ τ : E → E → ℂ} (hσ : BoundedTri σ) (hτ : BoundedTri τ) (f g h : S) :
    act (fun ξ η => σ ξ η + τ ξ η) f g h = act σ f g h + act τ f g h := by
  unfold act
  simp only [add_mul]
  exact integral_add (hσ.integrable _ _ _) (hτ.integrable _ _ _)

lemma act_sum {ι : Type*} {s : Finset ι} {σ : ι → E → E → ℂ}
    (hσ : ∀ i ∈ s, BoundedTri (σ i)) (f g h : S) :
    act (fun ξ η => ∑ i ∈ s, σ i ξ η) f g h = ∑ i ∈ s, act (σ i) f g h := by
  unfold act
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ (fun i hi => (hσ i hi).integrable _ _ _)

lemma act_eq {σ : E → E → ℂ} {T : L3Tri m} (hσ : BoundedTri σ) (hT : RealizesTri σ T)
    (f g h : S) :
    act σ f g h = T (LambdaL3 f) (LambdaL3 g) (LambdaL3 h) := by
  obtain ⟨_, h⟩ := hσ
  exact (hT.apply_LambdaL3 h _ _ _).2.symm

lemma comparable_action {σ : E → E → ℂ} {n : ℕ} {A : ℝ}
    (h : ComparableSymbol σ n A) : BoundedTri σ ∧ ∃ T : L3Tri m, RealizesTri σ T := by
  have hm : 1 ≤ m := NeZero.one_le
  obtain ⟨B,hB,hb⟩ := comparable_trilinear hm
  obtain ⟨⟨M,hM⟩, hbound⟩ := hb h
  have hA := h.nonneg hm
  obtain ⟨T,hT,_⟩ := hM.complete (by positivity : 0 ≤ B * (2 * (n : ℝ) + 5) * A) hbound
  exact ⟨⟨_,hM⟩,T,hT⟩

lemma cut_action {σ : E × E → ℂ} (h : PlaneSymbol σ)
    {K : ℤ} (hK : 8 ≤ K) :
    BoundedTri (cut K σ) ∧ ∃ T : L3Tri m, RealizesTri (cut K σ) T := by
  obtain ⟨_,_,ha⟩ := h.comparable hK
  exact comparable_action ha

end FlatCubic

end VacuumTransport
end
