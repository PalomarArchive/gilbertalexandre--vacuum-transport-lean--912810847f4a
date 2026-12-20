module

public import VacuumTransport.VacuumSequence.Angular

/-!
# Tests compactly supported over an open spatial set

Tests are unrestricted in angular parity. The bracket is evaluated on the
Hamiltonian vector by the actual Fréchet differential. Its integrability
follows for every locally finite measure on the cosphere bundle.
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

namespace Microlocal
open VacuumSequence


/-- Smooth degree-one test with spatial support compactly contained in
the open set where the transport identity will be tested. -/
structure TransportSymbolOn (U : Set (Rm m)) (a : Rm m × Rm m → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ a {z | z.2 ≠ 0}
  homog : ∀ x ξ (t : ℝ), 0 < t → a (x,t • ξ) = t * a (x,ξ)
  compact_x : ∃ K : Set (Rm m), IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0

namespace TransportSymbolOn

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

lemma mono (ha : TransportSymbolOn U a) {V : Set (Rm m)} (h : U ⊆ V) :
    TransportSymbolOn V a := by
  obtain ⟨K,hK,hU,hzero⟩ := ha.compact_x
  exact ⟨ha.smooth,ha.homog,K,hK,hU.trans h,hzero⟩

lemma compact_radius (ha : TransportSymbolOn U a) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ξ, R < ‖x‖ → a (x,ξ) = 0 := by
  obtain ⟨K,hK,_,hzero⟩ := ha.compact_x
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨max 0 R, le_max_left _ _, fun x ξ hx =>
    hzero x (fun h => hx.not_ge ((hR x h).trans (le_max_right _ _))) ξ⟩

end TransportSymbolOn

variable [NeZero m]

/-- The real Hamiltonian direction in canonical coordinates. -/
def hamiltonDirection (g : Rm m → LorentzMetric m) (z : Xs m) : Rm m × Rm m :=
  (∑ i, ∑ j, (2 * (g z.1).inv i j * (z.2 : Rm m) i) •
    ((EuclideanSpace.single j (1:ℝ), 0) : Rm m × Rm m)) -
  ∑ k, dqMetric_g (g z.1) (metricDeriv g z.1 k) (cv (z.2 : Rm m)) •
    ((0, EuclideanSpace.single k (1:ℝ)) : Rm m × Rm m)

lemma exactBracket_apply (g : Rm m → LorentzMetric m) (a : Rm m × Rm m → ℝ) (z : Xs m) :
    exactBracket g a z = fderiv ℝ a (z.1,(z.2 : Rm m)) (hamiltonDirection g z) := by
  rw [exactBracket,bracketQ,bdot_g,bdotI,hamiltonDirection]
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,symAx,symAξ,cv]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

lemma continuous_hamiltonDirection {g : Rm m → LorentzMetric m}
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) :
    Continuous (hamiltonDirection g) := by
  have hG : Continuous fun z : Xs m => (g z.1).inv := hinv.comp continuous_fst
  have hc := GaugeFreeData.continuous_cv (m := m)
  have h₃ : ∀ k, Continuous fun z : Xs m => metricDeriv g z.1 k := fun k =>
    (continuous_metricDeriv hg k).comp continuous_fst
  unfold hamiltonDirection
  simp only [dqMetric_g,bdot_g,bdotI,contr_g,contrI]
  fun_prop

/-- Spatial translation of the symbol inside the bracket, with the
metric and its derivative still evaluated at the original point. -/
def shiftedBracket (g : Rm m → LorentzMetric m) (a : Rm m × Rm m → ℝ)
    (t : Rm m) (z : Xs m) : ℝ :=
  fderiv ℝ a (z.1-t,(z.2 : Rm m)) (hamiltonDirection g z)

lemma shiftedBracket_zero (g : Rm m → LorentzMetric m) (a : Rm m × Rm m → ℝ) :
    shiftedBracket g a 0 = exactBracket g a := by
  funext z
  rw [shiftedBracket, sub_zero, exactBracket_apply]

namespace TransportSymbolOn

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ} {g : Rm m → LorentzMetric m}

lemma continuous_shifted (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) :
    Continuous (Function.uncurry (shiftedBracket g a)) := by
  have h := ha.smooth.continuousOn_fderiv_of_isOpen isOpen_cot (by simp)
  have hP : Continuous fun p : Rm m × Xs m => (p.2.1 - p.1,(p.2.2 : Rm m)) := by fun_prop
  exact (h.comp_continuous hP (fun p => cotPt_mem p.2)).clm_apply
    ((continuous_hamiltonDirection hinv hg).comp continuous_snd)

lemma continuous_bracket (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) :
    Continuous (exactBracket g a) := by
  rw [← shiftedBracket_zero]
  exact (ha.continuous_shifted hinv hg).comp
    (continuous_const (y := (0 : Rm m)) |>.prodMk continuous_id)

lemma compact_bracket (ha : TransportSymbolOn U a) (g : Rm m → LorentzMetric m) :
    HasCompactSupport (exactBracket g a) := by
  obtain ⟨R,_,hR⟩ := ha.compact_radius
  refine HasCompactSupport.intro
    ((isCompact_closedBall (0 : Rm m) R).prod (isCompact_univ (X := Sph m)))
    (fun z hz => exactBracket_eq_zero hR ?_)
  exact lt_of_not_ge fun h => hz ⟨mem_closedBall_zero_iff.mpr h,mem_univ _⟩

lemma integrable_bracket (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j)
    (μ : Measure (Xs m)) [IsLocallyFiniteMeasure μ] : Integrable (exactBracket g a) μ :=
  (ha.continuous_bracket hinv hg).integrable_of_hasCompactSupport (ha.compact_bracket g)

end TransportSymbolOn

/-- The hypothesis supplied by homogeneous angular tests and compactly
supported spatial tests. -/
def SeparatedTransport (g : Rm m → LorentzMetric m) (μ : Measure (Xs m)) (U : Set (Rm m)) : Prop :=
  ∀ φ : Cut m, tsupport φ.fn ⊆ U → ∀ a : Angular m,
    (∫ z, exactBracket g (fun p => φ p.1 * a p.2) z ∂μ) = 0

end Microlocal

end VacuumTransport
end
