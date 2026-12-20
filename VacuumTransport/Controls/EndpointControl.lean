module

public import VacuumTransport.Controls.EndpointKernelFormula

/-!
# The flat counterexample at the cubic endpoint

A smooth sequence of global Minkowski pullbacks satisfies the critical
vacuum assumptions with zero physical defect. Its low-wave estimate holds
at every finite exponent and fails at infinity, even with uniformly
integrable cubic derivative densities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

open Mixed
local notation "J" => (Fin m × FI m)

variable [NeZero m] {a : Fin m}

/-- The map, its smooth inverse and the exact metric and derivative estimates. -/
structure Pullbacks (a : Fin m) (S : OpenChart m 3) (ε : ℕ → ℝ) (A B C : ℝ) : Prop where
  pos : ∀ k, 0 < ε k
  limit : Tendsto ε atTop (𝓝 0)
  positive : 0 < A ∧ 0 < B ∧ 0 < C
  whole : S.dom = univ
  flat : S.g = fun _ => minkowskiMetric
  off : ∀ k x, 2 < ‖x‖ → S.G k x = minkowskiMetric
  inverse : ∀ k, let θ := shift a (displacement m (ε k))
    ContDiff ℝ ∞ θ ∧ ∃ Ψ : E → E, ContDiff ℝ ∞ Ψ ∧
      Function.LeftInverse Ψ θ ∧ Function.RightInverse Ψ θ
  frame : ∀ k x i j, (S.G k x).frame i j =
    fderiv ℝ (shift a (displacement m (ε k))) x (ev j) i
  curvature : ∀ k x i j b c,
    curvatureTerm (chart (S.G k)) (coord m x) i j b c =
      curvatureTerm (chart (S.G k)) (coord m x) i c j b
  slope : ∀ k x, ‖fderiv ℝ (displacement m (ε k)).fn x‖ ≤ A * ε k
  size : ∀ k x i j, |(S.G k x).mat i j - bmat i j| ≤ B * ε k
  gradient : ∀ k x, (‖x‖ + δ (ε k)) *
    arrAbs (dgF (chart (S.G k)) (coord m x)) ≤ C * ε k
  cubic : ∀ k, (∫⁻ x, ENNReal.ofReal (arrAbs (dgF (chart (S.G k)) (coord m x))) ^
    (3:ℝ)) ≤ ENNReal.ofReal ((C * ε k)^3 * ∫ x : E, major x ^ 3)

/-- The waves and coefficients are the metric entries and the actual coefficient
differences of the critical vacuum system. -/
structure MixedFields (S : OpenChart m 3) (w : ℕ → FI m → 𝓢(E,ℂ))
    (b : ℕ → J → J → 𝓢(E,ℂ)) : Prop where
  wave : ∀ k P x, w k P x = (((S.G k x).mat P.1 P.2 - bmat P.1 P.2 : ℝ) : ℂ)
  coefficient : ∀ k i j x, b k i j x =
    ((symCoefB (S.G k x) i.1 j.1 i.2 j.2 - symCoefB minkowskiMetric i.1 j.1 i.2 j.2 : ℝ) : ℂ)
  system : Nonempty (M9Sequence 3 (Principal.frozen minkowskiMetric) b w)

/-- Exact center asymptotics and comparison with the low-pass supremum. -/
structure RieszGrowth (a : Fin m) (w : ℕ → 𝓢(E,ℂ)) (ε : ℕ → ℝ) (c : ℝ) : Prop where
  positive : 0 < c
  center : ∀ k, ‖symbolOp (rieszSym a) (w k) 0 + Complex.I * (c * ((ε k)^2)⁻¹ : ℝ)‖ ≤
    5 * c * ε k
  convergence : ∀ k, TendstoUniformly (fun j : ℤ => angularLow (rieszSym a) j (w k))
    (symbolOp (rieszSym a) (w k)) atTop
  lower : ∀ k K, ENNReal.ofReal ((c / 2) * ((ε k)^2)⁻¹) ≤
    eLpNorm (lowWave a K (w k)) ⊤ volume
  finite : ∀ k K, eLpNorm (lowWave a K (w k)) ⊤ volume < ⊤
  unbounded : ∀ K : ℕ → ℤ, ¬ ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
    eLpNorm (lowWave a (K k) (w k)) ⊤ volume ≤ L * eLpNorm (⇑(w k)) ⊤ volume

namespace Bounds

variable {B : ℝ}

lemma pullbacks (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    Pullbacks a (h.openSequence ha hm) (scale B) (4*B) (10*B) (budget m B) := by
  have hB := h.pos
  refine ⟨h.scale_pos,scale_limit _,⟨by positivity,by positivity,h.budget_pos⟩,
    rfl,rfl,(h.compactFlat ha hm).off,fun k => ⟨shift_smooth a _,
      (h.scaled_small k).smooth_inverse a⟩,fun _ _ _ _ => rfl,
    fun k => curvature_flat ha (h.scaled_small k),
    fun k => h.grad (h.scale_pos k),
    fun k => h.metric_component (h.scale_pos k) (h.scaled_small k) ha,
    fun k => h.derivative (h.scale_pos k) (h.scaled_small k) ha,
    fun k => h.cubic (h.scale_pos k) (h.scaled_small k) ha hm⟩

lemma mixed (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    MixedFields (h.openSequence ha hm) (h.compactFlat ha hm).wave
      (h.compactFlat ha hm).perturbation :=
  ⟨(h.compactFlat ha hm).wave_apply,(h.compactFlat ha hm).perturbation_apply,
    (h.compactFlat ha hm).M9⟩

lemma growth (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    RieszGrowth a (fun k => (h.compactFlat ha hm).wave k (a,a)) (scale B) (coefficient a) := by
  refine ⟨coefficient_pos a,fun k => ?_,fun _ => low_uniform a _,fun k K => h.M18_lower ha hm K k,
    fun k K => ?_,h.M18_unbounded ha hm⟩
  · rw [h.mixed_wave ha hm]
    exact asymptotic a (h.scale_pos k)
  · rw [lowWave_norm]
    exact low_finite a _

end Bounds

/-- The critical-exponent example, in every dimension at least four and in
every spatial coordinate. The same sequence appears in the equation, the
physical extraction, the finite-exponent estimates and the divergent maximal
function. The gap can even depend on the index of the metric. -/
theorem critical (hm : 4 ≤ m) (ha : a ≠ 0) :
    ∃ (S : OpenChart m 3) (ε : ℕ → ℝ) (w : ℕ → FI m → 𝓢(E,ℂ)) (b : ℕ → J → J → 𝓢(E,ℂ))
      (A B C c : ℝ),
      Pullbacks a S ε A B C ∧ MixedFields S w b ∧
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal
        (arrAbs (dgF (chart (S.G k)) (coord m x))) ^ (3:ℝ)) atTop (𝓝 0) ∧
      UniformIntegrable
        (fun k x => arrAbs (dgF (chart (S.G k)) (coord m x)) ^ 3) 1 volume ∧
      (∀ r μ, S.Physical r μ → μ = 0) ∧
      (∃ r : Selection, S.EinsteinVlasov r 0) ∧
      Tendsto (fun k => eLpNorm (⇑(w k (a,a))) ⊤ volume) atTop (𝓝 0) ∧
      (∀ s : ℝ, 1 < s →
        (∀ K : ℕ → ℤ, Tendsto
          (fun k => ⨆ P, Lp' s (lowWave a (K k) (w k P))) atTop (𝓝 0)) ∧
        (s ≤ 3 → ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k P,
          Lp' s (gradSup (rieszSym a) (w k P)) ≤ L)) ∧
      RieszGrowth a (fun k => w k (a,a)) ε c ∧
      (∀ K : ℕ → ℤ, Tendsto (fun k =>
        eLpNorm (lowWave a (K k) (w k (a,a))) ⊤ volume) atTop (𝓝 ⊤)) ∧
      ¬ ∃ ρ : ℝ → ℝ, IntegrableOn (fun r => ρ r / r) (Ioo (0:ℝ) 1) ∧
        ∀ k (x : E), ‖x‖ < 1 →
          |(S.G k x).mat a a - (S.G k 0).mat a a| ≤ ρ ‖x‖ := by
  obtain ⟨B,h⟩ := bounds_exists m
  exact ⟨h.openSequence ha hm,scale B,(h.compactFlat ha hm).wave,(h.compactFlat ha hm).perturbation,
    4*B,10*B,budget m B,coefficient a,h.pullbacks ha hm,h.mixed ha hm,
    h.derivative_L3 ha hm,h.uniform_integrability ha hm,fun _ _ => h.no_defect ha hm,
    h.transport ha hm,by simp_rw [h.mixed_wave ha hm]; exact h.input_decay ha,
    fun _ hs => finite_M18 _ _ hs,h.growth ha hm,h.M18_divergent ha hm,h.not_dini ha⟩

end VacuumTransport.Endpoint
