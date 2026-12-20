module

public import VacuumTransport.Microlocal.Localization
public import VacuumTransport.CotangentAndMain

/-!
# Theorem 1 from PDE-level microlocal inputs

`HarmonicMicrolocalHypothesis` (in `VacuumTransport.CotangentAndMain`) postulates the measure `μ`
together with its finiteness on compacts, its support on Euclidean unit covectors and on the null
cone `{q_g = 0}`, and the two-variation identity. Here `μ` is **constructed** and those support
properties are **derived**:

* `μ = tr M` is the trace (`traceMeasure`) of the matrix defect measure `M` of the components
  `u_α` of `∂(g_i − g)`, produced by Gérard's theorem (`exists_matrixDefectMeasure`) along a
  subsequence; it is finite (`isFiniteMeasure_traceMeasure`) and carried by unit covectors
  (`ae_euclid_unit`).
* Null-cone support (`HarmonicPDEHypothesis.null_support`) follows from the localization theorem
  `IsDefectMeasure.ae_quad_eq_zero` applied to each diagonal entry, given the characteristic
  compactness `wave_compact`.

`HarmonicPDEHypothesis.toMicrolocal` then produces a `HarmonicMicrolocalHypothesis`, whence
Theorem 1 (`HarmonicPDEHypothesis.transport_equation`, `HarmonicPDEHypothesis.stress_form`).

## Named analytic inputs that are not derived here

* `weaklyNull`: `u_α = ∂(g_i − g)_α ⇀ 0` in `L²` (from `g_i → g` uniformly and the `L^p`,
  `p > 3`, bound on `∂g_i`, by integration by parts against test functions).
* `wave_compact`: `θ q_g(x, D/|D|) u_α → 0` in `L²` for every cutoff `θ` — the microlocal form of
  the `H⁻¹_loc` compactness of `g^{ab} ∂_a ∂_b (g_i − g)` that `Ric(g_i) = 0` in harmonic
  coordinates gives through `g_i^{ab} ∂_a ∂_b g_i = Q(∂g_i, ∂g_i)` with `‖∂g_i‖_{L^p} ≤ C`,
  `p > 3`.
* `transport_input`: the two-variation identity `(M8)` for the **actual** defect measures, i.e.
  that the cubic term of the Einstein expansion tends to `2∫{q_g, a} dμ`. This is the part of
  item 3 (deriving the cubic limit from the quadratic and cubic expansion of `Ric`) that is not
  formalized; unlike `HarmonicMicrolocalHypothesis.two_variations` it is no longer about a
  postulated measure.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-- Coordinates `(x, ω) ↦ (x, ω) ∈ ℝ^m × ℝ^m` of phase space. -/
def toPair (z : Xs m) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (WithLp.ofLp z.1, WithLp.ofLp (z.2 : Rm m))

lemma continuous_toPair : Continuous (toPair (m := m)) :=
  ((PiLp.continuous_ofLp 2 _).comp continuous_fst).prodMk
    ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd))

/-- The **trace measure** `tr M = Σ_α M_{αα}` of a matrix defect measure given by its quadratic
family `ν c = c* M c`, in coordinates. -/
def traceMeasure {N : ℕ} (ν : (Fin N → ℂ) → Measure (Xs m)) :
    Measure ((Fin m → ℝ) × (Fin m → ℝ)) :=
  (∑ α, ν (Pi.single α 1)).map toPair

lemma isFiniteMeasure_traceMeasure {N : ℕ} {ν : (Fin N → ℂ) → Measure (Xs m)}
    (h : ∀ c, IsFiniteMeasure (ν c)) : IsFiniteMeasure (traceMeasure ν) := by
  have : IsFiniteMeasure (∑ α, ν (Pi.single α 1)) := ⟨by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun α _ => measure_lt_top _ _⟩
  exact Measure.isFiniteMeasure_map _ _

lemma ae_traceMeasure {N : ℕ} {ν : (Fin N → ℂ) → Measure (Xs m)}
    {P : (Fin m → ℝ) × (Fin m → ℝ) → Prop} (hP : MeasurableSet {y | P y})
    (h : ∀ α, ∀ᵐ z ∂ν (Pi.single α 1), P (toPair z)) : ∀ᵐ y ∂traceMeasure ν, P y := by
  rw [traceMeasure, ae_map_iff continuous_toPair.measurable.aemeasurable hP, ae_iff,
    FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun α _ => ae_iff.mp (h α)

/-- The trace measure is carried by Euclidean unit covectors. -/
lemma ae_euclid_unit {N : ℕ} (ν : (Fin N → ℂ) → Measure (Xs m)) :
    ∀ᵐ y ∂traceMeasure ν, ∑ a, y.2 a ^ 2 = 1 := by
  refine ae_traceMeasure ((isClosed_eq (continuous_finsetSum _ fun a _ =>
    ((continuous_apply a).comp continuous_snd).pow 2) continuous_const).measurableSet)
    fun α => Eventually.of_forall fun z => ?_
  have hz : ‖(z.2 : Rm m)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.2
  have := EuclideanSpace.norm_eq (z.2 : Rm m)
  rw [hz] at this
  have h2 : ∑ a, ‖(z.2 : Rm m) a‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ a, ‖(z.2 : Rm m) a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := congrArg (· ^ 2) this
    simp only [one_pow, Real.sq_sqrt h0] at this
    exact this.symm
  show ∑ a, (WithLp.ofLp (z.2 : Rm m)) a ^ 2 = 1
  simpa only [Real.norm_eq_abs, sq_abs] using h2

lemma sum_single_smul_eq {N : ℕ} (u : Fin N → L2 m) (α : Fin N) :
    ∑ γ, (Pi.single α 1 : Fin N → ℂ) γ • u γ = u α := by
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

variable [NeZero m]

/-- The inverse metric on `ℝ^m` in Euclidean-space coordinates. -/
def ginvE (g : (Fin m → ℝ) → LorentzMetric m) (a c : Fin m) (x : Rm m) : ℝ :=
  (g (WithLp.ofLp x)).inv a c

/-- **PDE-level inputs of Theorem 1** in one harmonic chart: the smooth limit metric `g`, the
components `u_α ∈ L²(ℝ^m)` of `∂(g_i − g)`, weakly null, annihilated microlocally by the wave
operator of `g` (`wave_compact`), and the two-variation identity for their defect measures
(`transport_input`). See the module docstring for the status of each field. -/
structure HarmonicPDEHypothesis (m : ℕ) [NeZero m] (p q : ℝ) where
  g : (Fin m → ℝ) → LorentzMetric m
  inv_smooth : ContDiff ℝ ∞ fun x => matVec (g x).inv
  N : ℕ
  u : Fin N → ℕ → L2 m
  weaklyNull : ∀ α, WeaklyNull (u α)
  wave_compact : ∀ (α : Fin N) (θ : Rm m → ℂ), Continuous θ → HasCompactSupport θ →
    Tendsto (fun k => quadOp (ginvE g) θ (u α k)) atTop (𝓝 0)
  transport_input : ∀ (φ : ℕ → ℕ) (ν : (Fin N → ℂ) → Measure (Xs m)), StrictMono φ →
    (∀ c : Fin N → ℂ, IsDefectMeasure (fun k => ∑ α, c α • u α (φ k)) (ν c)) →
    ∀ a, IsTransportSymbol a → ∃ (cubic : ℕ → ℝ) (S₁ S₂ : ShrinkingBallData m p q),
      Nonempty (GoodBallExtraction S₁) ∧ Nonempty (GoodBallExtraction S₂) ∧
      Tendsto cubic atTop
        (𝓝 (2 * ∫ z, poissonBracket (qForm fun x => (g x).inv) a z ∂traceMeasure ν)) ∧
      Tendsto (fun i => cubic i - (S₁.Cubic i - S₂.Cubic i)) atTop (𝓝 0)

namespace HarmonicPDEHypothesis

variable {p q : ℝ} (H : HarmonicPDEHypothesis m p q)

lemma continuous_inv (a c : Fin m) : Continuous fun x => (H.g x).inv a c :=
  (continuous_apply c).comp ((continuous_apply a).comp H.inv_smooth.continuous)

lemma continuous_ginvE (a c : Fin m) : Continuous (ginvE H.g a c) :=
  (H.continuous_inv a c).comp (PiLp.continuous_ofLp 2 _)

/-- **Gérard's theorem** for the components of `∂(g_i − g)`. -/
theorem exists_defect : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : (Fin H.N → ℂ) → Measure (Xs m),
    ∀ c : Fin H.N → ℂ, IsDefectMeasure (fun k => ∑ α, c α • H.u α (φ k)) (ν c) := by
  obtain ⟨φ, hφ, ν, hfin, hlim, -⟩ := exists_matrixDefectMeasure H.weaklyNull
  exact ⟨φ, hφ, ν, fun c => ⟨hfin c, hlim c⟩⟩

/-- The extracted subsequence. -/
def φ : ℕ → ℕ := H.exists_defect.choose

lemma strictMono_φ : StrictMono H.φ := H.exists_defect.choose_spec.1

/-- The quadratic family of the matrix defect measure. -/
def ν : (Fin H.N → ℂ) → Measure (Xs m) := H.exists_defect.choose_spec.2.choose

lemma isDefectMeasure_ν (c : Fin H.N → ℂ) :
    IsDefectMeasure (fun k => ∑ α, c α • H.u α (H.φ k)) (H.ν c) :=
  H.exists_defect.choose_spec.2.choose_spec c

/-- The scalar measure `μ = tr M`. -/
def μ : Measure ((Fin m → ℝ) × (Fin m → ℝ)) := traceMeasure H.ν

instance isFiniteMeasure_μ : IsFiniteMeasure H.μ :=
  isFiniteMeasure_traceMeasure fun c => (H.isDefectMeasure_ν c).1

/-- **Null-cone support** of `μ`, derived from the localization theorem. -/
theorem null_support : ∀ᵐ y ∂H.μ, qb_g (H.g y.1) y.2 = 0 := by
  have hcont : Continuous fun y : (Fin m → ℝ) × (Fin m → ℝ) => qb_g (H.g y.1) y.2 := by
    simp only [qb_g, qbI, bdotI]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
      (((H.continuous_inv a c).comp continuous_fst).mul
        ((continuous_apply a).comp continuous_snd)).mul ((continuous_apply c).comp continuous_snd)
  refine ae_traceMeasure (isClosed_eq hcont continuous_const).measurableSet fun α => ?_
  have hv : ∀ k, ∑ γ, (Pi.single α 1 : Fin H.N → ℂ) γ • H.u γ (H.φ k) = H.u α (H.φ k) :=
    fun k => sum_single_smul_eq (fun γ => H.u γ (H.φ k)) α
  have hwn : WeaklyNull fun k => ∑ γ, (Pi.single α 1 : Fin H.N → ℂ) γ • H.u γ (H.φ k) :=
    WeaklyNull.sum_smul (fun γ => (H.weaklyNull γ).comp H.strictMono_φ) _
  have := (H.isDefectMeasure_ν (Pi.single α 1)).ae_quad_eq_zero hwn H.continuous_ginvE
    fun θ hθ hθs => ((H.wave_compact α θ hθ hθs).comp H.strictMono_φ.tendsto_atTop).congr
      fun k => by simp only [Function.comp_apply, hv k]
  filter_upwards [this] with z hz
  exact hz

/-- The `HarmonicMicrolocalHypothesis` with the constructed measure. -/
def toMicrolocal : HarmonicMicrolocalHypothesis m p q where
  g := H.g
  inv_smooth := H.inv_smooth
  μ := H.μ
  finite_compact := fun _ _ => measure_lt_top _ _
  euclid_unit := ae_euclid_unit H.ν
  null_support := H.null_support
  two_variations := H.transport_input H.φ H.ν H.strictMono_φ H.isDefectMeasure_ν

/-- **Theorem 1, transport**: `∫ {q_g, a} dμ = 0` for every transport symbol `a`, with `μ` the
trace of the defect measure of `∂(g_i − g)`. -/
theorem transport_equation {a : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (ha : IsTransportSymbol a) :
    ∫ z, poissonBracket (qForm fun x => (H.g x).inv) a z ∂H.μ = 0 :=
  H.toMicrolocal.transport_equation ha

/-- **Theorem 1, stress**: the null-dust form of the effective stress. -/
theorem stress_form :
    (∀ᵐ z ∂H.μ, (∀ α β, effStress z.2 α β = effStress z.2 β α) ∧
      ∑ α, ∑ β, (H.g z.1).inv α β * effStress z.2 α β = 0 ∧
      ∀ v w, IsFutureCausal (H.g z.1) v → IsFutureCausal (H.g z.1) w →
        0 ≤ ∑ α, ∑ β, effStress z.2 α β * v α * w β) ∧
    ∀ v w : (Fin m → ℝ) → (Fin m → ℝ), (∀ x, IsFutureCausal (H.g x) (v x)) →
      (∀ x, IsFutureCausal (H.g x) (w x)) →
      0 ≤ ∫ z, ∑ α, ∑ β, effStress z.2 α β * v z.1 α * w z.1 β ∂H.μ :=
  H.toMicrolocal.stress_form

end HarmonicPDEHypothesis

end VacuumTransport.Microlocal
