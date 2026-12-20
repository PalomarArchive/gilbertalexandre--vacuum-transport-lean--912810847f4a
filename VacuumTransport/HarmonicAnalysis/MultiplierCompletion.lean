module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Fourier multipliers on the completed Lebesgue spaces

Extend the Fourier formula on Schwartz functions along their dense inclusion in `Lᵖ`.
The construction checks integrability of the inverse transform and the norm bound
before taking the extension. In particular, angular multipliers here can have a
singularity at zero, and the input may be an arbitrary `L³` class.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" p:max => Lp ℂ p (volume : Measure E)

/-- The completed multiplier agrees with the literal Fourier formula on the dense class,
where the integrand is absolutely integrable. -/
def RealizesMultiplier {p : ℝ≥0∞} [Fact (1 ≤ p)] (σ : E → ℂ) (T : L p →L[ℂ] L p) : Prop :=
  ∀ f : 𝓢(E, ℂ), Integrable (fun ξ => σ ξ * 𝓕 (⇑f) ξ) ∧
    ⇑(T (f.toLp p volume)) =ᵐ[volume] symbolOp σ f

theorem dense_schwartz_complex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (fun f : 𝓢(E, ℂ) => f.toLp p volume) :=
  SchwartzMap.denseRange_toLpCLM (μ := volume) (F := ℂ) hp

private lemma char_integrable (x : E) {g : E → ℂ} (h : Integrable g) :
    Integrable (fun ξ => Real.fourierChar ⟪ξ, x⟫ • g ξ) := by
  have h' := h.bdd_mul (c := 1) (f := fun ξ => ((Real.fourierChar ⟪ξ, x⟫ : Circle) : ℂ))
    (by fun_prop) (Eventually.of_forall fun ξ => by simp)
  simpa only [Circle.smul_def, smul_eq_mul] using h'

private theorem symbolOp_add_schwartz {σ : E → ℂ}
    (hi : ∀ f : 𝓢(E, ℂ), Integrable (fun ξ => σ ξ * 𝓕 (⇑f) ξ)) (f g : 𝓢(E, ℂ)) :
    symbolOp σ (f + g : 𝓢(E, ℂ)) = symbolOp σ f + symbolOp σ g := by
  funext x
  have hadd (ξ : E) : 𝓕 (⇑(f + g)) ξ = 𝓕 (⇑f) ξ + 𝓕 (⇑g) ξ := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_add]; rfl
  simp only [symbolOp, Pi.add_apply, Real.fourierInv_eq, hadd, mul_add, smul_add]
  exact integral_add (char_integrable x (hi f)) (char_integrable x (hi g))

private theorem symbolOp_smul_schwartz (σ : E → ℂ) (c : ℂ) (f : 𝓢(E, ℂ)) :
    symbolOp σ (c • f : 𝓢(E, ℂ)) = c • symbolOp σ f := by
  funext x
  have hsmul (ξ : E) : 𝓕 (⇑(c • f)) ξ = c * 𝓕 (⇑f) ξ := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_smul]; rfl
  simp only [symbolOp, Pi.smul_apply, Real.fourierInv_eq, hsmul, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- Extension along Schwartz inclusion. The interpolation and the norm bound are
required only on Schwartz functions. The two hypotheses also rule out totalized
inverse transforms and infinite norm inputs. -/
theorem exists_multiplier_completion {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {σ : E → ℂ} (hi : ∀ f : 𝓢(E, ℂ), Integrable (fun ξ => σ ξ * 𝓕 (⇑f) ξ))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : 𝓢(E, ℂ),
      eLpNorm (symbolOp σ f) p volume ≤ ENNReal.ofReal C * eLpNorm (⇑f) p volume) :
    ∃ T : L p →L[ℂ] L p, RealizesMultiplier σ T ∧ ‖T‖ ≤ C := by
  have hmem : ∀ f : 𝓢(E, ℂ), MemLp (symbolOp σ f) p volume := fun f =>
    (hbound f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)
  let e : 𝓢(E, ℂ) →ₗ[ℂ] L p := (SchwartzMap.toLpCLM ℂ ℂ p volume).toLinearMap
  let A : 𝓢(E, ℂ) →ₗ[ℂ] L p :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (symbolOp_add_schwartz hi f g)))
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (symbolOp_smul_schwartz σ c f))) }
  have hd : DenseRange e := dense_schwartz_complex hp
  have hA : ∀ f, ‖A f‖ ≤ C * ‖e f‖ := fun f => by
    change ‖(hmem f).toLp _‖ ≤ C * ‖f.toLp p volume‖
    rw [Lp.norm_toLp, SchwartzMap.norm_toLp]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (f.memLp p volume).eLpNorm_ne_top) (hbound f)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
  refine ⟨A.extendOfNorm e, ?_, LinearMap.opNorm_extendOfNorm_le hd hC hA⟩
  intro f
  refine ⟨hi f, ?_⟩
  change ⇑(A.extendOfNorm e (e f)) =ᵐ[volume] _
  rw [LinearMap.extendOfNorm_eq hd ⟨C, hA⟩ f]
  exact (hmem f).coeFn_toLp

namespace RealizesMultiplier

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma memLp {σ : E → ℂ} {T : L p →L[ℂ] L p}
    (hT : RealizesMultiplier σ T) (f : 𝓢(E, ℂ)) :
    MemLp (symbolOp σ f) p volume :=
  (Lp.memLp _).ae_eq (hT f).2

lemma norm_apply {σ : E → ℂ} {T : L p →L[ℂ] L p}
    (hT : RealizesMultiplier σ T) (f : 𝓢(E, ℂ)) :
    ‖T (f.toLp p volume)‖ = (eLpNorm (symbolOp σ f) p volume).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (hT f).2]

/-- A bounded multiplier is determined by its action on the dense class. -/
theorem unique (hp : p ≠ ⊤) {σ : E → ℂ} {T : L p →L[ℂ] L p}
    (hT : RealizesMultiplier σ T) {S : L p →L[ℂ] L p}
    (hS : RealizesMultiplier σ S) : T = S := by
  apply DFunLike.coe_injective
  exact (dense_schwartz_complex hp).equalizer T.continuous S.continuous
    (funext fun f => Lp.ext ((hT f).2.trans (hS f).2.symm))

/-- If the symbols form a partition off zero then the corresponding completed
multipliers sum to the identity. The exclusion of the singleton uses `1 ≤ m`. -/
theorem sum_eq_id (hm : 1 ≤ m) (hp : p ≠ ⊤) {ι : Type*} {s : Finset ι}
    {σ : ι → E → ℂ} {T : ι → L p →L[ℂ] L p}
    (hs : ∀ i ∈ s, RealizesMultiplier (σ i) (T i))
    (hpart : ∀ ξ : E, ξ ≠ 0 → ∑ i ∈ s, σ i ξ = 1) (f : L p) :
    ∑ i ∈ s, T i f = f := by
  have : NeZero m := NeZero.of_pos hm
  have hsum (g : 𝓢(E, ℂ)) (x : E) : ∑ i ∈ s, symbolOp (σ i) g x = g x := by
    have h1 := congrFun (symbolOp_one_schwartz g) x
    refine Eq.trans ?_ h1
    simp only [symbolOp]
    rw [← fourierInv_finsetSum s (fun i ξ => σ i ξ * 𝓕 (⇑g) ξ)
      (fun i hi => (hs i hi g).1) x, Real.fourierInv_eq, Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    rw [← Finset.sum_mul, hpart ξ hξ]
  have hclosed : IsClosed {f : L p | ∑ i ∈ s, T i f = f} :=
    isClosed_eq (by fun_prop) continuous_id
  refine (dense_schwartz_complex hp).induction ?_ hclosed f
  rintro _ ⟨g, rfl⟩
  apply Lp.ext
  have hall : ∀ᵐ x ∂volume, ∀ i ∈ s, (T i (g.toLp p volume)) x = symbolOp (σ i) g x :=
    (eventually_all_finset s).2 fun i hi => (hs i hi g).2
  filter_upwards [Lp.coeFn_finsetSum s (fun i => T i (g.toLp p volume)), hall,
    g.coeFn_toLp p volume] with x hx hx' hg
  rw [hx, Finset.sum_apply, hg, Finset.sum_congr rfl hx', hsum]

end RealizesMultiplier

/-- Lemma 18 as an actual bounded homogeneous operator, with no Schwartz
hypothesis on the input to its extension. -/
theorem exists_cap_multiplier (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {ν : E} (hν : ‖ν‖ = 1) {ρ : E → ℂ} {B : ℝ} (hB : 0 < B) (hρ : CapProfile ρ B)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ T : L (ENNReal.ofReal p) →L[ℂ] L (ENNReal.ofReal p),
      RealizesMultiplier (capSym δ ν ρ) T ∧ ‖T‖ ≤ lemma18Const hm p * B := by
  have hC : 0 < lemma18Const hm p * B :=
    mul_pos (mul_pos (mikhlinConst_pos hp) (capMikhlin_pos hm)) hB
  exact exists_multiplier_completion ENNReal.ofReal_ne_top
    (integrable_mul_fourier_schwartz
      (measurable_capSym δ ν hρ.smooth.continuous).aestronglyMeasurable (norm_capSym_le hρ))
    hC.le (lemma18_uniform_cap_multiplier hm hδ hν hB hρ hp)

scoped instance fact_one_le_three_ennreal : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem exists_cap_multiplier_three (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {ν : E} (hν : ‖ν‖ = 1) {ρ : E → ℂ} {B : ℝ} (hB : 0 < B) (hρ : CapProfile ρ B) :
    ∃ T : L 3 →L[ℂ] L 3, RealizesMultiplier (capSym δ ν ρ) T ∧ ‖T‖ ≤ lemma18Const hm 3 * B := by
  have hC : 0 < lemma18Const hm 3 * B :=
    mul_pos (mul_pos (mikhlinConst_pos (by norm_num)) (capMikhlin_pos hm)) hB
  have h := lemma18_uniform_cap_multiplier hm hδ hν hB hρ (by norm_num : (1:ℝ) < 3)
  rw [show ENNReal.ofReal 3 = 3 by simp] at h
  exact exists_multiplier_completion ENNReal.ofNat_ne_top
    (integrable_mul_fourier_schwartz
      (measurable_capSym δ ν hρ.smooth.continuous).aestronglyMeasurable (norm_capSym_le hρ))
    hC.le h

/-- Dense extension of simultaneous cubic norm bounds. No interpolation is
performed on the input field itself. -/
theorem cubic_bound_of_schwartz {ι : Type*} {s : Finset ι} {σ : ι → E → ℂ}
    {T : ι → L 3 →L[ℂ] L 3} (hT : ∀ i ∈ s, RealizesMultiplier (σ i) (T i))
    {C : ℝ} (h : ∀ g : 𝓢(E, ℂ),
      ∑ i ∈ s, (eLpNorm (symbolOp (σ i) g) 3 volume).toReal ^ 3 ≤
        C * (eLpNorm (⇑g) 3 volume).toReal ^ 3) (f : L 3) :
    ∑ i ∈ s, ‖T i f‖ ^ 3 ≤ C * ‖f‖ ^ 3 := by
  have hclosed : IsClosed {f : L 3 | ∑ i ∈ s, ‖T i f‖ ^ 3 ≤ C * ‖f‖ ^ 3} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine (dense_schwartz_complex (m := m) (p := 3) ENNReal.ofNat_ne_top).induction ?_ hclosed f
  rintro _ ⟨g, rfl⟩
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => x ^ 3)
    ((hT i hi).norm_apply g)), SchwartzMap.norm_toLp]
  exact h g

/-- Proposition 19 for a general family of normalized homogeneous caps acting on
the completed space `L³`. The completed operator on each cap is unique by
`RealizesMultiplier.unique`. -/
theorem prop19_homogeneous_M13_L3 (hm : 1 ≤ m) {ι : Type*} (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (ν : ι → E) (hν : ∀ γ, ‖ν γ‖ = 1) (ρ : ι → E → ℂ) {B : ℝ} (hB : 0 < B)
    (hρ : ∀ γ, CapProfile (ρ γ) B) {q A N₀ : ℝ} (hq : 3 ≤ q) (hA : 0 < A)
    (hover : ∀ ξ, ∑ γ ∈ s, ‖capSym δ (ν γ) (ρ γ) ξ‖ ^ 2 ≤ A) (hN₀ : 0 ≤ N₀)
    (hcard : (s.card : ℝ) ≤ N₀ * δ ^ (-((m : ℝ) - 1))) :
    ∃ T : ι → L 3 →L[ℂ] L 3,
      (∀ γ, RealizesMultiplier (capSym δ (ν γ) (ρ γ)) (T γ) ∧
        ‖T γ‖ ≤ lemma18Const hm 3 * B) ∧
      ∀ f : L 3, ∑ γ ∈ s, ‖T γ f‖ ^ 3
        ≤ Real.sqrt A ^ (3 * (1 - capTheta q)) * (capLqConst hm q * B) ^ (3 * capTheta q)
          * N₀ ^ (1 / (q - 2)) * δ ^ (-((m : ℝ) - 1) / (q - 2)) * ‖f‖ ^ 3 := by
  choose T hT using fun γ => exists_cap_multiplier_three hm hδ (hν γ) hB (hρ γ)
  exact ⟨T, hT, cubic_bound_of_schwartz (s := s) (fun i _ => (hT i).1)
    (fun g => (prop19_homogeneous_M13 hm s hδ ν hν ρ hB hρ hq hA hover hN₀ hcard g).2)⟩

end VacuumTransport
