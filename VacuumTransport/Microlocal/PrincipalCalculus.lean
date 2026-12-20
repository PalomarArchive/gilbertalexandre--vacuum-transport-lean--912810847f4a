module

public import VacuumTransport.Microlocal.SpatialDefect

/-!
# Stability of the defect pairing under order-zero operations

Separated tests are closed under composition and adjoint modulo compact
operators. Applying that calculus on the testing side gives the same
formulas for operators with general principal symbols.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace CrossDefect

variable {u v : ℕ → L2 m} {μ : Measure (Xs m)} {ρ : Xs m → ℂ}
  (D : CrossDefect u v μ ρ)

lemma integrable_weight {f : Xs m → ℂ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ C) (hi : Integrable ρ μ) : Integrable (fun z => f z * ρ z) μ := by
  refine (hi.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

lemma integrable_factors (hi : Integrable ρ μ) {ψ σ : E → ℂ}
    (hp : Continuous ψ) (hk : HasCompactSupport ψ) (hs : Continuous σ) :
    Integrable (fun z : Xs m => ψ z.1 * σ z.2 * ρ z) μ := by
  obtain ⟨C,hC⟩ := (bdd_of_compactSupport hp hk).2
  refine integrable_weight ((hp.comp continuous_fst).mul
    (hs.comp continuous_snd.subtype_val)) (C := C * supS σ) (fun z => ?_) hi
  rw [norm_mul]
  exact mul_le_mul (hC _) (norm_le_supS hs (mem_sphere_zero_iff_norm.mp z.2.property))
    (norm_nonneg _) ((norm_nonneg _).trans (hC z.1))

lemma integrable_finite (hi : Integrable ρ μ) (a : S0Symbol m) :
    Integrable (fun z => a.principal z.1 z.2 * ρ z) μ := by
  simp only [S0Symbol.principal,Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrable_factors hi (a.χ_cont i)
    (a.χ_supp i) (a.σ_cont i)

include D

theorem finite (a : S0Symbol m) :
    Tendsto (fun k => inner ℂ (u k) (a.op (v k))) atTop
      (𝓝 (∫ z, a.principal z.1 z.2 * ρ z ∂μ)) := by
  simp only [S0Symbol.principal, Finset.sum_mul,S0Symbol.op,FunLike.coe_sum,
    Finset.sum_apply,inner_sum,ContinuousLinearMap.comp_apply]
  rw [integral_finsetSum _ fun i _ => integrable_factors D.int (a.χ_cont i) (a.χ_supp i)
    (a.σ_cont i)]
  exact tendsto_finsetSum _ fun i _ => D.lim _ _ (a.χ_cont i) (a.χ_supp i) (a.σ_cont i)

theorem compact_perturbation {T : L2 m →L[ℂ] L2 m} (a : S0Symbol m)
    (hT : IsCC (T - a.op)) :
    Tendsto (fun k => inner ℂ (u k) (T (v k))) atTop
      (𝓝 (∫ z, a.principal z.1 z.2 * ρ z ∂μ)) := by
  have ht := (hT.inner_pair D.left D.right).add (D.finite a)
  simpa only [sub_apply,inner_sub_right,sub_add_cancel,zero_add] using ht

theorem left_adjoint (a : S0Symbol m) :
    CrossDefect (fun k => ContinuousLinearMap.adjoint a.op (u k)) v μ
      (fun z => a.principal z.1 z.2 * ρ z) := by
  refine ⟨D.left.map _,D.right,integrable_finite D.int a,fun ψ σ hp hk hs => ?_⟩
  let b := S0Symbol.single ψ σ hp hk hs
  have hb : b.op = mulOp ψ ∘L fmult (homExt σ) := S0Symbol.op_single _ _ _ _ _
  have ht := D.compact_perturbation (a.mul b) (a.isCC_op_mul b)
  simp only [hb,ContinuousLinearMap.comp_apply,S0Symbol.principal_mul] at ht
  simp only [sf,ContinuousLinearMap.adjoint_inner_left]
  rw [show (fun z : Xs m => ψ z.1 * σ z.2 * (a.principal z.1 z.2 * ρ z)) =
    (fun z => a.principal z.1 z.2 * b.principal z.1 z.2 * ρ z) by
      funext z
      dsimp only [b]
      rw [S0Symbol.principal_single]
      ring]
  exact ht

theorem symm : CrossDefect v u μ (fun z => conj (ρ z)) := by
  refine ⟨D.right,D.left,?_,fun ψ σ hp hk hs => ?_⟩
  · exact D.int.mono (Complex.continuous_conj.comp_aestronglyMeasurable
      D.int.aestronglyMeasurable) (Eventually.of_forall fun x => (Complex.norm_conj _).le)
  let b := S0Symbol.single ψ σ hp hk hs
  have hb : b.op = mulOp ψ ∘L fmult (homExt σ) := S0Symbol.op_single _ _ _ _ _
  have ht := (Complex.continuous_conj.tendsto _).comp
    (D.compact_perturbation b.conjSym b.isCC_op_adjoint)
  simp only [Function.comp_def,ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm,← integral_conj,S0Symbol.principal_conjSym,map_mul,
    starRingEnd_self_apply,hb,ContinuousLinearMap.comp_apply] at ht
  simpa only [b,S0Symbol.principal_single,sf] using ht

end CrossDefect

/-- An operator has principal symbol `p` when its weak matrix limits
are the pairings against `p` for every cross defect. -/
def HasPrincipalSymbol (T : L2 m →L[ℂ] L2 m) (p : Xs m → ℂ) : Prop :=
  ∀ {u v : ℕ → L2 m} {μ : Measure (Xs m)} [IsFiniteMeasure μ] {ρ : Xs m → ℂ},
    CrossDefect u v μ ρ → Integrable (fun z => p z * ρ z) μ ∧
      Tendsto (fun k => inner ℂ (u k) (T (v k))) atTop (𝓝 (∫ z, p z * ρ z ∂μ))

theorem S0Symbol.hasPrincipalSymbol (a : S0Symbol m) :
    HasPrincipalSymbol a.op (fun z => a.principal z.1 z.2) :=
  fun D => ⟨CrossDefect.integrable_finite D.int a,D.finite a⟩

theorem SpatialSymbol.PrincipalPart.hasPrincipalSymbol {a s : SpatialSymbol m}
    (h : a.PrincipalPart s) : HasPrincipalSymbol a.op (fun z => s.val z.1 z.2) := by
  intro u v μ _ ρ D
  have hc : Continuous (fun z : Xs m => s.val z.1 z.2) :=
    s.cont.comp (f := fun z : Xs m => (z.1,z.2.val))
      (continuous_fst.prodMk continuous_snd.subtype_val)
  exact ⟨CrossDefect.integrable_weight hc (C := s.B) (fun z => (s.space _).norm_le _) D.int,
    D.limit_classical h⟩

variable {T U : L2 m →L[ℂ] L2 m} {p q : Xs m → ℂ}

theorem CrossDefect.right_apply {u v : ℕ → L2 m} {μ : Measure (Xs m)}
    [IsFiniteMeasure μ] {ρ : Xs m → ℂ} (D : CrossDefect u v μ ρ)
    (h : HasPrincipalSymbol T p) :
    CrossDefect u (fun k => T (v k)) μ (fun z => p z * ρ z) := by
  refine ⟨D.left,D.right.map T,(h D).1,fun ψ σ hp hk hs => ?_⟩
  let b := S0Symbol.single ψ σ hp hk hs
  have hb : b.op = mulOp ψ ∘L fmult (homExt σ) := S0Symbol.op_single _ _ _ _ _
  have ht := (h (D.left_adjoint b)).2
  simp only [hb,ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply] at ht
  rw [show (fun z : Xs m => ψ z.1 * σ z.2 * (p z * ρ z)) =
    (fun z => p z * (b.principal z.1 z.2 * ρ z)) by
      funext z
      dsimp only [b]
      rw [S0Symbol.principal_single]
      ring]
  exact ht

namespace HasPrincipalSymbol

theorem comp (hT : HasPrincipalSymbol T p) (hU : HasPrincipalSymbol U q) :
    HasPrincipalSymbol (T ∘L U) (fun z => p z * q z) := by
  intro u v μ _ ρ D
  simpa only [mul_assoc, ContinuousLinearMap.comp_apply] using hT (D.right_apply hU)

theorem sub (hT : HasPrincipalSymbol T p) (hU : HasPrincipalSymbol U q) :
    HasPrincipalSymbol (T-U) (fun z => p z - q z) := by
  intro u v μ _ ρ D
  obtain ⟨hi,ht⟩ := hT D
  obtain ⟨hj,hu⟩ := hU D
  simp only [sub_mul, integral_sub hi hj,sub_apply,inner_sub_right]
  exact ⟨hi.sub hj,ht.sub hu⟩

theorem add (hT : HasPrincipalSymbol T p) (hU : HasPrincipalSymbol U q) :
    HasPrincipalSymbol (T+U) (fun z => p z + q z) := by
  intro u v μ _ ρ D
  obtain ⟨hi,ht⟩ := hT D
  obtain ⟨hj,hu⟩ := hU D
  simp only [add_mul, integral_add hi hj,add_apply,inner_add_right]
  exact ⟨hi.add hj,ht.add hu⟩

theorem adjoint (hT : HasPrincipalSymbol T p) :
    HasPrincipalSymbol (ContinuousLinearMap.adjoint T) (fun z => conj (p z)) := by
  intro u v μ _ ρ D
  obtain ⟨hi,ht⟩ := hT D.symm
  have ht' := (Complex.continuous_conj.tendsto _).comp ht
  have hi' : Integrable (fun z => conj (p z * conj (ρ z))) μ :=
    hi.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (Complex.norm_conj _).le)
  simp only [Function.comp_def,inner_conj_symm,← integral_conj,map_mul,
    starRingEnd_self_apply] at ht'
  simp only [ContinuousLinearMap.adjoint_inner_right]
  refine ⟨?_,ht'⟩
  simpa only [map_mul,starRingEnd_self_apply] using hi'


theorem zero_iff_compact [NeZero m] :
    HasPrincipalSymbol T (fun _ => 0) ↔ IsCC T := by
  constructor
  · intro h u hu
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    let V := u ∘ ns
    have hv : WeaklyNull V :=
      ⟨⟨hu.1.choose,fun i => hu.1.choose_spec (ns i)⟩,fun v => (hu.2 v).comp hns⟩
    let U : Bool → ℕ → L2 m := fun b => if b then fun k => T (V k) else V
    have hw : ∀ b, WeaklyNull (U b) := by
      rintro (_|_)
      · exact hv
      · exact hv.map T
    obtain ⟨D⟩ := exists_matrixDefect hw
    have : IsFiniteMeasure D.τ := D.finite
    have ht := (h (D.entry hw true false)).2
    simp only [zero_mul,integral_zero] at ht
    have h₀ := (Real.continuous_sqrt.tendsto 0).comp (tendsto_norm_zero.comp ht)
    rw [Real.sqrt_zero] at h₀
    refine ⟨D.φ,squeeze_zero_norm (fun k => ?_) h₀⟩
    change ‖T (V (D.φ k))‖ ≤ Real.sqrt ‖inner ℂ (T (V (D.φ k))) (T (V (D.φ k)))‖
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact RCLike.re_le_norm _
  · intro h u v μ _ ρ D
    simp only [zero_mul,integral_zero]
    exact ⟨integrable_zero _ _ _,h.inner_pair D.left D.right⟩

theorem difference [NeZero m] (hT : HasPrincipalSymbol T p)
    (hU : HasPrincipalSymbol U p) : IsCC (T-U) := by
  apply zero_iff_compact.mp
  intro u v μ _ ρ D
  simpa only [sub_self] using hT.sub hU D

theorem commutator [NeZero m] (hT : HasPrincipalSymbol T p)
    (hU : HasPrincipalSymbol U q) : IsCC (T ∘L U - U ∘L T) := by
  apply difference (T := T ∘L U) (U := U ∘L T) (p := fun z => p z * q z) (hT.comp hU)
  intro u v μ _ ρ D
  simpa only [mul_comm] using hU.comp hT D

end HasPrincipalSymbol

end VacuumTransport.Microlocal
