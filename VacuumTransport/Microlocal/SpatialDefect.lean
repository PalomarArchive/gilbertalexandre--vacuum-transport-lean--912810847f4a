module

public import VacuumTransport.Microlocal.SpatialQuantization

/-!
# Matrix defects for classical symbols of order zero

The high-frequency remainder tends to zero in each spatial Fourier
coefficient. The localized remainder is therefore compact for every
coefficient. An integrable envelope permits passage through the full
operator integral on a common selected sequence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace SpatialSymbol

theorem PrincipalPart.remainder {q s : SpatialSymbol m} (h : q.PrincipalPart s) (t : E) :
    IsCC (q.summand t - mulOp (q.window t) ∘L fmult (homExt (s.coeff t))) := by
  rw [summand,← ContinuousLinearMap.comp_sub,← fmult_sub (q.coeff_bdd t)
    (bdd_homExt (s.coeff_continuous t))]
  exact isCC_mulOp_fmult_of_tendsto (q.window_bdd t)
    ((q.continuous_window t).memLp_of_hasCompactSupport (q.window_compact t))
    ((q.coeff_bdd t).sub (bdd_homExt (s.coeff_continuous t))) (h.coeff_tail t)

theorem PrincipalPart.inversion {q s : SpatialSymbol m} (h : q.PrincipalPart s)
    (x : E) {n : E} (hn : ‖n‖ = 1) :
    s.val x n = ∫ t : E, q.window t x * s.coeff t n := by
  simp_rw [q.window_eq,mul_assoc]
  rw [integral_const_mul,← s.inversion]
  by_cases hx : x ∈ closedBall 0 q.R
  · rw [q.cutoff.one_of_mem_closedBall hx, Complex.ofReal_one, one_mul]
  · rw [h.supp hx hn,mul_zero]

set_option maxHeartbeats 600000 in
theorem PrincipalPart.integral {q s : SpatialSymbol m} (h : q.PrincipalPart s)
    {μ : Measure (Xs m)} [IsFiniteMeasure μ] {f : Xs m → ℂ} (hf : Integrable f μ) :
    (∫ z, s.val z.1 z.2 * f z ∂μ) =
      ∫ t : E, ∫ z, q.window t z.1 * s.coeff t z.2 * f z ∂μ := by
  let F := fun (t : E) (z : Xs m) => q.window t z.1 * s.coeff t z.2 * f z
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    have hw : Continuous (fun p : E × Xs m => q.window p.1 p.2.1) :=
      q.window_cont.comp (f := fun p : E × Xs m => (p.1,p.2.1))
        (continuous_fst.prodMk continuous_snd.fst)
    have hs : Continuous (fun p : E × Xs m => s.coeff p.1 p.2.2) :=
      s.coeff_cont.comp (f := fun p : E × Xs m => (p.1,p.2.2.val))
        (continuous_fst.prodMk continuous_snd.snd.subtype_val)
    refine (s.majorant_integrable.mul_prod hf.norm).mono'
      (((hw.mul hs).aestronglyMeasurable).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry,F,norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) (q.window_norm _ _)).trans (s.coeff_le _ _))
      (norm_nonneg _)
  rw [integral_integral_swap (f := F) hi]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only [F]
    rw [h.inversion z.1 (mem_sphere_zero_iff_norm.mp z.2.property), integral_mul_const])

end SpatialSymbol

lemma IsCC.inner_pair {T : L2 m →L[ℂ] L2 m} (hT : IsCC T)
    {u v : ℕ → L2 m} (hu : WeaklyNull u) (hv : WeaklyNull v) :
    Tendsto (fun k => inner ℂ (u k) (T (v k))) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hu.norm_le
  have h := (tendsto_norm_zero.comp (hT v hv)).const_mul C
  rw [mul_zero] at h
  exact squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) h


/-- One matrix entry of a defect measure. This formulation also
applies after multiplying either sequence by a fixed operator. -/
structure CrossDefect (u v : ℕ → L2 m) (μ : Measure (Xs m)) (ρ : Xs m → ℂ) : Prop where
  left : WeaklyNull u
  right : WeaklyNull v
  int : Integrable ρ μ
  lim : ∀ ψ σ : E → ℂ, Continuous ψ → HasCompactSupport ψ → Continuous σ →
    Tendsto (fun k => sf (u k) (v k) ψ σ) atTop
      (𝓝 (∫ z, ψ z.1 * σ z.2 * ρ z ∂μ))

namespace CrossDefect

variable {u v : ℕ → L2 m} {μ : Measure (Xs m)} {ρ : Xs m → ℂ}
  {a s : SpatialSymbol m} (D : CrossDefect u v μ ρ)

include D

theorem limit_summand (h : a.PrincipalPart s) (t : E) :
    Tendsto (fun k => inner ℂ (u k) (a.summand t (v k))) atTop
      (𝓝 (∫ z, a.window t z.1 * s.coeff t z.2 * ρ z ∂μ)) := by
  have hl := D.lim (a.window t) (s.coeff t) (a.continuous_window t)
    (a.window_compact t) (s.coeff_continuous t)
  have hr := (h.remainder t).inner_pair D.left D.right
  have ht := hr.add hl
  simp only [sub_apply, ContinuousLinearMap.comp_apply,inner_sub_right,sf,
    sub_add_cancel,zero_add] at ht
  exact ht

theorem limit_classical [IsFiniteMeasure μ] (h : a.PrincipalPart s) :
    Tendsto (fun k => inner ℂ (u k) (a.op (v k))) atTop
      (𝓝 (∫ z, s.val z.1 z.2 * ρ z ∂μ)) := by
  obtain ⟨C,hC,hc⟩ := D.left.norm_le
  obtain ⟨B,_,hb⟩ := D.right.norm_le
  rw [h.integral D.int]
  simp_rw [a.inner_op]
  refine tendsto_integral_of_dominated_convergence (fun t => C * (a.majorant t * B))
    (fun k => ((a.summand_eval_int (v k)).const_inner (u k)).aestronglyMeasurable)
    ((a.majorant_integrable.mul_const _).const_mul _)
    (fun k => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall (D.limit_summand h))
  refine (a.summand_pair_bound t _ _).trans ?_
  exact mul_le_mul (hc _) (mul_le_mul_of_nonneg_left (hb _) (a.majorant_nonneg t))
    (mul_nonneg (a.majorant_nonneg t) (norm_nonneg _)) hC

end CrossDefect

namespace MatrixDefect

variable {ι : Type*} {u : ι → ℕ → L2 m}
  (D : MatrixDefect u) (hu : ∀ α, WeaklyNull (u α))
  {a s : SpatialSymbol m}

include hu

theorem entry (α β : ι) :
    CrossDefect (u α ∘ D.φ) (u β ∘ D.φ) D.τ (fun z => D.D z α β) :=
  ⟨(hu α).comp D.mono, (hu β).comp D.mono,D.integrable α β,D.lim α β⟩

/-- Matrix defect convergence for variable-coefficient operators
without a finite separation hypothesis on their symbols. -/
theorem limit_classical (h : a.PrincipalPart s) (α β : ι) :
    Tendsto (fun k => inner ℂ (u α (D.φ k)) (a.op (u β (D.φ k)))) atTop
      (𝓝 (∫ z, s.val z.1 z.2 * D.D z α β ∂D.τ)) := by
  have : IsFiniteMeasure D.τ := D.finite
  exact (D.entry hu α β).limit_classical h

end MatrixDefect

end VacuumTransport.Microlocal
