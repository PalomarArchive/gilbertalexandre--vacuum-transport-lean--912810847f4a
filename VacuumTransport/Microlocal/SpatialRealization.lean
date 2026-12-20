module

public import VacuumTransport.Microlocal.SpatialDefect
public import VacuumTransport.Microlocal.SpatialOutput

/-!
# Realization of the classical quantization

Testing the norm-convergent integral against an arbitrary L² function
gives the usual oscillatory formula for every integrable Fourier input.
No representative of an abstract Bochner integral is evaluated pointwise.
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

variable (a : SpatialSymbol m) {g : Rm m → ℂ}

set_option maxHeartbeats 500000 in
lemma integral_pairing (w : L2 m) (hg : Integrable g) :
    (∫ t : E, ∫ x : E, conj (w x) * a.summandOutput g t x) =
      ∫ x : E, conj (w x) * a.output g x := by
  let F := fun t x : E => conj (w x) * a.summandOutput g t x
  have h₂ : MemLp (⇑a.cutoff) 2 volume :=
    a.cutoff.continuous.memLp_of_hasCompactSupport a.cutoff.hasCompactSupport
  have hW := (Lp.memLp w).norm.integrable_mul h₂
  have hi : Integrable (Function.uncurry F) := by
    refine ((a.majorant_integrable.mul_const (∫ ξ, ‖g ξ‖)).mul_prod hW).mono'
      (((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul (a.summandOutput_cont hg).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    simp only [F,Function.uncurry,norm_mul,Complex.norm_conj,Pi.mul_apply]
    exact (mul_le_mul_of_nonneg_left (a.summandOutput_bound hg _ _) (norm_nonneg _)).trans_eq
      (by ring)
  rw [integral_integral_swap (f := F) hi]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only [F]
    rw [a.output_superposition hg,integral_const_mul])

theorem op_eq_output {u : L2 m} (hu : (⇑(FTL m u)) =ᵐ[volume] g) (hg : Integrable g) :
    a.op u = (a.output_memLp hg).toLp (a.output g) := by
  apply ext_inner_left ℂ
  intro w
  rw [a.inner_op]
  refine Eq.trans ?_ ((a.integral_pairing w hg).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [a.summand_rep hu hg t] with x hx
    rw [hx,RCLike.inner_apply,mul_comm]
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(a.output_memLp hg).coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply,mul_comm]

theorem op_realizes {u : L2 m} (hu : (⇑(FTL m u)) =ᵐ[volume] g) (hg : Integrable g) :
    (∀ x : E, Integrable (fun ξ : E => (𝐞 ⟪ξ,x⟫ : ℂ) * (a.val x ξ * g ξ))) ∧
      ∀ᵐ x : E, a.op u x = ∫ ξ : E, (𝐞 ⟪ξ,x⟫ : ℂ) * (a.val x ξ * g ξ) := by
  rw [a.op_eq_output hu hg]
  exact ⟨a.output_integrable hg,(a.output_memLp hg).coeFn_toLp⟩

theorem op_schwartz (f : 𝓢(E, ℂ)) :
    (∀ x : E, Integrable (fun ξ : E => (𝐞 ⟪ξ,x⟫ : ℂ) * (a.val x ξ * 𝓕 (⇑f) ξ))) ∧
      ∀ᵐ x : E, a.op (f.toLp 2 volume) x =
        ∫ ξ : E, (𝐞 ⟪ξ,x⟫ : ℂ) * (a.val x ξ * 𝓕 (⇑f) ξ) := by
  rw [← SchwartzMap.fourier_coe]
  exact a.op_realizes (by rw [FTL_toLp]; exact (𝓕 f : 𝓢(E,ℂ)).coeFn_toLp 2 volume)
    (𝓕 f : 𝓢(E,ℂ)).integrable

end SpatialSymbol

end VacuumTransport.Microlocal
