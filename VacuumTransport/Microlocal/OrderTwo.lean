module

public import VacuumTransport.Microlocal.SpatialIntegration
public import VacuumTransport.Microlocal.DerivativeDefect

/-!
# Order-two quadratic forms

Write a classical order-two symbol as (1 + 4π²|ξ|²) times a bounded
symbol. The formula is exact also at the origin. Moving one derivative
to the first input leaves a first-order term from the symbol and a
zeroth-order mass term, both small by strong L² convergence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


local notation "S" => 𝓢(Rm m,ℂ)

open SpatialSymbol

/-- An order-two symbol given by its normalization and the actual
coordinate derivatives of that normalization. -/
structure OrderTwoSymbol (n : ℕ) where
  normalized : SpatialSymbol n
  grad : Fin n → SpatialSymbol n
  derivative : ∀ j x ξ, (grad j).val x ξ =
    fderiv ℝ (fun y => normalized.val y ξ) x (ev j)

namespace OrderTwoSymbol

variable (a : OrderTwoSymbol m)

def val (x ξ : E) : ℂ := a.normalized.val x ξ * (weightTwo ξ : ℂ)

def density (f g : S) (z : E × E) : ℂ :=
  conj (f z.1) * (SpatialSymbol.phase z.1 z.2 * (a.val z.1 z.2 * 𝓕 (⇑g) z.2))

def form (f g : S) : ℂ := ∫ z : E × E, a.density f g z

variable [NeZero m]

lemma density_eq (f g : S) : a.density f g =
    Function.uncurry (a.normalized.pairDensity f (bessel g)) := by
  funext z
  simp only [Function.uncurry,density,val,pairDensity,bessel_fourier,
    ← SchwartzMap.fourier_coe,mul_assoc]

lemma integrable (f g : S) : Integrable (a.density f g) := by
  rw [a.density_eq]
  exact a.normalized.pair_integrable _ _

lemma form_eq (f g : S) :
    a.form f g = inner ℂ (f.toLp 2 volume) (a.normalized.op ((bessel g).toLp 2 volume)) := by
  rw [form,Measure.volume_eq_prod,integral_prod_symm _ (a.integrable f g),a.density_eq,a.normalized.pair_formula]
  exact integral_congr_ae (Eventually.of_forall fun ξ => a.normalized.pair_moment f _ ξ)

theorem parts (f g : S) :
    a.form f g = inner ℂ (f.toLp 2 volume) (a.normalized.op (g.toLp 2 volume)) +
      (∑ j : Fin m, inner ℂ ((dS f j).toLp 2 volume)
        (a.normalized.op ((dS g j).toLp 2 volume))) +
      ∑ j : Fin m, inner ℂ (f.toLp 2 volume) ((a.grad j).op ((dS g j).toLp 2 volume)) := by
  rw [a.form_eq,bessel_toLp,map_sub,map_sum,inner_sub_right,inner_sum,
    add_assoc,← Finset.sum_add_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    (a.normalized.transfer _ j (a.derivative j) f (dS g j)).symm)

end OrderTwoSymbol

theorem CrossDefect.order_two [NeZero m] {f g : ℕ → 𝓢(Rm m,ℂ)}
    {μ : Measure (Xs m)} [IsFiniteMeasure μ] {ρ : Xs m → ℂ}
    (D : CrossDefect (lam ∘ f) (lam ∘ g) μ ρ)
    (hf : Tendsto (fun k => ‖(f k).toLp 2 volume‖) atTop (𝓝 0))
    (hg : Tendsto (fun k => ‖(g k).toLp 2 volume‖) atTop (𝓝 0))
    (a : OrderTwoSymbol m) {s : SpatialSymbol m} (h : a.normalized.PrincipalPart s) :
    Tendsto (fun k => a.form (f k) (g k)) atTop
      (𝓝 (∫ z, s.val z.1 z.2 * ρ z ∂μ)) := by
  have hh := tendsto_zero_iff_norm_tendsto_zero.mpr hg
  have hz₀ := (a.normalized.op.continuous.tendsto 0).comp hh
  rw [map_zero] at hz₀
  have hz := tendsto_norm_zero.comp hz₀
  have hm : Tendsto (fun k => inner ℂ ((f k).toLp 2 volume)
      (a.normalized.op ((g k).toLp 2 volume))) atTop (𝓝 0) := by
    have ht := hf.mul hz
    rw [zero_mul] at ht
    exact squeeze_zero_norm (fun _ => norm_inner_le_norm _ _) ht
  have ht := D.trace (T := a.normalized.op) (p := fun z => s.val z.1 z.2)
    h.hasPrincipalSymbol
  have hr := tendsto_finsetSum Finset.univ fun j : Fin m => fun _ =>
    strong_weak_pair hf ((D.derivatives j j).right.map (a.grad j).op)
  simpa only [a.parts,Finset.sum_const_zero,zero_add,add_zero] using (hm.add ht).add hr

end VacuumTransport.Microlocal
