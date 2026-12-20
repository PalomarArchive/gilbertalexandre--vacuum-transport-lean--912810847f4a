module

public import VacuumTransport.Microlocal.ClassicalSymbols

/-!
# Classical matrix tests on one subsequence

Lean's complex inner product is conjugate linear in the first slot.
The matrix entry obtained from the pair (P,Q) therefore has the order
conjugate(u_P) u_Q. The density in the trace formula is its transpose.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


open scoped Matrix ComplexOrder
namespace MatrixDefect
variable {ι : Type*} [Fintype ι] {u : ι → ℕ → L2 m} (D : MatrixDefect u)

def density (z : Xs m) : Matrix ι ι ℂ := (D.D z)ᵀ

omit [Fintype ι] in
lemma density_psd : ∀ᵐ z ∂D.τ, (D.density z).PosSemidef :=
  D.psd.mono fun _ hz => hz.transpose

lemma trace_eq (p : ι → ι → Xs m → ℂ) (z : Xs m) :
    (Matrix.of (fun P Q => p P Q z) * D.density z).trace =
      ∑ P, ∑ Q, p P Q z * D.D z P Q := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,density,
    Matrix.transpose_apply]

theorem trace_limit {w : ι → ι → ℕ → ℂ} {p : ι → ι → Xs m → ℂ}
    (hi : ∀ P Q, Integrable (fun z => p P Q z * D.D z P Q) D.τ)
    (h : ∀ P Q, Tendsto (w P Q) atTop (𝓝 (∫ z, p P Q z * D.D z P Q ∂D.τ))) :
    Integrable (fun z => (Matrix.of (fun P Q => p P Q z) * D.density z).trace) D.τ ∧
      Tendsto (fun k => ∑ P, ∑ Q, w P Q k) atTop
        (𝓝 (∫ z, (Matrix.of (fun P Q => p P Q z) * D.density z).trace ∂D.τ)) := by
  simp only [D.trace_eq]
  refine ⟨integrable_finsetSum _ (fun P _ => integrable_finsetSum _ (fun Q _ => hi P Q)),?_⟩
  rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => hi P Q]
  refine tendsto_finsetSum _ fun P _ => ?_
  rw [integral_finsetSum _ fun Q _ => hi P Q]
  exact tendsto_finsetSum _ fun Q _ => h P Q

variable (hu : ∀ P, WeaklyNull (u P))

include hu

theorem matrix_limit {A : ι → ι → L2 m →L[ℂ] L2 m} {p : ι → ι → Xs m → ℂ}
    (h : ∀ P Q, HasPrincipalSymbol (A P Q) (p P Q)) :
    Integrable (fun z => (Matrix.of (fun P Q => p P Q z) * D.density z).trace) D.τ ∧
      Tendsto (fun k => ∑ P, inner ℂ (u P (D.φ k)) (∑ Q, A P Q (u Q (D.φ k)))) atTop
        (𝓝 (∫ z, (Matrix.of (fun P Q => p P Q z) * D.density z).trace ∂D.τ)) := by
  have : IsFiniteMeasure D.τ := D.finite
  simp only [inner_sum]
  exact D.trace_limit (p := p)
    (w := fun P Q k => inner ℂ (u P (D.φ k)) (A P Q (u Q (D.φ k))))
    (fun P Q => (h P Q (D.entry hu P Q)).1)
    (fun P Q => (h P Q (D.entry hu P Q)).2)

theorem classical_matrix {a s : ι → ι → SpatialSymbol m}
    (h : ∀ P Q, (a P Q).PrincipalPart (s P Q)) :
    Integrable (fun z => (Matrix.of (fun P Q => (s P Q).val z.1 z.2) * D.density z).trace) D.τ ∧
      Tendsto (fun k => ∑ P, inner ℂ (u P (D.φ k)) (∑ Q, (a P Q).op (u Q (D.φ k)))) atTop
        (𝓝 (∫ z, (Matrix.of (fun P Q => (s P Q).val z.1 z.2) * D.density z).trace ∂D.τ)) :=
  D.matrix_limit hu (A := fun P Q => (a P Q).op)
    (p := fun P Q z => (s P Q).val z.1 z.2) (fun P Q => (h P Q).hasPrincipalSymbol)


theorem order_two_matrix [NeZero m] {f : ι → ℕ → 𝓢(Rm m,ℂ)}
    (hf : ∀ P, Tendsto (fun k => ‖(f P k).toLp 2 volume‖) atTop (𝓝 0))
    (hF : ∀ P k, ⇑(FTL m (u P k)) =ᵐ[volume] lamDensity (f P k))
    {a : ι → ι → OrderTwoSymbol m} {s : ι → ι → SpatialSymbol m}
    (h : ∀ P Q, (a P Q).normalized.PrincipalPart (s P Q)) :
    Integrable (fun z => (Matrix.of (fun P Q => (s P Q).val z.1 z.2) * D.density z).trace) D.τ ∧
      Tendsto (fun k => ∑ P, ∑ Q, (a P Q).form (f P (D.φ k)) (f Q (D.φ k))) atTop
        (𝓝 (∫ z, (Matrix.of (fun P Q => (s P Q).val z.1 z.2) * D.density z).trace ∂D.τ)) := by
  have : IsFiniteMeasure D.τ := D.finite
  exact D.trace_limit (p := fun P Q z => (s P Q).val z.1 z.2)
    (w := fun P Q k => (a P Q).form (f P (D.φ k)) (f Q (D.φ k)))
    (fun P Q => ((h P Q).hasPrincipalSymbol (D.entry hu P Q)).1)
    (fun P Q => D.limit_order_two_of_fourier hu hf hF _ (h P Q) P Q)

end MatrixDefect

end VacuumTransport.Microlocal
