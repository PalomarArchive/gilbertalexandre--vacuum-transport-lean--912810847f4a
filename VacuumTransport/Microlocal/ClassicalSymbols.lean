module

public import VacuumTransport.Microlocal.OrderTwo

/-!
# From bounds on the full symbol to normalized operators

The derivative fields used in the integration-by-parts formula are
constructed directly from the full order-two symbol. The class only
needs spatial derivative bounds through order m+2.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


local notation "N" => m+1

namespace SpatialSymbol

lemma derivative_profile {R B : ℝ} {f : E → ℂ}
    (hf : Sharp.Profile f (m+2) R B) (j : Fin m) :
    Sharp.Profile (fun x => fderiv ℝ f x (ev j)) N R B := by
  have hd : ContDiff ℝ N (fderiv ℝ f) := hf.smooth.fderiv_right (by simp; rw [add_assoc]; norm_num)
  refine ⟨hd.clm_apply contDiff_const,?_,fun i hi x => ?_⟩
  · intro x hx
    apply (closure_minimal hf.supp isClosed_closedBall)
    apply support_fderiv_subset ℝ
    exact fun h => hx (by dsimp only; rw [show fderiv ℝ f x = 0 from h]; rfl)
  · refine (norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by exact_mod_cast hi)).trans ?_
    rw [ev,PiLp.norm_single,norm_one,one_mul,norm_iteratedFDeriv_fderiv]
    exact hf.bound _ (Nat.succ_le_succ hi) _

lemma derivative_cont {F : E → E → ℂ} (hF : ContDiff ℝ (m+2:ℕ) (Function.uncurry F))
    (j : Fin m) :
    Continuous (fun p : E × E => fderiv ℝ (fun x => F x p.2) p.1 (ev j)) := by
  have hd := hF.continuous_fderiv (by simp)
  have he : (fun p : E × E => fderiv ℝ (fun x => F x p.2) p.1 (ev j)) =
      fun p : E × E => fderiv ℝ (Function.uncurry F) p (ev j,0) := by
    funext p
    obtain ⟨x,ξ⟩ := p
    have hp := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const ξ x)
    have h := (hF.differentiable (by simp) (x,ξ)).hasFDerivAt.comp x hp
    exact congrArg (fun A : E →L[ℝ] ℂ => A (ev j)) h.fderiv
  rw [he]
  exact hd.clm_apply continuous_const

lemma weight_pos (ξ : E) : 0 < weightTwo ξ := by unfold weightTwo; positivity

lemma weight_smooth : ContDiff ℝ ∞ (weightTwo (m := m)) := by
  unfold weightTwo
  simp only [mul_pow]
  exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))

def reduceTwo (q : E → E → ℂ) (x ξ : E) : ℂ := (weightTwo ξ : ℂ)⁻¹ • q x ξ

lemma reduce_cont {q : E → E → ℂ} (hq : ContDiff ℝ (m+2:ℕ) (Function.uncurry q)) :
    ContDiff ℝ (m+2:ℕ) (Function.uncurry (reduceTwo q)) := by
  have hc : ContDiff ℝ (m+2:ℕ) (fun p : E × E => (weightTwo p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((weight_smooth.of_le (by simp)).comp contDiff_snd)
  exact (hc.inv fun p => Complex.ofReal_ne_zero.mpr (weight_pos p.2).ne').smul hq

lemma reduce_profile {q : E → E → ℂ} {R B : ℝ} {ξ : E}
    (hq : Sharp.Profile (fun x => q x ξ) (m+2) R (B * weightTwo ξ)) :
    Sharp.Profile (fun x => reduceTwo q x ξ) (m+2) R B := by
  refine ⟨hq.smooth.const_smul _,?_,fun i hi x => ?_⟩
  · exact fun x hx => hq.supp (fun he => hx (by simp only [reduceTwo,he,smul_zero]))
  · have hξ := weight_pos ξ
    rw [show (fun x => reduceTwo q x ξ) = (weightTwo ξ : ℂ)⁻¹ • fun x => q x ξ from rfl,
      iteratedFDeriv_const_smul_apply (hq.smooth.contDiffAt.of_le (by exact_mod_cast hi)),
      norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hξ.le,
      inv_mul_le_iff₀ hξ,mul_comm]
    exact hq.bound i hi x

end SpatialSymbol

open SpatialSymbol

theorem OrderTwoSymbol.of_symbol {q : E → E → ℂ}
    (h : ContDiff ℝ (m+2:ℕ) (Function.uncurry q)) {R B : ℝ} (hR : 0 < R)
    (hb : ∀ ξ, Sharp.Profile (fun x => q x ξ) (m+2) R (B * weightTwo ξ)) :
    ∃ a : OrderTwoSymbol m, a.val = q ∧ a.normalized.val = reduceTwo q := by
  have hq := reduce_cont h
  have hs := fun ξ => reduce_profile (hb ξ)
  let a : SpatialSymbol m := ⟨reduceTwo q, hq.continuous,R,B,hR,fun ξ =>
    ⟨(hs ξ).smooth.of_le (by exact_mod_cast Nat.le_succ (m+1)), (hs ξ).supp,
      fun i hi => (hs ξ).bound i (hi.trans (Nat.le_succ _))⟩⟩
  let b : Fin m → SpatialSymbol m := fun j => ⟨fun x ξ => fderiv ℝ (fun y => reduceTwo q y ξ) x (ev j),
    derivative_cont hq j, R,B,hR,fun ξ => derivative_profile (hs ξ) j⟩
  refine ⟨⟨a,b,fun _ _ _ => rfl⟩,?_,rfl⟩
  funext x ξ
  change reduceTwo q x ξ * (weightTwo ξ : ℂ) = _
  rw [reduceTwo,smul_eq_mul,mul_right_comm,inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr (weight_pos ξ).ne'),one_mul]

namespace MatrixDefect

theorem limit_order_two [NeZero m] {ι : Type*} {f : ι → ℕ → 𝓢(Rm m,ℂ)}
    (D : MatrixDefect (fun P => lam ∘ f P))
    (hw : ∀ P, WeaklyNull (lam ∘ f P))
    (hf : ∀ P, Tendsto (fun k => ‖(f P k).toLp 2 volume‖) atTop (𝓝 0))
    (a : OrderTwoSymbol m) {s : SpatialSymbol m} (h : a.normalized.PrincipalPart s)
    (P Q : ι) : Tendsto (fun k => a.form (f P (D.φ k)) (f Q (D.φ k))) atTop
      (𝓝 (∫ z, s.val z.1 z.2 * D.D z P Q ∂D.τ)) := by
  have : IsFiniteMeasure D.τ := D.finite
  exact CrossDefect.order_two (f := f P ∘ D.φ) (g := f Q ∘ D.φ) (D.entry hw P Q)
    ((hf P).comp D.mono.tendsto_atTop) ((hf Q).comp D.mono.tendsto_atTop) a h

theorem limit_order_two_of_fourier [NeZero m] {ι : Type*} {u : ι → ℕ → L2 m}
    (D : MatrixDefect u) (hu : ∀ P, WeaklyNull (u P))
    {f : ι → ℕ → 𝓢(Rm m,ℂ)}
    (hf : ∀ P, Tendsto (fun k => ‖(f P k).toLp 2 volume‖) atTop (𝓝 0))
    (hF : ∀ P k, ⇑(FTL m (u P k)) =ᵐ[volume] lamDensity (f P k))
    (a : OrderTwoSymbol m) {s : SpatialSymbol m} (h : a.normalized.PrincipalPart s)
    (P Q : ι) : Tendsto (fun k => a.form (f P (D.φ k)) (f Q (D.φ k))) atTop
      (𝓝 (∫ z, s.val z.1 z.2 * D.D z P Q ∂D.τ)) := by
  have he : u = fun P => lam ∘ f P := by
    funext P k
    exact FTL_injective (Lp.ext ((hF P k).trans (FTL_lam (f P k)).symm))
  subst u
  exact D.limit_order_two hu hf a h P Q

end MatrixDefect

end VacuumTransport.Microlocal
