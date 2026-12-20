module

public import VacuumTransport.Microlocal.Gerard

/-!
# Localization of defect measures

If `Op(a) v_k → 0` in `L²` for an order-zero symbol `a`, the defect measure of `v_k` is carried by
the characteristic set `{a₀ = 0}` (`IsDefectMeasure.ae_principal_eq_zero`): since
`Op(a)* Op(a) = Op(|a|²)` modulo completely continuous operators,
`∫ |a₀|² dμ = lim ⟨v_k, Op(|a|²) v_k⟩ = lim ‖Op(a) v_k‖² = 0`.

For the quadratic symbol `θ(x) q_G(x, ξ/|ξ|)`, `q_G(x, ω) = Σ G_{ac}(x) ω_a ω_c`, this gives
`μ`-a.e. `q_G = 0` (`IsDefectMeasure.ae_quad_eq_zero`): a sequence that is microlocally
annihilated by the wave operator `G^{ac} ∂_a ∂_c` has its defect measure on the null cone.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric ComplexConjugate
open scoped ENNReal

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-- `μ` is a **defect measure** of `v`: a finite measure on `ℝ^m × 𝕊^{m−1}` with
`⟨v_k, ψ σ(D) v_k⟩ → ∫ ψ σ dμ` for all continuous compactly supported `ψ` and continuous `σ`. -/
def IsDefectMeasure (v : ℕ → L2 m) (μ : Measure (Xs m)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ ψ σ : Rm m → ℂ, Continuous ψ → HasCompactSupport ψ → Continuous σ →
    Tendsto (fun k => qf (v k) ψ σ) atTop (𝓝 (∫ z, ψ z.1 * σ z.2 ∂μ))

lemma TentConvergent.isDefectMeasure {v : ℕ → L2 m} (hv : TentConvergent v) :
    IsDefectMeasure v hv.measure :=
  ⟨hv.isFiniteMeasure, fun _ _ hψ hψs hσ => hv.tendsto_qf hψ hψs hσ⟩

namespace IsDefectMeasure

variable {v : ℕ → L2 m} {μ : Measure (Xs m)} (h : IsDefectMeasure v μ)

include h

lemma integrable_principal (a : S0Symbol m) :
    Integrable (fun z : Xs m => a.principal z.1 z.2) μ := by
  have := h.1
  simp only [S0Symbol.principal]
  exact integrable_finsetSum _ fun i _ => (continuous_prod_sph (a.χ_cont i)
    (a.σ_cont i)).integrable_of_hasCompactSupport (hasCompactSupport_prod (a.χ_supp i))

/-- `⟨v_k, Op(a) v_k⟩ → ∫ a₀ dμ`. -/
theorem tendsto_op (a : S0Symbol m) :
    Tendsto (fun k => inner ℂ (v k) (a.op (v k))) atTop (𝓝 (∫ z, a.principal z.1 z.2 ∂μ)) := by
  have := h.1
  have e : ∀ k, inner ℂ (v k) (a.op (v k)) = ∑ i, qf (v k) (a.χ i) (a.σ i) := fun k =>
    inner_op_eq_sum_sf a _ _
  simp only [S0Symbol.principal]
  rw [integral_finsetSum _ fun i _ => (continuous_prod_sph (a.χ_cont i)
    (a.σ_cont i)).integrable_of_hasCompactSupport (hasCompactSupport_prod (a.χ_supp i))]
  exact (tendsto_finsetSum _ fun i _ => h.2 _ _ (a.χ_cont i) (a.χ_supp i)
    (a.σ_cont i)).congr fun k => (e k).symm

/-- **Localization**: if `Op(a) v_k → 0` in `L²`, then `a₀ = 0` `μ`-almost everywhere. -/
theorem ae_principal_eq_zero (hv : WeaklyNull v) (a : S0Symbol m)
    (ha : Tendsto (fun k => a.op (v k)) atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, a.principal z.1 z.2 = 0 := by
  set b := a.conjSym.mul a
  set K := ContinuousLinearMap.adjoint a.op ∘L a.op - b.op with hK
  have hKcc : IsCC K := by
    have e : K = (ContinuousLinearMap.adjoint a.op - a.conjSym.op) ∘L a.op +
        (a.conjSym.op ∘L a.op - b.op) := by
      rw [hK, ContinuousLinearMap.sub_comp]; abel
    rw [e]
    exact (a.isCC_op_adjoint.comp_right _).add (a.conjSym.isCC_op_mul a)
  have h1 : Tendsto (fun k => inner ℂ (v k) (b.op (v k))) atTop (𝓝 0) := by
    have hn : Tendsto (fun k => inner ℂ (a.op (v k)) (a.op (v k))) atTop (𝓝 0) := by
      have := (tendsto_norm_zero.comp ha).pow 2
      rw [zero_pow two_ne_zero] at this
      refine (Complex.continuous_ofReal.tendsto 0 |>.comp this).congr' ?_ |>.trans ?_
      · exact Eventually.of_forall fun k => by
          simp [inner_self_eq_norm_sq_to_K]
      · simp
    have := hn.sub (hKcc.inner_tendsto hv)
    rw [sub_zero] at this
    refine this.congr fun k => ?_
    rw [hK, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have h2 := tendsto_nhds_unique (h.tendsto_op b) h1
  have hb : ∀ z : Xs m, b.principal z.1 z.2 = ((‖a.principal z.1 z.2‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [S0Symbol.principal_mul, S0Symbol.principal_conjSym, Complex.conj_mul']
    push_cast; rfl
  simp only [hb, integral_complex_ofReal, Complex.ofReal_eq_zero] at h2
  have hint : Integrable (fun z : Xs m => ‖a.principal z.1 z.2‖ ^ 2) μ := by
    have := (h.integrable_principal b).re
    refine this.congr (Eventually.of_forall fun z => ?_)
    show RCLike.re (b.principal z.1 z.2) = _
    rw [hb]
    exact Complex.ofReal_re _
  have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mp h2
  filter_upwards [this] with z hz
  simpa using hz

end IsDefectMeasure

/-! ### Quadratic symbols and the null cone -/

/-- The quadratic form `q_G(x, ω) = Σ_{a,c} G_{ac}(x) ω_a ω_c`. -/
def quadForm (G : Fin m → Fin m → Rm m → ℝ) (x ω : Rm m) : ℝ := ∑ a, ∑ c, G a c x * ω a * ω c

/-- The quantization `Σ_{a,c} θ G_{ac}(x) (D_a D_c/|D|²)` of `θ(x) q_G(x, ξ/|ξ|)`. -/
def quadOp (G : Fin m → Fin m → Rm m → ℝ) (θ : Rm m → ℂ) : L2 m →L[ℂ] L2 m :=
  ∑ p : Fin m × Fin m, mulOp (fun x => θ x * (G p.1 p.2 x : ℂ)) ∘L
    fmult (homExt fun ω => (ω p.1 : ℂ) * (ω p.2 : ℂ))

lemma continuous_coord_mul (a c : Fin m) : Continuous fun ω : Rm m => (ω a : ℂ) * (ω c : ℂ) :=
  (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) a).continuous).mul
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) c).continuous)

/-- The order-zero symbol `θ(x) q_G(x, ξ/|ξ|)`. -/
def quadSym (G : Fin m → Fin m → Rm m → ℝ) (hG : ∀ a c, Continuous (G a c)) (θ : Rm m → ℂ)
    (hθ : Continuous θ) (hθs : HasCompactSupport θ) : S0Symbol m where
  ι := Fin m × Fin m
  χ := fun p x => θ x * (G p.1 p.2 x : ℂ)
  σ := fun p ω => (ω p.1 : ℂ) * (ω p.2 : ℂ)
  χ_cont := fun p => hθ.mul (Complex.continuous_ofReal.comp (hG p.1 p.2))
  χ_supp := fun _ => hθs.mul_right
  σ_cont := fun p => continuous_coord_mul p.1 p.2

lemma quadSym_op (G : Fin m → Fin m → Rm m → ℝ) (hG : ∀ a c, Continuous (G a c))
    (θ : Rm m → ℂ) (hθ : Continuous θ) (hθs : HasCompactSupport θ) :
    (quadSym G hG θ hθ hθs).op = quadOp G θ := rfl

lemma quadSym_sum (G : Fin m → Fin m → Rm m → ℝ) (hG : ∀ a c, Continuous (G a c))
    (θ : Rm m → ℂ) (hθ : Continuous θ) (hθs : HasCompactSupport θ) {M : Type*} [AddCommMonoid M]
    (f : (quadSym G hG θ hθ hθs).ι → M) : ∑ p, f p = ∑ a : Fin m, ∑ c : Fin m, f (a, c) :=
  Fintype.sum_prod_type f

lemma quadSym_principal (G : Fin m → Fin m → Rm m → ℝ) (hG : ∀ a c, Continuous (G a c))
    (θ : Rm m → ℂ) (hθ : Continuous θ) (hθs : HasCompactSupport θ) (x ω : Rm m) :
    (quadSym G hG θ hθ hθs).principal x ω = θ x * (quadForm G x ω : ℂ) := by
  rw [S0Symbol.principal, quadSym_sum]
  simp only [quadSym, quadForm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

namespace IsDefectMeasure

variable {v : ℕ → L2 m} {μ : Measure (Xs m)} (h : IsDefectMeasure v μ)

include h

/-- **Null-cone localization**: if `θ q_G(x, D/|D|) v_k → 0` in `L²` for every cutoff `θ`, the
defect measure is carried by the cone `{q_G = 0}`. -/
theorem ae_quad_eq_zero (hv : WeaklyNull v) {G : Fin m → Fin m → Rm m → ℝ}
    (hG : ∀ a c, Continuous (G a c))
    (hloc : ∀ θ : Rm m → ℂ, Continuous θ → HasCompactSupport θ →
      Tendsto (fun k => quadOp G θ (v k)) atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, quadForm G z.1 z.2 = 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ z ∂μ, ‖z.1‖ ≤ n → quadForm G z.1 z.2 = 0 := by
    intro n
    obtain ⟨θ, hθ, hθs, -, hθ1⟩ := exists_cutoff (isCompact_closedBall (0 : Rm m) n)
    have hθc : Continuous fun x => (θ x : ℂ) := continuous_ofReal_comp hθ
    have hθcs : HasCompactSupport fun x => (θ x : ℂ) := hasCompactSupport_ofReal_comp hθs
    have := h.ae_principal_eq_zero hv (quadSym G hG _ hθc hθcs)
      (by rw [quadSym_op]; exact hloc _ hθc hθcs)
    filter_upwards [this] with z hz hzn
    rw [quadSym_principal, hθ1 z.1 (mem_closedBall_zero_iff.mpr hzn), Complex.ofReal_one,
      one_mul, Complex.ofReal_eq_zero] at hz
    exact hz
  filter_upwards [ae_all_iff.mpr hn] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z.1‖
  exact hz n hn

end IsDefectMeasure

end VacuumTransport.Microlocal
