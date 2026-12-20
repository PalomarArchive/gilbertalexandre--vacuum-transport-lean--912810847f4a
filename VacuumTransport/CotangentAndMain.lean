module

public import VacuumTransport.SeparatedSubprincipal

/-!
# Cotangent invariance of `{q_g, a}` and the assembly of Theorem 1

* **The canonical Poisson bracket** `poissonBracket F H = Σ_a (∂_{ξ_a}F ∂_{x_a}H − ∂_{x_a}F ∂_{ξ_a}H)`
  on `T*ℝ^m = ℝ^m × ℝ^m`, with all derivatives taken from `fderiv`.
* **Cotangent lift** `cotangentLift φ ψ (y, η) = (φ y, Dψ(φ y)ᵀ η)` of a chart transition `φ` with
  local inverse `ψ` (`⟨Dψᵀη, Dφ v⟩ = ⟨η, v⟩`).
* **`poissonBracket_cotangentLift`**: `{F ∘ Φ, H ∘ Φ}(y, η) = {F, H}(Φ(y, η))`, proved from the
  chain rule and the symmetry of `D²ψ` (`ContDiffAt.isSymmSndFDerivAt`): the second derivatives
  `∂_a∂_bψ^c` produced by `∂_y(Dψᵀη)` cancel between the two halves of the bracket precisely because
  `∂_a∂_bψ^c = ∂_b∂_aψ^c`. Only `ψ(φ y) = y` and `φ ∘ ψ = id` near `φ y` are used.
* **`qForm_cotangentLift`**: `q_g ∘ Φ = q_{φ^*g}` with `(φ^*g)⁻¹ = Dψ g⁻¹ Dψᵀ`, so null covectors
  correspond; `unit_realization_weight`: the two unit-sphere realizations of a degree-two observable
  differ by the weight `|Dψᵀη|²` (the Remark after Theorem 1).
* **`bracket_integral_chart_invariant`**: `∫{F∘Φ, H∘Φ} dν = ∫{F, H} d(Φ_*ν)`, the chart patching of
  the transport functional.
* **The stress form** (first identity of `(M2)`, Prop. stress): on the null cosphere the effective
  stress density `¼ ξ_α ξ_β` is symmetric, `g⁻¹`-trace-free, and satisfies the dominant energy
  condition `T(v, w) ≥ 0` for future causal `v, w` (`nullDust_dominant`, `stress_dominant_integral`).
* **`HarmonicMicrolocalHypothesis`**: the external analytic inputs of Section 2 (the measure
  `μ = ¼ j_g trp M` of Gérard's theorem with the `(M5)` trace, supported on `{q_g = 0}`, and the
  two-variation identity of Prop. M8 with the localized cubics of Section 3).
  **`transport_equation`** (second identity of `(M2)`): `∫ {q_g, a} dμ = 0`.
* **Non-vacuity**: a geometric-optics null-dust measure — Lebesgue measure along the null ray of the
  Euclidean unit null covector `(1, 1, 0, 0)/√2` of Minkowski space — satisfies every field, has
  `T₀₀ > 0`, and has `∫{q_η, a} dμ = 0` by the fundamental theorem of calculus.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology Set Metric Finset MeasureTheory
open scoped ContDiff

noncomputable section

namespace VacuumTransport

/-! ### The canonical Poisson bracket and the cotangent lift -/

section Bracket

variable {m : ℕ}

/-- The standard basis covector `e_a`. -/
abbrev ebasis (a : Fin m) : Fin m → ℝ := Pi.single a 1

/-- `∂_{x_a} F(z)`. -/
def dxP (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) (a : Fin m) : ℝ :=
  fderiv ℝ F z (ebasis a, 0)

/-- `∂_{ξ_a} F(z)`. -/
def dξP (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) (a : Fin m) : ℝ :=
  fderiv ℝ F z (0, ebasis a)

/-- **The canonical Poisson bracket** on `T*ℝ^m`:
`{F, H} = Σ_a (∂_{ξ_a}F ∂_{x_a}H − ∂_{x_a}F ∂_{ξ_a}H)`. -/
def poissonBracket (F H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  ∑ a, (dξP F z a * dxP H z a - dxP F z a * dξP H z a)

/-- **The cotangent lift** of a chart map `φ` with local inverse `ψ`:
`(y, η) ↦ (φ y, Dψ(φ y)ᵀ η)`, i.e. `ξ_a = Σ_c ∂_aψ^c(φ y) η_c`. -/
def cotangentLift (φ ψ : (Fin m → ℝ) → (Fin m → ℝ)) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (φ z.1, fun a => ∑ c, fderiv ℝ ψ (φ z.1) (ebasis a) c * z.2 c)

lemma clm_apply_eq_sum (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (u : Fin m → ℝ) :
    ℓ u = ∑ b, u b * ℓ (ebasis b) := by
  conv_lhs => rw [vec_eq_sum_single u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]

lemma vec_apply_eq_sum (T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (u : Fin m → ℝ) (c : Fin m) :
    T u c = ∑ b, u b * T (ebasis b) c := by
  conv_lhs => rw [vec_eq_sum_single u]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- The derivative of a scalar function on `T*ℝ^m` splits into its `x` and `ξ` partials. -/
lemma fderiv_prod_split (D : (Fin m → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ) (u w : Fin m → ℝ) :
    D (u, w) = ∑ b, u b * D (ebasis b, 0) + ∑ b, w b * D (0, ebasis b) := by
  have h : (u, w) = (u, (0 : Fin m → ℝ)) + ((0 : Fin m → ℝ), w) := by simp
  have h1 := clm_apply_eq_sum (D.comp (ContinuousLinearMap.inl ℝ _ _)) u
  have h2 := clm_apply_eq_sum (D.comp (ContinuousLinearMap.inr ℝ _ _)) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [h, map_add, h1, h2]

/-! #### The finite-dimensional core -/

/-- `Σ_a (Σ_b A_ab u_b)(Σ_c L_ca v_c) = Σ_b u_b v_b` when `Σ_a A_ab L_ca = δ_cb`. -/
lemma sum_contract (A L : Fin m → Fin m → ℝ) (u v : Fin m → ℝ)
    (h : ∀ b c, ∑ a, A a b * L c a = if c = b then 1 else 0) :
    ∑ a, (∑ b, A a b * u b) * (∑ c, L c a * v c) = ∑ b, u b * v b := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have : ∀ c, ∑ a, A a b * u b * (L c a * v c) = u b * v c * (if c = b then 1 else 0) := by
    intro c; rw [← h b c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `Σ_a (Σ_b A_ab u_b)(Σ_d κ_ad v_d) = Σ_b Σ_d S_bd u_b v_d` when `Σ_a A_ab κ_ad = S_bd`. -/
lemma sum_second (A κ S : Fin m → Fin m → ℝ) (u v : Fin m → ℝ)
    (h : ∀ b d, ∑ a, A a b * κ a d = S b d) :
    ∑ a, (∑ b, A a b * u b) * (∑ d, κ a d * v d) = ∑ b, ∑ d, S b d * u b * v d := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← h b d, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **The algebraic core of symplectic invariance**: with `Σ_a A_ab L_ca = δ_cb` and the
second-derivative term `S = Σ_a A_ab κ_ad` symmetric, the lifted bracket equals the bracket. -/
theorem bracket_core (A L κ S : Fin m → Fin m → ℝ) (fx fξ hx hξ : Fin m → ℝ)
    (h1 : ∀ b c, ∑ a, A a b * L c a = if c = b then 1 else 0)
    (h2 : ∀ b d, ∑ a, A a b * κ a d = S b d) (hS : ∀ b d, S b d = S d b) :
    ∑ a, ((∑ b, A a b * fξ b) * (∑ c, L c a * hx c + ∑ d, κ a d * hξ d)
        - (∑ c, L c a * fx c + ∑ d, κ a d * fξ d) * (∑ b, A a b * hξ b))
      = ∑ b, (fξ b * hx b - fx b * hξ b) := by
  have e : ∀ a, (∑ b, A a b * fξ b) * (∑ c, L c a * hx c + ∑ d, κ a d * hξ d)
        - (∑ c, L c a * fx c + ∑ d, κ a d * fξ d) * (∑ b, A a b * hξ b)
      = (∑ b, A a b * fξ b) * (∑ c, L c a * hx c)
        + (∑ b, A a b * fξ b) * (∑ d, κ a d * hξ d)
        - (∑ b, A a b * hξ b) * (∑ c, L c a * fx c)
        - (∑ b, A a b * hξ b) * (∑ d, κ a d * fξ d) := fun a => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_contract A L fξ hx h1, sum_contract A L hξ fx h1, sum_second A κ S fξ hξ h2,
    sum_second A κ S hξ fξ h2]
  have hswap : ∑ b, ∑ d, S b d * hξ b * fξ d = ∑ b, ∑ d, S b d * fξ b * hξ d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by rw [hS]; ring
  rw [hswap]
  have : ∑ b, hξ b * fx b = ∑ b, fx b * hξ b := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this]
  ring

/-! #### The derivative of the cotangent lift -/

section Lift

variable {φ ψ : (Fin m → ℝ) → (Fin m → ℝ)} {y η : Fin m → ℝ}

/-- The second-derivative coefficient `κ_{ad} = Σ_c η_c (D²ψ(φ y)(Dφ(y) e_a, e_d))^c` of
`∂_{y_a}(Dψᵀ η)_d`. -/
def liftKappa (φ ψ : (Fin m → ℝ) → (Fin m → ℝ)) (y η : Fin m → ℝ) (a d : Fin m) : ℝ :=
  ∑ c, η c * fderiv ℝ (fderiv ℝ ψ) (φ y) (fderiv ℝ φ y (ebasis a)) (ebasis d) c

/-- **The derivative of the cotangent lift** on the two kinds of basis vectors:
`DΦ(e_a, 0) = (Dφ e_a, κ_a·)` and `DΦ(0, e_a) = (0, (Dψ e_·)_a)`. -/
theorem hasFDerivAt_cotangentLift (hφ : DifferentiableAt ℝ φ y)
    (hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (φ y)) :
    ∃ Φ' : (Fin m → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) × (Fin m → ℝ),
      HasFDerivAt (cotangentLift φ ψ) Φ' (y, η) ∧
      (∀ a, Φ' (ebasis a, 0) = (fderiv ℝ φ y (ebasis a), fun d => liftKappa φ ψ y η a d)) ∧
      (∀ a, Φ' (0, ebasis a) = (0, fun d => fderiv ℝ ψ (φ y) (ebasis d) a)) := by
  set L := fderiv ℝ φ y
  set D2 := fderiv ℝ (fderiv ℝ ψ) (φ y)
  have h1 : HasFDerivAt (fun y' => fderiv ℝ ψ (φ y')) (D2.comp L) y :=
    hψ2.hasFDerivAt.comp y hφ.hasFDerivAt
  have hT := h1.comp (y, η) (hasFDerivAt_fst (𝕜 := ℝ) (p := (y, η)))
  have hcomp : ∀ d c, HasFDerivAt (fun z : (Fin m → ℝ) × (Fin m → ℝ) =>
      fderiv ℝ ψ (φ z.1) (ebasis d) c * z.2 c)
      (fderiv ℝ ψ (φ y) (ebasis d) c •
          ((ContinuousLinearMap.proj c).comp (ContinuousLinearMap.snd ℝ _ _))
        + η c • ((ContinuousLinearMap.proj c).comp
          ((fderiv ℝ ψ (φ y)).comp (0 : (Fin m → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
            + ((D2.comp L).comp (ContinuousLinearMap.fst ℝ _ _)).flip (ebasis d)))) (y, η) := by
    intro d c
    have hTd := hT.clm_apply (hasFDerivAt_const (ebasis d) (y, η))
    have hG := hasFDerivAt_pi'.mp hTd c
    have hs := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin m => ℝ) c η).comp (y, η)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (y, η)))
    exact hG.fun_mul hs
  have hΞ := hasFDerivAt_pi.mpr fun d => HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) =>
    hcomp d c
  have hφ1 := hφ.hasFDerivAt.comp (y, η) (hasFDerivAt_fst (𝕜 := ℝ) (p := (y, η)))
  have hΦ := hφ1.prodMk hΞ
  refine ⟨_, hΦ, fun a => ?_, fun a => ?_⟩
  · ext d
    · simp [L]
    · simp [liftKappa, L, D2, mul_comm]
  · ext d
    · simp
    · simp [Pi.single_apply]

variable {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}

/-- **The lifted first derivatives** (chain rule):
`∂_{y_a}(F ∘ Φ) = Σ_c (Dφ e_a)^c ∂_{x_c}F + Σ_d κ_{ad} ∂_{ξ_d}F` and
`∂_{η_a}(F ∘ Φ) = Σ_b (Dψ e_b)^a ∂_{ξ_b}F`. -/
theorem lift_partials (hφ : DifferentiableAt ℝ φ y)
    (hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (φ y))
    (hF : DifferentiableAt ℝ F (cotangentLift φ ψ (y, η))) (a : Fin m) :
    dxP (F ∘ cotangentLift φ ψ) (y, η) a
        = ∑ c, fderiv ℝ φ y (ebasis a) c * dxP F (cotangentLift φ ψ (y, η)) c
          + ∑ d, liftKappa φ ψ y η a d * dξP F (cotangentLift φ ψ (y, η)) d ∧
      dξP (F ∘ cotangentLift φ ψ) (y, η) a
        = ∑ b, fderiv ℝ ψ (φ y) (ebasis b) a * dξP F (cotangentLift φ ψ (y, η)) b := by
  obtain ⟨Φ', hΦ, h1, h2⟩ := hasFDerivAt_cotangentLift (η := η) hφ hψ2
  have hD := (hF.hasFDerivAt.comp (y, η) hΦ).fderiv
  refine ⟨?_, ?_⟩
  · rw [dxP, hD, ContinuousLinearMap.comp_apply, h1, fderiv_prod_split]
    rfl
  · rw [dξP, hD, ContinuousLinearMap.comp_apply, h2, fderiv_prod_split]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rfl

/-- **Symplectic invariance of the Poisson bracket under cotangent lifts of chart transitions.**
If `φ` is differentiable at `y`, `ψ` is `C²` at `φ y` with `ψ (φ y) = y` and `φ ∘ ψ = id` near
`φ y`, then for `F`, `H` differentiable at `Φ(y, η)`:
`{F ∘ Φ, H ∘ Φ}(y, η) = {F, H}(Φ(y, η))`. The `∂_y(Dψᵀη)` terms produce `∂_a∂_bψ^c`, which cancel
between the two halves of the bracket by the symmetry of `D²ψ`. -/
theorem poissonBracket_cotangentLift (hφ : DifferentiableAt ℝ φ y) (hψ : ContDiffAt ℝ 2 ψ (φ y))
    (hψφ : ψ (φ y) = y) (hφψ : ∀ᶠ x in 𝓝 (φ y), φ (ψ x) = x)
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hF : DifferentiableAt ℝ F (cotangentLift φ ψ (y, η)))
    (hH : DifferentiableAt ℝ H (cotangentLift φ ψ (y, η))) :
    poissonBracket (F ∘ cotangentLift φ ψ) (H ∘ cotangentLift φ ψ) (y, η)
      = poissonBracket F H (cotangentLift φ ψ (y, η)) := by
  have hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (φ y) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψd : DifferentiableAt ℝ ψ (φ y) := hψ.differentiableAt (by norm_num)
  set L := fderiv ℝ φ y
  set A := fderiv ℝ ψ (φ y)
  set D2 := fderiv ℝ (fderiv ℝ ψ) (φ y)
  -- `Dφ(y) ∘ Dψ(φ y) = id`
  have hLA : L.comp A = ContinuousLinearMap.id ℝ _ := by
    have hφ' : HasFDerivAt φ L (ψ (φ y)) := by rw [hψφ]; exact hφ.hasFDerivAt
    have h1 : HasFDerivAt (fun x => φ (ψ x)) (L.comp A) (φ y) := hφ'.comp (φ y) hψd.hasFDerivAt
    have h2 : HasFDerivAt (fun x => φ (ψ x)) (ContinuousLinearMap.id ℝ _) (φ y) :=
      (hasFDerivAt_id (φ y)).congr_of_eventuallyEq hφψ
    exact h1.unique h2
  -- symmetry of `D²ψ`
  have hsymm : ∀ u w, D2 u w = D2 w u :=
    hψ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- the lifted partials
  have pF := fun a => lift_partials (F := F) (η := η) hφ hψ2 hF a
  have pH := fun a => lift_partials (F := H) (η := η) hφ hψ2 hH a
  set z' := cotangentLift φ ψ (y, η)
  unfold poissonBracket
  simp only [fun a => (pF a).1, fun a => (pF a).2, fun a => (pH a).1, fun a => (pH a).2]
  refine bracket_core (fun a b => A (ebasis b) a) (fun c a => L (ebasis a) c)
    (fun a d => liftKappa φ ψ y η a d)
    (fun b d => ∑ c, η c * D2 (ebasis b) (ebasis d) c) _ _ _ _ ?_ ?_ ?_
  · intro b c
    have := vec_apply_eq_sum L (A (ebasis b)) c
    rw [← ContinuousLinearMap.comp_apply, hLA, ContinuousLinearMap.id_apply] at this
    rw [← this]
    simp [ebasis, Pi.single_apply, eq_comm]
  · intro b d
    have hlin : ∀ c, D2 (L (A (ebasis b))) (ebasis d) c
        = ∑ a, A (ebasis b) a * D2 (L (ebasis a)) (ebasis d) c := fun c =>
      vec_apply_eq_sum ((D2.comp L).flip (ebasis d)) (A (ebasis b)) c
    have hLAb : L (A (ebasis b)) = ebasis b := by
      rw [← ContinuousLinearMap.comp_apply, hLA, ContinuousLinearMap.id_apply]
    simp only [liftKappa, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hLAb, hlin c, Finset.mul_sum, hLAb]
    exact Finset.sum_congr rfl fun a _ => by ring
  · intro b d
    exact Finset.sum_congr rfl fun c _ => by rw [hsymm]

end Lift

end Bracket

/-! ### The null quadratic form, the cosphere weights and chart patching -/

section Charts

variable {m : ℕ}

/-- `q_g(x, ξ) = Σ_{a,c} g^{ac}(x) ξ_a ξ_c` for an inverse-metric field `g⁻¹`. -/
def qForm (ginv : (Fin m → ℝ) → Fin m → Fin m → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  ∑ a, ∑ c, ginv z.1 a c * z.2 a * z.2 c

/-- The inverse of the pulled-back metric, `(φ^*g)⁻¹(y) = Dψ(φ y) g⁻¹(φ y) Dψ(φ y)ᵀ`, in components
`Σ_{a,a'} ∂_aψ^c g^{aa'} ∂_{a'}ψ^d`. -/
def pullbackInv (φ ψ : (Fin m → ℝ) → (Fin m → ℝ)) (ginv : (Fin m → ℝ) → Fin m → Fin m → ℝ)
    (y : Fin m → ℝ) (c d : Fin m) : ℝ :=
  ∑ a, ∑ a', fderiv ℝ ψ (φ y) (ebasis a) c * ginv (φ y) a a' * fderiv ℝ ψ (φ y) (ebasis a') d

/-- **`q_g ∘ Φ = q_{φ^*g}`**: the null quadratic form is carried by the cotangent lift to the null
quadratic form of the pulled-back metric. -/
theorem qForm_cotangentLift (φ ψ : (Fin m → ℝ) → (Fin m → ℝ))
    (ginv : (Fin m → ℝ) → Fin m → Fin m → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    qForm ginv (cotangentLift φ ψ z) = qForm (pullbackInv φ ψ ginv) z := by
  obtain ⟨y, η⟩ := z
  set M : Fin m → Fin m → ℝ := fun c a => fderiv ℝ ψ (φ y) (ebasis a) c
  have lhs : qForm ginv (cotangentLift φ ψ (y, η))
      = ∑ a, ∑ a', ∑ c, ∑ d, ginv (φ y) a a' * M c a * M d a' * η c * η d := by
    simp only [qForm, cotangentLift, M]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have rhs : qForm (pullbackInv φ ψ ginv) (y, η)
      = ∑ c, ∑ d, ∑ a, ∑ a', ginv (φ y) a a' * M c a * M d a' * η c * η d := by
    simp only [qForm, pullbackInv, M]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a' _ => by ring
  rw [lhs, rhs]
  have step1 : ∀ a, ∑ a', ∑ c, ∑ d, ginv (φ y) a a' * M c a * M d a' * η c * η d
      = ∑ c, ∑ d, ∑ a', ginv (φ y) a a' * M c a * M d a' * η c * η d := fun a => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp only [step1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **Null covectors correspond**: `q_g(Φ(y, η)) = 0 ↔ q_{φ^*g}(y, η) = 0`. -/
theorem null_iff_cotangentLift (φ ψ : (Fin m → ℝ) → (Fin m → ℝ))
    (ginv : (Fin m → ℝ) → Fin m → Fin m → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    qForm ginv (cotangentLift φ ψ z) = 0 ↔ qForm (pullbackInv φ ψ ginv) z = 0 := by
  rw [qForm_cotangentLift]

/-- The cotangent lift is linear on each fibre. -/
lemma cotangentLift_smul (φ ψ : (Fin m → ℝ) → (Fin m → ℝ)) (y η : Fin m → ℝ) (t : ℝ) :
    cotangentLift φ ψ (y, t • η) = (φ y, t • (cotangentLift φ ψ (y, η)).2) := by
  ext a
  · rfl
  · simp only [cotangentLift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- A degree-two homogeneous observable is `‖ξ‖²` times its value at `ξ/‖ξ‖`. -/
theorem homog_two_unit {β : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hβ : ∀ x ξ (t : ℝ), 0 < t → β (x, t • ξ) = t ^ 2 * β (x, ξ)) {x ξ : Fin m → ℝ}
    (hξ : ξ ≠ 0) : β (x, ξ) = ‖ξ‖ ^ 2 * β (x, ‖ξ‖⁻¹ • ξ) := by
  rw [← hβ x _ _ (norm_pos_iff.mpr hξ), smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ)]

/-- **The two unit-sphere realizations differ by the weight `|Dψᵀη|²`** (the Remark after
Theorem 1): for a degree-two observable `β`, a nonzero covector `η` at `y` and its image
`ξ = Dψᵀη` at `φ y`, `‖η‖² β(Φ(y, η̂)) = ‖ξ‖² β(φ y, ξ̂)`. -/
theorem unit_realization_weight {β : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (hβ : ∀ x ξ (t : ℝ), 0 < t → β (x, t • ξ) = t ^ 2 * β (x, ξ))
    (φ ψ : (Fin m → ℝ) → (Fin m → ℝ)) {y η : Fin m → ℝ} (hη : η ≠ 0)
    (hξ : (cotangentLift φ ψ (y, η)).2 ≠ 0) :
    ‖η‖ ^ 2 * β (cotangentLift φ ψ (y, ‖η‖⁻¹ • η))
      = ‖(cotangentLift φ ψ (y, η)).2‖ ^ 2
        * β (φ y, ‖(cotangentLift φ ψ (y, η)).2‖⁻¹ • (cotangentLift φ ψ (y, η)).2) := by
  have hn : 0 < ‖η‖ := norm_pos_iff.mpr hη
  rw [← homog_two_unit hβ hξ, cotangentLift_smul,
    hβ _ _ _ (inv_pos.mpr hn), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul]

/-- The cotangent lift of a `C²` chart map is continuous. -/
lemma continuous_cotangentLift {φ ψ : (Fin m → ℝ) → (Fin m → ℝ)} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 ψ) : Continuous (cotangentLift φ ψ) := by
  have hDψ : Continuous fun z : (Fin m → ℝ) × (Fin m → ℝ) => fderiv ℝ ψ (φ z.1) :=
    (hψ.continuous_fderiv (by norm_num)).comp (hφ.continuous.comp continuous_fst)
  refine (hφ.continuous.comp continuous_fst).prodMk (continuous_pi fun a => ?_)
  refine continuous_finsetSum _ fun c _ => ?_
  exact ((continuous_apply c).comp (hDψ.clm_apply continuous_const)).mul
    ((continuous_apply c).comp continuous_snd)

/-- The Poisson bracket of any two functions is measurable. -/
lemma measurable_poissonBracket (F H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) :
    Measurable (poissonBracket F H) := by
  unfold poissonBracket dxP dξP
  exact Finset.measurable_sum _ fun a _ =>
    ((measurable_fderiv_apply_const ℝ F _).mul (measurable_fderiv_apply_const ℝ H _)).sub
      ((measurable_fderiv_apply_const ℝ F _).mul (measurable_fderiv_apply_const ℝ H _))

/-- **Chart patching of the transport functional**: for a `C²` chart transition `φ` with inverse
`ψ`, `∫ {F ∘ Φ, H ∘ Φ} dν = ∫ {F, H} d(Φ_* ν)` whenever `F`, `H` are differentiable on the image of
`ν`-almost every covector. -/
theorem bracket_integral_chart_invariant {φ ψ : (Fin m → ℝ) → (Fin m → ℝ)} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 ψ) (hψφ : ∀ y, ψ (φ y) = y) (hφψ : ∀ x, φ (ψ x) = x)
    {F H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (ν : Measure ((Fin m → ℝ) × (Fin m → ℝ)))
    (hdiff : ∀ᵐ z ∂ν, DifferentiableAt ℝ F (cotangentLift φ ψ z) ∧
      DifferentiableAt ℝ H (cotangentLift φ ψ z)) :
    ∫ z, poissonBracket (F ∘ cotangentLift φ ψ) (H ∘ cotangentLift φ ψ) z ∂ν
      = ∫ w, poissonBracket F H w ∂(ν.map (cotangentLift φ ψ)) := by
  rw [integral_map (continuous_cotangentLift hφ hψ).aemeasurable
    (measurable_poissonBracket F H).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hdiff] with z hz
  obtain ⟨y, η⟩ := z
  exact poissonBracket_cotangentLift (hφ.differentiable (by norm_num) y) hψ.contDiffAt (hψφ y)
    (Eventually.of_forall hφψ) hz.1 hz.2

/-- **The transport functional is chart invariant**: with `μ = Φ_* ν`, the bracket of the pulled
back null form `q_{φ^*g} = q_g ∘ Φ` with the transformed symbol `a ∘ Φ` integrates against `ν` to
`∫ {q_g, a} dμ`. -/
theorem transport_chart_invariant {φ ψ : (Fin m → ℝ) → (Fin m → ℝ)} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 ψ) (hψφ : ∀ y, ψ (φ y) = y) (hφψ : ∀ x, φ (ψ x) = x)
    {ginv : (Fin m → ℝ) → Fin m → Fin m → ℝ} {a : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    (ν : Measure ((Fin m → ℝ) × (Fin m → ℝ)))
    (hdiff : ∀ᵐ z ∂ν, DifferentiableAt ℝ (qForm ginv) (cotangentLift φ ψ z) ∧
      DifferentiableAt ℝ a (cotangentLift φ ψ z)) :
    ∫ z, poissonBracket (qForm (pullbackInv φ ψ ginv)) (a ∘ cotangentLift φ ψ) z ∂ν
      = ∫ w, poissonBracket (qForm ginv) a w ∂(ν.map (cotangentLift φ ψ)) := by
  have hq : qForm (pullbackInv φ ψ ginv) = qForm ginv ∘ cotangentLift φ ψ :=
    funext fun z => (qForm_cotangentLift φ ψ ginv z).symm
  rw [hq]
  exact bracket_integral_chart_invariant hφ hψ hψφ hφψ ν hdiff

end Charts

/-! ### The null-dust stress and the dominant energy condition -/

section Stress

open Matrix

variable {m : ℕ} [NeZero m]

/-- The effective stress density `¼ ξ_α ξ_β` carried by a null covector. -/
def effStress (ξ : Cov m) (α β : Fin m) : ℝ := (1 / 4) * ξ α * ξ β

/-- `T(v, w) = Σ_{α,β} ¼ ξ_α ξ_β v^α w^β = ¼ ξ(v) ξ(w)`. -/
lemma effStress_pair (ξ v w : Cov m) :
    ∑ α, ∑ β, effStress ξ α β * v α * w β = (1 / 4) * (ξ ⬝ᵥ v) * (ξ ⬝ᵥ w) := by
  simp only [effStress, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring

/-- A future-directed causal vector of `b`: `b(v, v) ≤ 0` and `b(v, T₀) < 0` for the frame time
`T₀` of `b`. -/
def IsFutureCausal (b : LorentzMetric m) (v : Cov m) : Prop :=
  v ⬝ᵥ (b.mat *ᵥ v) ≤ 0 ∧ v ⬝ᵥ (b.mat *ᵥ frameTime b) < 0

lemma mat_pairing_frame (b : LorentzMetric m) (v w : Cov m) :
    v ⬝ᵥ (b.mat *ᵥ w) = bdot (b.frame *ᵥ v) (b.frame *ᵥ w) := by
  rw [b.mat_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_bmat_mulVec]

lemma isFutureCausal_iff_frame (b : LorentzMetric m) (v : Cov m) :
    IsFutureCausal b v ↔ qb (b.frame *ᵥ v) ≤ 0 ∧ 0 < (b.frame *ᵥ v) 0 := by
  rw [IsFutureCausal, mat_pairing_frame, mat_pairing_frame, frame_mulVec_frameTime, qb]
  have : bdot (b.frame *ᵥ v) (Pi.single 0 1) = -(b.frame *ᵥ v) 0 := by
    simp [bdot, Pi.single_apply, η]
  rw [this, neg_lt_zero]

/-- In Minkowski space a null covector pairs with a future causal vector with the sign of its
time component: `x₀ · x(V) ≥ 0`. -/
lemma minkowski_time_pairing_nonneg {x V : Cov m} (hx : qb x = 0) (hV : qb V ≤ 0)
    (hV0 : 0 ≤ V 0) : 0 ≤ x 0 * (x ⬝ᵥ V) := by
  have hsplit : ∀ f : Fin m → ℝ, ∑ i, f i = f 0 + ∑ i ∈ Finset.univ.erase 0, f i :=
    fun f => (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  rw [qb_eq_sum_sq, hsplit] at hx hV
  rw [dotProduct, hsplit]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : Fin m)) x V
  set A := ∑ i ∈ Finset.univ.erase 0, x i ^ 2
  set B := ∑ i ∈ Finset.univ.erase 0, V i ^ 2
  set C := ∑ i ∈ Finset.univ.erase 0, x i * V i
  have hA : A = x 0 ^ 2 := by linarith
  have hB : B ≤ V 0 ^ 2 := by linarith
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg (V i)
  rw [hA] at hCS
  have h1 : (x 0 * C) ^ 2 ≤ (x 0 ^ 2 * V 0) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hB (sq_nonneg (x 0 ^ 2))
    nlinarith
  have h2 : 0 ≤ x 0 ^ 2 * V 0 := mul_nonneg (sq_nonneg _) hV0
  have h3 : -(x 0 ^ 2 * V 0) ≤ x 0 * C := by
    by_contra hlt
    push Not at hlt
    have : (x 0 ^ 2 * V 0) ^ 2 < (x 0 * C) ^ 2 := by nlinarith
    linarith
  nlinarith

/-- **Dominant energy condition in Minkowski space**: for a null covector `x` and future causal
`V`, `W`, `x(V) x(W) ≥ 0`. -/
lemma minkowski_dominant {x V W : Cov m} (hx : qb x = 0) (hV : qb V ≤ 0) (hW : qb W ≤ 0)
    (hV0 : 0 < V 0) (hW0 : 0 < W 0) : 0 ≤ (x ⬝ᵥ V) * (x ⬝ᵥ W) := by
  by_cases hx0 : x 0 = 0
  · have : x = 0 := by
      by_contra hne; exact time_ne_zero_of_null hx hne hx0
    simp [this]
  · have h1 := minkowski_time_pairing_nonneg hx hV hV0.le
    have h2 := minkowski_time_pairing_nonneg hx hW hW0.le
    have h3 : 0 ≤ x 0 ^ 2 * ((x ⬝ᵥ V) * (x ⬝ᵥ W)) := by nlinarith
    have hpos : 0 < x 0 ^ 2 := by positivity
    nlinarith

/-- **The null-dust stress (first identity of `(M2)`, pointwise form)**: for a `b`-null covector
`ξ`, the stress density `¼ ξ_α ξ_β` is symmetric, trace-free with respect to `b⁻¹`, and satisfies
the dominant energy condition `T(v, w) ≥ 0` for all future causal `v`, `w`. -/
theorem nullDust_stress (b : LorentzMetric m) {ξ : Cov m} (hq : qb_g b ξ = 0) :
    (∀ α β, effStress ξ α β = effStress ξ β α) ∧
      ∑ α, ∑ β, b.inv α β * effStress ξ α β = 0 ∧
      ∀ v w, IsFutureCausal b v → IsFutureCausal b w →
        0 ≤ ∑ α, ∑ β, effStress ξ α β * v α * w β := by
  refine ⟨fun α β => by simp only [effStress]; ring, ?_, fun v w hv hw => ?_⟩
  · have : ∑ α, ∑ β, b.inv α β * effStress ξ α β = (1 / 4) * qb_g b ξ := by
      simp only [effStress, qb_g, qbI, bdotI, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [this, hq, mul_zero]
  · rw [effStress_pair, pairing_frame b ξ v, pairing_frame b ξ w]
    rw [isFutureCausal_iff_frame] at hv hw
    have hx : qb (b.frame⁻¹ᵀ *ᵥ ξ) = 0 := by rw [← qb_g_frame]; exact hq
    have := minkowski_dominant hx hv.1 hw.1 hv.2 hw.2
    nlinarith

/-- **Integrated dominant energy condition**: for a measure supported on the null cone of the
metric field `g` and future causal vector fields `v`, `w`,
`∫ ¼ ξ(v) ξ(w) dμ ≥ 0`. -/
theorem stress_dominant_integral (g : (Fin m → ℝ) → LorentzMetric m)
    (μ : Measure ((Fin m → ℝ) × (Fin m → ℝ))) (hnull : ∀ᵐ z ∂μ, qb_g (g z.1) z.2 = 0)
    (v w : (Fin m → ℝ) → (Fin m → ℝ)) (hv : ∀ x, IsFutureCausal (g x) (v x))
    (hw : ∀ x, IsFutureCausal (g x) (w x)) :
    0 ≤ ∫ z, ∑ α, ∑ β, effStress z.2 α β * v z.1 α * w z.1 β ∂μ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hnull] with z hz
  exact (nullDust_stress (g z.1) hz).2.2 _ _ (hv z.1) (hw z.1)

end Stress

/-! ### Theorem 1 -/

section Main

/-- Symbols of the transport law: `a(x, ξ)` smooth off `ξ = 0`, positively homogeneous of degree one
in `ξ`, and compactly supported in `x`. -/
structure IsTransportSymbol {m : ℕ} (a : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ a {z | z.2 ≠ 0}
  homog : ∀ x ξ (t : ℝ), 0 < t → a (x, t • ξ) = t * a (x, ξ)
  compact_x : ∃ R, ∀ x ξ, R < ‖x‖ → a (x, ξ) = 0

/-- **The external analytic inputs of Theorem 1** in one chart: the smooth limit metric `g`; the
scalar measure `μ = ¼ j_g trp M` obtained from Gérard's `L²` defect measure `M` of `Λh` by the
`(M5)` trace (Prop. stress), carried by Euclidean unit covectors on the null cone `{q_g = 0}`
and finite on compacts; and, for every transport symbol `a`, the two-variation identity
`(M8)` of Prop. M8: the cubic term converges to `2∫{q_g, a} dμ` (because
`½⟨[L_g, 𝒜]h, h⟩ → −∫{q_g, a} dμ`), and by Lemma M11(1),(3) it is the difference
`I_i(ζ₁) − I_i(ζ₂) + o(1)` of two localized cubics, each with shrinking-ball data and the flat
extraction of Prop. good. -/
structure HarmonicMicrolocalHypothesis (m : ℕ) [NeZero m] (p q : ℝ) where
  g : (Fin m → ℝ) → LorentzMetric m
  inv_smooth : ContDiff ℝ ∞ fun x => matVec (g x).inv
  μ : Measure ((Fin m → ℝ) × (Fin m → ℝ))
  finite_compact : ∀ K, IsCompact K → μ K < ⊤
  euclid_unit : ∀ᵐ z ∂μ, ∑ a, z.2 a ^ 2 = 1
  null_support : ∀ᵐ z ∂μ, qb_g (g z.1) z.2 = 0
  two_variations : ∀ a, IsTransportSymbol a →
    ∃ (cubic : ℕ → ℝ) (S₁ S₂ : ShrinkingBallData m p q),
      Nonempty (GoodBallExtraction S₁) ∧ Nonempty (GoodBallExtraction S₂) ∧
      Tendsto cubic atTop (𝓝 (2 * ∫ z, poissonBracket (qForm fun x => (g x).inv) a z ∂μ)) ∧
      Tendsto (fun i => cubic i - (S₁.Cubic i - S₂.Cubic i)) atTop (𝓝 0)

namespace HarmonicMicrolocalHypothesis

variable {m : ℕ} [NeZero m] {p q : ℝ} (Hy : HarmonicMicrolocalHypothesis m p q)

/-- **Theorem 1, `(M2)`, transport**: `∫ {q_g, a} dμ = 0` for every transport symbol `a`. The
cubic of `(M8)` tends to `2∫{q_g, a} dμ` and, being `I_i(ζ₁) − I_i(ζ₂) + o(1)`, also to `0` by
`shrinkingBall_cubic_tendsto_zero` (bad balls, freezing, Prop. good and the flat lemma). -/
theorem transport_equation {a : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (ha : IsTransportSymbol a) :
    ∫ z, poissonBracket (qForm fun x => (Hy.g x).inv) a z ∂Hy.μ = 0 := by
  obtain ⟨cubic, S₁, S₂, ⟨X₁⟩, ⟨X₂⟩, hlim, hdiff⟩ := Hy.two_variations a ha
  have h₁ := S₁.shrinkingBall_cubic_tendsto_zero X₁
  have h₂ := S₂.shrinkingBall_cubic_tendsto_zero X₂
  have h0 : Tendsto cubic atTop (𝓝 0) := by
    have := hdiff.add (h₁.sub h₂)
    simp only [sub_zero, add_zero, sub_add_cancel] at this
    exact this
  have := tendsto_nhds_unique hlim h0
  linarith

/-- **Theorem 1, `(M2)`, stress side**: `μ`-almost every covector is null, and the null-dust stress
`¼ ξ_α ξ_β` is symmetric, `g⁻¹`-trace-free and satisfies the dominant energy condition; the
integrated stress paired with future causal fields is nonnegative. -/
theorem stress_form :
    (∀ᵐ z ∂Hy.μ, (∀ α β, effStress z.2 α β = effStress z.2 β α) ∧
      ∑ α, ∑ β, (Hy.g z.1).inv α β * effStress z.2 α β = 0 ∧
      ∀ v w, IsFutureCausal (Hy.g z.1) v → IsFutureCausal (Hy.g z.1) w →
        0 ≤ ∑ α, ∑ β, effStress z.2 α β * v α * w β) ∧
    ∀ v w : (Fin m → ℝ) → (Fin m → ℝ), (∀ x, IsFutureCausal (Hy.g x) (v x)) →
      (∀ x, IsFutureCausal (Hy.g x) (w x)) →
      0 ≤ ∫ z, ∑ α, ∑ β, effStress z.2 α β * v z.1 α * w z.1 β ∂Hy.μ :=
  ⟨by filter_upwards [Hy.null_support] with z hz; exact nullDust_stress _ hz,
    fun v w hv hw => stress_dominant_integral Hy.g Hy.μ Hy.null_support v w hv hw⟩

end HarmonicMicrolocalHypothesis

end Main

/-! ### The bracket with a constant metric -/

section ConstantMetric

variable {m : ℕ}

/-- For a constant inverse metric, `∂_x q = 0` and `∂_{ξ_b} q = Σ_c G_bc ξ_c + Σ_a G_ab ξ_a`. -/
theorem qForm_const_partials (G : Fin m → Fin m → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    DifferentiableAt ℝ (qForm fun _ => G) z ∧ (∀ b, dxP (qForm fun _ => G) z b = 0) ∧
      ∀ b, dξP (qForm fun _ => G) z b = ∑ c, G b c * z.2 c + ∑ a, G a b * z.2 a := by
  have hs : ∀ a, HasFDerivAt (fun w : (Fin m → ℝ) × (Fin m → ℝ) => w.2 a)
      ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)) z := fun a =>
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin m => ℝ) a z.2).comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hterm : ∀ a c, HasFDerivAt (fun w : (Fin m → ℝ) × (Fin m → ℝ) => G a c * w.2 a * w.2 c)
      ((G a c * z.2 a) • ((ContinuousLinearMap.proj c).comp (ContinuousLinearMap.snd ℝ _ _))
        + z.2 c • (G a c • ((ContinuousLinearMap.proj a).comp
          (ContinuousLinearMap.snd ℝ _ _)))) z := fun a c =>
    ((hs a).const_mul (G a c)).fun_mul (hs c)
  have hq := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) => hterm a c
  have hD := hq.fderiv
  refine ⟨hq.differentiableAt, fun b => ?_, fun b => ?_⟩
  · rw [dxP]
    change fderiv ℝ (fun w : (Fin m → ℝ) × (Fin m → ℝ) => ∑ a, ∑ c, G a c * w.2 a * w.2 c) z
      (ebasis b, 0) = 0
    rw [hD]; simp
  · rw [dξP]
    change fderiv ℝ (fun w : (Fin m → ℝ) × (Fin m → ℝ) => ∑ a, ∑ c, G a c * w.2 a * w.2 c) z
      (0, ebasis b) = _
    rw [hD]
    simp [Pi.single_apply, Finset.sum_add_distrib, mul_comm, mul_left_comm]
    exact add_comm _ _

/-- **The bracket with a constant symmetric metric**: `{q_G, a}(x, ξ) = 2 Da(x, ξ)(Gξ, 0)`, the
derivative of `a` along the null geodesic direction `ξ^♯ = Gξ`. -/
theorem poissonBracket_qForm_const {G : Fin m → Fin m → ℝ} (hG : ∀ a c, G a c = G c a)
    {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    poissonBracket (qForm fun _ => G) F z = 2 * fderiv ℝ F z (fun b => ∑ c, G b c * z.2 c, 0) := by
  obtain ⟨-, hx, hξ⟩ := qForm_const_partials G z
  unfold poissonBracket
  simp only [hx, hξ, zero_mul, sub_zero]
  rw [fderiv_prod_split]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : ∑ a, G a b * z.2 a = ∑ c, G b c * z.2 c :=
    Finset.sum_congr rfl fun a _ => by rw [hG]
  rw [this, dxP]; ring

end ConstantMetric

/-! ### A geometric-optics null-dust witness -/

section Witness

open Matrix

/-- The Euclidean unit null covector `ξ̂ = (1, 1, 0, 0)/√2` of Minkowski space. -/
def xiHat : Cov 4 := (Real.sqrt 2)⁻¹ • ξ4

lemma sqrt_two_inv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

lemma xiHat_euclid : ∑ a, xiHat a ^ 2 = 1 := by
  simp only [xiHat, Pi.smul_apply, smul_eq_mul, mul_pow, Fin.sum_univ_four, sqrt_two_inv_sq]
  simp [ξ4]; norm_num

lemma qb_g_xiHat : qb_g minkowskiMetric xiHat = 0 := by
  rw [qb_g_minkowski]
  have : qb xiHat = ((Real.sqrt 2)⁻¹) ^ 2 * qb ξ4 := by
    simp only [qb, bdot, xiHat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this, qb_ξ4, mul_zero]

lemma xiHat_zero : xiHat 0 = (Real.sqrt 2)⁻¹ := by simp [xiHat, ξ4]

lemma xiHat_ne_zero : xiHat ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [xiHat_zero] at this
  simp at this

/-- The null geodesic direction `u = η ξ̂`. -/
def uRay : Cov 4 := (bmat : Mat 4) *ᵥ xiHat

lemma uRay_zero : uRay 0 = -(Real.sqrt 2)⁻¹ := by
  simp [uRay, bmat_eq_diagonal, mulVec_diagonal, η, xiHat_zero]

lemma uRay_norm_pos : 0 < ‖uRay‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have := congrFun h 0
  rw [uRay_zero] at this
  simp at this

/-- The null ray `t ↦ (t u, ξ̂)` in `T*ℝ⁴`. -/
def rayCurve (t : ℝ) : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (t • uRay, xiHat)

lemma continuous_rayCurve : Continuous rayCurve :=
  (continuous_id.smul continuous_const).prodMk continuous_const

/-- **The geometric-optics null-dust measure**: Lebesgue measure along the null ray, carried by
the single Euclidean unit null covector `ξ̂`. -/
def rayMeasure : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := Measure.map rayCurve volume

lemma rayMeasure_snd : ∀ᵐ z ∂rayMeasure, z.2 = xiHat :=
  (ae_map_iff continuous_rayCurve.aemeasurable
    (isClosed_eq continuous_snd continuous_const).measurableSet).mpr
    (ae_of_all _ fun _ => rfl)

lemma rayMeasure_finite_compact (K : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ))) (hK : IsCompact K) :
    rayMeasure K < ⊤ := by
  rw [rayMeasure, Measure.map_apply continuous_rayCurve.measurable hK.isClosed.measurableSet]
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : (Fin 4 → ℝ) × (Fin 4 → ℝ))).mp
    hK.isBounded
  refine lt_of_le_of_lt (measure_mono fun t ht => ?_) (measure_closedBall_lt_top (x := (0 : ℝ))
    (r := r / ‖uRay‖))
  have h1 := hr ht
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : ‖t • uRay‖ ≤ r := (norm_fst_le _).trans h1
  rw [norm_smul, Real.norm_eq_abs] at h2
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, le_div_iff₀ uRay_norm_pos]
  exact h2

/-- **`∫ {q_η, a} dμ = 0` along the null ray**: the bracket is `2 d/dt a(γ(t))`, whose integral
vanishes because `a` has compact support in `x`. -/
theorem rayMeasure_bracket_zero {a : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (ha : IsTransportSymbol a) :
    ∫ z, poissonBracket (qForm fun _ => (bmat : Mat 4)) a z ∂rayMeasure = 0 := by
  have hopen : IsOpen {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | z.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hmem : ∀ t, rayCurve t ∈ {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | z.2 ≠ 0} :=
    fun _ => xiHat_ne_zero
  have hdiff : ∀ t, DifferentiableAt ℝ a (rayCurve t) := fun t =>
    (ha.smooth.contDiffAt (hopen.mem_nhds (hmem t))).differentiableAt (by simp)
  set f' : ℝ → ℝ := fun t => fderiv ℝ a (rayCurve t) (uRay, 0)
  have hγ : ∀ t, HasDerivAt rayCurve (uRay, 0) t := fun t => by
    have h := ((hasDerivAt_id t).smul_const uRay).prodMk (hasDerivAt_const t xiHat)
    rw [one_smul] at h
    exact h
  have hderiv : ∀ t, HasDerivAt (fun s => a (rayCurve s)) (f' t) t := fun t =>
    (hdiff t).hasFDerivAt.comp_hasDerivAt t (hγ t)
  -- compact support of `a ∘ γ` and of its derivative
  obtain ⟨R, hR⟩ := ha.compact_x
  set T := (|R| + 1) / ‖uRay‖
  have hfar : ∀ t, t ∉ closedBall (0 : ℝ) T → R < ‖(rayCurve t).1‖ := fun t ht => by
    rw [mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at ht
    simp only [rayCurve, norm_smul, Real.norm_eq_abs]
    have : (|R| + 1) / ‖uRay‖ * ‖uRay‖ < |t| * ‖uRay‖ :=
      mul_lt_mul_of_pos_right ht uRay_norm_pos
    rw [div_mul_cancel₀ _ uRay_norm_pos.ne'] at this
    linarith [le_abs_self R]
  have hzero : ∀ t, t ∉ closedBall (0 : ℝ) T → a (rayCurve t) = 0 := fun t ht =>
    hR _ _ (hfar t ht)
  have hzero' : ∀ t, t ∉ closedBall (0 : ℝ) T → f' t = 0 := fun t ht => by
    have hev : a =ᶠ[𝓝 (rayCurve t)] fun _ => 0 := by
      have hO : IsOpen {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | R < ‖z.1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
      filter_upwards [hO.mem_nhds (hfar t ht)] with z hz using hR z.1 z.2 hz
    simp only [f', hev.fderiv_eq]
    simp
  have hcont : ContinuousOn (fderiv ℝ a) {z : (Fin 4 → ℝ) × (Fin 4 → ℝ) | z.2 ≠ 0} :=
    ha.smooth.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hf'c : Continuous f' :=
    (hcont.comp_continuous continuous_rayCurve hmem).clm_apply continuous_const
  have hfc : Continuous fun t => a (rayCurve t) :=
    ha.smooth.continuousOn.comp_continuous continuous_rayCurve hmem
  have hf'i : Integrable f' := hf'c.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 T) hzero')
  have hfi : Integrable fun t => a (rayCurve t) := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 T) hzero)
  have hFTC := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'i hfi
  rw [rayMeasure, integral_map continuous_rayCurve.aemeasurable
    (measurable_poissonBracket _ _).aestronglyMeasurable]
  have hpt : ∀ t, poissonBracket (qForm fun _ => (bmat : Mat 4)) a (rayCurve t) = 2 * f' t :=
    fun t => by
      rw [poissonBracket_qForm_const (fun a c => bmat_symM a c)]
      rfl
  simp only [hpt]
  rw [integral_const_mul, hFTC, mul_zero]

/-- **The null-dust witness of Theorem 1**: Minkowski space, the null-ray measure, and for every
transport symbol the trivially vanishing cubic split into two copies of `witnessBallData`. -/
def nullDustHypothesis : HarmonicMicrolocalHypothesis 4 4 6 where
  g := fun _ => minkowskiMetric
  inv_smooth := contDiff_const
  μ := rayMeasure
  finite_compact := rayMeasure_finite_compact
  euclid_unit := rayMeasure_snd.mono fun z hz => by rw [hz]; exact xiHat_euclid
  null_support := rayMeasure_snd.mono fun z hz => by rw [hz]; exact qb_g_xiHat
  two_variations := fun a ha => ⟨fun _ => 0, witnessBallData, witnessBallData,
    ⟨witnessExtraction⟩, ⟨witnessExtraction⟩, by
      have h := rayMeasure_bracket_zero ha
      rw [show (qForm fun x => ((fun _ => (minkowskiMetric : LorentzMetric 4)) x).inv)
        = qForm fun _ => (bmat : Mat 4) from rfl, h, mul_zero]
      exact tendsto_const_nhds, by simp⟩

/-- A nonzero transport symbol: `a(x, ξ) = χ(x) ξ₀` with a bump `χ`. -/
theorem exists_transport_symbol :
    ∃ a : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ, IsTransportSymbol a ∧ a (0, Pi.single 0 1) = 1 := by
  set χ := stdBump (E := Fin 4 → ℝ) 1 2 one_pos one_lt_two
  refine ⟨fun z => χ z.1 * z.2 0, ⟨?_, fun x ξ t _ => ?_, ⟨2, fun x ξ hx => ?_⟩⟩, ?_⟩
  · exact (((stdBump_contDiff 1 2 one_pos one_lt_two).comp contDiff_fst).mul
      ((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (n := ∞) 0).comp
        contDiff_snd)).contDiffOn
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    simp [this]
  · simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]

/-- **`HarmonicMicrolocalHypothesis` is satisfiable by a genuine null dust**: the null-ray measure
is nonzero, every covector in its support is the null covector `ξ̂` with `T₀₀ = ¼ ξ̂₀² = 1/8 > 0`,
and `transport_equation` holds for it (here also checked directly). -/
theorem exists_null_dust_witness :
    ∃ Hy : HarmonicMicrolocalHypothesis 4 4 6, Hy.μ ≠ 0 ∧
      (∀ᵐ z ∂Hy.μ, qb_g (Hy.g z.1) z.2 = 0 ∧ effStress z.2 0 0 = 1 / 8) ∧
      ∀ a, IsTransportSymbol a → ∫ z, poissonBracket (qForm fun x => (Hy.g x).inv) a z ∂Hy.μ = 0 := by
  refine ⟨nullDustHypothesis, ?_, ?_, fun a ha => nullDustHypothesis.transport_equation ha⟩
  · show Measure.map rayCurve volume ≠ 0
    rw [Measure.map_ne_zero_iff continuous_rayCurve.aemeasurable]
    exact NeZero.ne volume
  · filter_upwards [rayMeasure_snd] with z hz
    refine ⟨by rw [hz]; exact qb_g_xiHat, ?_⟩
    rw [hz, effStress, xiHat_zero]
    have := sqrt_two_inv_sq
    rw [sq] at this
    rw [mul_assoc, this]; norm_num

end Witness

end VacuumTransport

end
