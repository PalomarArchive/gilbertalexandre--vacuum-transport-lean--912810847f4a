module

public import VacuumTransport.Controls.SingleCap
public import VacuumTransport.HarmonicAnalysis.AngularPrincipal
public import VacuumTransport.HarmonicAnalysis.AngularWindow

/-!
# Non-attainability of the fourth-order current in the third control

Bounded completed `L³` fields control the same single moving cap tests that
detect the quartic normal derivative. This applies to every extraction
of the actual normalized fields from (M9).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

namespace Control3


open scoped Matrix
local notation "E" => EuclideanSpace ℝ (Fin 4)

private lemma dot_norm (x : E) : toCov x ⬝ᵥ toCov x = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [dotProduct,toCov,pow_two]

private def centre : E := WithLp.toLp 2 north

private lemma centre_unit : ‖centre‖ = 1 := by
  have h : ‖centre‖^2 = 1 := (dot_norm centre).symm.trans north_unit
  nlinarith [norm_nonneg centre]

private def pullWindow (x : E) : ℝ := window (toCov x)

private lemma smooth_pull : ContDiff ℝ ∞ pullWindow :=
  smooth_window.comp (by unfold toCov; fun_prop)

private lemma support_pull : Function.support pullWindow ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (supported (by rw [dot_norm]; nlinarith))

private def high : AngularFn 4 :=
  ⟨fun _ n => cut (toCov n - north),
    (smooth_cut.comp (f := fun p : E × E => toCov p.2 - north)
      (by unfold toCov; fun_prop)).contDiffOn⟩

/-- The component selected by the three (1,1)-entries. -/
def componentTest (Ψ : AngularFn 4) : TensorTest :=
  fun e n U V W => ↑(Ψ.val (WithLp.toLp 2 e) (WithLp.toLp 2 n) * U 1 1 * V 1 1 * W 1 1)

private lemma cap_component (δ : ℝ) :
    componentTest (high.lowWindow smooth_pull δ centre) = cap δ := rfl

/-- Uniform control on the exact cap used by the fourth-order current,
for every realization of the trilinear functional. -/
theorem cap_action_bound (D : SepBands 4) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∀ K : ℤ,
      let σ := sepSym D.low D.band K (angularTest (fun e n =>
        window (δ⁻¹ • (toCov e - north)) * cut (toCov n - north)))
      (∃ T : L3Tri 4, RealizesTri σ T) ∧ ∀ T : L3Tri 4, RealizesTri σ T → ‖T‖ ≤ C := by
  obtain ⟨C,_,h⟩ := D.lowWindow_bound high smooth_pull support_pull
  refine ⟨C,fun δ hδ hd K => ⟨⟨_,D.realizes K (high.lowWindow smooth_pull δ centre)⟩,
    fun T hT => ?_⟩⟩
  rw [hT.unique (D.realizes K (high.lowWindow smooth_pull δ centre))]
  exact h centre_unit hδ hd K

theorem excludes_extraction {ι : Type*} {D : SepBands 4}
    {u : ℕ → ι → L3Field 4} {I : Filter ℕ} {G : Filter ℤ} [I.NeBot] [G.NeBot]
    (X : AngularExtraction D u I G) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖u i A‖ ≤ M)
    (A B C : ι) :
    ¬ ∀ (Ψ : AngularFn 4) (hΨ : componentTest Ψ ∈ tests),
      X.outer A B C Ψ = current ⟨componentTest Ψ,hΨ⟩ := by
  intro h
  obtain ⟨R,_,hR⟩ := X.lowWindow_bound hM hu high smooth_pull support_pull
  apply no_single_cap_bound
  refine ⟨max R (24*4^4),fun δ hδ hδ' => ?_⟩
  by_cases hd : δ ≤ 1/4
  · apply le_max_of_le_left
    have hb := hR A B C centre_unit hδ hd
    have hc : componentTest (high.lowWindow smooth_pull δ centre) ∈ tests :=
      (cap_component δ).symm ▸ cap_admissible hδ hδ'
    rw [h _ hc] at hb
    exact hb
  · apply le_max_of_le_right
    rw [cap_growth hδ hδ', div_le_iff₀ (pow_pos hδ 4)]
    have h₀ : (1/4:ℝ) ^ 4 ≤ δ ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (not_le.mp hd).le 4
    linarith

theorem excludes_M9 {ι : Type*} [Fintype ι] {p : ℝ}
    {C : (Fin 4 × ι) → (Fin 4 × ι) → ℂ}
    {B : ℕ → (Fin 4 × ι) → (Fin 4 × ι) → 𝓢(E, ℂ)} {w : ℕ → ι → 𝓢(E, ℂ)}
    (hp : 3 ≤ p) (H : Mixed.M9Sequence p C B w)
    {D : SepBands 4} {I : Filter ℕ} {G : Filter ℤ} [I.NeBot] [G.NeBot]
    (X : AngularExtraction D (normalized w) I G) (a b c : ι) :
    ¬ ∀ (Ψ : AngularFn 4) (hΨ : componentTest Ψ ∈ tests),
      X.outer a b c Ψ = current ⟨componentTest Ψ,hΨ⟩ := by
  obtain ⟨_,hM,hu⟩ := H.lambda_bound_norm hp
  exact excludes_extraction X hM hu a b c

end Control3

end VacuumTransport
