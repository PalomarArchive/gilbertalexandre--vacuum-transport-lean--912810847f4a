module

public import VacuumTransport.HarmonicAnalysis.JointAngular
public import VacuumTransport.HarmonicAnalysis.AngularPhases
public import VacuumTransport.HarmonicAnalysis.AngularTest
public import VacuumTransport.HarmonicAnalysis.JointProjections

/-!
# Lemma 17(3) for unrestricted joint angular profiles

Full-direction phase estimates on the two inputs give the uniform bound in
the test seminorm. A smooth cutoff in squared radius then gives the statement
for an arbitrary smooth real test on the product of the punctured spaces.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

lemma phaseChart_dirN (hm : 3 ≤ m) :
    ∃ C : ℝ, PhaseChart (dirN (m := m)) (fun _ => 1) C := by
  obtain ⟨C, hC, h⟩ := angularPhase_L3 hm
  have he : ∀ u : E, chartMode dirN (fun _ => 1) u = angularPhase u := by
    intro u
    funext ξ
    simp only [chartMode, angularPhase, dirN, one_mul]
  refine ⟨C, ?_, SlotSymbol.one, hC, fun u => ?_, fun u g hg => ?_⟩
  · exact measurable_of_continuousOn_compl_singleton 0 contDiffOn_phaseDirection.continuousOn
  · rw [he]
    exact ⟨(smooth_linearPhase u).comp_contDiffOn contDiffOn_phaseDirection,
      1, fun _ => (Circle.norm_coe _).le⟩
  · rw [he]
    exact h u g hg

/-- Lemma 17(3), with a uniform seminorm estimate for joint angular functions.
There is no tensor product hypothesis on the angular profile. -/
theorem sepAngular_joint (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℤ) (Ψ : E2 → ℂ) (B : ℝ), JointProfile Ψ (triOrder m) B →
      (∃ A : ℝ, TriSymbol (sepSym χ d K (fun ξ η => Ψ (jn (dirN ξ) (dirN η)))) A) ∧
      ∀ f g h : 𝓢(E, ℂ),
        ‖triForm (sepSym χ d K (fun ξ η => Ψ (jn (dirN ξ) (dirN η)))) f g h‖ₑ ≤
          ENNReal.ofReal (C * B) * eLpNorm (⇑f) 3 volume * eLpNorm (⇑g) 3 volume *
            eLpNorm (⇑h) 3 volume := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨D, hD⟩ := phaseChart_dirN hm
  obtain ⟨A, V, hV, hv⟩ := sep_trilinear_base hm1 hχ hd hc ha
  obtain ⟨J, hJ, hj⟩ := joint_chart_trilinear (m := m) hm1
  have := hD.nonneg
  refine ⟨J * V * D * D, by positivity, fun K Ψ B hΨ => ?_⟩
  have he : sepSym χ d K (fun ξ η => Ψ (jn (dirN ξ) (dirN η))) =
      fun ξ η => sepSym χ d K (fun _ _ => 1) ξ η * Ψ (pairChart dirN dirN ξ η) :=
    funext fun ξ => funext fun η => sepSym_eq_mul _ _ _ _ _ _
  rw [he]
  refine ⟨⟨_, (hv K).1.mul (hΨ.pullback (pairChart_measurable hD.meas hD.meas))⟩,
    fun f g h => ?_⟩
  have h' := hj (hv K).1 hV (hv K).2 hD hD hΨ SlotSymbol.one SlotSymbol.one SlotSymbol.one f g h
  simpa only [triFactors, chartTest, one_mul, mul_one, symbolOp_one_schwartz] using h'

/-- A smooth cutoff in squared radius, one near the unit sphere. -/
def unitShellBump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def unitShell (x : E) : ℝ := unitShellBump (‖x‖ ^ 2)

lemma unitShell_smooth : ContDiff ℝ ∞ (unitShell (m := m)) :=
  unitShellBump.contDiff.comp (contDiff_norm_sq ℝ)

lemma unitShell_one {x : E} (hx : ‖x‖ = 1) : unitShell x = 1 :=
  unitShellBump.one_of_mem_closedBall (by simp [hx, unitShellBump, mem_closedBall])

lemma unitShell_zero {x : E} (hx : ‖x‖ ^ 2 ≤ 1 / 2 ∨ 3 / 2 ≤ ‖x‖ ^ 2) :
    unitShell x = 0 := by
  apply unitShellBump.zero_of_le_dist
  rw [Real.dist_eq, le_abs]
  change (1 : ℝ) / 2 ≤ ‖x‖ ^ 2 - 1 ∨ 1 / 2 ≤ -(‖x‖ ^ 2 - 1)
  rcases hx with h | h
  · right; linarith
  · left; linarith

/-- Smooth extension on the ambient Euclidean space by cutting away both axes. -/
def angularExtension (Ψ : E → E → ℝ) (z : E2) : ℂ :=
  ((unitShell (pr₁ z) * unitShell (pr₂ z) * Ψ (pr₁ z) (pr₂ z) : ℝ) : ℂ)

lemma angularExtension_apply (Ψ : E → E → ℝ) (ξ η : E) :
    angularExtension Ψ (jn (dirN ξ) (dirN η)) = angularTest Ψ ξ η := by
  rw [angularExtension, pr₁_jn, pr₂_jn, angularTest]
  by_cases hξ : ξ = 0
  · have h0 : unitShell (0 : E) = 0 := unitShell_zero (Or.inl (by simp))
    simp [hξ, dirN, h0]
  by_cases hη : η = 0
  · have h0 : unitShell (0 : E) = 0 := unitShell_zero (Or.inl (by simp))
    simp [hη, dirN, h0]
  rw [ite_eq_left ⟨hξ, hη⟩, unitShell_one (norm_dirN hξ), unitShell_one (norm_dirN hη), one_mul, one_mul]

lemma angularExtension_support (Ψ : E → E → ℝ) :
    Function.support (angularExtension Ψ) ⊆ closedBall 0 2 := by
  intro z hz
  change angularExtension Ψ z ≠ 0 at hz
  have h₁ : ‖pr₁ z‖ ^ 2 < 3 / 2 := by
    by_contra! h
    exact hz (by rw [angularExtension, unitShell_zero (Or.inr h), zero_mul, zero_mul, Complex.ofReal_zero])
  have h₂ : ‖pr₂ z‖ ^ 2 < 3 / 2 := by
    by_contra! h
    exact hz (by rw [angularExtension, unitShell_zero (Or.inr h), mul_zero, zero_mul, Complex.ofReal_zero])
  have he := norm_jn_sq (pr₁ z) (pr₂ z)
  rw [jn_pr] at he
  rw [mem_closedBall_zero_iff]
  nlinarith

lemma angularExtension_regular {N : ℕ∞ω} (hN : N ≤ (∞ : ℕ∞ω)) {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ N (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ContDiff ℝ N (angularExtension Ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne (pr₁ z) 0 with h | h₁
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have ht : ∀ᶠ x in 𝓝 z, ‖pr₁ x‖ ^ 2 < 1 / 2 :=
      (continuous_pr₁.norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simp [h])
    filter_upwards [ht] with x hx
    rw [angularExtension, unitShell_zero (Or.inl hx.le), zero_mul, zero_mul, Complex.ofReal_zero]
  rcases eq_or_ne (pr₂ z) 0 with h | h₂
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have ht : ∀ᶠ x in 𝓝 z, ‖pr₂ x‖ ^ 2 < 1 / 2 :=
      (continuous_pr₂.norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simp [h])
    filter_upwards [ht] with x hx
    rw [angularExtension, unitShell_zero (Or.inl hx.le), mul_zero, zero_mul, Complex.ofReal_zero]
  have hu : IsOpen (({0}ᶜ ×ˢ {0}ᶜ) : Set (E × E)) :=
    isOpen_compl_singleton.prod isOpen_compl_singleton
  have hv := (hΨ.contDiffAt (hu.mem_nhds (show (pr₁ z, pr₂ z) ∈ _ from ⟨h₁,h₂⟩))).comp z
    ((pr₁_contDiff.prodMk pr₂_contDiff).of_le hN).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((((unitShell_smooth.comp pr₁_contDiff).mul
      (unitShell_smooth.comp pr₂_contDiff)).of_le hN).contDiffAt.mul hv)

lemma angularExtension_smooth {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ContDiff ℝ ∞ (angularExtension Ψ) := angularExtension_regular le_rfl hΨ

/-- Compact support and the stated finite differentiability order supply the
uniform seminorm bound used in the joint Fourier estimate. -/
theorem JointProfile.of_support {Ψ : E2 → ℂ} {N : ℕ} (hN : m + m < N)
    (ht : ContDiff ℝ N Ψ) (hs : Function.support Ψ ⊆ closedBall 0 2) :
    ∃ B : ℝ, JointProfile Ψ N B := by
  have hc := hasCompactSupport_of_support_subset_closedBall hs
  have h (j : Fin (N+1)) : ∃ B, ∀ y, ‖iteratedFDeriv ℝ j.val Ψ y‖ ≤ B :=
    (ht.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      ).bounded_above_of_compact_support (hc.iteratedFDeriv _)
  choose C hC using h
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B, ht, hs, ?_, hN⟩
  intro i hi y
  let j : Fin (N+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  exact (hC j y).trans (hB (mem_range_self j))

theorem angularExtension_profile {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ∃ B : ℝ, JointProfile (angularExtension Ψ) (triOrder m) B :=
  JointProfile.of_support (by unfold triOrder; omega) (angularExtension_regular (by simp) hΨ)
    (angularExtension_support Ψ)

/-- Every angular test at the finite derivative threshold admits the separated
estimate, uniformly over all dyadic gaps. -/
theorem sepAngular_bound_finite (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {Ψ : E → E → ℝ} (hΨ : ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, (∃ A : ℝ, TriSymbol (sepSym χ d K (angularTest Ψ)) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (sepSym χ d K (angularTest Ψ)) f g h‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (⇑f) 3 volume * eLpNorm (⇑g) 3 volume *
          eLpNorm (⇑h) 3 volume := by
  obtain ⟨C, hC, hc'⟩ := sepAngular_joint hm hχ hd hc ha
  obtain ⟨B, hB⟩ := angularExtension_profile hΨ
  refine ⟨C * B, mul_nonneg hC hB.nonneg, fun K => ?_⟩
  simpa only [angularExtension_apply] using hc' K _ B hB

/-- The smooth specialization used in the compactness argument. -/
theorem sepAngular_bound (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {Ψ : E → E → ℝ} (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, (∃ A : ℝ, TriSymbol (sepSym χ d K (angularTest Ψ)) A) ∧
      ∀ f g h : 𝓢(E, ℂ), ‖triForm (sepSym χ d K (angularTest Ψ)) f g h‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (⇑f) 3 volume * eLpNorm (⇑g) 3 volume *
          eLpNorm (⇑h) 3 volume := by
  exact sepAngular_bound_finite hm hχ hd hc ha (hΨ.of_le (by simp))

end VacuumTransport
end
