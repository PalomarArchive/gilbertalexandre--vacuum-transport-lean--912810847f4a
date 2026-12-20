module

public import VacuumTransport.HarmonicAnalysis.CollarSynthesis
public import VacuumTransport.HarmonicAnalysis.SummedCaploc

/-!
# Homogeneous diagonal collar for the separated Fourier multiplier

Starting with the true low-pass and annular factors, the joint rescaled seminorm,
the signed partition of unity, the enlarged opposite cap on the third input,
and the completed estimates of Proposition 19 yield a decaying operator norm.
The final theorem specializes this to the tensor coefficient of (M15).
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m

/-- **The diagonal collar bound.** The constant works for all gaps in range,
all apertures and arbitrary independent inputs in `L³`. The proof constructs
the three families from `prop19_homogeneous_M13_cap_partition` and applies
the summed trilinear estimate with the actual enlarged caps. -/
theorem homogeneous_collar (hm : 3 ≤ m) {q : ℝ} (hq : 3 ≤ q)
    {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {Ψ : E → E → ℝ} (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain m))
    {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ u v| ≤ M * δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1/100 →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ → ∃ T : L3Tri m,
        RealizesTri (sepSym χ d K (collarTest δ Ψ)) T ∧
          ‖T‖ ≤ D * δ ^ (1 - ((m:ℝ) - 1) / (q - 2)) := by
  obtain ⟨C, hC, hl⟩ := sep_caploc_trilinear hm hχ hd hc ha
  have hm₁ : 1 ≤ m := by omega
  refine homogeneous_collar_of_caploc hm₁ hq hC ?_ hΨ hM hnear
  intro K δ hK hδ ν ω₁ hν hω Φ B hΦ
  have hδ₀ := (zpow_pos two_pos _).trans_le hK
  exact ⟨sep_caploc_triSymbol hm hχ hd ha K hδ₀ hν hω hΦ,
    hl K δ hK hδ ν ω₁ hν hω Φ B hΦ _ _ _ (sharpCap_enlarged hm₁ hδ₀ hδ hν)
      (sharpCap_enlarged hm₁ hδ₀ hδ hω) (flatCap_enlarged hm₁ hδ₀ hδ hω)⟩

/-- The cancellation for (M15) holds for any smooth angular coefficient. -/
theorem homogeneous_sigma_collar (hm : 3 ≤ m) {q : ℝ} (hq : 3 ≤ q)
    {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {a : E → ℝ} {A : E × E → ℝ} (hs : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : E), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) (hA : ContDiffOn ℝ ∞ A (angularDomain m)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1/100 →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ → ∃ T : L3Tri m,
        RealizesTri (sepSym χ d K (collarTest δ (sigmaTest a A))) T ∧
          ‖T‖ ≤ D * δ ^ (1 - ((m:ℝ) - 1) / (q - 2)) := by
  obtain ⟨hΨ, _, hM, hnear⟩ := sigmaTest_bounds hs hhom hodd hA
  exact homogeneous_collar hm hq hχ hd hc ha hΨ hM hnear

variable [NeZero m]

/-- Coordinate change transporting the Fréchet derivative without assumptions
comparing the two ambient norms. -/
def toCovCLM : E →L[ℝ] Cov m where
  toFun := toCov
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := contDiff_toCov.continuous

omit [NeZero m] in
lemma toCov_ne {x : E} (hx : x ≠ 0) : toCov x ≠ 0 :=
  fun h => hx (PiLp.ext fun i => congrFun h i)

theorem smooth_dMetricP_g (b : LorentzMetric m) (H U W : Mat m) :
    ContDiff ℝ ∞ (fun n => dMetricP_g b H n U W) := by
  have h := isBilin_dBformI b.inv b.jb H U W
  have he : (fun n => dMetricP_g b H n U W) =
      fun n : Cov m => ∑ α, ∑ β, n α * n β *
        dBformI b.inv b.jb H (Pi.single α 1) U (Pi.single β 1) W := by
    funext n
    rw [← dBformI_diag]
    exact h.expand n n
  rw [he]
  fun_prop

/-- The Euclidean coordinate expression of the manuscript's tensor test. -/
def psiAngular (b : LorentzMetric m) (a : Cov m → ℝ) (H U W : Mat m) (u v : E) : ℝ :=
  Psi_g b a (toCov u) (toCov v) H U W

lemma psiAngular_eq (b : LorentzMetric m) {a : Cov m → ℝ} (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (H U W : Mat m) {u v : E} (hv : v ≠ 0) :
    psiAngular b a H U W u v =
      sigmaTest (a ∘ toCov) (fun z => dMetricP_g b H (toCov z.2) U W) u v := by
  have hc := (ha.contDiffAt (isOpen_ne.mem_nhds (toCov_ne hv))).differentiableAt (by simp)
  have hd : fderiv ℝ (a ∘ toCov) v = (fderiv ℝ a (toCov v)).comp toCovCLM :=
    (hc.hasFDerivAt.comp v (toCovCLM (m := m)).hasFDerivAt).fderiv
  rw [psiAngular, Psi_g, sepWeight, sigmaTest, hd]
  rfl

theorem psiAngular_bounds (b : LorentzMetric m) {a : Cov m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) (H U W : Mat m) :
    ContDiffOn ℝ ∞ (Function.uncurry (psiAngular b a H U W)) (angularDomain m) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
        (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |psiAngular b a H U W u v| ≤ M * δ := by
  have hs : ContDiffOn ℝ ∞ (a ∘ toCov) {x : E | x ≠ 0} :=
    ha.comp contDiff_toCov.contDiffOn (fun _ hx => toCov_ne hx)
  have hA : ContDiffOn ℝ ∞ (fun z : E × E => dMetricP_g b H (toCov z.2) U W) (angularDomain m) :=
    ((smooth_dMetricP_g b H U W).comp (contDiff_toCov.comp contDiff_snd)).contDiffOn
  obtain ⟨h, M, hM, hnear⟩ := sigmaTest_bounds hs (fun t x ht => hhom t (toCov x) ht)
    (fun x => hodd (toCov x)) hA
  refine ⟨h.congr (fun x hx => psiAngular_eq b ha H U W hx.2), M, hM, ?_⟩
  intro δ hδ hd u v hu hv hn
  rw [psiAngular_eq b ha H U W (norm_ne_zero_iff.mp (by rw [hv]; norm_num : ‖v‖ ≠ 0))]
  exact hnear δ hδ hd u v hu hv hn

/-- **The (M15) tensor collar.** The genuine metric derivative of any constant
Lorentzian background enters this bound. -/
theorem homogeneous_M15_collar (hm : 3 ≤ m) {q : ℝ} (hq : 3 ≤ q)
    {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    (b : LorentzMetric m) {a : Cov m → ℝ} (hs : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) (H U W : Mat m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1/100 →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ → ∃ T : L3Tri m,
        RealizesTri (sepSym χ d K (collarTest δ (psiAngular b a H U W))) T ∧
          ‖T‖ ≤ D * δ ^ (1 - ((m:ℝ) - 1) / (q - 2)) := by
  obtain ⟨hΨ, _, hM, hnear⟩ := psiAngular_bounds b hs hhom hodd H U W
  exact homogeneous_collar hm hq hχ hd hc ha hΨ hM hnear

end VacuumTransport
