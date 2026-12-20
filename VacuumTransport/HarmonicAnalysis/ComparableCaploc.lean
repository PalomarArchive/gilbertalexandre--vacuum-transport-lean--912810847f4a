module

public import VacuumTransport.HarmonicAnalysis.SharpCap
public import VacuumTransport.HarmonicAnalysis.BonyCommutatorComplete
public import VacuumTransport.HarmonicAnalysis.ComparableSummation
public import VacuumTransport.HarmonicAnalysis.SummedCaploc
public import VacuumTransport.HarmonicAnalysis.TrilinearCompletion

/-!
# Uniform comparable cap estimates

A separately controlled multiplier on each slot suffices once the underlying
comparable symbol estimate is known. The proof also allows the angular factor
in any slot to vanish to first or second order in its chart.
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

/-- A cap and any bounded smooth off-origin cutoff equal to one on the cap.
The profile constant is dimensionless and can include small vanishing factors. -/
structure LocalizedCap (a χ : E → ℂ) (B : ℝ) : Prop where
  profile : ∃ (δ : ℝ) (ν : E) (ρ : E → ℂ),
    0 < δ ∧ ‖ν‖ = 1 ∧ SharpCap ρ B ∧ a = capSym δ ν ρ
  outer : SlotSymbol χ
  one : ∀ ξ, a ξ ≠ 0 → χ ξ = 1

lemma LocalizedCap.nonneg {a χ : E → ℂ} {B : ℝ} (h : LocalizedCap a χ B) : 0 ≤ B := by
  obtain ⟨_, _, _, _, _, hp, _⟩ := h.profile
  exact hp.nonneg

lemma LocalizedCap.slot {a χ : E → ℂ} {B : ℝ} (h : LocalizedCap a χ B) : SlotSymbol a := by
  obtain ⟨δ, ν, ρ, hδ, _, hp, rfl⟩ := h.profile
  exact ⟨contDiffOn_capSym hδ ν hp.smooth hp.support, B, hp.norm_le⟩

/-- Inserting a smooth outer cutoff and truncating it annularly recovers
the original multiplier pointwise by dominated convergence in frequency. -/
lemma LocalizedCap.tendsto (hm : 1 ≤ m)
    {a χ : E → ℂ} {B : ℝ} (h : LocalizedCap a χ B) (f : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun n => symbolOp a (smult (h.outer.trunc n).toS f) x)
      atTop (𝓝 (symbolOp a f x)) := by
  let g := fun ξ => a ξ * 𝓕 (⇑f) ξ
  have hi : Integrable g := h.slot.integrable f
  have he (n : ℕ) : symbolOp a (smult (h.outer.trunc n).toS f) =
      𝓕⁻ (fun ξ => truncSym n ξ * g ξ) := by
    unfold symbolOp
    congr 1
    funext ξ
    rw [fourier_smult, IsCS.toS_apply]
    unfold g
    rcases eq_or_ne (a ξ) 0 with hz | hz
    · simp [hz]
    · rw [h.one ξ hz]
      ring
  simp_rw [he]
  let : Nontrivial E := nontrivial_euclidean hm
  refine tendsto_fourierInv_dominated (F := fun n ξ => truncSym n ξ * g ξ) (G := g)
    (fun n => (contDiff_truncSym n).continuous.aestronglyMeasurable.mul hi.1)
    hi.norm (fun n ξ => ?_) ?_ x
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_truncSym_le n ξ)
  · filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
    simpa only [one_mul] using (tendsto_truncSym hξ).mul_const (g ξ)

lemma LocalizedCap.norm (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a χ : E → ℂ} {B : ℝ}, LocalizedCap a χ B →
      ∀ f : 𝓢(E, ℂ), eLpNorm (symbolOp a f) 3 volume ≤
        ENNReal.ofReal (C * B) * eLpNorm (symbolOp χ f) 3 volume := by
  have hm₁ : 1 ≤ m := by omega
  let D := SharpCap.constant hm₁ 3
  let J := mikhlinConst m 3 * truncA m
  have hD : 0 < D := SharpCap.constant_pos _ _
  have hJ : 0 < J := mul_pos (mikhlinConst_pos (by norm_num)) truncA_pos
  refine ⟨J * D, by positivity, fun {a χ B} ha f => ?_⟩
  let u := fun n => smult (ha.outer.trunc n).toS f
  have hmeas (n : ℕ) : AEStronglyMeasurable (symbolOp a (u n)) volume :=
    (Sharp.inverse_continuous (ha.slot.integrable (u n))).aestronglyMeasurable
  have ht : AEStronglyMeasurable (symbolOp a f) volume :=
    (Sharp.inverse_continuous (ha.slot.integrable f)).aestronglyMeasurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ ht
    (Eventually.of_forall (ha.tendsto hm₁ f))).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
  obtain ⟨δ, ν, ρ, hδ, hν, hp, rfl⟩ := ha.profile
  have h := SharpCap.multiplier hm₁ hδ hν hp (by norm_num : (1:ℝ) < 3) (u n)
  rw [ENNReal.ofReal_ofNat] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (ha.outer.trunc_bound hm₁ n f)
    zero_le).trans_eq ?_)
  rw [mul_assoc J D B, ENNReal.ofReal_mul hJ.le]
  unfold J D
  ring

/-- A gain of one or two powers of the cap radius in any chosen slot.
The outer cutoff still needs to be one only on the original cap. -/
theorem localizedCap_vanishing {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {ν : E}
    (hν : ‖ν‖ = 1) {ρ χ : E → ℂ} {B : ℝ} (hρ : SharpCap ρ B)
    (hχ : SlotSymbol χ) (hone : ∀ ξ, capSym δ ν ρ ξ ≠ 0 → χ ξ = 1)
    {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {θ : E} (hθ : ‖θ‖ ≤ capR * δ) (hvan : ∀ i < k, iteratedFDeriv ℝ i G θ = 0)
    {M : ℝ} (hM : ∀ i ≤ m / 2 + 1 + k, ∀ x, ‖iteratedFDeriv ℝ i G x‖ ≤ M) :
    LocalizedCap (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ) χ
      (δ ^ k * (vanConst m * M * B)) := by
  exact ⟨⟨δ, ν, _, hδ, hν, hρ.vanishing hδ hδ' hG hk hθ hvan hM,
    SharpCap.capSym_product hδ ν ρ G⟩, hχ,
    fun ξ h => hone ξ (right_ne_zero_of_mul h)⟩

/-- Lemma 20(1). Independent slot multiplier bounds give the statement for
arbitrary triples of cap centres and radii. A common axis is unnecessary. -/
theorem comparable_caploc_trilinear (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : E → E → ℂ} {L : ℕ} {A : ℝ}, ComparableSymbol σ L A →
      ∀ {a b c χ₁ χ₂ χ₃ : E → ℂ} {B₁ B₂ B₃ : ℝ},
      LocalizedCap a χ₁ B₁ → LocalizedCap b χ₂ B₂ → LocalizedCap c χ₃ B₃ →
      (∃ M : ℝ, TriSymbol (fun ξ η => σ ξ η * triFactors a b c ξ η) M) ∧
      ∀ f g h : 𝓢(E, ℂ),
        ‖triForm (fun ξ η => σ ξ η * triFactors a b c ξ η) f g h‖ₑ ≤
          ENNReal.ofReal (C * (2 * (L : ℝ) + 5) * A * B₁ * B₂ * B₃) *
            eLpNorm (symbolOp χ₁ f) 3 volume * eLpNorm (symbolOp χ₂ g) 3 volume *
            eLpNorm (symbolOp χ₃ h) 3 volume := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨V, hV, hv⟩ := comparable_trilinear hm1
  obtain ⟨D, hD, hd⟩ := LocalizedCap.norm hm
  obtain ⟨R, hR, hr⟩ := trilinear_insert hm1
  refine ⟨R * V * D ^ 3, by positivity, fun {σ L A} hσ {a b c χ₁ χ₂ χ₃ B₁ B₂ B₃} h₁ h₂ h₃ => ?_⟩
  obtain ⟨⟨M,hM⟩, hc⟩ := hv hσ
  obtain ⟨J, hJ⟩ := triFactors_slot h₁.slot h₂.slot h₃.slot
  refine ⟨⟨_, hM.mul hJ⟩, fun f g h => ?_⟩
  have hh := hr hM hc h₁.slot h₂.slot h₃.slot f g h
  have hA := hσ.nonneg hm1
  have hB₁ := h₁.nonneg
  have hB₂ := h₂.nonneg
  have hB₃ := h₃.nonneg
  let K := R * (V * (2 * (L : ℝ) + 5) * A)
  have hK : 0 ≤ K := by unfold K; positivity
  refine hh.trans ?_
  calc
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (D * B₁) * eLpNorm (symbolOp χ₁ f) 3 volume) *
        (ENNReal.ofReal (D * B₂) * eLpNorm (symbolOp χ₂ g) 3 volume) *
        (ENNReal.ofReal (D * B₃) * eLpNorm (symbolOp χ₃ h) 3 volume) := by
      unfold K
      gcongr
      · exact hd h₁ f
      · exact hd h₂ g
      · exact hd h₃ h
    _ = _ := by
      rw [show R * V * D ^ 3 * (2 * (L : ℝ) + 5) * A * B₁ * B₂ * B₃ =
        K * (D * B₁) * (D * B₂) * (D * B₃) by unfold K; ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ K * (D * B₁) * (D * B₂)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ K * (D * B₁)), ENNReal.ofReal_mul hK]
      ring

/-- The bound on the actual continuous trilinear form on the three complete
`L³` spaces. -/
theorem comparable_caploc_completion (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : E → E → ℂ} {L : ℕ} {A : ℝ}, ComparableSymbol σ L A →
      ∀ {a b c χ₁ χ₂ χ₃ : E → ℂ} {B₁ B₂ B₃ : ℝ},
      LocalizedCap a χ₁ B₁ → LocalizedCap b χ₂ B₂ → LocalizedCap c χ₃ B₃ →
      ∀ {P Q R : L3Field m →L[ℂ] L3Field m},
      RealizesMultiplier χ₁ P → RealizesMultiplier χ₂ Q → RealizesMultiplier χ₃ R →
      ∃ T : L3Tri m, RealizesTri (fun ξ η => σ ξ η * triFactors a b c ξ η) T ∧
        ∀ f g h : L3Field m, ‖T f g h‖ ≤
          C * (2 * (L : ℝ) + 5) * A * B₁ * B₂ * B₃ * ‖P f‖ * ‖Q g‖ * ‖R h‖ := by
  obtain ⟨C, hC, hc⟩ := comparable_caploc_trilinear hm
  refine ⟨C, hC,
    fun {σ L A} hσ {a b c χ₁ χ₂ χ₃ B₁ B₂ B₃} h₁ h₂ h₃ {P Q R} hP hQ hR => ?_⟩
  obtain ⟨⟨M, hM⟩, hb⟩ := hc hσ h₁ h₂ h₃
  have hA := hσ.nonneg (by omega)
  have hB₁ := h₁.nonneg
  have hB₂ := h₂.nonneg
  have hB₃ := h₃.nonneg
  exact exists_localized_trilinear_completion hM hP hQ hR (by positivity) hb

end VacuumTransport
end
