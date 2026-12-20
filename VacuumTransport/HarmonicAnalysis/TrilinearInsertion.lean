module

public import VacuumTransport.HarmonicAnalysis.SeparatedLeading

/-!
# Trilinear multiplier insertion on the zero-sum frequency plane

A common annular truncation realizes bounded smooth symbols on Schwartz space.
Dominated convergence removes the truncation from the actual integral. Uniform
Mikhlin estimates on the truncation alone keep the result independent of the
derivatives of the inserted symbols.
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

/-- A bounded slot multiplier, smooth off zero. It need not be homogeneous. -/
structure SlotSymbol (a : E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ a {0}ᶜ
  bdd : ∃ A : ℝ, ∀ ξ, ‖a ξ‖ ≤ A

lemma SlotSymbol.meas {a : E → ℂ} (ha : SlotSymbol a) : Measurable a :=
  measurable_of_continuousOn_compl_singleton 0 ha.smooth.continuousOn

lemma SlotSymbol.integrable {a : E → ℂ} (ha : SlotSymbol a) (f : 𝓢(E, ℂ)) :
    Integrable (fun ξ => a ξ * 𝓕 (⇑f) ξ) := by
  obtain ⟨A, hA⟩ := ha.bdd
  exact (integrable_fourier_schwartz f).bdd_mul ha.meas.aestronglyMeasurable
    (Eventually.of_forall hA)

lemma SlotSymbol.one : SlotSymbol (fun _ : E => (1 : ℂ)) :=
  ⟨contDiffOn_const, 1, by simp⟩

lemma SlotSymbol.mul {a b : E → ℂ} (ha : SlotSymbol a) (hb : SlotSymbol b) :
    SlotSymbol (fun ξ => a ξ * b ξ) := by
  obtain ⟨A, hA⟩ := ha.bdd
  obtain ⟨B, hB⟩ := hb.bdd
  refine ⟨ha.smooth.mul hb.smooth, A * B, fun ξ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA ξ))

lemma IsEnlargedCap.slot {δ : ℝ} {ν : E} {χ : E → ℂ} (h : IsEnlargedCap δ ν χ) :
    SlotSymbol χ := ⟨h.smooth, h.bdd⟩

lemma SlotSymbol.trunc {a : E → ℂ} (ha : SlotSymbol a) (n : ℕ) :
    IsCS (fun ξ => a ξ * truncSym n ξ) :=
  IsCS.mul_of_vanish ⟨contDiff_truncSym n, hasCompactSupport_truncSym n⟩ ha.smooth
    (by positivity : 0 < ((2 : ℝ) ^ n)⁻¹) (fun _ h => truncSym_eq_zero_of_lt _ h)

lemma SlotSymbol.trunc_bound (hm : 1 ≤ m) {a : E → ℂ} (ha : SlotSymbol a)
    (n : ℕ) (f : 𝓢(E, ℂ)) :
    eLpNorm (⇑(smult (ha.trunc n).toS f)) 3 volume ≤
      ENNReal.ofReal (mikhlinConst m 3 * truncA m) * eLpNorm (symbolOp a f) 3 volume := by
  have h := mikhlin_fourierInv_Lp hm truncA_pos (mikhlinSymbol_truncSym n)
    (by norm_num : (1 : ℝ) < 3) (ha.integrable f)
  rw [show ENNReal.ofReal 3 = 3 by norm_num] at h
  rw [smult_eq_symbolOp, show ⇑(ha.trunc n).toS = (fun ξ => a ξ * truncSym n ξ) from rfl]
  unfold symbolOp
  rw [show (fun ξ => a ξ * truncSym n ξ * 𝓕 (⇑f) ξ) =
      fun ξ => truncSym n ξ * (a ξ * 𝓕 (⇑f) ξ) from by funext ξ; ring]
  exact h

lemma triPlane_ae_ne (hm : 1 ≤ m) :
    ∀ᵐ p : E × E, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ -(p.1 + p.2) ≠ 0 := by
  let : NeZero m := ⟨by omega⟩
  have h := Measure.ae_ne (volume : Measure E) 0
  have hp := measurePreserving_prod_add (volume : Measure E) volume
  have h₁ : ∀ᵐ p : E × E, p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h
  have h₂ : ∀ᵐ p : E × E, p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h₁, h₂, hp.quasiMeasurePreserving.ae h₂] with p hξ hη hz
  exact ⟨hξ, hη, neg_ne_zero.mpr hz⟩

lemma TriSymbol.mul {σ τ : E → E → ℂ} {A B : ℝ} (hσ : TriSymbol σ A) (hτ : TriSymbol τ B) :
    TriSymbol (fun ξ η => σ ξ η * τ ξ η) (A * B) where
  meas := hσ.meas.mul hτ.meas
  bound := fun ξ η => by
    rw [norm_mul]
    exact mul_le_mul (hσ.bound _ _) (hτ.bound _ _) (norm_nonneg _) hσ.nonneg

lemma triFactors_slot {a b c : E → ℂ} (ha : SlotSymbol a) (hb : SlotSymbol b) (hc : SlotSymbol c) :
    ∃ A : ℝ, TriSymbol (triFactors a b c) A := by
  obtain ⟨A, hA⟩ := ha.bdd
  obtain ⟨B, hB⟩ := hb.bdd
  obtain ⟨C, hC⟩ := hc.bdd
  exact ⟨_, triFactors_sym ha.meas hb.meas hc.meas hA hB hC⟩

/-- Removing an annular truncation in every slot at once. The three exceptional
frequency hyperplanes are controlled for product Haar measure. -/
theorem TriSymbol.trunc_tendsto (hm : 1 ≤ m) {σ : E → E → ℂ} {A : ℝ} (hσ : TriSymbol σ A)
    (f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    Tendsto (fun n => triForm (fun ξ η =>
      σ ξ η * triFactors (truncSym n) (truncSym n) (truncSym n) ξ η) f₁ f₂ f₃)
        atTop (𝓝 (triForm σ f₁ f₂ f₃)) := by
  let g := fun p : E × E => σ p.1 p.2 * triDens (⇑f₁) (⇑f₂) (⇑f₃) p
  let a := fun (n : ℕ) (p : E × E) => triFactors (truncSym n) (truncSym n) (truncSym n) p.1 p.2
  have hg : Integrable g := hσ.integrable _ _ _
  have ha : ∀ n, TriSymbol (triFactors (truncSym (m := m) n) (truncSym n) (truncSym n)) 1 := by
    intro n
    have ht := (contDiff_truncSym (m := m) n).continuous.measurable
    have hn := norm_truncSym_le (m := m) n
    simpa only [one_mul] using triFactors_sym ht ht ht hn hn hn
  have he : ∀ n, triForm (fun ξ η =>
      σ ξ η * triFactors (truncSym n) (truncSym n) (truncSym n) ξ η) f₁ f₂ f₃ =
      ∫ p, a n p * g p := by
    intro n
    rw [triForm_eq]
    exact integral_congr_ae (Eventually.of_forall fun p => by dsimp [a, g]; ring)
  simp_rw [he]
  rw [triForm_eq]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖g p‖)
    (fun n => (ha n).meas.aestronglyMeasurable.mul hg.aestronglyMeasurable) hg.norm
    (fun n => Eventually.of_forall fun p => ?_) ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((ha n).bound p.1 p.2)
  · filter_upwards [triPlane_ae_ne hm] with p hp
    have h := ((tendsto_truncSym hp.1).mul (tendsto_truncSym hp.2.1)).mul
      (tendsto_truncSym hp.2.2)
    simpa only [one_mul, a, g, triFactors] using h.mul_const (g p)

lemma triForm_smult_three (σ : E → E → ℂ) (a b c f₁ f₂ f₃ : 𝓢(E, ℂ)) :
    triForm σ (smult a f₁) (smult b f₂) (smult c f₃) =
      triForm (fun ξ η => σ ξ η * triFactors a b c ξ η) f₁ f₂ f₃ := by
  unfold triForm
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [fourier_smult, triFactors]
  ring

/-- Pass a Schwartz trilinear estimate to bounded off-origin smooth multipliers
on each slot. Only their actual output norms are charged, independently of every
seminorm or cap radius. -/
theorem trilinear_insert (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : E → E → ℂ} {A B : ℝ}, TriSymbol σ A →
      (∀ f₁ f₂ f₃ : 𝓢(E, ℂ), ‖triForm σ f₁ f₂ f₃‖ₑ ≤ ENNReal.ofReal B *
        eLpNorm (⇑f₁) 3 volume * eLpNorm (⇑f₂) 3 volume * eLpNorm (⇑f₃) 3 volume) →
      ∀ {a b c : E → ℂ}, SlotSymbol a → SlotSymbol b → SlotSymbol c →
      ∀ f₁ f₂ f₃ : 𝓢(E, ℂ),
        ‖triForm (fun ξ η => σ ξ η * triFactors a b c ξ η) f₁ f₂ f₃‖ₑ ≤
          ENNReal.ofReal (C * B) * eLpNorm (symbolOp a f₁) 3 volume *
            eLpNorm (symbolOp b f₂) 3 volume * eLpNorm (symbolOp c f₃) 3 volume := by
  let J := mikhlinConst m 3 * truncA m
  have hJ : 0 < J := mul_pos (mikhlinConst_pos (by norm_num)) truncA_pos
  refine ⟨J ^ 3, by positivity, fun {σ A B} hσ hbnd {a b c} ha hb hc f₁ f₂ f₃ => ?_⟩
  obtain ⟨D, hD⟩ := triFactors_slot ha hb hc
  have ht := (hσ.mul hD).trunc_tendsto hm f₁ f₂ f₃
  refine le_of_tendsto ht.eNorm (Eventually.of_forall fun n => ?_)
  let u := (ha.trunc n).toS
  let v := (hb.trunc n).toS
  let w := (hc.trunc n).toS
  have he : (fun ξ η => σ ξ η * triFactors a b c ξ η *
      triFactors (truncSym n) (truncSym n) (truncSym n) ξ η) =
      (fun ξ η => σ ξ η * triFactors u v w ξ η) := by
    funext ξ η
    simp only [triFactors, u, v, w, IsCS.toS_apply]
    ring
  rw [he, ← triForm_smult_three]
  refine (hbnd _ _ _).trans ?_
  calc
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal J * eLpNorm (symbolOp a f₁) 3 volume) *
        (ENNReal.ofReal J * eLpNorm (symbolOp b f₂) 3 volume) *
        (ENNReal.ofReal J * eLpNorm (symbolOp c f₃) 3 volume) := by
      gcongr
      · exact ha.trunc_bound hm n f₁
      · exact hb.trunc_bound hm n f₂
      · exact hc.trunc_bound hm n f₃
    _ = _ := by
      rw [ENNReal.ofReal_mul (pow_nonneg hJ.le _), ENNReal.ofReal_pow hJ.le]
      ring

end VacuumTransport
end
