module

public import VacuumTransport.HarmonicAnalysis.M10Family

/-!
# Principal cancellation in the three slots

Insert the actual normalized residual, contract the corresponding tensor
index, and apply (M12). Cyclic symmetry supplies the other two slots.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

open Principal

variable [NeZero m] (b : LorentzMetric m)

/-- The comparable interaction and the separation estimate require only
the normalized principal residual and uniform cubic integrability.
The forcing in (M9) is not part of these hypotheses. -/
structure M12Sequence (w : ℕ → FI m → S) : Prop where
  symm : ∀ i a c, w i (a,c) = w i (c,a)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ i A, ‖LambdaL3 (w i A)‖ ≤ M
  small : ∀ P, Tendsto (fun i => eLpNorm (residual b (w i) P) 3 volume) atTop (𝓝 0)

theorem M12Sequence.of_system {p : ℝ} (hp : 3 < p)
    {D : ℕ → J → J → S} {w : ℕ → FI m → S} (H : Mixed.M9Sequence p (frozen b) D w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) : M12Sequence b w :=
  ⟨hs,H.lambda_bound_norm hp.le,M12 b hp H hs⟩

theorem M12Sequence.normalized {w : ℕ → FI m → S} (H : M12Sequence b w) (P : FI m) :
    Tendsto (fun i => ‖(density_fourierData b (w i) P).field‖) atTop (𝓝 0) := by
  simp_rw [residual_norm]
  simpa only [Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (H.small P)

def coeff (P A : FI m) (ξ : E) : ℂ := (coefficient b P A (dirN ξ) : ℂ)

lemma coeff_scale (P A : FI m) (ξ : E) :
    (coefficient b P A ξ : ℂ) = (‖ξ‖ : ℂ)^2 * coeff b P A ξ := by
  have he : coefficient b P A ξ = ‖ξ‖ ^ 2 * coefficient b P A (dirN ξ) := by
    have hs : coefficient b P A (‖ξ‖ • dirN ξ) =
        ‖ξ‖ ^ 2 * coefficient b P A (dirN ξ) :=
      Pform_g_smul b ‖ξ‖ (toCov (dirN ξ)) _ _
    rwa [norm_dirN_recover] at hs
  rw [he, Complex.ofReal_mul, Complex.ofReal_pow, coeff]

lemma coeff_slot (P A : FI m) : SlotSymbol (coeff b P A) := by
  have hs := Complex.ofRealCLM.contDiff (n := ∞) |>.comp (coefficient_smooth b P A)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hs.continuous.continuousOn
  refine ⟨?_,M,fun ξ => hM (dirN ξ) ?_⟩
  · exact hs.comp_contDiffOn contDiffOn_phaseDirection
  · rw [mem_closedBall_zero_iff]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [dirN]
    exact (norm_dirN hξ).le

lemma coeff_bounded (P A : FI m) {σ : E → E → ℂ} (h : BoundedTri σ) :
    BoundedTri (fun ξ η => coeff b P A ξ * σ ξ η) := by
  obtain ⟨M,hM⟩ := (coeff_slot b P A).bdd
  obtain ⟨D,hD⟩ := h
  refine ⟨M * D,((coeff_slot b P A).meas.comp measurable_fst).mul hD.meas, fun ξ η => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM _) (hD.bound _ _) (norm_nonneg _) ((norm_nonneg _).trans (hM ξ))

/-- Pairing on the first principal residual. This is an identity for
the completed trilinear map, not a sequence-level estimate. -/
lemma coeff_sum (P : FI m) {σ : E → E → ℂ} (h : BoundedTri σ)
    {T : L3Tri m} (hT : RealizesTri σ T) {w : FI m → S}
    (hw : ∀ i j, w (i,j) = w (j,i)) (f g : S) :
    ∑ A, act (fun ξ η => coeff b P A ξ * σ ξ η) (w A) f g =
      T (density_fourierData b w P).field (LambdaL3 f) (LambdaL3 g) := by
  have hi := fun A => (coeff_bounded b P A h).integrable (w A) f g
  obtain ⟨_,hσ⟩ := h
  have he := (hT.apply_FourierData hσ (density_fourierData b w P)
    (lamDensity_fourierData f) (lamDensity_fourierData g)).2
  change _ = T (density_fourierData b w P).field (lamDensity_fourierData f).field
    (lamDensity_fourierData g).field
  unfold act
  rw [he, ← integral_finsetSum _ (fun A _ => hi A)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [density_angular b hw, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => by rw [coeff,third]; ring

def principalPiece (K : ℤ) (P : FI m) (σ : FI m → FI m → E × E → ℂ) : TriFamily m :=
  fun A B C ξ η => coeff b P A ξ * cut K (σ B C) ξ η

/-- A homogeneous degree-zero trilinear amplitude multiplying any one
principal coefficient vanishes after the corresponding index is summed.
The other two fields only use the uniform cubic bound. -/
theorem principal_vanish
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K)
    (P : FI m) {σ : FI m → FI m → E × E → ℂ} (hσ : ∀ B C, PlaneSymbol (σ B C)) :
    Vanishes w (principalPiece b K P σ) := by
  obtain ⟨M,hM,hu⟩ := H.bound
  have ht := H.normalized b P
  have hb := fun B C => (cut_action (hσ B C) hK).1
  have hv (B C : FI m) :
      Tendsto (fun i => ∑ A, act (principalPiece b K P σ A B C) (w i A) (w i B) (w i C))
        atTop (𝓝 0) := by
    obtain ⟨T,hT⟩ := (cut_action (hσ B C) hK).2
    have hz : Tendsto
        (fun i => ‖T‖ * ‖(density_fourierData b (w i) P).field‖ * M * M) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((ht.const_mul ‖T‖).mul_const M).mul_const M
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => ?_) hz)
    rw [show (∑ A, act (principalPiece b K P σ A B C) (w i A) (w i B) (w i C)) =
      T (density_fourierData b (w i) P).field (LambdaL3 (w i B)) (LambdaL3 (w i C)) from
      coeff_sum b P (hb B C) hT (H.symm i) _ _]
    refine (norm_tri_apply_le _ _ _ _).trans ?_
    gcongr
    · exact hu i B
    · exact hu i C
  refine ⟨fun A B C => coeff_bounded b P A (hb B C), ?_⟩
  have hlim := tendsto_finsetSum Finset.univ fun B _ =>
    tendsto_finsetSum Finset.univ fun C _ => hv B C
  simp only [Finset.sum_const_zero] at hlim
  refine hlim.congr (fun i => ?_)
  exact (sum_rotate (fun B C A => act (principalPiece b K P σ A B C) (w i A) (w i B) (w i C))).symm

theorem principal_vanish_second
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K)
    (P : FI m) {σ : FI m → FI m → E × E → ℂ} (hσ : ∀ A C, PlaneSymbol (σ A C)) :
    Vanishes w (fun A B C ξ η => coeff b P B η * cut K (σ A C) ξ η) := by
  have h := (principal_vanish b H hK P (σ := fun C A => (σ A C ∘ turn) ∘ turn)
    (fun C A => (hσ A C).turn.turn)).cycle
  convert h using 1
  funext A B C ξ η
  let p := (ξ,η)
  change _ = coeff b P B η * cut K ((σ A C ∘ turn) ∘ turn) (turn p).1 (turn p).2
  rw [cut_turn, cut_turn, turn_cube]

theorem principal_vanish_third
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K)
    (P : FI m) {σ : FI m → FI m → E × E → ℂ} (hσ : ∀ A B, PlaneSymbol (σ A B)) :
    Vanishes w (fun A B C ξ η => coeff b P C (third (ξ,η)) * cut K (σ A B) ξ η) := by
  have h := (principal_vanish b H hK P (σ := fun A B => σ A B ∘ turn)
    (fun A B => (hσ A B).turn)).cycle.cycle
  convert h using 1
  funext A B C ξ η
  let p := (ξ,η)
  change _ = coeff b P C (third p) * cut K (σ A B ∘ turn) (turn (turn p)).1 (turn (turn p)).2
  rw [cut_turn, turn_cube]

end FlatCubic

end VacuumTransport
end
