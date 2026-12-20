module

public import VacuumTransport.HarmonicAnalysis.AngularFourierLimits

/-!
# Common bounds for the two angular orders of high slots

The reflection in the high argument is an isometry of the sampled jet norm.
A single constant controls both completed trilinear operators and their transfer error.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Reflection of the high argument preserves the critical derivative bound. -/
lemma AngularN.flip_bound (Ψ : AngularN m) {B : ℝ} (h : Transfer.AngularBound Ψ.val B) :
    Transfer.AngularBound Ψ.flipHigh.val B := by
  intro i hi e u he hu
  let T : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (-(ContinuousLinearMap.snd ℝ E E))
  have hT : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro x
    change ‖(x.1,-x.2)‖ ≤ _
    simp [Prod.norm_def]
  have hm : T (e,u) ∈ angularDomain m :=
    spherePair_subset ⟨mem_sphere_zero_iff_norm.mpr he,
      mem_sphere_zero_iff_norm.mpr (show ‖-u‖ = 1 by simp [hu])⟩
  have ho := isOpen_angularDomain m
  have hp := ho.preimage T.continuous
  have hh := T.iteratedFDerivWithin_comp_right Ψ.regular ho.uniqueDiffOn hp.uniqueDiffOn hm
    (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hp (show (e,u) ∈ _ from hm),
    iteratedFDerivWithin_of_isOpen i ho hm] at hh
  change ‖iteratedFDeriv ℝ i (Function.uncurry Ψ.val ∘ T) (e,u)‖ ≤ _
  rw [hh]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hT)).trans ?_
  exact h i hi e (-u) he (by simp [hu])

lemma AngularN.flip_isometry (Ψ : AngularN m) : ‖Ψ.flipHigh.embed‖ = ‖Ψ.embed‖ := by
  simp only [AngularN.norm_embed]
  exact le_antisymm
    ((Ψ.flipHigh.norm_jet_le (norm_nonneg (AngularN.jet Ψ))).mpr (Ψ.flip_bound Ψ.bound))
    ((Ψ.norm_jet_le (norm_nonneg (AngularN.jet Ψ.flipHigh))).mpr (by
      have he : Ψ.flipHigh.flipHigh = Ψ := by
        apply Subtype.ext
        funext e u
        change Ψ.val e (- -u) = Ψ.val e u
        rw [neg_neg]
      have h := Ψ.flipHigh.flip_bound Ψ.flipHigh.bound
      rw [he] at h
      exact h))

namespace SepBands

/-- One constant controls the two separated forms in operator norm at
every integer gap, and the exchange error for gaps at least eight. -/
theorem transfer_bounded (D : SepBands m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      0 ≤ B → Transfer.AngularBound Ψ B → ∀ K : ℤ, ∃ T U : L3Tri m,
        RealizesTri (sepSym D.low D.band K (angularTest Ψ)) T ∧
        RealizesTri (sepSym D.low D.band K (angularTest (fun e n => Ψ e (-n)))) U ∧
        ‖T‖ ≤ C * B ∧ ‖U‖ ≤ C * B ∧ (8 ≤ K →
        ∀ f g h : L3Field m,
          ‖T f g h - U f h g‖ ≤ C * B * (2:ℝ)^(-K) * ‖f‖ * ‖g‖ * ‖h‖) := by
  obtain ⟨R,hR,h⟩ := D.finiteAction_bound
  obtain ⟨S,hS,h'⟩ := D.transfer_uniform
  refine ⟨max R S,le_max_of_le_left hR,fun Ψ B hΨ hB hb K => ?_⟩
  let Z : AngularN m := ⟨Ψ,hΨ⟩
  refine ⟨D.finiteAction K Z,D.finiteAction K Z.flipHigh,D.finiteRealizes K Z,
    D.finiteRealizes K Z.flipHigh,?_,?_,fun hK f g u => ?_⟩
  · exact (h K Z).trans (mul_le_mul (le_max_left _ _)
      ((Z.norm_jet_le hB).mpr hb) (norm_nonneg _) (le_max_of_le_left hR))
  · refine (h K Z.flipHigh).trans ?_
    rw [Z.flip_isometry]
    exact mul_le_mul (le_max_left _ _) ((Z.norm_jet_le hB).mpr hb)
      (norm_nonneg _) (le_max_of_le_left hR)
  · refine (h' Ψ B hΨ hB hb K hK _ _ (D.finiteRealizes K Z)
      (D.finiteRealizes K Z.flipHigh) f g u).trans ?_
    gcongr
    exact le_max_right _ _

end SepBands

end VacuumTransport
