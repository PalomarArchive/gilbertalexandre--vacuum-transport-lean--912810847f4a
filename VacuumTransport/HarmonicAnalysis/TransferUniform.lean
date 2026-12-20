module

public import VacuumTransport.HarmonicAnalysis.TransferProfiles
public import VacuumTransport.HarmonicAnalysis.AngularTransfer

/-!
# High-slot direction transfer, uniform in the test

The angular derivative bound is measured on the two unit spheres. One
constant works for all gaps, inputs and tests of the stated regularity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


local notation "E" => EuclideanSpace ℝ (Fin m)
open Transfer

theorem sepAngular_transfer_uniform (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2) (ha : ∀ ξ, d ξ ≠ 0 → 1/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      0 ≤ B → AngularBound Ψ B → ∀ K : ℤ, 8 ≤ K → ∀ f g h : 𝓢(E,ℂ),
        ‖triForm (sepSym χ d K (angularTest Ψ)) f g h -
          triForm (sepSym χ d K (angularTest (fun e n => Ψ e (-n)))) f h g‖ₑ ≤
          ENNReal.ofReal (C * B * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
            eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  obtain ⟨A,hA,hp⟩ := normalized_profiles hd ha
  obtain ⟨C,hC,h⟩ := lowSeries_trilinear (by omega : 1 ≤ m) hχ hc
  refine ⟨C*A,mul_nonneg hC hA,fun Ψ B hΨ hB hb K hK f g u => ?_⟩
  obtain ⟨_, -, h₁⟩ := sepAngular_bound_finite hm hχ hd hc ha hΨ
  obtain ⟨_, -, h₂⟩ := sepAngular_bound_finite hm hχ hd hc ha (angular_reflect_regular hΨ)
  obtain ⟨_, ha'⟩ := (h₁ K).1
  obtain ⟨_, hb'⟩ := (h₂ K).1
  rw [triForm_flipHigh,triForm_diff ha'.flipHigh hb' f u g,sep_transfer_symbol hc ha]
  let W := fun (k : ℤ) (ξ η : E) => radialTest (transferDiff Ψ) ξ η *
    d ((2 : ℝ) ^ (-k) • η) * d ((2 : ℝ) ^ (-k) • (-(ξ+η)))
  have he : sepSym χ d K (radialTest (transferDiff Ψ)) = lowSeries χ K W := by
    funext ξ η
    simp only [sepSym,lowSeries,W,mul_assoc]
  rw [he]
  have hm' := h K W (radialProfiles d (transferDiff Ψ)) (A * B)
    (fun k η => by simp [W,radialTest,transferDiff_zero])
    (fun k l hkl => hp Ψ B hΨ hB hb _ ⟨zpow_pos two_pos _,
      zpow_le_zpow_right₀ one_le_two (by omega)⟩)
    (fun k l _ ξ η => by
      rw [radialProfiles,normalizeFamily_cancel (zpow_pos two_pos _)]
      simp only [radialBand_eval,W,mul_assoc])
  exact ((hm'.2 f u g).trans_eq (by rw [← mul_assoc C A B]; ring))

namespace SepBands

/-- Existence of a completed action for tests of finite order. -/
theorem finite_realization (D : SepBands m) {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) (K : ℤ) :
    ∃ T : L3Tri m, RealizesTri (sepSym D.low D.band K (angularTest Ψ)) T := by
  obtain ⟨C,hC,h⟩ := sepAngular_bound_finite D.dim D.lowCS D.bandCS
    D.lowSupport D.bandSupport hΨ
  obtain ⟨⟨_,ha⟩,hb⟩ := h K
  exact (ha.complete hC hb).imp fun _ h' => h'.1

/-- The high-slot estimate on completed L³ spaces. It applies to every realization
and the constant is independent of the test, the inputs and the gap. -/
theorem transfer_uniform (D : SepBands m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      0 ≤ B → AngularBound Ψ B → ∀ K : ℤ, 8 ≤ K → ∀ T U : L3Tri m,
        RealizesTri (sepSym D.low D.band K (angularTest Ψ)) T →
        RealizesTri (sepSym D.low D.band K (angularTest (fun e n => Ψ e (-n)))) U →
        ∀ f g h : L3Field m,
          ‖T f g h - U f h g‖ ≤ C * B * (2:ℝ)^(-K) * ‖f‖ * ‖g‖ * ‖h‖ := by
  obtain ⟨C,hC,h⟩ := sepAngular_transfer_uniform D.dim D.lowCS D.bandCS
    D.lowSupport D.bandSupport
  refine ⟨C,hC,fun Ψ B hΨ hB hb K hK T U hT hU f g u => ?_⟩
  let P (v : L3Field m × L3Field m × L3Field m) :=
    ‖T v.1 v.2.1 v.2.2 - U v.1 v.2.2 v.2.1‖ ≤
      C * B * (2:ℝ)^(-K) * ‖v.1‖ * ‖v.2.1‖ * ‖v.2.2‖
  have hp : IsClosed {v | P v} := isClosed_le (by fun_prop) (by fun_prop)
  have hd := dense_schwartz_complex (m := m) (p := 3) ENNReal.ofNat_ne_top
  refine (hd.prodMap (hd.prodMap hd)).induction_on (p := P) (f,g,u) hp ?_
  rintro ⟨x,y,z⟩
  simp only [P,Prod.map_apply,(hT x y z).2,(hU x z y).2]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (x.memLp 3 volume).eLpNorm_ne_top)
    (y.memLp 3 volume).eLpNorm_ne_top) (z.memLp 3 volume).eLpNorm_ne_top)
    (h Ψ B hΨ hB hb K hK x y z)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (show 0 ≤ C * B * (2:ℝ)^(-K) by positivity), toReal_eNorm, SchwartzMap.norm_toLp] using ht


/-- Completed trilinear forms exist for both orders and obey the same estimate. -/
theorem transfer_pair (D : SepBands m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      0 ≤ B → AngularBound Ψ B → ∀ K : ℤ, 8 ≤ K → ∃ T U : L3Tri m,
        RealizesTri (sepSym D.low D.band K (angularTest Ψ)) T ∧
        RealizesTri (sepSym D.low D.band K (angularTest (fun e n => Ψ e (-n)))) U ∧
        ∀ f g h : L3Field m,
          ‖T f g h - U f h g‖ ≤ C * B * (2:ℝ)^(-K) * ‖f‖ * ‖g‖ * ‖h‖ := by
  obtain ⟨C,hC,h⟩ := D.transfer_uniform
  refine ⟨C,hC,fun Ψ B hΨ hB hb K hK => ?_⟩
  obtain ⟨T,hT⟩ := D.finite_realization hΨ K
  obtain ⟨U,hU⟩ := D.finite_realization (angular_reflect_regular hΨ) K
  exact ⟨T,U,hT,hU,h Ψ B hΨ hB hb K hK T U hT hU⟩

end SepBands

end VacuumTransport
