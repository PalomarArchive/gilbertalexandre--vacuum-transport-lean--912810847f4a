module

public import VacuumTransport.HarmonicAnalysis.LowpassInsertion
public import VacuumTransport.HarmonicAnalysis.AngularLeading
public import VacuumTransport.HarmonicAnalysis.SummedCaploc
public import VacuumTransport.HarmonicAnalysis.TriPermutation

/-!
# Pre-Fourier high-slot direction transfer

An exact measure-preserving involution exchanges the high inputs. The symbol
difference is a smooth function of the ratio and directions and vanishes at
ratio zero. The full sum therefore has a first-order dyadic gain.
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

lemma dirN_idem (x : E) : dirN (dirN x) = dirN x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [dirN]
  change ‖dirN x‖⁻¹ • dirN x = dirN x
  rw [norm_dirN h, inv_one, one_smul]

lemma dirN_negate (x : E) : dirN (-x) = -dirN x := by
  rw [dirN, norm_neg, smul_neg, dirN]

lemma norm_dirN_recover (x : E) : ‖x‖ • dirN x = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [dirN, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

lemma shifted_dirN_eq (ξ : E) {η : E} (hη : η ≠ 0) :
    dirN (dirN η + (‖ξ‖ / ‖η‖) • dirN ξ) = dirN (ξ + η) := by
  rw [← dirN_smul (norm_pos_iff.mpr hη), smul_add, norm_dirN_recover, smul_smul,
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hη), norm_dirN_recover, add_comm]

/-- Pre-expansion difference of the original and exchanged tests. -/
def transferDiff (Ψ : E → E → ℝ) (r : ℝ) (e n : E) : ℂ :=
  ((Ψ (dirN e) (-dirN (dirN n + r • dirN e)) - Ψ (dirN e) (-dirN n) : ℝ) : ℂ)

lemma transferDiff_zero (Ψ : E → E → ℝ) (e n : E) : transferDiff Ψ 0 e n = 0 := by
  rw [transferDiff, zero_smul, add_zero, dirN_idem, sub_self, Complex.ofReal_zero]

lemma transferDiff_regular {N : ℕ} {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ N (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ContDiffOn ℝ N (fun p : ℝ × E × E => transferDiff Ψ p.1 p.2.1 p.2.2)
      (Ioo (-(1/4)) (1/4) ×ˢ {0}ᶜ ×ˢ {0}ᶜ) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have he : p.2.1 ≠ 0 := hp.2.1
  have hn : p.2.2 ≠ 0 := hp.2.2
  have hr : |p.1| < 1 / 4 := abs_lt.mpr hp.1
  have hz : dirN p.2.2 + p.1 • dirN p.2.1 ≠ 0 := by
    intro h
    have h' := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_dirN he, norm_dirN hn, mul_one] at h'
    linarith
  have hu : ContDiffAt ℝ ∞ (fun q : ℝ × E × E => dirN q.2.1) p :=
    (dirN_contDiffAt he).comp (f := fun q : ℝ × E × E => q.2.1) p (by fun_prop)
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × E × E => dirN q.2.2) p :=
    (dirN_contDiffAt hn).comp (f := fun q : ℝ × E × E => q.2.2) p (by fun_prop)
  have hw := (dirN_contDiffAt hz).comp p (hv.add (contDiffAt_fst.smul hu))
  have hs : IsOpen (({0}ᶜ ×ˢ {0}ᶜ) : Set (E × E)) :=
    isOpen_compl_singleton.prod isOpen_compl_singleton
  have h₁ := (hΨ.contDiffAt (hs.mem_nhds
    (show (dirN p.2.1, -dirN (dirN p.2.2 + p.1 • dirN p.2.1)) ∈ _ from
      ⟨dirN_ne_zero he, neg_ne_zero.mpr (dirN_ne_zero hz)⟩))).comp p ((hu.prodMk hw.neg).of_le (by simp))
  have h₂ := (hΨ.contDiffAt (hs.mem_nhds
    (show (dirN p.2.1, -dirN p.2.2) ∈ _ from
      ⟨dirN_ne_zero he, neg_ne_zero.mpr (dirN_ne_zero hn)⟩))).comp p ((hu.prodMk hv.neg).of_le (by simp))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (h₁.sub h₂)

lemma sepSym_high_base (χ d : E → ℂ) (K : ℤ) (ξ η : E) :
    sepSym χ d K (fun _ _ => 1) ξ (-(ξ+η)) = sepSym χ d K (fun _ _ => 1) ξ η := by
  simp only [sepSym, highSlot_involutive]
  exact tsum_congr fun k => by ring

lemma sep_transfer_symbol {χ d : E → ℂ} (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) (K : ℤ) (Ψ : E → E → ℝ) :
    (fun ξ η => flipHigh (sepSym χ d K (angularTest Ψ)) ξ η -
      sepSym χ d K (angularTest (fun e n => Ψ e (-n))) ξ η) =
        sepSym χ d K (radialTest (transferDiff Ψ)) := by
  funext ξ η
  rw [flipHigh, sepSym_eq_mul, sepSym_eq_mul χ d K (angularTest (fun e n => Ψ e (-n))),
    sepSym_eq_mul χ d K (radialTest _), sepSym_high_base, ← mul_sub]
  rcases eq_or_ne (sepSym χ d K (fun _ _ => 1) ξ η) 0 with hz | hz
  · rw [hz, zero_mul, zero_mul]
  obtain ⟨-, hη, hp, -⟩ := sepSym_geometry hc ha hz
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [angularTest, radialTest, transferDiff_zero]
  rw [angularTest, angularTest, ite_eq_left ⟨hξ, hp⟩, ite_eq_left ⟨hξ, hη⟩]
  simp only [dirN_negate, radialTest, transferDiff, dirN_idem, shifted_dirN_eq ξ hη, Complex.ofReal_sub]

lemma angular_reflect_regular {N : ℕ} {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ N (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ContDiffOn ℝ N (Function.uncurry (fun e n => Ψ e (-n))) ({0}ᶜ ×ˢ {0}ᶜ) :=
  hΨ.comp (f := fun p : E × E => (p.1,-p.2)) (by fun_prop)
    (fun _ hp => ⟨hp.1, neg_ne_zero.mpr hp.2⟩)

/-- High-slot exchange after reversing the high direction. The first-order
gain is obtained before the Fourier expansion by applying the vanishing
radial-family estimate to the difference of the tests. -/
theorem sepAngular_transfer_finite (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {Ψ : E → E → ℝ} (hΨ : ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K → ∀ f g h : 𝓢(E, ℂ),
      ‖triForm (sepSym χ d K (angularTest Ψ)) f g h -
        triForm (sepSym χ d K (angularTest (fun e n => Ψ e (-n)))) f h g‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  have hN : m + 1 + (m + 1) + 1 ≤ triOrder m := by unfold triOrder; omega
  obtain ⟨C, hC, hc'⟩ := sepRadial_trilinear (by omega) hχ hd hc ha
    ((transferDiff_regular hΨ).of_le (by exact_mod_cast hN)) (transferDiff_zero Ψ)
  obtain ⟨_, -, h₁⟩ := sepAngular_bound_finite hm hχ hd hc ha hΨ
  obtain ⟨_, -, h₂⟩ := sepAngular_bound_finite hm hχ hd hc ha (angular_reflect_regular hΨ)
  refine ⟨C, hC, fun K hK f g h => ?_⟩
  obtain ⟨_, ha'⟩ := (h₁ K).1
  obtain ⟨_, hb'⟩ := (h₂ K).1
  rw [triForm_flipHigh, triForm_diff ha'.flipHigh hb' f h g, sep_transfer_symbol hc ha]
  exact ((hc' K hK).2 f h g).trans_eq (by ring)

/-- Smooth high-slot transfer used in the angular limits. -/
theorem sepAngular_transfer (hm : 3 ≤ m) {χ d : E → ℂ} (hχ : IsCS χ) (hd : IsCS d)
    (hc : ∀ ξ, χ ξ ≠ 0 → ‖ξ‖ ≤ 2)
    (ha : ∀ ξ, d ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2)
    {Ψ : E → E → ℝ} (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K → ∀ f g h : 𝓢(E, ℂ),
      ‖triForm (sepSym χ d K (angularTest Ψ)) f g h -
        triForm (sepSym χ d K (angularTest (fun e n => Ψ e (-n)))) f h g‖ₑ ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-K)) * eLpNorm (⇑f) 3 volume *
          eLpNorm (⇑g) 3 volume * eLpNorm (⇑h) 3 volume := by
  exact sepAngular_transfer_finite hm hχ hd hc ha (hΨ.of_le (by simp))

end VacuumTransport
end
