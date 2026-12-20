module

public import VacuumTransport.HarmonicAnalysis.AngularPrincipal
public import VacuumTransport.HarmonicAnalysis.HighSlotTransfer

/-!
# High-slot exchange and the third principal ideal

The exchanged direction at finite separation differs from the antipodal
direction of the original high slot. The uniform error bound survives the
completion and the first limit. It vanishes only in the second limit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

open Microlocal Principal Mixed

variable {m : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m
local notation "J" => (Fin m × FI m)

theorem SepBands.action_transfer (D : SepBands m) (Ψ : AngularFn m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, 8 ≤ K → ∀ f g h : L,
    ‖D.action K Ψ f g h - D.action K Ψ.flipHigh f h g‖ ≤
      C * (2:ℝ)^(-K) * ‖f‖ * ‖g‖ * ‖h‖ := by
  obtain ⟨C, hC, hc⟩ :=
    sepAngular_transfer D.dim D.lowCS D.bandCS D.lowSupport D.bandSupport Ψ.smooth
  refine ⟨C, hC, fun K hK f g h => ?_⟩
  let P (v : L × L × L) :=
    ‖D.action K Ψ v.1 v.2.1 v.2.2 - D.action K Ψ.flipHigh v.1 v.2.2 v.2.1‖ ≤
      C * (2:ℝ)^(-K) * ‖v.1‖ * ‖v.2.1‖ * ‖v.2.2‖
  have hp : IsClosed {v | P v} := isClosed_le (by fun_prop) (by fun_prop)
  have hd := dense_schwartz_complex (m := m) (p := 3) ENNReal.ofNat_ne_top
  refine (hd.prodMap (hd.prodMap hd)).induction_on (p := P) (f,g,h) hp ?_
  rintro ⟨x,y,z⟩
  simp only [P, Prod.map_apply, (D.realizes K Ψ x y z).2, (D.realizes K Ψ.flipHigh x z y).2]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (x.memLp 3 volume).eLpNorm_ne_top)
    (y.memLp 3 volume).eLpNorm_ne_top) (z.memLp 3 volume).eLpNorm_ne_top) (hc K hK x y z)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (show 0 ≤ C * (2:ℝ)^(-K) by positivity), toReal_eNorm, SchwartzMap.norm_toLp,
    symbol, AngularFn.flipHigh] using ht

namespace AngularExtraction

variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ} [I.NeBot] [G.NeBot]

/-- Exchange of the two high labels includes reflection of the corresponding
angular argument. -/
theorem exchange {u : ℕ → ι → L} (X : AngularExtraction D u I G)
    (hG : G ≤ atTop) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖u i A‖ ≤ M)
    (A B C : ι) (Ψ : AngularFn m) : X.outer A B C Ψ = X.outer A C B Ψ.flipHigh := by
  obtain ⟨R, hR, hb⟩ := D.action_transfer Ψ
  have ht := ((two_zpow_neg_tendsto_zero.mono_left hG).const_mul R).mul_const (M ^ 3)
  rw [mul_zero, zero_mul] at ht
  refine sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto ((X.second A B C Ψ).sub (X.second A C B Ψ.flipHigh)).norm ht ?_))
  filter_upwards [(eventually_ge_atTop (8:ℤ)).filter_mono hG] with K hK
  refine le_of_tendsto' ((X.first K A B C Ψ).sub (X.first K A C B Ψ.flipHigh)).norm fun i => ?_
  refine (hb K hK _ _ _).trans ?_
  rw [show R * (2:ℝ)^(-K) * M ^ 3 = R * (2:ℝ)^(-K) * M * M * M by ring]
  gcongr <;> exact hu _ _

/-- The third ideal follows from the second in the *outer* limit. -/
theorem principal_third [NeZero m] {w : ℕ → FI m → 𝓢(E,ℂ)}
    (X : AngularExtraction D (normalized w) I G) (hI : I ≤ atTop) (hG : G ≤ atTop)
    (b : LorentzMetric m) {p : ℝ} (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P R S : FI m) (Ψ : AngularFn m) :
    ∑ Q, X.outer R S Q (Ψ.mul (highDir b P Q)) = 0 := by
  obtain ⟨M, hM, hu⟩ := H.lambda_bound_norm hp.le
  have he (Q) : (Ψ.mul (highDir b P Q)).flipHigh = Ψ.flipHigh.mul (highDir b P Q) := by
    apply Subtype.ext
    funext e n
    change Ψ.val e (-n) * coefficient b P Q (-n) = Ψ.val e (-n) * coefficient b P Q n
    rw [coefficient_even]
  refine (Finset.sum_congr rfl fun Q _ => ?_).trans
    (X.principal_second hI b hp H hs P R S Ψ.flipHigh)
  rw [X.exchange hG hM hu, he]

end AngularExtraction

end VacuumTransport
