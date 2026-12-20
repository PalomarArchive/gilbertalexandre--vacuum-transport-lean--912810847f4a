module

public import VacuumTransport.HarmonicAnalysis.AngularLowerBound
public import VacuumTransport.HarmonicAnalysis.AngularCompletedCalculus
public import VacuumTransport.HarmonicAnalysis.M10Assembly

/-!
# The sequential angular contradiction and the fixed-gap rate

For symmetric waves satisfying the frozen system, failure of (M10) would give an
ordinary two-stage subsequence with a nonzero (M15) contraction. The diagonal
identity excludes this and gives the geometric rate for the first limits.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

namespace FlatCubic
open Microlocal SchwartzPDE Microlocal.VacuumSequence Principal
variable [NeZero m] (b : LorentzMetric m) (a : Angular m)
local notation "J" => Fin m × FI m

/-- Sequential form of (M10). The fixed-gap obstruction is bounded by
a single geometric tail for every filtered realization of the inner limit. -/
theorem sequential_M10 (hm : 4 ≤ m) {p : ℝ} (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E,ℂ)} {w : ℕ → FI m → 𝓢(E,ℂ)}
    (H : Mixed.M9Sequence p (frozen b) B w)
    (hs : ∀ i j k, w i (j,k) = w i (k,j)) :
    Tendsto (fun i => Complex.I / 3 * finSum (m14 b a) (w i)) atTop (𝓝 0) ∧
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {I : Filter ℕ} {G : Filter ℤ} [I.NeBot],
      I ≤ atTop → ∀ X : AngularNExtraction (bands (by omega : 3 ≤ m)) (normalized w) I G,
      ∀ K : ℤ, 8 ≤ K →
        ‖X.fixed K (fun A B C => smoothInclusion (leadingTest b a A B C))‖ ≤ R * (2:ℝ)^(-K) := by
  let D := bands (by omega : 3 ≤ m)
  let Ψ := fun A B C => smoothInclusion (leadingTest b a A B C)
  let J₀ (i : ℕ) := Complex.I / 3 * finSum (m14 b a) (w i)
  obtain ⟨R,hR,hr⟩ := BA1 b a hm (M12Sequence.of_system b hp H hs)
  obtain ⟨M,-,hu⟩ := H.lambda_bound_norm hp.le
  have hb (K : ℤ) (hK : 8 ≤ K) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop,
      ‖J₀ i - Complex.I * ∑ A, ∑ B, ∑ C, D.finiteAction K (Ψ A B C)
        (normalized w i A) (normalized w i B) (normalized w i C)‖ ≤ R * (2:ℝ)^(-K) + δ := by
    simp only [J₀,Ψ,SepBands.finiteAction_smooth]
    have h := hr K hK δ hδ
    simp only [finSum_leading] at h
    exact h
  have ht : Tendsto J₀ atTop (𝓝 0) := by
    by_contra hf
    obtain ⟨σ,κ,hσ,-,-,hκ,X,ε,hε,-,-,hl⟩ := angular_obstruction hu Ψ hb hf
    have hz : X.pairing Ψ = 0 :=
      X.smooth.M15 hσ.tendsto_atTop hκ rfl b hp H hs
        (onCov_smooth a) (onCov_hom a) (onCov_odd a)
    rw [hz,norm_zero] at hl
    exact (not_le.mpr hε) hl
  refine ⟨ht,R,hR,?_⟩
  intro I G inst hI X K hK
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hh := (ht.mono_left hI).sub ((X.fixed_limit K Ψ).const_mul Complex.I)
  have he := le_of_tendsto hh.norm ((hb K hK δ hδ).filter_mono hI)
  rw [zero_sub,norm_neg,norm_mul,Complex.norm_I,one_mul] at he
  exact he

end FlatCubic

end VacuumTransport
