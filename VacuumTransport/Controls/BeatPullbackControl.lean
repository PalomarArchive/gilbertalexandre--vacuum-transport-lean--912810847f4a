module

public import VacuumTransport.Controls.BeatPullbackWeight
public import VacuumTransport.Controls.BeatPullbackPrincipal

/-!
# The fixed-gap counterexample on smooth vacuum metrics

The examples have genuinely oscillating derivatives and vanishing
physical measure. The inner limits violate both high-slot exchange and
the third principal constraint. All outer limits are zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open Microlocal Microlocal.VacuumSequence FlatCubic

local notation "E" => Rm 4
local notation "S" => 𝓢(E, ℂ)

variable {t r : ℝ} {χ : Cut 4} {Ψ : AngularFn 4} (D : SepBands 4) (K : ℤ)


open Principal Mixed

namespace Tail

variable (T : Tail χ t)

/-- The actual sequence of compactly supported pullback differences. -/
def fields (j : ℕ) (P : FI 4) := wave χ t (T.start+j) P

lemma fields_eq (j : ℕ) (P : FI 4) (x : E) :
    T.fields j P x = ((((T.jacobian j x).transpose * (bmat : Mat 4) * T.jacobian j x : Mat 4)
      P.1 P.2 - bmat P.1 P.2 : ℝ) : ℂ) := by
  rw [fields,T.wave_eq,T.pullback_eq]

lemma integral_exists (Ψ : AngularFn 4) (P Q R : FI 4) (j : ℕ) :
    Integrable (fun p : E × E => D.symbol K Ψ p.1 p.2 * lamDensity (T.fields j P) p.1 *
      lamDensity (T.fields j Q) p.2 * lamDensity (T.fields j R) (-(p.1+p.2))) :=
  BoundedTri.integrable (D.triSymbol K Ψ) _ _ _

theorem strict_limits (ht : 0 < t) (hΨ : Isolates t r Ψ)
    (ha : amplitude χ D K t ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ z = amplitude χ D K t * (2 * t) ∧
      Tendsto (fun j => act (D.symbol K Ψ)
        (T.fields j (2,2)) (T.fields j (1,2)) (T.fields j (2,2))) atTop (𝓝 z) ∧
      Tendsto (fun j => act (D.symbol K Ψ.flipHigh)
        (T.fields j (2,2)) (T.fields j (2,2)) (T.fields j (1,2))) atTop (𝓝 0) ∧
      Tendsto (fun j => ∑ Q, act (D.symbol K (Ψ.mul (highDir minkowskiMetric (0,0) Q)))
        (T.fields j (2,2)) (T.fields j (1,2)) (T.fields j Q)) atTop (𝓝 (-z/2)) := by
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨_,mul_ne_zero ha (mul_ne_zero two_ne_zero ht'),rfl,?_,?_,?_⟩
  · have h := fixed_gap_integral χ D K Ψ (2,2) (1,2) (2,2) ht.ne'
    rw [hΨ.entry χ D K (2,2) ht,polar_C,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
    exact h.comp T.large
  · have h := fixed_gap_integral χ D K Ψ.flipHigh (2,2) (2,2) (1,2) ht.ne'
    rw [hΨ.reflected χ D K (2,2) (1,2) ht] at h
    exact h.comp T.large
  · rw [show -(amplitude χ D K t * (2*t))/2 = amplitude χ D K t * -(t:ℂ) by ring]
    exact (hΨ.third_limit χ D K ht).comp T.large

end Tail

theorem Tail.strict_inner (T : Tail χ t) (ht : 0 < t) (hΨ : Isolates t r Ψ)
    (ha : amplitude χ D K t ≠ 0) :
    let X := T.extraction D ht.ne'
    X.inner K (2,2) (1,2) (2,2) Ψ ≠ X.inner K (2,2) (2,2) (1,2) Ψ.flipHigh ∧
      (∑ Q, X.inner K (2,2) (1,2) Q (Ψ.mul (highDir minkowskiMetric (0,0) Q))) ≠ 0 ∧
      ∀ P Q R Φ, X.outer P Q R Φ = 0 := by
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨?_,?_,fun _ _ _ _ => rfl⟩
  · change pairing χ D K Ψ (2,2) (1,2) (2,2) t ≠ pairing χ D K Ψ.flipHigh (2,2) (2,2) (1,2) t
    rw [hΨ.reflected χ D K (2,2) (1,2) ht,hΨ.entry χ D K (2,2) ht,polar_C]
    exact mul_ne_zero ha (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero ht.ne'))
  · exact (hΨ.third χ D K ht).trans_ne (mul_ne_zero ha (neg_ne_zero.mpr ht'))

/-- Every normalized choice of separated bands detects the obstruction.
Only the smallness threshold for the beat is allowed to depend on them. -/
theorem arbitrary_failure (hD : D.weight K 0 B = 1)
    (hχ : (∫ x, χ.sch x ^ 3) ≠ 0) (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < (2:ℝ)^(-K-2) ∧
      ∃ (T : Tail χ t) (Ψ : AngularFn 4), Isolates t r Ψ ∧
        ∃ z : ℂ, z ≠ 0 ∧
          Tendsto (fun j => act (D.symbol K Ψ)
            (T.fields j (2,2)) (T.fields j (1,2)) (T.fields j (2,2))) atTop (𝓝 z) ∧
          Tendsto (fun j => act (D.symbol K Ψ.flipHigh)
            (T.fields j (2,2)) (T.fields j (2,2)) (T.fields j (1,2))) atTop (𝓝 0) ∧
          Tendsto (fun j => ∑ Q, act (D.symbol K (Ψ.mul (highDir minkowskiMetric (0,0) Q)))
            (T.fields j (2,2)) (T.fields j (1,2)) (T.fields j Q)) atTop (𝓝 (-z/2)) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < (2:ℝ)^(-K-2) by positivity)).filter_mono nhdsWithin_le_nhds,
    (near_zero_weight K hD).filter_mono nhdsWithin_le_nhds] with t ht hk hw
  obtain ⟨T⟩ := tail_exists χ t
  obtain ⟨Ψ,hΨ⟩ := test_exists ht hr
  obtain ⟨z,hz,_,hh⟩ := T.strict_limits D K ht hΨ
    (amplitude_nonzero K hχ ht fun h => by simp [h] at hw)
  exact ⟨ht,hk,T,Ψ,hΨ,z,hz,hh⟩

/-- Fixed-gap exchange fails on a full tail of genuine smooth vacuum
metrics satisfying the mixed system. All physical measures are zero,
although a first derivative has strictly positive limiting energy. -/
theorem control {p : ℝ} (hp : 3 < p) (hr : 0 < r) :
    ∃ (t : ℝ) (ht : 0 < t) (T : Tail cutoff t) (Ψ : AngularFn 4),
      t < (2:ℝ)^(-K-2) ∧ Isolates t r Ψ ∧
      Nonempty (M9Sequence p (frozen minkowskiMetric) 0 T.fields) ∧
      (∀ j P x, T.fields j P x =
        ((((T.sequence hp).G j x).mat P.1 P.2 - ((T.sequence hp).g x).mat P.1 P.2 : ℝ) : ℂ)) ∧
      (∃ s, (T.sequence hp).EinsteinVlasov s 0) ∧
      (∀ s μ, (T.sequence hp).Physical s μ → μ = 0) ∧
      (∃ c : ℝ, 0 < c ∧ Tendsto (fun j =>
        ∫ x, dgF (chart (T.pullback j)) (coord 4 x) 1 1 2 ^ 2) atTop (𝓝 c)) ∧
      let X := T.extraction standard ht.ne'
      X.inner K (2,2) (1,2) (2,2) Ψ ≠ X.inner K (2,2) (2,2) (1,2) Ψ.flipHigh ∧
      (∑ Q, X.inner K (2,2) (1,2) Q (Ψ.mul (highDir minkowskiMetric (0,0) Q))) ≠ 0 ∧
      ∀ P Q R Φ, X.outer P Q R Φ = 0 := by
  obtain ⟨T⟩ := tail_exists cutoff (beatSize K)
  obtain ⟨Ψ,hΨ⟩ := test_exists (beatSize_pos K) hr
  refine ⟨beatSize K,beatSize_pos K,T,Ψ,beatSize_lt K,hΨ,
    ⟨T.mixed_tail _ (by linarith : 0 < p)⟩,T.matches_metric hp,T.transport hp,
    fun _ _ => T.no_defect hp,⟨_,T.nontrivial (beatSize_pos K).ne' ⟨0,by simp [cutoff_zero]⟩⟩,
    T.strict_inner standard K (beatSize_pos K) hΨ (sample_nonzero K)⟩

end VacuumTransport.Beats.Exchange
