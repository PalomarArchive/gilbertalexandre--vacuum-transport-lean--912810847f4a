module

public import VacuumTransport.HarmonicAnalysis.M10Comparable
public import VacuumTransport.HarmonicAnalysis.M10Physical
public import VacuumTransport.HarmonicAnalysis.AngularM15

/-!
# The flat cubic theorem

The comparable contraction tends to zero at every fixed gap. For the
three separated contractions, cyclic permutation gives one angular form
and one summably small error. The extracted angular theorem kills the
remaining limit. This proves (M10) on the physical, real cubic.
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

variable [NeZero m] (b : LorentzMetric m) (a : Angular m)

def lowFamily (K : ℤ) : TriFamily m := fun A B C => low b a A B C K

def leadingFamily (hm : 3 ≤ m) (K : ℤ) : TriFamily m :=
  fun A B C => (bands hm).symbol K (leadingTest b a A B C)

def errFamily (K : ℤ) : TriFamily m := fun A B C => correction b a A B C K

lemma leading_bounded (hm : 3 ≤ m) (K : ℤ) : BoundedFamily (leadingFamily b a hm K) :=
  fun _ _ _ => (bands hm).triSymbol K _

lemma err_bounded {K : ℤ} (hK : 8 ≤ K) : BoundedFamily (errFamily b a K) := by
  intro A B C
  obtain ⟨_,_,h⟩ := correction_bound b a A B C NeZero.one_le
  exact (h K hK).1

lemma low_decompose (hm : 3 ≤ m) (K : ℤ) :
    lowFamily b a K = leadingFamily b a hm K + errFamily b a K := by
  funext A B C ξ η
  exact correction_eq b a A B C hm K ξ η

lemma family_decompose (K : ℤ) :
    m14 b a = regularFamily b a K + lowFamily b a K + cyclic (lowFamily b a K) +
      cyclic (cyclic (lowFamily b a K)) := by
  funext A B C ξ η
  have h := split_symbol b a A B C K (ξ,η)
  simp only [Pi.add_apply,cyclic,lowFamily,regularFamily]
  rw [show third (η, third (ξ,η)) = ξ from third_rot (ξ,η)]
  exact h

lemma err_finSum_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {K : ℤ}, 8 ≤ K → ∀ {M : ℝ} {w : FI m → S},
      (∀ A, ‖LambdaL3 (w A)‖ ≤ M) →
      ‖finSum (errFamily b a K) w‖ ≤ D * (2 : ℝ) ^ (-K) * M ^ 3 := by
  choose D hD hd using fun A B C => correction_bound b a A B C NeZero.one_le
  refine ⟨∑ A, ∑ B, ∑ C, D A B C, Finset.sum_nonneg fun A _ =>
    Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun C _ => hD A B C,
    fun {_} hK {_ _} hw => finSum_bound (err_bounded b a hK) (D := D) ?_ hw⟩
  intro A B C
  obtain ⟨⟨_,hσ⟩,hb⟩ := hd A B C _ hK
  exact hσ.complete (mul_nonneg (hD A B C) (zpow_pos two_pos _).le) hb

lemma finSum_leading (hm : 3 ≤ m) (K : ℤ) (w : FI m → S) :
    finSum (leadingFamily b a hm K) w = ∑ A, ∑ B, ∑ C,
      (bands hm).action K (leadingTest b a A B C)
        (LambdaL3 (w A)) (LambdaL3 (w B)) (LambdaL3 (w C)) := by
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => ?_
  exact act_eq (leading_bounded b a hm K A B C) ((bands hm).realizes K _) _ _ _

lemma finSum_decompose (hm : 3 ≤ m) {K : ℤ} (hK : 8 ≤ K) (w : FI m → S) :
    finSum (m14 b a) w = finSum (regularFamily b a K) w +
      3 * (finSum (leadingFamily b a hm K) w + finSum (errFamily b a K) w) := by
  have hr := regular_bounded b a hK
  have he := err_bounded b a hK
  have ht := leading_bounded b a hm K
  have hl : BoundedFamily (lowFamily b a K) := by
    rw [low_decompose b a hm K]
    exact ht.add he
  rw [family_decompose b a K, finSum_add ((hr.add hl).add hl.cycle) hl.cycle.cycle,
    finSum_add (hr.add hl) hl.cycle, finSum_add hr hl]
  simp only [finSum_cyclic,low_decompose b a hm K,finSum_add ht he]
  ring

/-- The uniform gap estimate (BA1). At each fixed gap the comparable term
can be made arbitrarily small by increasing the sequence index. -/
theorem BA1 (hm : 4 ≤ m)
    {w : ℕ → FI m → S} (H : M12Sequence b w) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ K : ℤ, 8 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ‖Complex.I / 3 * finSum (m14 b a) (w i) -
        Complex.I * finSum (leadingFamily b a (by omega) K) (w i)‖ ≤
      R * (2 : ℝ) ^ (-K) + ε := by
  obtain ⟨M,hM,hu⟩ := H.bound
  obtain ⟨R,hR,hr⟩ := err_finSum_bound b a
  refine ⟨R * M ^ 3, by positivity, fun K hK ε hε => ?_⟩
  have ht := (regular_vanish b a hm H hK).lim
  have ht' := ht.const_mul (Complex.I / 3)
  rw [mul_zero] at ht'
  filter_upwards [Metric.tendsto_nhds.mp ht' ε hε] with i hi
  rw [dist_zero_right] at hi
  rw [finSum_decompose b a (by omega) hK]
  have he (z x y : ℂ) : Complex.I / 3 * (z + 3 * (x + y)) - Complex.I * x =
      Complex.I * y + Complex.I / 3 * z := by ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hi.le)
  rw [norm_mul, Complex.norm_I, one_mul, mul_right_comm R]
  exact hr hK (hu i)

/-- The complete contraction estimate for symmetric Schwartz waves satisfying
(M9), before conversion back to the physical cubic. -/
theorem contracted_tendsto (hm : 4 ≤ m) {p : ℝ} (hp : 3 < p)
    {D : ℕ → J → J → S} {w : ℕ → FI m → S} (H : Mixed.M9Sequence p (frozen b) D w)
    (hs : ∀ i j k, w i (j,k) = w i (k,j)) :
    Tendsto (fun i => Complex.I / 3 * finSum (m14 b a) (w i)) atTop (𝓝 0) := by
  obtain ⟨R,_,hr⟩ := BA1 b a hm (M12Sequence.of_system b hp H hs)
  refine M15_tendsto_of_BA1 (bands (by omega : 3 ≤ m)) rfl b hp H hs
    (onCov_smooth a) (onCov_hom a) (onCov_odd a) (R := R) ?_
  intro K hK ε hε
  have ht := hr K hK ε hε
  simp only [finSum_leading] at ht
  exact ht

/-- **The flat cubic limit (M10).** The only sequence hypotheses are the
principal PDE system with its quantitative bounds and symmetry of the
fields. The separated and comparable Fourier estimates are internal. -/
theorem cubic_tendsto (hm : 4 ≤ m) {p : ℝ} (hp : 3 < p) (a : Angular m)
    (b : LorentzMetric m) (B : ℕ → J → J → S) (w : ℕ → FI m → Cut m)
    (H : Mixed.M9Sequence p (frozen b) B (fun n Q => (w n Q).sch))
    (hs : ∀ n i j, (w n (i,j)).sch = (w n (j,i)).sch) :
    Tendsto (fun n => cubic (fun _ => b.mat) a (w n)) atTop (𝓝 0) := by
  have ht := contracted_tendsto b a hm hp H hs
  have hz : Tendsto (fun n => (cubic (fun _ => b.mat) a (w n) : ℂ)) atTop (𝓝 0) :=
    ht.congr (fun n => (cubic_eq b a (w n) (hs n)).symm)
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.tendsto 0).comp hz

end FlatCubic

end VacuumTransport
end
