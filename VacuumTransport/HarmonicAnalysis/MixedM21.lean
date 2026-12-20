module

public import VacuumTransport.HarmonicAnalysis.MixedNormalized
public import VacuumTransport.HarmonicAnalysis.AngularPrincipal

/-!
# The angular identity (M21) for the actual normalized fields

The leading integral is a finite contraction of completed angular tests.
Subtracting the summed mixed identity leaves a uniform dyadic remainder.
This gives both a diagonal limit and the successive weak limits on the
angular test space.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)



variable {ι : Type*} [Fintype ι] [NeZero m]
local notation "J" => (Fin m × ι)
local notation "S" => 𝓢(E, ℂ)

/-- The leading contraction in (M21), before any limits. -/
def leading (D : SepBands m) (K : ℤ) {r f : E → ℝ}
    (hr : ContDiffOn ℝ ∞ r {0}ᶜ) (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (C : J → J → ℂ) (w : ι → S) (A : ι) :=
  ∑ i : J, ∑ j : J, C i j * D.action K (variationTest i.1 j.1 hr hf)
    (LambdaL3 (w A)) (LambdaL3 (w i.2)) (LambdaL3 (w j.2))

/-- Retain the exact radial correction before applying any estimate. -/
theorem leading_sub_mixed (D : SepBands m) (hlow : D.low = bumpC) {K : ℤ} (hK : 8 ≤ K)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) {C : J → J → ℂ} (hC : ∀ i j, C i j = C j i)
    (w : ι → S) (A : ι) :
    leading D K hr hf C w A - (-I) * ((2 * Real.pi : ℂ) *
      (2 * ∑' k : ℤ, M19Band D.bandCS r (lowSymbol f) C w A K k)) =
      -(∑ i : J, ∑ j : J, C i j * correctionEntry D K i.1 j.1 r f (w A) (w i.2) (w j.2)) := by
  rw [M19_fourier (by have := D.dim; omega) D.bandCS D.bandSupport hr hh
    (lowSymbol_smooth hf) (lowSymbol_hom f) hC, leading]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (2 * Real.pi : ℂ) (C i j), normalized_entry D hlow hK hr hh ho hf,
    mul_left_comm (-I) (C i j), ← mul_assoc (-I) I, neg_mul, I_mul_I, neg_neg, one_mul]
  ring

/-- Uniform control of the discrepancy by a geometric factor. The same
constant works for every row of the system, with no dependence on `K`. -/
theorem leading_bound (D : SepBands m) (hlow : D.low = bumpC)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) {C : J → J → ℂ} (hC : ∀ i j, C i j = C j i)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ K : ℤ, 8 ≤ K → ∀ w : ι → S, (∀ P, ‖LambdaL3 (w P)‖ ≤ M) →
      ∀ A, ‖leading D K hr hf C w A - (-I) * ((2 * Real.pi : ℂ) *
      (2 * ∑' k : ℤ, M19Band D.bandCS r (lowSymbol f) C w A K k))‖ ≤ R * (2 : ℝ) ^ (-K) := by
  choose L hL h using fun α β => correction_bound D α β hr hf
  refine ⟨∑ i : J, ∑ j : J, ‖C i j‖ * L i.1 j.1 * M ^ 3, ?_, fun K hK w hw A => ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (hL _ _)) (pow_nonneg hM _)
  rw [leading_sub_mixed D hlow hK hr hh ho hf hC, norm_neg]
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((h i.1 j.1 K hK _ _ _).2 M (hw A) (hw i.2) (hw j.2))
    (norm_nonneg (C i j))).trans ?_
  exact le_of_eq (by ring)

omit [NeZero m] in
lemma geometric_limit (R : ℝ) : Tendsto (fun K : ℤ => R * (2 : ℝ) ^ (-K)) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℤ => (2 : ℝ) ^ K) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt b (one_lt_two : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop (N : ℤ)] with K hK
    exact hN.le.trans (by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK)
  simpa only [zpow_neg, Function.comp_def, mul_zero] using
    (tendsto_inv_atTop_zero.comp h).const_mul R

/-- The leading term tends to zero along every joint limit, even when
the frequency separation varies with the sequence index. -/
theorem M21_joint (D : SepBands m) (hlow : D.low = bumpC)
    {p : ℝ} (hp : 3 < p) {C : J → J → ℂ} {B : ℕ → J → J → S} {w : ℕ → ι → S}
    (H : M9Sequence p C B w) (hC : ∀ i j, C i j = C j i) (A : ι)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    {α : Type*} {T : Filter α} {i : α → ℕ} {K : α → ℤ}
    (hi : Tendsto i T atTop) (hK : Tendsto K T atTop) :
    Tendsto (fun a => leading D (K a) hr hf C (w (i a)) A) T (𝓝 0) := by
  obtain ⟨M, hM, hw⟩ := H.lambda_bound_norm hp.le
  obtain ⟨R, -, hR⟩ := leading_bound D hlow hr hh ho hf hC M hM
  have h8 := hK.eventually (eventually_ge_atTop 8)
  have h := (M19 (by have := D.dim; omega) D.bandCS D.bandSupport hr hh ho
    (lowSymbol_smooth hf) (lowSymbol_hom f) hp H A).2.2
  let F (a : α) := ∑' k : ℤ, M19Band D.bandCS r (lowSymbol f) C (w (i a)) A (K a) k
  have ht : Tendsto F T (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h8, hi.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)] with a hka ha
    exact (dist_comm _ _).trans_lt (ha (K a) hka)
  have hz := ((ht.const_mul 2).const_mul (2 * Real.pi : ℂ)).const_mul (-I)
  rw [mul_zero, mul_zero, mul_zero] at hz
  have hsub : Tendsto (fun a => leading D (K a) hr hf C (w (i a)) A -
      (-I) * ((2 * Real.pi : ℂ) * (2 * F a))) T (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((geometric_limit R).comp hK)
    exact h8.mono fun a ha => hR _ ha _ (hw (i a)) A
  simpa only [sub_add_cancel, add_zero] using hsub.add hz

/-- At the inner weak limit only the geometric error remains. -/
theorem M21_bound (D : SepBands m) (hlow : D.low = bumpC)
    {p : ℝ} (hp : 3 < p) {C : J → J → ℂ} {B : ℕ → J → J → S} {w : ℕ → ι → S}
    (H : M9Sequence p C B w) (hC : ∀ i j, C i j = C j i) (A : ι)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) {T : Filter ℕ} [T.NeBot] {G : Filter ℤ}
    (hT : T ≤ atTop) (X : AngularExtraction D (normalized w) T G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ K : ℤ, 8 ≤ K →
      ‖∑ i : J, ∑ j : J, C i j *
      X.inner K A i.2 j.2 (variationTest i.1 j.1 hr hf)‖ ≤ R * (2 : ℝ) ^ (-K) := by
  obtain ⟨M, hM, hw⟩ := H.lambda_bound_norm hp.le
  obtain ⟨R, hR, h⟩ := leading_bound D hlow hr hh ho hf hC M hM
  refine ⟨R, hR, fun K hK => ?_⟩
  have ht := ((M19 (by have := D.dim; omega) D.bandCS D.bandSupport hr hh ho
    (lowSymbol_smooth hf) (lowSymbol_hom f) hp H A).2.2.tendsto_at
      (show K ∈ Ici 8 from hK)).mono_left hT
  have hz := ((ht.const_mul 2).const_mul (2 * Real.pi : ℂ)).const_mul (-I)
  rw [mul_zero, mul_zero, mul_zero] at hz
  have hl := tendsto_finsetSum Finset.univ fun i : J => fun _ =>
    tendsto_finsetSum Finset.univ fun j : J => fun _ =>
      (X.first K A i.2 j.2 (variationTest i.1 j.1 hr hf)).const_mul (C i j)
  have hlim := (hl.sub hz).norm
  rw [sub_zero] at hlim
  exact le_of_tendsto' hlim fun n => h K hK _ (hw n) A

/-- **(M21)** with an arbitrary simultaneous extraction of the angular forms. -/
theorem M21 (D : SepBands m) (hlow : D.low = bumpC)
    {p : ℝ} (hp : 3 < p) {C : J → J → ℂ} {B : ℕ → J → J → S} {w : ℕ → ι → S}
    (H : M9Sequence p C B w) (hC : ∀ i j, C i j = C j i) (A : ι)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) {T : Filter ℕ} [T.NeBot] {G : Filter ℤ}
    (hT : T ≤ atTop) (X : AngularExtraction D (normalized w) T G) :
    Tendsto (fun K : ℤ => ∑ i : J, ∑ j : J, C i j *
      X.inner K A i.2 j.2 (variationTest i.1 j.1 hr hf)) atTop (𝓝 0) := by
  obtain ⟨R, -, h⟩ := M21_bound D hlow hp H hC A hr hh ho hf hT X
  exact squeeze_zero_norm' ((eventually_ge_atTop 8).mono h) (geometric_limit R)

/-- The limiting angular distribution annihilates the contracted variation. -/
theorem M21_outer (D : SepBands m) (hlow : D.low = bumpC)
    {p : ℝ} (hp : 3 < p) {C : J → J → ℂ} {B : ℕ → J → J → S} {w : ℕ → ι → S}
    (H : M9Sequence p C B w) (hC : ∀ i j, C i j = C j i) (A : ι)
    {r f : E → ℝ} (hr : ContDiffOn ℝ ∞ r {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, r (c • ξ) = c * r ξ) (ho : ∀ ξ, r (-ξ) = -r ξ)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) {T : Filter ℕ} [T.NeBot] {G : Filter ℤ}
    (hT : T ≤ atTop) (X : AngularExtraction D (normalized w) T G) [G.NeBot] (hG : G ≤ atTop) :
    ∑ i : J, ∑ j : J, C i j * X.outer A i.2 j.2 (variationTest i.1 j.1 hr hf) = 0 := by
  have hl := tendsto_finsetSum Finset.univ fun i : J => fun _ =>
    tendsto_finsetSum Finset.univ fun j : J => fun _ =>
      (X.second A i.2 j.2 (variationTest i.1 j.1 hr hf)).const_mul (C i j)
  exact tendsto_nhds_unique hl ((M21 D hlow hp H hC A hr hh ho hf hT X).mono_left hG)

end VacuumTransport.Mixed
