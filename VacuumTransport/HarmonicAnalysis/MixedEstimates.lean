module

public import VacuumTransport.HarmonicAnalysis.MixedBands

/-!
# Summing the three errors in the mixed test

The exponents are `s = p/(p-3)` and `t = p/(p-2)`. The low wave `g` is left free:
only its small `Lˢ` norm and a bound on its derivative in `Lᵗ` will be required.
Every estimate sums absolute values over an arbitrary finite set of bands.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The norm of one Schwartz factor. -/
def sn (p : ℝ) (u : 𝓢(E, ℂ)) := eLpNorm (⇑u) (ENNReal.ofReal p) volume

lemma sn_ne_top (p : ℝ) (u : 𝓢(E, ℂ)) : sn p u ≠ ⊤ :=
  (u.memLp _ volume).eLpNorm_ne_top

lemma sn_dj_le (p : ℝ) (α : Fin m) (u : 𝓢(E, ℂ)) : sn p (dj α u) ≤ grad p u :=
  Finset.single_le_sum (f := fun j => sn p (dj j u)) (fun _ _ => zero_le) (Finset.mem_univ α)

def s (p : ℝ) := p / (p - 3)
def t (p : ℝ) := p / (p - 2)

lemma s_gt {p : ℝ} (hp : 3 < p) : 1 < s p := by
  rw [s, lt_div_iff₀ (by linarith)]; linarith

lemma t_gt {p : ℝ} (hp : 3 < p) : 1 < t p := by
  rw [t, lt_div_iff₀ (by linarith)]; linarith

lemma ht_eq {p : ℝ} (hp : 3 < p) : 1 / t p = 1 / s p + 1 / p := by
  have : 0 < p := by linarith
  unfold t s; field_simp; ring

lemma hq_eq {p : ℝ} (hp : 3 < p) : 1 = 1 / (p / 2) + 1 / t p := by
  have : 0 < p := by linarith
  unfold t; field_simp; ring

lemma hc_eq {p : ℝ} (hp : 3 < p) : 1 / (p / (p - 1)) = 1 / t p + 1 / p := by
  have : 0 < p := by linarith
  unfold t; field_simp; ring

lemma hd_eq {p : ℝ} (hp : 3 < p) : 1 = 1 / (p / (p - 1)) + 1 / p := by
  have : 0 < p := by linarith
  field_simp; ring

lemma square_const_mul {p : ℝ} (hp : 0 < p) (S : Finset ℤ) (b : 𝓢(E, ℂ))
    {U : ℝ≥0∞} (hb : ∀ x, ‖b x‖ₑ ≤ U) (v : ℤ → 𝓢(E, ℂ)) :
    square p S (fun k => smul2 b (v k)) ≤ U * square p S v := by
  unfold square
  rw [← Lp'_const_mul hp _ (sq_meas S v)]
  refine Lp'_mono hp fun x => ?_
  rw [← sqE_const_mul]
  refine sqE_mono (fun k _ y => ?_) x
  rw [smul2_apply, eNorm_mul]
  exact mul_le_mul_left (hb y) _

/-- The low input `S_{k-K}g`. -/
def low (K k : ℤ) (g : 𝓢(E, ℂ)) := Sj (k - K) g

/-- The differentiated wave `𝒜_r w_k`. -/
def high {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (k : ℤ) (w : 𝓢(E, ℂ)) := AS ha k (band hd k w)

/-- The mixed test function `V_k`. -/
def testFn {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w : 𝓢(E, ℂ)) := smul2 (low K k g) (high hd ha k w)

lemma test_support {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {K : ℤ} (hK : 3 ≤ K)
    (g w : 𝓢(E, ℂ)) (k : ℤ) :
    FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (testFn hd ha K k g w) :=
  FAnn_mul_band (smul2_apply _ _)
    ((FBall_Sj (k - K) g).mono (zpow_le_zpow_right₀ one_le_two (by omega)))
    ((FAnn_band hd hA k w).smult _)

lemma test_deriv {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w : 𝓢(E, ℂ)) (α : Fin m) :
    dj α (testFn hd ha K k g w) =
      testFn hd ha K k (dj α g) w +
        smul2 (low K k g) (AS ha k (band hd k (dj α w))) := by
  simp only [testFn, low, high, dj_smul2, dj_Sj, dj_AS, dj_band]

lemma test_square (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (h : 1 / r = 1 / q + 1 / p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (K : ℤ) (g w : 𝓢(E, ℂ)),
      square r S (fun k => testFn hd ha K k g w) ≤ C * sn q g * grad p w := by
  obtain ⟨L, hL, hl⟩ := lowpass_control hm hq
  obtain ⟨A, hB, hb⟩ := AS_band_square hm hd hA ha hh hp
  refine ⟨L * A, ENNReal.mul_ne_top hL hB, fun S K g w => ?_⟩
  obtain ⟨G, hG, -, hpt, hGq⟩ := hl g
  refine (square_mul_le (by linarith) (by linarith) (by linarith) h S hG
    (fun k => low K k g) (fun k => high hd ha k w) (fun k _ => hpt (k - K))).trans ?_
  exact (mul_le_mul' hGq (hb S w)).trans_eq (by unfold sn; ring)

/-- The forcing `∫ d_k F · V_k`. -/
def force {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w F : 𝓢(E, ℂ)) := pair (band hd k F) (testFn hd ha K k g w)

/-- The projection error, with the factors `2^k` and `2^{-k}` cancelling. -/
def projErr {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w b X : 𝓢(E, ℂ)) (α : Fin m) :=
  pair (scaledComm hd k b X) ((((2 : ℝ) ^ (-k) : ℝ) : ℂ) • dj α (testFn hd ha K k g w))

/-- `E₁` in (M19). -/
theorem force_bound (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ)
    {p : ℝ} (hp : 3 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (K : ℤ) (g w F : 𝓢(E, ℂ)),
      ∑ k ∈ S, ‖force hd ha K k g w F‖ₑ ≤ C * sn (s p) g * sn (p / 2) F * grad p w := by
  have hp1 : 1 < p := by linarith
  have h2 : 1 < p / 2 := by linarith
  obtain ⟨D, hD, hb⟩ := annular_square hm hd hA h2
  obtain ⟨A, hB, hV⟩ := test_square hm hd hA ha hh hp1 (s_gt hp) (t_gt hp) (ht_eq hp)
  refine ⟨D * A, ENNReal.mul_ne_top hD hB, fun S K g w F => ?_⟩
  refine (pair_square (by linarith) (by linarith [t_gt hp]) (hq_eq hp) S
    (fun k => band hd k F) (fun k => testFn hd ha K k g w)).trans ?_
  exact (mul_le_mul' (hb S F) (hV S K g w)).trans_eq (by unfold sn; ring)

/-- `E₂` in (M19). This is the square-function estimate (M20) paired with vector Bernstein. -/
theorem proj_bound (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ)
    {p : ℝ} (hp : 3 < p) (α : Fin m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (K : ℤ), 3 ≤ K → ∀ g w b X : 𝓢(E, ℂ),
      ∑ k ∈ S, ‖projErr hd ha K k g w b X α‖ₑ ≤
        C * sn (s p) g * grad p b * sn p X * grad p w := by
  have hp1 : 1 < p := by linarith
  obtain ⟨D, hD, hb⟩ := M20_finset hm hd hA (by linarith : 2 < p)
  obtain ⟨A, hB, hV⟩ := test_square hm hd hA ha hh hp1 (s_gt hp) (t_gt hp) (ht_eq hp)
  obtain ⟨H, hH, hbern⟩ := vector_bernstein hm (t_gt hp) α
  refine ⟨D * H * A, ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hH) hB, fun S K hK g w b X => ?_⟩
  have h := hbern S (fun k => testFn hd ha K k g w) (test_support hd hA ha hK g w)
  refine (pair_square (by linarith) (by linarith [t_gt hp]) (hq_eq hp) S
    (fun k => scaledComm hd k b X)
    (fun k => (((2 : ℝ) ^ (-k) : ℝ) : ℂ) • dj α (testFn hd ha K k g w))).trans ?_
  exact (mul_le_mul' (hb S b X) (h.trans (mul_le_mul_right (hV S K g w) H))).trans_eq
    (by unfold sn; ring)

/-- The part of the freezing term in which the derivative lands on the low wave. -/
def freezeLow {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w b X : 𝓢(E, ℂ)) (α : Fin m) :=
  pair (smul2 b (band hd k X)) (testFn hd ha K k (dj α g) w)

/-- The part with two differentiated high slots, before symmetrization. -/
def freezeHigh {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g b X Y : 𝓢(E, ℂ)) :=
  pair (smul2 (smul2 b (low K k g)) (band hd k X)) (AS ha k (band hd k Y))

/-- First part of `E₃`. -/
theorem freezeLow_bound (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ)
    {p : ℝ} (hp : 3 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (K : ℤ) (g w b X : 𝓢(E, ℂ)) (α : Fin m)
      (U : ℝ≥0∞), (∀ x, ‖b x‖ₑ ≤ U) →
      ∑ k ∈ S, ‖freezeLow hd ha K k g w b X α‖ₑ ≤
        C * U * grad (t p) g * sn p X * grad p w := by
  have hp1 : 1 < p := by linarith
  have hq : 1 < p / (p - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨D, hD, hband⟩ := annular_square hm hd hA hp1
  obtain ⟨A, hB, hV⟩ := test_square hm hd hA ha hh hp1 (t_gt hp) hq (hc_eq hp)
  refine ⟨D * A, ENNReal.mul_ne_top hD hB, fun S K g w b X α U hb => ?_⟩
  have hs := square_const_mul (by linarith : 0 < p) S b hb (fun k => band hd k X)
  have ht := (hV S K (dj α g) w).trans
    (mul_le_mul_left (mul_le_mul_right (sn_dj_le (t p) α g) A) (grad p w))
  unfold freezeLow
  simp_rw [pair_symm (smul2 b _)]
  refine (pair_square (by linarith) (by linarith) (hd_eq hp) S
    (fun k => testFn hd ha K k (dj α g) w) (fun k => smul2 b (band hd k X))).trans ?_
  exact (mul_le_mul' ht (hs.trans (mul_le_mul_right (hband S X) U))).trans_eq (by unfold sn; ring)

/-- A common derivative bound for the varying coefficient `c_k = B S_{k-K} g`.
It holds for all integers `k` and all separations `K` simultaneously. -/
lemma freeze_grad (hm : 1 ≤ m) {p : ℝ} (hp : 3 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (g b : 𝓢(E, ℂ)) (U : ℝ≥0∞), U ≠ ⊤ → (∀ x, ‖b x‖ₑ ≤ U) →
      ∃ G : E → ℝ≥0∞, Measurable G ∧ (∀ x, G x ≠ ⊤) ∧
      (∀ K k x, ‖fderiv ℝ (smul2 b (low K k g)) x‖ₑ ≤ G x) ∧
      Lp' (t p) G ≤ C * (U * grad (t p) g + grad p b * sn (s p) g) := by
  obtain ⟨L, hL, hl⟩ := lowpass_control hm (s_gt hp)
  obtain ⟨D, hD, hd⟩ := lowpass_grad_control hm (t_gt hp)
  refine ⟨D + L, ENNReal.add_ne_top.2 ⟨hD, hL⟩, fun g b U hU hb => ?_⟩
  obtain ⟨A, hAm, hAf, hAp, hAn⟩ := hl g
  obtain ⟨B, hBm, hBf, hBp, hBn⟩ := hd g
  let R := fun x => ∑ α, ‖dj α b x‖ₑ
  have hR : Measurable R :=
    Finset.measurable_sum _ fun α _ => (dj α b).continuous.measurable.eNorm
  have hRfin : ∀ x, R x ≠ ⊤ := fun x => ENNReal.sum_ne_top.2 fun _ _ => eNorm_ne_top
  refine ⟨fun x => U * B x + A x * R x,
    (measurable_const.mul hBm).add (hAm.mul hR), fun x =>
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hU (hBf x), ENNReal.mul_ne_top (hAf x) (hRfin x)⟩,
    fun K k x => ?_, ?_⟩
  · let u := low K k g
    have e : ⇑(smul2 b u) = ⇑b * ⇑u := rfl
    change ‖fderiv ℝ (smul2 b u) x‖ₑ ≤ _
    rw [e, fderiv_mul (b.differentiableAt (x := x)) (u.differentiableAt (x := x))]
    refine (eNorm_add_le (b x • fderiv ℝ u x) (u x • fderiv ℝ b x)).trans ?_
    simp only [eNorm_smul]
    exact add_le_add (mul_le_mul' (hb x) (hBp (k - K) x)) (mul_le_mul' (hAp (k - K) x) (enorm_fderiv_le b x))
  · have hpt : 0 < t p := by linarith [t_gt hp]
    have hps : 0 < s p := by linarith [s_gt hp]
    have hpp : 0 < p := by linarith
    have hRlp : Lp' p R ≤ grad p b := by
      refine (Lp'_sum (by linarith : 1 ≤ p) Finset.univ
        (fun α => (dj α b).continuous.measurable.eNorm.aemeasurable)).trans ?_
      exact Finset.sum_le_sum fun α _ => (eLpNorm_eq_Lp' hpp
        (dj α b).continuous.aestronglyMeasurable).symm.le
    refine (Lp'_add (t_gt hp).le (measurable_const.mul hBm).aemeasurable
      (hAm.mul hR).aemeasurable).trans ?_
    have hx := (Lp'_holder hps hpp (ht_eq hp) hAm.aemeasurable hR.aemeasurable).trans
      (mul_le_mul' hAn hRlp)
    change Lp' (t p) (fun x => U * B x) + Lp' (t p) (A * R) ≤ _
    rw [Lp'_const_mul hpt U hBm.aemeasurable, mul_add]
    refine add_le_add ?_ ?_
    · calc U * Lp' (t p) B ≤ U * ((D + L) * grad (t p) g) :=
            mul_le_mul_right (hBn.trans (mul_le_mul_left (le_add_right le_rfl) _)) _
        _ = _ := by ring
    · calc Lp' (t p) (A * R) ≤ (D + L) * sn (s p) g * grad p b :=
            hx.trans (mul_le_mul_left (mul_le_mul_left (le_add_left le_rfl) _) _)
        _ = _ := by ring

/-- Second part of `E₃`. The individual pairings need no uniform bound.
The symmetric combination is the commutator with the *varying* coefficient. -/
theorem freezeHigh_bound (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ) (ho : ∀ ξ, a (-ξ) = -a ξ)
    {p : ℝ} (hp : 3 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (K : ℤ) (g b X Y : 𝓢(E, ℂ))
      (U : ℝ≥0∞), U ≠ ⊤ → (∀ x, ‖b x‖ₑ ≤ U) →
      ∑ k ∈ S, ‖freezeHigh hd ha K k g b X Y + freezeHigh hd ha K k g b Y X‖ₑ ≤
        C * (U * grad (t p) g + grad p b * sn (s p) g) * sn p X * sn p Y := by
  have hp1 : 1 < p := by linarith
  have hq : 1 < p / (p - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨D, hD, hband⟩ := annular_square hm hd hA hp1
  obtain ⟨χ, hχ, hswap⟩ := pair_exchange ha hh ho
  obtain ⟨A, hB, hV⟩ := varying_commutator hm hχ (t_gt hp) hp1 hq (hc_eq hp)
  obtain ⟨H, hH, hgrad⟩ := freeze_grad hm hp
  refine ⟨A * H * D * D, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hH) hD) hD, fun S K g b X Y U hU hb => ?_⟩
  obtain ⟨G, hG, hfin, hpt, hlp⟩ := hgrad g b U hU hb
  let c := fun k => smul2 b (low K k g)
  have h1 := hV S c (fun k => band hd k Y) G hG hfin (fun k _ => hpt K k)
  have h2 := h1.trans (mul_le_mul' (mul_le_mul_right hlp A) (hband S Y))
  simp only [freezeHigh, hswap, eNorm_neg]
  refine (pair_square (by linarith) (by linarith) (hd_eq hp) S
    (fun k => scaledComm hχ k (c k) (band hd k Y)) (fun k => band hd k X)).trans ?_
  exact (mul_le_mul' h2 (hband S X)).trans_eq (by unfold sn; ring)

end VacuumTransport.Mixed
