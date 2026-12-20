module

public import VacuumTransport.HarmonicAnalysis.MixedEstimates

/-!
# Testing a divergence system against the long wave

The forcing here is the divergence of the flux built from the *same* wave and
coefficient perturbation that occur in the errors. A paired index consists of
a coordinate derivative and a field component. The exchange argument uses
symmetry only under swapping those paired indices.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

variable {ι : Type*}

local notation "J" => (Fin m × ι)

/-- A component of `∂w`. -/
def slope (w : ι → 𝓢(E, ℂ)) (i : J) := dj i.1 (w i.2)

/-- One summand of the flux `(C + B) ∂w`. -/
def flux (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ)) (i j : J) :=
  C i j • slope w j + smul2 (B i j) (slope w j)

variable [Fintype ι]

/-- The divergence in (M9). A bound on this function is precisely a bound on
the forcing of the system. -/
def forcing (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ)) (A : ι) :=
  ∑ α : Fin m, dj α (∑ j, flux C B w (α, A) j)


/-- The constant-coefficient expression on a single band of (M19). -/
def mixedBand {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (C : J → J → ℂ) (w : ι → 𝓢(E, ℂ)) (g : 𝓢(E, ℂ)) (K k : ℤ) :=
  ∑ i : J, ∑ j : J, C i j * pair (dj j.1 (band hd k (w j.2)))
    (dj i.1 (testFn hd ha K k g (w i.2)))

lemma band_sum {d : E → ℂ} (hd : IsCS d) {ι : Type*} (S : Finset ι) (k : ℤ) (v : ι → 𝓢(E, ℂ)) :
    band hd k (∑ i ∈ S, v i) = ∑ i ∈ S, band hd k (v i) :=
  smult_sum _ _ _

lemma pair_right_add (x y z : 𝓢(E, ℂ)) :
    pair x (y + z) = pair x y + pair x z := by
  rw [pair_symm x, pair_add, pair_symm x y, pair_symm x z]

lemma projErr_eq {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w b X : 𝓢(E, ℂ)) (α : Fin m) :
    projErr hd ha K k g w b X α =
      pair (band hd k (smul2 b X)) (dj α (testFn hd ha K k g w)) -
      pair (smul2 b (band hd k X)) (dj α (testFn hd ha K k g w)) := by
  rw [projErr, scaledComm, pair_smul, pair_symm, pair_smul, pair_symm, ← mul_assoc,
    ← Complex.ofReal_mul, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero,
    Complex.ofReal_one, one_mul, pair_sub]

lemma freeze_split {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (K k : ℤ) (g w b X : 𝓢(E, ℂ)) (α : Fin m) :
    pair (smul2 b (band hd k X)) (dj α (testFn hd ha K k g w)) =
      freezeLow hd ha K k g w b X α + freezeHigh hd ha K k g b X (dj α w) := by
  rw [test_deriv, pair_right_add, freezeLow, freezeHigh]
  congr 1
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul2_apply]
  ring

omit [Fintype ι] in
lemma flux_split {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ))
    (g : 𝓢(E, ℂ)) (K k : ℤ) (i j : J) :
    pair (band hd k (flux C B w i j)) (dj i.1 (testFn hd ha K k g (w i.2))) =
      C i j * pair (dj j.1 (band hd k (w j.2))) (dj i.1 (testFn hd ha K k g (w i.2))) +
        projErr hd ha K k g (w i.2) (B i j) (slope w j) i.1 +
        freezeLow hd ha K k g (w i.2) (B i j) (slope w j) i.1 +
        freezeHigh hd ha K k g (B i j) (slope w j) (slope w i) := by
  rw [flux, band_add, band_smul, pair_add, pair_smul, dj_band, projErr_eq, freeze_split]
  unfold slope
  abel

/-- Apply the band projection to the actual divergence and integrate by parts in each coordinate. -/
theorem tested_divergence {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ))
    (g : 𝓢(E, ℂ)) (K k : ℤ) :
    ∑ A, force hd ha K k g (w A) (forcing C B w A) =
      -∑ i : J, ∑ j, pair (band hd k (flux C B w i j)) (dj i.1 (testFn hd ha K k g (w i.2))) := by
  rw [Fintype.sum_prod_type_right]
  simp only [force, forcing, dj_sum, band_sum, ← dj_band, pair_sum, pair_ibp, Finset.sum_neg_distrib]

/-- The exact bandwise decomposition of (M19). The coefficient perturbation
is the same in the divergence, projection error and both freezing terms. -/
theorem tested_split {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ))
    (g : 𝓢(E, ℂ)) (K k : ℤ) :
    mixedBand hd ha C w g K k =
      -(∑ A, force hd ha K k g (w A) (forcing C B w A)) -
      (∑ i : J, ∑ j, projErr hd ha K k g (w i.2) (B i j) (slope w j) i.1) -
      (∑ i : J, ∑ j, freezeLow hd ha K k g (w i.2) (B i j) (slope w j) i.1) -
      (∑ i : J, ∑ j, freezeHigh hd ha K k g (B i j) (slope w j) (slope w i)) := by
  rw [tested_divergence]
  simp only [mixedBand, flux_split, Finset.sum_add_distrib]
  abel

lemma sum_swap_le {d : E → ℂ} (hd : IsCS d) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (B : J → J → 𝓢(E, ℂ)) (hB : ∀ i j, B i j = B j i)
    (w : ι → 𝓢(E, ℂ)) (g : 𝓢(E, ℂ)) (K k : ℤ) :
    ‖∑ i : J, ∑ j, freezeHigh hd ha K k g (B i j) (slope w j) (slope w i)‖ₑ ≤
      ‖∑ i : J, ∑ j, (freezeHigh hd ha K k g (B i j) (slope w j) (slope w i) +
        freezeHigh hd ha K k g (B i j) (slope w i) (slope w j))‖ₑ := by
  let e := fun i j => freezeHigh hd ha K k g (B i j) (slope w j) (slope w i)
  have he : ∀ i j, freezeHigh hd ha K k g (B i j) (slope w i) (slope w j) = e j i := by
    intro i j
    unfold e
    rw [hB i j]
  simp only [he, Finset.sum_add_distrib]
  change ‖∑ i, ∑ j, e i j‖ₑ ≤ ‖(∑ i, ∑ j, e i j) + (∑ i, ∑ j, e j i)‖ₑ
  rw [Finset.sum_comm (f := fun i j => e j i), ← two_mul, eNorm_mul,
    ← ofReal_norm (2 : ℂ), Complex.norm_two, ENNReal.ofReal_ofNat]
  exact le_mul_of_one_le_left' one_le_two

lemma sum_family {β : Type*} [Fintype β] (S : Finset ℤ) (u : ℤ → β → ℂ) {M : ℝ≥0∞}
    (h : ∀ i, ∑ k ∈ S, ‖u k i‖ₑ ≤ M) :
    ∑ k ∈ S, ‖∑ i, u k i‖ₑ ≤ Fintype.card β * M := by
  refine (Finset.sum_le_sum (fun k _ => eNorm_sum_le _ (u k))).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])

lemma sum_matrix {β : Type*} [Fintype β] (S : Finset ℤ) (u : ℤ → β → β → ℂ) {M : ℝ≥0∞}
    (h : ∀ i j, ∑ k ∈ S, ‖u k i j‖ₑ ≤ M) :
    ∑ k ∈ S, ‖∑ i, ∑ j, u k i j‖ₑ ≤ Fintype.card β * (Fintype.card β * M) :=
  sum_family S (fun k i => ∑ j, u k i j) fun i => sum_family S (fun k j => u k i j) (h i)


/-- Uniform bounds required of a single member of (M9). The matrix `C` is frozen.
All norms refer to the same perturbation `B`, the same field `w` and their divergence. -/
structure M9 (p : ℝ) (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ))
    (M U : ℝ≥0∞) : Prop where
  symmetric : ∀ i j, B i j = B j i
  coeff : ∀ i j x, ‖B i j x‖ₑ ≤ U
  derivative : ∀ i j, grad p (B i j) ≤ M
  wave : ∀ A, grad p (w A) ≤ M
  rhs : ∀ A, sn (p / 2) (forcing C B w A) ≤ M

lemma sum_three_sub_le (S : Finset ℤ) (x y z w : ℤ → ℂ) :
    ∑ k ∈ S, ‖-x k - y k - z k - w k‖ₑ ≤
    (∑ k ∈ S, ‖x k‖ₑ) + (∑ k ∈ S, ‖y k‖ₑ) + (∑ k ∈ S, ‖z k‖ₑ) + (∑ k ∈ S, ‖w k‖ₑ) := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  refine eNorm_sub_le.trans (add_le_add_left ?_ _)
  refine eNorm_sub_le.trans (add_le_add_left ?_ _)
  exact eNorm_sub_le.trans (by rw [eNorm_neg])

/-- Quantitative (M19), with an arbitrary Schwartz low wave and the actual
divergence system. All constants are independent of the gap, matrix, waves,
supremum bound of the coefficient, and finite set of bands. -/
theorem mixed_finset (hm : 1 ≤ m) {d : E → ℂ} (hd : IsCS d) (hA : Annular d)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ c : ℝ, 0 < c → ∀ ξ, a (c • ξ) = c * a ξ) (ho : ∀ ξ, a (-ξ) = -a ξ)
    {p : ℝ} (hp : 3 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (C : J → J → ℂ) (B : J → J → 𝓢(E, ℂ)) (w : ι → 𝓢(E, ℂ))
      (U : ℝ≥0∞), U ≠ ⊤ → M9 p C B w M U → ∀ (g : 𝓢(E, ℂ)) (K : ℤ), 3 ≤ K →
      ∀ S : Finset ℤ, ∑ k ∈ S, ‖mixedBand hd ha C w g K k‖ₑ ≤
        L * (sn (s p) g + U * grad (t p) g) := by
  obtain ⟨A, hA', hforce⟩ := force_bound hm hd hA ha hh hp
  choose D hD hproj using fun α => proj_bound hm hd hA ha hh hp α
  obtain ⟨F, hF, hlow⟩ := freezeLow_bound hm hd hA ha hh hp
  obtain ⟨G, hG, hhigh⟩ := freezeHigh_bound hm hd hA ha hh ho hp
  let n : ℝ≥0∞ := Fintype.card J
  let N : ℝ≥0∞ := Fintype.card ι
  let d₀ := ∑ α, D α
  refine ⟨N * (A * M * M) + n * (n * (d₀ * M * M * M)) +
    n * (n * (F * M * M)) + n * (n * (G * (1 + M) * M * M)), ?_,
    fun C B w U hU H g K hK S => ?_⟩
  · have hn : n ≠ ⊤ := ENNReal.natCast_ne_top _
    have hN : N ≠ ⊤ := ENNReal.natCast_ne_top _
    have hD' : d₀ ≠ ⊤ := ENNReal.sum_ne_top.2 fun α _ => hD α
    finiteness
  let R := sn (s p) g + U * grad (t p) g
  have hs : sn (s p) g ≤ R := le_add_right le_rfl
  have ht : U * grad (t p) g ≤ R := le_add_left le_rfl
  have hw : ∀ i : J, sn p (slope w i) ≤ M :=
    fun i => (sn_dj_le p i.1 (w i.2)).trans (H.wave i.2)
  simp_rw [tested_split hd ha C B w g K]
  refine (sum_three_sub_le S _ _ _ _).trans ?_
  rw [add_mul, add_mul, add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [mul_assoc N, mul_right_comm (A * M) M R, mul_right_comm A M R]
    exact sum_family S _ fun i =>
      (hforce S K g (w i) _).trans (mul_le_mul' (mul_le_mul'
        (mul_le_mul_right hs A) (H.rhs i)) (H.wave i))
  · rw [mul_assoc n, mul_assoc n, mul_right_comm (d₀ * M * M) M R,
      mul_right_comm (d₀ * M) M R, mul_right_comm d₀ M R]
    refine sum_matrix S _ fun i j => (hproj i.1 S K hK g (w i.2) _ _).trans ?_
    have hd₀ : D i.1 ≤ d₀ :=
      Finset.single_le_sum (f := D) (fun _ _ => zero_le) (Finset.mem_univ i.1)
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hd₀ hs) (H.derivative i j))
      (hw j)) (H.wave i.2)
  · rw [mul_assoc n, mul_assoc n, mul_right_comm (F * M) M R, mul_right_comm F M R]
    refine sum_matrix S _ fun i j =>
      (hlow S K g (w i.2) _ _ i.1 U (H.coeff i j)).trans ?_
    rw [mul_assoc F U]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul_right ht F) (hw j)) (H.wave i.2)
  · refine (Finset.sum_le_sum (fun k _ => sum_swap_le hd ha B H.symmetric w g K k)).trans ?_
    rw [mul_assoc n, mul_assoc n, mul_right_comm (G * (1 + M) * M) M R,
      mul_right_comm (G * (1 + M)) M R, mul_assoc G (1 + M), add_mul, one_mul]
    refine sum_matrix S _ fun i j =>
      (hhigh S K g _ _ _ U hU (H.coeff i j)).trans ?_
    exact mul_le_mul' (mul_le_mul'
      (mul_le_mul_right (add_le_add ht (mul_le_mul' (H.derivative i j) hs)) G) (hw j)) (hw i)

end VacuumTransport.Mixed
