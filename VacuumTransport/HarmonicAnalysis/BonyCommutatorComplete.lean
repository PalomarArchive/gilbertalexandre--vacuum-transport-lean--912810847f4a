module

public import VacuumTransport.HarmonicAnalysis.SquareVecComplete

/-!
# Proposition `prop:M7`: the general Bony paraproduct commutator estimate

For `𝒜₁ = i a₁(D)` with `a₁` smooth off `0` and homogeneous of degree one (not smoothed at
`ξ = 0`), and `1 < p₁, p₂, p₃ < ∞` with `1/p₃ = 1/p₁ + 1/p₂`,
`‖[𝒜₁, c] v‖_{p₃} ≤ C ‖∂c‖_{p₁} ‖v‖_{p₂}` (manuscript §2.2). Here `bc a₁ c v = 𝒜₁(c v) − c 𝒜₁ v`.

* **Exact decomposition** (`bc_decomp`): for `𝓕c` in `|ξ| ≤ 2^J` and `𝓕v` in
  `2^{-J} ≤ |ξ| ≤ 2^J`, `[𝒜₁, c] v = Σ_k [𝒜₁, S_{k-3}c] P_k v + Σ_j [𝒜₁, P_j c] S_{j-3} v
  + Σ_{|l|≤2} Σ_k [𝒜₁, P_{k+l}c] P_k v`.
* **Term I** (`termI_Lp`): the kernel of `𝒜₁ d̃_k` and the mean value theorem give
  `|I_k| ≤ (Σ_α M∂_α c) (C Φ_{k,m+1} ∗ |P_k v|)`; then converse `lem:sq`, Hölder, `lem:vec` at `p₂`,
  `lem:sq` and the maximal theorem.
* **Term II** (`termII_Lp`): `|II_j| ≤ C Φ_{j,m+1} ∗ (M v · 2^j|P_j c|) + C M v · 2^j |P_j c|` by
  `lem:maj`(3), (4); then converse `lem:sq`, `lem:vec` at `p₃`, Hölder, and
  `2^j P_j = Σ_α ρ^α(2^{-j}D) ∂_α`.
* **Term III** (`termIII_Lp`): `𝒜₁` is bounded on `∇` (Mikhlin, `opA_Lp`) and each derivative
  lands on a diagonal sum, bounded by Cauchy–Schwarz in `k`, Hölder and `lem:sq`.
* **Results.** `bony_commutator_M7` (band-limited: `𝓕c` compactly supported, `𝓕v` in a compact
  annulus); `bony_commutator_M7_schwartz` (all Schwartz `c, v`: approximation by
  `S_n c`, `S_n v − S_{-n} v`, dominated convergence on the Fourier side, and Fatou);
  `bony_commutator_M7_cc` (the real `CommutatorEstimate` on `C_c^∞`, the `[M7]` hypothesis of the
  downstream corollaries); `bony_commutator_M7_localized` (`‖[χ𝒜₁χ, c] v‖ ≤ C ‖χ‖_∞² ‖∂c‖ ‖v‖`);
  `bony_m7_nonlinear_odd_witness` (`a₁ = ξ₀³/|ξ|²`, explicit Schwartz `c = v` with
  `[𝒜₁, c] v ≠ 0` in every `L^p`; nonlinear for `m ≥ 2` by `cubicSym_not_linear`).

The constants are existential (finite), not explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

/-! ### `L^p` quasi-norms of nonnegative functions and square functions -/

section LpTools

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- `(∫ g^p)^{1/p}` for `g ≥ 0`. -/
def Lp' (p : ℝ) (g : E → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ x, g x ^ p) ^ (1 / p)

lemma Lp'_mono {p : ℝ} (hp : 0 < p) {g h : E → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    Lp' p g ≤ Lp' p h := by
  unfold Lp'
  gcongr with x
  exact hgh x

lemma Lp'_const_mul {p : ℝ} (hp : 0 < p) (c : ℝ≥0∞) {g : E → ℝ≥0∞} (hg : AEMeasurable g) :
    Lp' p (fun x => c * g x) = c * Lp' p g := by
  unfold Lp'
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hg.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

lemma Lp'_add {p : ℝ} (hp : 1 ≤ p) {g h : E → ℝ≥0∞} (hg : AEMeasurable g) (hh : AEMeasurable h) :
    Lp' p (fun x => g x + h x) ≤ Lp' p g + Lp' p h :=
  ENNReal.lintegral_Lp_add_le hg hh hp

lemma Lp'_sum {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (S : Finset ι) {g : ι → E → ℝ≥0∞}
    (hg : ∀ i, AEMeasurable (g i)) : Lp' p (fun x => ∑ i ∈ S, g i x) ≤ ∑ i ∈ S, Lp' p (g i) := by
  classical
  have hp0 : 0 < p := by linarith
  induction S using Finset.induction_on with
  | empty =>
    unfold Lp'
    simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (Lp'_add hp (hg i) (Finset.aemeasurable_fun_sum _ fun j _ => hg j)).trans
      (by gcongr)

lemma Lp'_holder {p₁ p₂ p₃ : ℝ} (h1 : 0 < p₁) (h2 : 0 < p₂) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂)
    {F G : E → ℝ≥0∞} (hF : AEMeasurable F) (hG : AEMeasurable G) :
    Lp' p₃ (fun x => F x * G x) ≤ Lp' p₁ F * Lp' p₂ G :=
  ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr ⟨by rw [← one_div, ← one_div, ← one_div, hp], h1, h2⟩
    volume hF hG

lemma eLpNorm_eq_Lp' {p : ℝ} (hp : 0 < p) {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal p) volume = Lp' p (fun x => ‖f x‖ₑ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]; rfl

lemma Lp'_le_eLpNorm {p : ℝ} (hp : 0 < p) {g : E → ℝ≥0∞} {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : ∀ x, g x ≤ ‖f x‖ₑ) :
    Lp' p g ≤ eLpNorm f (ENNReal.ofReal p) volume := by
  rw [eLpNorm_eq_Lp' hp hf]; exact Lp'_mono hp hg

lemma eLpNorm_le_Lp' {p : ℝ} (hp : 0 < p) {g : E → ℝ≥0∞} {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : ∀ x, ‖f x‖ₑ ≤ g x) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ Lp' p g := by
  rw [eLpNorm_eq_Lp' hp hf]; exact Lp'_mono hp hg

/-- **The maximal theorem** in `Lp'` form. -/
lemma Lp'_hlMaximal_le {p : ℝ} (hp : 1 < p) (f : E → ℂ) :
    Lp' p (hlMaximal volume f) ≤
      hlMaximalConst m (ENNReal.ofReal p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have h := hlMaximal_Lp_bound_euclidean (ENNReal.one_lt_ofReal.2 hp) f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
    (measurable_hlMaximal volume f).aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
    at h
  simp only [eNorm_eq_self] at h
  exact h

/-- The square function `(Σ_{k ∈ S} a_k²)^{1/2}` of a finite family of nonnegative functions. -/
def sqE (S : Finset ℤ) (a : ℤ → E → ℝ≥0∞) (x : E) : ℝ≥0∞ := (∑ k ∈ S, a k x ^ 2) ^ (1 / 2 : ℝ)

lemma Lp'_sqE {s : ℝ} (_hs : 0 < s) (S : Finset ℤ) (a : ℤ → E → ℝ≥0∞) :
    Lp' s (sqE S a) = (∫⁻ x, (∑ k ∈ S, a k x ^ 2) ^ (s / 2)) ^ (1 / s) := by
  unfold Lp' sqE
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_mul]; congr 1; ring

lemma aemeasurable_sqE {S : Finset ℤ} {a : ℤ → E → ℝ≥0∞} (ha : ∀ k, AEMeasurable (a k)) :
    AEMeasurable (sqE S a) :=
  (Finset.aemeasurable_fun_sum _ fun k _ => (ha k).pow_const 2).pow_const _

lemma sqE_mono {S : Finset ℤ} {a b : ℤ → E → ℝ≥0∞} (hab : ∀ k ∈ S, ∀ x, a k x ≤ b k x) (x : E) :
    sqE S a x ≤ sqE S b x := by
  unfold sqE
  gcongr with k hk
  exact hab k hk x

/-- `sqE` of `c_k a_k` with `c_k ≤ c`. -/
lemma sqE_const_mul (S : Finset ℤ) (c : ℝ≥0∞) (a : ℤ → E → ℝ≥0∞) (x : E) :
    sqE S (fun k y => c * a k y) x = c * sqE S a x := by
  unfold sqE
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- Pointwise `ℓ²` triangle inequality, in squared form: `sqE(a + b) ≤ sqE a + sqE b`. -/
lemma sqE_add_le (S : Finset ℤ) (a b : ℤ → E → ℝ≥0∞) (x : E) :
    sqE S (fun k y => a k y + b k y) x ≤ sqE S a x + sqE S b x := by
  have h22 : (1 : ℝ) ≤ 2 := by norm_num
  have := ENNReal.Lp_add_le S (fun k => a k x) (fun k => b k x) h22
  simpa only [sqE, ENNReal.rpow_two] using this

/-- Cauchy–Schwarz: `‖Σ_k u_k v_k‖ ≤ sqE ‖u‖ · sqE ‖v‖`. -/
lemma enorm_sum_mul_le_sqE (S : Finset ℤ) (u v : ℤ → E → ℂ) (x : E) :
    ‖∑ k ∈ S, u k x * v k x‖ₑ ≤
      sqE S (fun k y => ‖u k y‖ₑ) x * sqE S (fun k y => ‖v k y‖ₑ) x :=
  enorm_sum_mul_le S _ _

/-- **Lemma `lem:vec`** in `Lp'` form for the dyadic majorants `C Φ_{k,m+1}`. -/
theorem vec_Lp' (hm : 1 ≤ m) (S : Finset ℤ) {C : ℝ} (hC : 0 ≤ C) {a : ℤ → E → ℝ≥0∞}
    (ha : ∀ k, Measurable (a k)) {s : ℝ} (hs : 1 < s) :
    Lp' s (sqE S fun k x =>
        convMaj volume (fun z => ENNReal.ofReal (phiRad m C k ‖z‖)) (a k) x) ≤
      vecConst m s (ENNReal.ofReal (C * phiL1 m)) ^ (1 / s) * Lp' s (sqE S a) := by
  have hs0 : 0 < s := by linarith
  rw [Lp'_sqE hs0, Lp'_sqE hs0, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  gcongr
  exact vec_phiRad hm S (fun k => k) hC ha hs

/-- **Lemma `lem:sq`** (finitely many bands, `a = 0`) in `Lp'` form. -/
theorem sq_Lp' (hm : 1 ≤ m) {χ : E → ℂ} (hχ : IsCS χ) {L : ℕ}
    (hχL : ∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ (L : ℤ)) {s : ℝ} (hs : 1 < s) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (f : 𝓢(E, ℂ)),
      Lp' s (sqE S fun k x => ‖smult (hχ.dil k).toS f x‖ₑ) ≤
        K * eLpNorm (⇑f) (ENNReal.ofReal s) volume := by
  obtain ⟨B, -, hB⟩ := hχ.cpt.exists_bound_iteratedFDeriv hχ.smooth (m + 1)
  have hs0 : 0 < s := by linarith
  set K := sqConst m s L
    (maj2Const m (m + 1) * ((2 : ℝ) ^ (L : ℤ)) ^ m * B * (1 + ‖(0 : E)‖) ^ (m + 1))
  refine ⟨K ^ (1 / s), ENNReal.rpow_ne_top_of_nonneg (by positivity) (sqConst_ne_top hs _ _),
    fun S f => ?_⟩
  rw [Lp'_sqE hs0, eLpNorm_eq_Lp' hs0 f.continuous.aestronglyMeasurable, Lp',
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  gcongr
  have := sq_finset hm hχ hχL hB 0 hs S f
  simpa only [smul_zero, add_zero] using this

/-- **The converse square-function bound** in `Lp'` form. -/
theorem converse_Lp' (hm : 1 ≤ m) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (g : ℤ → 𝓢(E, ℂ)),
      (∀ k ∈ S, FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (g k)) →
      eLpNorm (⇑(∑ k ∈ S, g k)) (ENNReal.ofReal s) volume ≤
        C * Lp' s (sqE S fun k x => ‖g k x‖ₑ) := by
  obtain ⟨C, hC, h⟩ := converse_square_function_Lp hm hs
  refine ⟨C, hC, fun S g hg => ?_⟩
  rw [Lp'_sqE (by linarith)]
  exact h S g hg

end LpTools

/-! ### Schwartz products, the commutator, and band-limited bookkeeping -/

section Bands

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The pointwise product of Schwartz functions. -/
def smul2 (f g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

@[simp] lemma smul2_apply (f g : 𝓢(E, ℂ)) (x : E) : smul2 f g x = f x * g x := by
  simp [smul2]

lemma smul2_sum_right {ι : Type*} (s : Finset ι) (f : 𝓢(E, ℂ)) (g : ι → 𝓢(E, ℂ)) :
    smul2 f (∑ i ∈ s, g i) = ∑ i ∈ s, smul2 f (g i) := by
  ext x; simp [Finset.mul_sum]

lemma smul2_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝓢(E, ℂ)) (g : 𝓢(E, ℂ)) :
    smul2 (∑ i ∈ s, f i) g = ∑ i ∈ s, smul2 (f i) g := by
  ext x; simp [Finset.sum_mul]

lemma smul2_add_left (f f' g : 𝓢(E, ℂ)) : smul2 (f + f') g = smul2 f g + smul2 f' g := by
  ext x; simp [add_mul]

lemma smul2_sub_right (f g g' : 𝓢(E, ℂ)) : smul2 f (g - g') = smul2 f g - smul2 f g' := by
  ext x; simp [mul_sub]

/-- **The commutator** `[𝒜₁, f] g = 𝒜₁(f g) − f 𝒜₁ g` on Schwartz functions. -/
def bc (a₁ : E → ℝ) (f g : 𝓢(E, ℂ)) : E → ℂ :=
  fun x => opA a₁ ⇑(smul2 f g) x - f x * opA a₁ ⇑g x

lemma bc_sum_right {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {ι : Type*} (s : Finset ι)
    (f : 𝓢(E, ℂ)) (g : ι → 𝓢(E, ℂ)) (x : E) :
    bc a₁ f (∑ i ∈ s, g i) x = ∑ i ∈ s, bc a₁ f (g i) x := by
  simp only [bc]
  rw [smul2_sum_right, opA_sum ha hhom, opA_sum ha hhom, Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma bc_sum_left {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(E, ℂ)) (g : 𝓢(E, ℂ)) (x : E) :
    bc a₁ (∑ i ∈ s, f i) g x = ∑ i ∈ s, bc a₁ (f i) g x := by
  simp only [bc]
  rw [smul2_sum_left, opA_sum ha hhom, schwartz_sum_apply, Finset.sum_mul,
    ← Finset.sum_sub_distrib]

lemma bc_add_left {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f f' g : 𝓢(E, ℂ)) (x : E) :
    bc a₁ (f + f') g x = bc a₁ f g x + bc a₁ f' g x := by
  simp only [bc]
  rw [smul2_add_left, opA_add ha hhom]
  simp only [add_apply]
  ring

lemma FAnn.mono {r R r' R' : ℝ} {f : 𝓢(E, ℂ)} (hf : FAnn r R f) (hr : r' ≤ r) (hR : R ≤ R') :
    FAnn r' R' f := fun ξ hξ => ⟨hr.trans (hf ξ hξ).1, (hf ξ hξ).2.trans hR⟩

lemma FBall.mono {R R' : ℝ} {f : 𝓢(E, ℂ)} (hf : FBall R f) (hR : R ≤ R') : FBall R' f :=
  fun ξ hξ => (hf ξ hξ).trans hR

lemma FAnn.toFBall {r R : ℝ} {f : 𝓢(E, ℂ)} (hf : FAnn r R f) : FBall R f := fun ξ hξ => (hf ξ hξ).2

lemma FAnn.sub {r R : ℝ} {f g : 𝓢(E, ℂ)} (hf : FAnn r R f) (hg : FAnn r R g) :
    FAnn r R (f - g) := fun ξ hξ => by
  rw [fourier_coe_sub] at hξ
  by_cases h : 𝓕 (⇑f) ξ = 0
  · exact hg ξ fun h' => hξ (by rw [h, h', sub_zero])
  · exact hf ξ h

lemma FBall.sum {R : ℝ} {ι : Type*} (s : Finset ι) {g : ι → 𝓢(E, ℂ)}
    (hg : ∀ i ∈ s, FBall R (g i)) : FBall R (∑ i ∈ s, g i) := fun ξ hξ => by
  rw [fourier_coe_sum] at hξ
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  exact hg i hi ξ h

lemma lpPsiC_ne_zero_bounds {η : E} (h : lpPsiC η ≠ 0) : 1 / 2 < ‖η‖ ∧ ‖η‖ < 2 := by
  constructor
  · by_contra hc; exact h (lpPsiC_eq_zero_of_le (not_lt.1 hc))
  · by_contra hc; exact h (lpPsiC_eq_zero_of_ge (not_lt.1 hc))

lemma bumpC_ne_zero_bound {η : E} (h : bumpC η ≠ 0) : ‖η‖ < 2 := by
  by_contra hc; exact h (bumpC_eq_zero (not_lt.1 hc))

lemma norm_dil (k : ℤ) (ξ : E) : ‖(2 : ℝ) ^ (-k) • ξ‖ = 2 ^ (-k) * ‖ξ‖ := norm_zpow_smul _ _

lemma Pj_fourier_bounds {k : ℤ} {f : 𝓢(E, ℂ)} {ξ : E} (hξ : 𝓕 (⇑(Pj k f)) ξ ≠ 0) :
    (2 : ℝ) ^ (k - 1) < ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1) := by
  rw [fourier_Pj] at hξ
  obtain ⟨h1, h2⟩ := lpPsiC_ne_zero_bounds (left_ne_zero_of_mul hξ)
  rw [norm_dil] at h1 h2
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have e1 : (2 : ℝ) ^ (k - 1) = 2 ^ k / 2 := by rw [zpow_sub_one₀ two_ne_zero]; ring
  have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := by rw [zpow_add_one₀ two_ne_zero]
  have e3 : (2 : ℝ) ^ (-k) = (2 ^ k)⁻¹ := zpow_neg _ _
  rw [e3] at h1 h2
  rw [e1, e2]
  constructor
  · rw [inv_mul_eq_div, lt_div_iff₀ hk] at h1; linarith
  · rw [inv_mul_eq_div, div_lt_iff₀ hk] at h2; linarith

lemma FAnn_Pj (k : ℤ) (f : 𝓢(E, ℂ)) : FAnn ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1)) (Pj k f) :=
  fun _ hξ => ⟨(Pj_fourier_bounds hξ).1.le, (Pj_fourier_bounds hξ).2.le⟩

lemma FBall_Sj (j : ℤ) (f : 𝓢(E, ℂ)) : FBall ((2 : ℝ) ^ (j + 1)) (Sj j f) := fun ξ hξ => by
  rw [fourier_Sj] at hξ
  have h := bumpC_ne_zero_bound (left_ne_zero_of_mul hξ)
  rw [norm_dil, zpow_neg, inv_mul_eq_div, div_lt_iff₀ (zpow_pos two_pos j)] at h
  rw [zpow_add_one₀ two_ne_zero]; linarith

/-- `S_j f = f` when `𝓕f` lives in `B̄(0, 2^j)`. -/
lemma Sj_eq_self {j : ℤ} {f : 𝓢(E, ℂ)} (hf : FBall ((2 : ℝ) ^ j) f) : Sj j f = f :=
  smult_eq_self fun ξ hξ => by
    rw [IsCS.toS_apply]
    refine bumpC_eq_one ?_
    rw [norm_dil, zpow_neg, inv_mul_eq_div, div_le_one (zpow_pos two_pos j)]
    exact hf ξ hξ

/-- `S_j f = 0` when `𝓕f` lives in `{|ξ| ≥ 2^{j+1}}`. -/
lemma Sj_eq_zero {j : ℤ} {r R : ℝ} {f : 𝓢(E, ℂ)} (hf : FAnn r R f) (hr : (2 : ℝ) ^ (j + 1) ≤ r) :
    Sj j f = 0 :=
  smult_eq_zero fun ξ hξ => by
    rw [IsCS.toS_apply]
    refine bumpC_eq_zero ?_
    rw [norm_dil, zpow_neg, inv_mul_eq_div, le_div_iff₀ (zpow_pos two_pos j)]
    have := (hf ξ hξ).1
    rw [zpow_add_one₀ two_ne_zero] at hr
    linarith

/-- `P_k f = 0` unless the band `(2^{k-1}, 2^{k+1})` meets the Fourier support. -/
lemma Pj_eq_zero {k : ℤ} {r R : ℝ} {f : 𝓢(E, ℂ)} (hf : FAnn r R f)
    (hk : (2 : ℝ) ^ (k + 1) ≤ r ∨ R ≤ (2 : ℝ) ^ (k - 1)) : Pj k f = 0 :=
  smult_eq_zero fun ξ hξ => by
    rw [IsCS.toS_apply]
    by_contra hne
    obtain ⟨h1, h2⟩ := Pj_fourier_bounds (k := k) (f := f) (ξ := ξ)
      (by rw [fourier_Pj]; exact mul_ne_zero hne hξ)
    rcases hk with hk | hk
    · linarith [(hf ξ hξ).1]
    · linarith [(hf ξ hξ).2]

/-- **Littlewood–Paley reconstruction** on a band-limited `v`. -/
lemma sum_Pj_eq_self {J : ℤ} (hJ : 0 ≤ J) {v : 𝓢(E, ℂ)}
    (hv : FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v) {a b : ℤ} (ha : a ≤ -J) (hb : J ≤ b) : ∑ k ∈ Finset.Icc a b, Pj k v = v := by
  rw [sum_Pj_eq (by omega), Sj_eq_self (hv.toFBall.mono (zpow_le_zpow_right₀ one_le_two hb)),
    Sj_eq_zero (j := a - 1) hv (zpow_le_zpow_right₀ one_le_two (by omega)), sub_zero]

lemma dj_Pj (α : Fin m) (k : ℤ) (f : 𝓢(E, ℂ)) : dj α (Pj k f) = Pj k (dj α f) :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_lineDeriv_apply, fourier_Pj, fourier_Pj, fourier_lineDeriv_apply]; ring

lemma dj_Sj (α : Fin m) (k : ℤ) (f : 𝓢(E, ℂ)) : dj α (Sj k f) = Sj k (dj α f) :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_lineDeriv_apply, fourier_Sj, fourier_Sj, fourier_lineDeriv_apply]; ring

lemma fourier_coe_smul (a : ℂ) (f : 𝓢(E, ℂ)) (ξ : E) : 𝓕 (⇑(a • f)) ξ = a * 𝓕 (⇑f) ξ := by
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_smul]; rfl

lemma norm_clm_le_sum_coord (ℓ : E →L[ℝ] ℂ) : ‖ℓ‖ ≤ ∑ α, ‖ℓ (coordDir α)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv : v = ∑ α, v α • coordDir α := by
    ext i; simp [coordDir, Pi.single_apply, mul_ite]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  exact PiLp.norm_apply_le v α

end Bands

/-! ### The band operators `𝒜₁ d̃_k` and the dyadic symbols -/

section BandOps

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The real annular profile `d̃`. -/
def dtR (η : E) : ℝ := dtOut η - dtIn η

lemma dtilC_eq_dtR (η : E) : dtilC η = (dtR η : ℂ) := rfl

lemma dtilC_vanish {η : E} (h : ‖η‖ < 1 / 16) : dtilC η = 0 := by
  by_contra hne
  have := (dtilC_support hne).1
  norm_num at this
  linarith

lemma dtR_vanish {η : E} (h : ‖η‖ < 1 / 16) : dtR η = 0 := by
  have := dtilC_vanish h
  rwa [dtilC_eq_dtR, Complex.ofReal_eq_zero] at this

lemma dtR_support : Function.support (dtR (m := m)) ⊆ closedBall 0 16 := fun η hη => by
  have hne : dtilC η ≠ 0 := by rw [dtilC_eq_dtR]; exact_mod_cast hη
  have := (dtilC_support hne).2
  rw [mem_closedBall_zero_iff]
  norm_num at this
  exact this

lemma dtilC_dil_vanish (k : ℤ) : ∀ ξ : E, ‖ξ‖ < 2 ^ k / 16 → dtilC ((2 : ℝ) ^ (-k) • ξ) = 0 :=
  fun ξ hξ => dtilC_vanish (by
    rw [norm_dil, zpow_neg, inv_mul_eq_div, div_lt_iff₀ (zpow_pos two_pos k)]; linarith)

lemma two_zpow_div_pos (k : ℤ) : (0 : ℝ) < 2 ^ k / 16 := by positivity

/-- **`𝒜₁` on band `k`**: the Schwartz multiplier `(i a₁ d̃(2^{-k}·))(D)`. -/
def AS {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (k : ℤ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  smult ((isCS_dtilC.dil k).mulA ha (two_zpow_div_pos k) (dtilC_dil_vanish k)).toS f

/-- On functions with Fourier support in `{2^{k-3} ≤ |ξ| ≤ 2^{k+3}}`, `𝒜₁ = 𝒜₁ d̃_k`. -/
lemma opA_eq_AS {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) {k : ℤ} {f : 𝓢(E, ℂ)}
    (hf : FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) f) : opA a₁ ⇑f = ⇑(AS ha k f) :=
  opA_eq_smult_of_eq_one ha (isCS_dtilC.dil k) (two_zpow_div_pos k) (dtilC_dil_vanish k)
    fun ξ hξ => dtilC_dil_eq_one (hf ξ hξ).1 (hf ξ hξ).2

lemma AS_eq_kconv {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (k : ℤ) (f : 𝓢(E, ℂ)) :
    ⇑(AS ha k f) = kconv (𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * (dtR ((2 : ℝ) ^ (-k) • ξ) : ℂ))) ⇑f := by
  rw [AS, smult_eq_kconv]; rfl

/-- **Lemma `lem:maj`(4), kernel claim, for `d̃`**: the kernel `L_k` of `𝒜₁ d̃_k` obeys
`|L_k(z)| ≤ C_N 2^{k(m+1)} (1 + 2^k|z|)^{-N}`. -/
lemma AS_kernel_bound {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (z : E),
      ‖𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * (dtR ((2 : ℝ) ^ (-k) • ξ) : ℂ)) z‖
        ≤ C * ((2 : ℝ) ^ k) ^ (m + 1) / (1 + 2 ^ k * ‖z‖) ^ N :=
  maj4_kernel_bound ha hhom (dtOut.contDiff.sub dtIn.contDiff) (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (0 : ℝ) ≤ 16) (fun ξ hξ => dtR_vanish hξ) dtR_support N

/-- `|𝒜₁ d̃_k f(x)| ≤ (C 2^k Φ_{k,m+1} ∗ |f|)(x)`. -/
lemma AS_enorm_le {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (f : 𝓢(E, ℂ)) (x : E),
      ‖AS ha k f x‖ₑ ≤ convMaj volume (fun z => ENNReal.ofReal (phiRad m (C * 2 ^ k) k ‖z‖))
        (fun y => ‖f y‖ₑ) x := by
  obtain ⟨C, hC0, hC⟩ := AS_kernel_bound ha hhom (m + 1)
  refine ⟨C, hC0, fun k f x => ?_⟩
  rw [AS_eq_kconv]
  refine enorm_kconv_le_convMaj (fun z => (hC k z).trans (le_of_eq ?_)) f x
  unfold phiRad; rw [pow_succ]; ring

/-- The symbol `ρ^α(η) = −i η_α (2π|η|²)⁻¹ ψ(η)`, with `Σ_α ρ^α(η) 2πi η_α = ψ(η)`. -/
def rhoC (α : Fin m) (η : E) : ℂ :=
  (-I * ((η α / (2 * Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ)) * lpPsiC η

lemma contDiffOn_rhoFactor (α : Fin m) :
    ContDiffOn ℝ ∞ (fun η : E => -I * ((η α / (2 * Real.pi * ‖η‖ ^ 2) : ℝ) : ℂ)) {0}ᶜ := by
  refine contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn ?_)
  refine ((ContinuousLinearMap.contDiff
    (EuclideanSpace.proj α : E →L[ℝ] ℝ)).contDiffOn).div
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn (fun η hη => ?_)
  have := norm_pos_iff.2 (Set.mem_compl_singleton_iff.1 hη)
  positivity

lemma isCS_rhoC (α : Fin m) : IsCS (rhoC α) :=
  isCS_lpPsiC.mul_of_vanish (contDiffOn_rhoFactor α) (by norm_num : (0 : ℝ) < 1 / 2)
    fun ξ hξ => lpPsiC_eq_zero_of_le hξ.le

lemma annular_of_lpPsiC {σ : E → ℂ} (h : ∀ η, σ η ≠ 0 → lpPsiC η ≠ 0) :
    ∀ η, σ η ≠ 0 → (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ ((1 : ℕ) : ℤ) := fun η hη => by
  obtain ⟨h1, h2⟩ := lpPsiC_ne_zero_bounds (h η hη)
  constructor
  · norm_num; linarith
  · norm_num; linarith

lemma rhoC_annular (α : Fin m) :
    ∀ η : E, rhoC α η ≠ 0 → (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ ((1 : ℕ) : ℤ) :=
  annular_of_lpPsiC fun _ h => right_ne_zero_of_mul h

lemma sum_rhoC_mul (η : E) :
    ∑ α, rhoC α η * (2 * Real.pi * I * (η α : ℂ)) = lpPsiC η := by
  by_cases hη : η = 0
  · subst hη
    simp [rhoC, lpPsiC_eq_zero_of_le (by simp : ‖(0 : E)‖ ≤ 1 / 2)]
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  have hπ := Real.pi_pos
  have key : ∀ α, rhoC α η * (2 * Real.pi * I * (η α : ℂ)) =
      ((η α ^ 2 / ‖η‖ ^ 2 : ℝ) : ℂ) * lpPsiC η := fun α => by
    have hr : η α / (2 * Real.pi * ‖η‖ ^ 2) * (2 * Real.pi * η α) = η α ^ 2 / ‖η‖ ^ 2 := by
      field_simp
    calc rhoC α η * (2 * Real.pi * I * (η α : ℂ))
        = ((η α / (2 * Real.pi * ‖η‖ ^ 2) * (2 * Real.pi * η α) : ℝ) : ℂ) * (-I * I)
          * lpPsiC η := by unfold rhoC; push_cast; ring
      _ = _ := by rw [hr]; simp
  simp_rw [key, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, sum_sq_eq_norm_sq, div_self (by positivity)]
  simp

/-- `2^j P_j c = Σ_α ρ^α(2^{-j}D) ∂_α c`. -/
lemma zpow_smul_Pj_eq_sum (j : ℤ) (c : 𝓢(E, ℂ)) :
    (((2 : ℝ) ^ j : ℝ) : ℂ) • Pj j c = ∑ α, smult ((isCS_rhoC α).dil j).toS (dj α c) := by
  refine schwartz_eq_of_fourier fun ξ => ?_
  rw [fourier_coe_smul, fourier_coe_sum, fourier_Pj]
  simp_rw [fourier_smult, fourier_lineDeriv_apply, IsCS.toS_apply]
  set η : E := (2 : ℝ) ^ (-j) • ξ with hη
  have hξ : ∀ α, (ξ α : ℂ) = ((2 : ℝ) ^ j : ℝ) * (η α : ℂ) := fun α => by
    rw [hη, PiLp.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← mul_assoc,
      ← zpow_add₀ two_ne_zero]
    simp
  have e : ∀ α, rhoC α η * (2 * Real.pi * I * (ξ α : ℂ) * 𝓕 (⇑c) ξ) =
      ((2 : ℝ) ^ j : ℝ) * 𝓕 (⇑c) ξ * (rhoC α η * (2 * Real.pi * I * (η α : ℂ))) := fun α => by
    rw [hξ]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_rhoC_mul]; ring

/-- The symbol `χ_α(η) = 2πi η_α ψ(η)` of `2^{-k} ∂_α P_k`. -/
def chiD (α : Fin m) (η : E) : ℂ := (2 * Real.pi * I * (η α : ℂ)) * lpPsiC η

lemma isCS_chiD (α : Fin m) : IsCS (chiD α) :=
  isCS_lpPsiC.mul_left (contDiff_const.mul (ofRealCLM.contDiff.comp
    (ContinuousLinearMap.contDiff (EuclideanSpace.proj α : E →L[ℝ] ℝ))))

lemma chiD_annular (α : Fin m) :
    ∀ η : E, chiD α η ≠ 0 → (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ ((1 : ℕ) : ℤ) :=
  annular_of_lpPsiC fun _ h => right_ne_zero_of_mul h

/-- `∂_α P_k v = 2^k χ_α(2^{-k}D) v`. -/
lemma dj_Pj_eq (α : Fin m) (k : ℤ) (v : 𝓢(E, ℂ)) :
    dj α (Pj k v) = (((2 : ℝ) ^ k : ℝ) : ℂ) • smult ((isCS_chiD α).dil k).toS v := by
  refine schwartz_eq_of_fourier fun ξ => ?_
  rw [fourier_lineDeriv_apply, fourier_Pj, fourier_coe_smul, fourier_smult, IsCS.toS_apply]
  unfold chiD
  rw [PiLp.smul_apply, smul_eq_mul]
  have : (ξ α : ℂ) = ((2 : ℝ) ^ k : ℝ) * (((2 : ℝ) ^ (-k) * ξ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
  rw [this]; ring

/-- The symbol `χ_A(η) = i a₁(η) ψ(η)` of `2^{-k} 𝒜₁ P_k`. -/
def chiA (a₁ : E → ℝ) (η : E) : ℂ := (I * (a₁ η : ℂ)) * lpPsiC η

lemma isCS_chiA {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) : IsCS (chiA a₁) :=
  isCS_lpPsiC.mulA ha (by norm_num : (0 : ℝ) < 1 / 2) fun ξ hξ => lpPsiC_eq_zero_of_le hξ.le

lemma chiA_annular (a₁ : E → ℝ) :
    ∀ η : E, chiA a₁ η ≠ 0 → (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ ((1 : ℕ) : ℤ) :=
  annular_of_lpPsiC fun _ h => right_ne_zero_of_mul h

/-- `𝒜₁ P_k v = 2^k χ_A(2^{-k}D) v` (homogeneity of `a₁`). -/
lemma opA_Pj_eq {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (k : ℤ) (v : 𝓢(E, ℂ)) :
    opA a₁ ⇑(Pj k v) = ⇑((((2 : ℝ) ^ k : ℝ) : ℂ) • smult ((isCS_chiA ha).dil k).toS v) := by
  have hv : ∀ ξ : E, ‖ξ‖ < 2 ^ k / 2 → lpPsiC ((2 : ℝ) ^ (-k) • ξ) = 0 := fun ξ hξ =>
    lpPsiC_eq_zero_of_le (by
      rw [norm_dil, zpow_neg, inv_mul_eq_div, div_le_iff₀ (zpow_pos two_pos k)]; linarith)
  rw [Pj, opA_smult ha (isCS_lpPsiC.dil k) (by positivity) hv]
  congr 1
  refine schwartz_eq_of_fourier fun ξ => ?_
  rw [fourier_smult, fourier_coe_smul, fourier_smult, IsCS.toS_apply, IsCS.toS_apply]
  unfold chiA
  rw [hhom _ (zpow_pos two_pos _)]
  have : (a₁ ξ : ℂ) = ((2 : ℝ) ^ k : ℝ) * (((2 : ℝ) ^ (-k) * a₁ ξ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
  rw [this]; ring

end BandOps

/-! ### The three-term Bony decomposition -/

section Decomposition

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The Bony decomposition** of `[𝒜₁, c] v` for `𝓕c ⊂ B̄(0, 2^J)` and
`𝓕v ⊂ {2^{-J} ≤ |ξ| ≤ 2^J}` (all sums finite):
`[𝒜₁, c]v = Σ_k [𝒜₁, S_{k-3}c] P_k v + Σ_j [𝒜₁, P_j c] S_{j-3} v
  + Σ_{|l| ≤ 2} Σ_k [𝒜₁, P_{k+l} c] P_k v`, from `v = Σ_k P_k v` and
`c = S_{k-3} c + Σ_{j ≥ k-2} P_j c`. -/
theorem bc_decomp {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {J : ℤ} (hJ : 0 ≤ J)
    {c v : 𝓢(E, ℂ)} (hc : FBall ((2 : ℝ) ^ J) c) (hv : FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v)
    (x : E) :
    bc a₁ c v x =
      (∑ k ∈ Finset.Icc (-J) (J + 2), bc a₁ (Sj (k - 3) c) (Pj k v) x) +
      (∑ j ∈ Finset.Icc (3 - J) (J + 5), bc a₁ (Pj j c) (Sj (j - 3) v) x) +
      ∑ l ∈ Finset.Icc (-2 : ℤ) 2, ∑ k ∈ Finset.Icc (-J) (J + 2),
        bc a₁ (Pj (k + l) c) (Pj k v) x := by
  set K := Finset.Icc (-J) (J + 2) with hK
  have hvsum : ∑ k ∈ K, Pj k v = v := sum_Pj_eq_self hJ hv le_rfl (by omega)
  have hcsplit : ∀ k ∈ K, c = Sj (k - 3) c + ∑ j ∈ Finset.Icc (k - 2) (J + 5), Pj j c := by
    intro k hk
    rw [hK, Finset.mem_Icc] at hk
    rw [sum_Pj_eq (by omega), Sj_eq_self (j := J + 5)
      (hc.mono (zpow_le_zpow_right₀ one_le_two (by omega))), show k - 2 - 1 = k - 3 by ring]
    abel
  have hsplitIcc : ∀ k ∈ K, ∑ j ∈ Finset.Icc (k - 2) (J + 5), bc a₁ (Pj j c) (Pj k v) x =
      (∑ l ∈ Finset.Icc (-2 : ℤ) 2, bc a₁ (Pj (k + l) c) (Pj k v) x) +
      ∑ j ∈ Finset.Icc (k + 3) (J + 5), bc a₁ (Pj j c) (Pj k v) x := by
    intro k hk
    rw [hK, Finset.mem_Icc] at hk
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (k - 2) (J + 5)) (fun j => j ≤ k + 2)]
    congr 1
    · have e : (Finset.Icc (k - 2) (J + 5)).filter (fun j => j ≤ k + 2) =
          (Finset.Icc (-2 : ℤ) 2).image (k + ·) := by
        rw [Finset.image_add_left_Icc]; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [e, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have step1 : bc a₁ c v x = ∑ k ∈ K, bc a₁ c (Pj k v) x := by
    conv_lhs => rw [← hvsum]
    exact bc_sum_right ha hhom K c _ x
  have step2 : ∀ k ∈ K, bc a₁ c (Pj k v) x = bc a₁ (Sj (k - 3) c) (Pj k v) x +
      ((∑ l ∈ Finset.Icc (-2 : ℤ) 2, bc a₁ (Pj (k + l) c) (Pj k v) x) +
      ∑ j ∈ Finset.Icc (k + 3) (J + 5), bc a₁ (Pj j c) (Pj k v) x) := by
    intro k hk
    conv_lhs => rw [hcsplit k hk]
    rw [bc_add_left ha hhom, bc_sum_left ha hhom, hsplitIcc k hk]
  have step3 : ∑ k ∈ K, ∑ j ∈ Finset.Icc (k + 3) (J + 5), bc a₁ (Pj j c) (Pj k v) x =
      ∑ j ∈ Finset.Icc (3 - J) (J + 5), bc a₁ (Pj j c) (Sj (j - 3) v) x := by
    rw [Finset.sum_comm' (t' := Finset.Icc (3 - J) (J + 5))
      (s' := fun j => Finset.Icc (-J) (j - 3))
      (fun k j => by simp only [hK, Finset.mem_Icc]; omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [← bc_sum_right ha hhom, sum_Pj_eq (by omega),
      Sj_eq_zero (j := -J - 1) hv (zpow_le_zpow_right₀ one_le_two (by omega)), sub_zero]
  rw [step1, Finset.sum_congr rfl step2, Finset.sum_add_distrib, Finset.sum_add_distrib, step3,
    Finset.sum_comm (s := K) (t := Finset.Icc (-2 : ℤ) 2)]
  ring

lemma FAnn.mul_FBall' {r R ρ : ℝ} {f g : 𝓢(E, ℂ)} {p : 𝓢(E, ℂ)} (hp : ∀ x, p x = g x * f x)
    (hf : FBall ρ f) (hg : FAnn r R g) : FAnn (r - ρ) (R + ρ) p :=
  FAnn.mul_FBall (fun x => by rw [hp, mul_comm]) hf hg

lemma two_zpow_add' (k n : ℤ) : (2 : ℝ) ^ (k + n) = 2 ^ k * 2 ^ n := zpow_add₀ two_ne_zero k n

/-- The product of a band-`(k-2)` lowpass and a band-`k` piece lives in `{2^{k-3} ≤ |ξ| ≤ 2^{k+3}}`. -/
lemma FAnn_mul_band {k : ℤ} {b u p : 𝓢(E, ℂ)} (hp : ∀ x, p x = b x * u x)
    (hb : FBall ((2 : ℝ) ^ (k - 2)) b) (hu : FAnn ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1)) u) :
    FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) p := by
  refine (FAnn.mul_FBall hp hb hu).mono ?_ ?_
  · rw [sub_eq_add_neg k 3, sub_eq_add_neg k 1, sub_eq_add_neg k 2, two_zpow_add', two_zpow_add',
      two_zpow_add']
    have := zpow_pos (two_pos : (0 : ℝ) < 2) k
    norm_num; nlinarith
  · rw [sub_eq_add_neg k 2, two_zpow_add', two_zpow_add', two_zpow_add']
    have := zpow_pos (two_pos : (0 : ℝ) < 2) k
    norm_num; nlinarith

lemma FAnn_mul_band' {k : ℤ} {b u p : 𝓢(E, ℂ)} (hp : ∀ x, p x = u x * b x)
    (hb : FBall ((2 : ℝ) ^ (k - 2)) b) (hu : FAnn ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1)) u) :
    FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) p :=
  FAnn_mul_band (fun x => by rw [hp, mul_comm]) hb hu

lemma FBall_Sj_sub3 (k : ℤ) (f : 𝓢(E, ℂ)) : FBall ((2 : ℝ) ^ (k - 2)) (Sj (k - 3) f) := by
  have := FBall_Sj (k - 3) f
  rwa [show k - 3 + 1 = k - 2 by ring] at this

/-- **Term I** as a Schwartz function: `[𝒜₁, S_{k-3}c] P_k v` with `𝒜₁ = 𝒜₁ d̃_k` on its band. -/
def termI {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (k : ℤ) (c v : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  AS ha k (smul2 (Sj (k - 3) c) (Pj k v)) - smul2 (Sj (k - 3) c) (AS ha k (Pj k v))

lemma FAnn_Pj_band (k : ℤ) (f : 𝓢(E, ℂ)) :
    FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (Pj k f) :=
  (FAnn_Pj k f).mono (zpow_le_zpow_right₀ one_le_two (by omega))
    (zpow_le_zpow_right₀ one_le_two (by omega))

lemma bc_eq_termI {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (k : ℤ) (c v : 𝓢(E, ℂ)) (x : E) :
    bc a₁ (Sj (k - 3) c) (Pj k v) x = termI ha k c v x := by
  have h1 := opA_eq_AS ha (FAnn_mul_band (fun y => smul2_apply _ _ y) (FBall_Sj_sub3 k c)
    (FAnn_Pj k v))
  have h2 := opA_eq_AS ha (FAnn_Pj_band k v)
  simp only [bc, termI, sub_apply, smul2_apply]
  rw [h1, h2]

lemma FAnn_termI {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (k : ℤ) (c v : 𝓢(E, ℂ)) :
    FAnn ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 3)) (termI ha k c v) :=
  ((FAnn_mul_band (fun y => smul2_apply _ _ y) (FBall_Sj_sub3 k c) (FAnn_Pj k v)).smult _).sub
    (FAnn_mul_band (fun y => smul2_apply _ _ y) (FBall_Sj_sub3 k c) ((FAnn_Pj k v).smult _))

/-- **Term II** as a Schwartz function, for `𝓕v ⊂ {|ξ| ≥ 2^{-J}}`. -/
def termII {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (J j : ℤ) (c v : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  AS ha j (smul2 (Pj j c) (Sj (j - 3) v)) -
    smul2 (Pj j c) (∑ k ∈ Finset.Icc (-J) (j - 3), AS ha k (Pj k v))

lemma bc_eq_termII {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {J j : ℤ} (hj : 3 - J ≤ j)
    (c : 𝓢(E, ℂ)) {v : 𝓢(E, ℂ)} (hv : FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v) (x : E) :
    bc a₁ (Pj j c) (Sj (j - 3) v) x = termII ha J j c v x := by
  have hS : Sj (j - 3) v = ∑ k ∈ Finset.Icc (-J) (j - 3), Pj k v := by
    rw [sum_Pj_eq (by omega), Sj_eq_zero (j := -J - 1) hv
      (zpow_le_zpow_right₀ one_le_two (by omega)), sub_zero]
  have h1 := opA_eq_AS ha (FAnn_mul_band' (fun y => smul2_apply _ _ y)
    (FBall_Sj_sub3 j v) (FAnn_Pj j c))
  simp only [bc, termII, sub_apply, smul2_apply]
  rw [h1]
  congr 2
  conv_lhs => rw [hS]
  rw [opA_sum ha hhom, schwartz_sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [opA_eq_AS ha (FAnn_Pj_band k v)]

lemma FAnn_termII {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (J j : ℤ) (c v : 𝓢(E, ℂ)) :
    FAnn ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 3)) (termII ha J j c v) := by
  refine ((FAnn_mul_band' (fun y => smul2_apply _ _ y) (FBall_Sj_sub3 j v)
    (FAnn_Pj j c)).smult _).sub (FAnn_mul_band' (fun y => smul2_apply _ _ y) ?_ (FAnn_Pj j c))
  refine FBall.sum _ fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact ((FAnn_Pj k v).smult _).toFBall.mono (zpow_le_zpow_right₀ one_le_two (by omega))

end Decomposition

/-! ### Term I: `c` below `v` -/

section TermI

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma sqE_mul_left (S : Finset ℤ) (c : E → ℝ≥0∞) (b : ℤ → E → ℝ≥0∞) (x : E) :
    sqE S (fun k y => c y * b k y) x = c x * sqE S b x := by
  unfold sqE
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

lemma sqE_sum_le {ι : Type*} (T : Finset ι) (S : Finset ℤ) (b : ι → ℤ → E → ℝ≥0∞) (x : E) :
    sqE S (fun k y => ∑ i ∈ T, b i k y) x ≤ ∑ i ∈ T, sqE S (b i) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [sqE]
  | insert i T hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (sqE_add_le S (b i) (fun k y => ∑ j ∈ T, b j k y) x).trans (by gcongr)

lemma sqE_shift (S : Finset ℤ) (l : ℤ) (a : ℤ → E → ℝ≥0∞) (x : E) :
    sqE S (fun k => a (k + l)) x = sqE (S.image (· + l)) a x := by
  unfold sqE
  rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]

lemma integrable_schwartz_kernel_mul (K f : 𝓢(E, ℂ)) (x : E) :
    Integrable (fun y => K (x - y) * f y) := by
  refine f.integrable.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 K)
    (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa using K.norm_le_seminorm ℝ (x - y)

lemma segment_norm_sub_le {x y z : E} (hz : z ∈ segment ℝ x y) : ‖z - x‖ ≤ ‖y - x‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- **Mean value with maximal control**: if `Σ_α |∂_α b| ≤ C_d g` on `[x, y]`, then
`|b(y) − b(x)| ≤ C_d |y − x| g`. -/
lemma enorm_sub_le_of_dj {b : 𝓢(E, ℂ)} {x y : E} {g : ℝ≥0∞} {Cd : ℝ} (hCd : 0 < Cd)
    (hb : ∀ z ∈ segment ℝ x y, ∑ α, ‖dj α b z‖ₑ ≤ ENNReal.ofReal Cd * g) :
    ‖b y - b x‖ₑ ≤ ENNReal.ofReal (Cd * ‖y - x‖) * g := by
  by_cases hxy : y = x
  · subst hxy; simp
  rcases eq_or_ne g ⊤ with rfl | hg
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2
      (mul_pos hCd (norm_pos_iff.2 (sub_ne_zero.2 hxy)))).ne']
    exact le_top
  set g' := g.toReal with hg'
  have hgg : g = ENNReal.ofReal g' := (ENNReal.ofReal_toReal hg).symm
  have hg'0 : 0 ≤ g' := ENNReal.toReal_nonneg
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (⇑b) z‖ ≤ Cd * g' := fun z hz => by
    refine (norm_clm_le_sum_coord _).trans ?_
    have h := hb z hz
    rw [hgg, ← ENNReal.ofReal_mul hCd.le] at h
    have e : ∑ α, ‖dj α b z‖ₑ = ENNReal.ofReal (∑ α, ‖fderiv ℝ (⇑b) z (coordDir α)‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [dj_apply, ofReal_norm]
    rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => b.differentiableAt) hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [← ofReal_norm, hgg, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h.trans (le_of_eq (by ring)))

/-- `|L(z)| |z| (1 + 2^k|z|)^{m+1} ≤ C Φ_{k,m+1}(z)` when `|L(z)| ≤ C 2^{k(m+1)}(1 + 2^k|z|)^{-(2m+3)}`. -/
lemma kernel_moment_le {CL : ℝ} (k : ℤ) (z : E) {Lz : ℝ} (hL0 : 0 ≤ Lz)
    (hL : Lz ≤ CL * ((2 : ℝ) ^ k) ^ (m + 1) / (1 + 2 ^ k * ‖z‖) ^ (2 * m + 3)) :
    Lz * ((1 + 2 ^ k * ‖z‖) ^ (m + 1) * ‖z‖) ≤ CL * phiMaj m k (m + 1) z := by
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set t := 2 ^ k * ‖z‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hpos : 0 < (1 + t) ^ (2 * m + 3) := by positivity
  rw [le_div_iff₀ hpos] at hL
  rw [phiMaj, ← ht, mul_div_assoc', le_div_iff₀ (by positivity)]
  have key : Lz * ((1 + t) ^ (m + 1) * ‖z‖) * (1 + t) ^ (m + 1) * 2 ^ k ≤
      CL * ((2 : ℝ) ^ k) ^ m * 2 ^ k := by
    calc Lz * ((1 + t) ^ (m + 1) * ‖z‖) * (1 + t) ^ (m + 1) * 2 ^ k
        = Lz * t * (1 + t) ^ (2 * m + 2) := by rw [ht]; ring
      _ ≤ Lz * (1 + t) * (1 + t) ^ (2 * m + 2) := by gcongr; linarith
      _ = Lz * (1 + t) ^ (2 * m + 3) := by ring
      _ ≤ CL * ((2 : ℝ) ^ k) ^ (m + 1) := hL
      _ = CL * ((2 : ℝ) ^ k) ^ m * 2 ^ k := by ring
  exact le_of_mul_le_mul_right (by linarith) h2

/-- **Term I, pointwise** (manuscript, Term I): with `G = Σ_α M ∂_α c`,
`|[𝒜₁, S_{k-3}c] P_k v (x)| ≤ G(x) (C Φ_{k,m+1} ∗ |P_k v|)(x)`. The kernel `L_k` of `𝒜₁ d̃_k`
obeys `|L_k(z)| ≤ C 2^{k(m+1)}(1 + 2^k|z|)^{-2m-3}`, and by the mean value theorem and
Lemma `lem:maj`(3) for `∂S_{k-3}c = S_{k-3}∂c`,
`|b(y) − b(x)| ≤ C |x − y| (1 + 2^k|x − y|)^{m+1} G(x)`. -/
lemma termI_pointwise (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℤ) (c v : 𝓢(E, ℂ)) (x : E),
      ‖termI ha k c v x‖ₑ ≤ (∑ α, hlMaximal volume (⇑(dj α c)) x) *
        convMaj volume (fun z => ENNReal.ofReal (phiRad m C k ‖z‖)) (fun y => ‖Pj k v y‖ₑ) x := by
  obtain ⟨CL, hCL0, hCL⟩ := AS_kernel_bound ha hhom (2 * m + 3)
  obtain ⟨Bς, hBς0, hBς⟩ := (isCS_bumpC (m := m)).cpt.exists_bound_iteratedFDeriv
    isCS_bumpC.smooth (m + 1)
  have hsupp : Function.support (bumpC (m := m)) ⊆ closedBall 0 2 := fun η hη =>
    mem_closedBall_zero_iff.2 (bumpC_ne_zero_bound hη).le
  set C3 : ℝ := maj2Const m (m + 1) * 2 ^ m * Bς * phiL1 m + 1 with hC3def
  have hC3' : 0 ≤ maj2Const m (m + 1) * 2 ^ m * Bς * phiL1 m := by
    have := maj2Const_nonneg (m := m) (m + 1); have := phiL1_nonneg (m := m); positivity
  have hC3 : 0 < C3 := by rw [hC3def]; linarith
  refine ⟨CL * C3, by positivity, fun k c v x => ?_⟩
  set b := Sj (k - 3) c with hb
  set u := Pj k v with hu
  set G := ∑ α, hlMaximal volume (⇑(dj α c)) x with hG
  have hdb : ∀ y, ∀ z ∈ segment ℝ x y, ∑ α, ‖dj α b z‖ₑ ≤
      ENNReal.ofReal (C3 * (1 + 2 ^ k * ‖y - x‖) ^ (m + 1)) * G := by
    intro y z hz
    rw [hG, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [hb, dj_Sj, Sj, smult_eq_kconv, IsCS.coe_toS]
    have h := maj3_lowpass hm (σ := bumpC) (R := 2) (B := Bς) (by norm_num) isCS_bumpC.smooth
      hsupp hBς (j := k - 3) (k := k) (by omega) (f := ⇑(dj α c))
      (dj α c).continuous.aestronglyMeasurable x z
    refine h.trans ?_
    gcongr ?_ * _
    refine ENNReal.ofReal_le_ofReal ?_
    have hzx := segment_norm_sub_le hz
    calc maj2Const m (m + 1) * 2 ^ m * Bς * (1 + 2 ^ k * ‖z - x‖) ^ (m + 1) * phiL1 m
        = (maj2Const m (m + 1) * 2 ^ m * Bς * phiL1 m) * (1 + 2 ^ k * ‖z - x‖) ^ (m + 1) := by
          ring
      _ ≤ C3 * (1 + 2 ^ k * ‖y - x‖) ^ (m + 1) := by
          gcongr
          · linarith
  have hbsub : ∀ y, ‖b y - b x‖ₑ ≤
      ENNReal.ofReal (C3 * (1 + 2 ^ k * ‖y - x‖) ^ (m + 1) * ‖y - x‖) * G := fun y =>
    enorm_sub_le_of_dj (by positivity) (hdb y)
  set σS := ((isCS_dtilC.dil k).mulA ha (two_zpow_div_pos k) (dtilC_dil_vanish k)).toS with hσS
  set L : 𝓢(E, ℂ) := 𝓕⁻ σS with hL
  have hLfun : ⇑L = 𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * (dtR ((2 : ℝ) ^ (-k) • ξ) : ℂ)) := by
    rw [hL, SchwartzMap.fourierInv_coe]; rfl
  have hAS : ∀ (f : 𝓢(E, ℂ)) (x' : E), AS ha k f x' = ∫ y, L (x' - y) * f y := fun f x' => by
    rw [AS, smult_eq_kconv, kconv_apply, ← SchwartzMap.fourierInv_coe]
  have hrep : termI ha k c v x = ∫ y, L (x - y) * ((b y - b x) * u y) := by
    simp only [termI, sub_apply, smul2_apply]
    rw [← hb, ← hu, hAS, hAS, ← integral_const_mul, ← integral_sub
      (integrable_schwartz_kernel_mul L (smul2 b u) x)
      ((integrable_schwartz_kernel_mul L u x).const_mul _)]
    congr 1; funext y; simp only [smul2_apply]; ring
  have hκm : Measurable fun z : E => ENNReal.ofReal (phiRad m (CL * C3) k ‖z‖) :=
    ENNReal.measurable_ofReal.comp ((measurable_phiRad _ k).comp measurable_norm)
  rw [hrep]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ y, ‖L (x - y) * ((b y - b x) * u y)‖ₑ
      ≤ ∫⁻ y, G * (ENNReal.ofReal (phiRad m (CL * C3) k ‖x - y‖) * ‖u y‖ₑ) :=
        lintegral_mono fun y => by
          rw [eNorm_mul, eNorm_mul]
          calc ‖L (x - y)‖ₑ * (‖b y - b x‖ₑ * ‖u y‖ₑ)
              ≤ ‖L (x - y)‖ₑ * (ENNReal.ofReal (C3 * (1 + 2 ^ k * ‖y - x‖) ^ (m + 1) * ‖y - x‖)
                  * G * ‖u y‖ₑ) := by gcongr; exact hbsub y
            _ = G * (ENNReal.ofReal (‖L (x - y)‖ *
                  (C3 * (1 + 2 ^ k * ‖y - x‖) ^ (m + 1) * ‖y - x‖)) * ‖u y‖ₑ) := by
                rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]; ring
            _ ≤ G * (ENNReal.ofReal (phiRad m (CL * C3) k ‖x - y‖) * ‖u y‖ₑ) := by
                gcongr
                rw [phiRad_norm, norm_sub_rev y x]
                have := kernel_moment_le (Lz := ‖L (x - y)‖) k (x - y) (norm_nonneg _)
                  (by rw [hLfun]; exact hCL k (x - y))
                calc ‖L (x - y)‖ * (C3 * (1 + 2 ^ k * ‖x - y‖) ^ (m + 1) * ‖x - y‖)
                    = C3 * (‖L (x - y)‖ * ((1 + 2 ^ k * ‖x - y‖) ^ (m + 1) * ‖x - y‖)) := by
                      ring
                  _ ≤ C3 * (CL * phiMaj m k (m + 1) (x - y)) := by gcongr
                  _ = _ := by ring
    _ = G * convMaj volume (fun z => ENNReal.ofReal (phiRad m (CL * C3) k ‖z‖))
          (fun y => ‖u y‖ₑ) x := by
        rw [lintegral_const_mul _ (show Measurable fun y : E =>
          ENNReal.ofReal (phiRad m (CL * C3) k ‖x - y‖) * ‖u y‖ₑ from
          (hκm.comp (measurable_const.sub measurable_id)).mul u.continuous.measurable.eNorm)]
        rfl

/-- **Term I in `L^{p₃}`**: `‖Σ_{k∈S} [𝒜₁, S_{k-3}c] P_k v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}`,
uniformly in the finite set `S` (converse `lem:sq`, Hölder, `lem:vec` at `p₂`,
Littlewood–Paley and the maximal theorem). -/
theorem termI_Lp (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (c v : 𝓢(E, ℂ)),
      eLpNorm (⇑(∑ k ∈ S, termI ha k c v)) (ENNReal.ofReal p₃) volume ≤
        C * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨Cc, hCc, hconv⟩ := converse_Lp' hm h3
  obtain ⟨C, hC0, hpt⟩ := termI_pointwise hm ha hhom
  obtain ⟨KP, hKP, hLP⟩ := sq_Lp' hm isCS_lpPsiC (annular_of_lpPsiC fun _ h => h) h2
  set V := vecConst m p₂ (ENNReal.ofReal (C * phiL1 m)) with hV
  set CM := hlMaximalConst m (ENNReal.ofReal p₁) with hCM
  refine ⟨Cc * (CM * (V ^ (1 / p₂) * KP)), ENNReal.mul_ne_top hCc (ENNReal.mul_ne_top
    (hlMaximalConst_ne_top h1) (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (vecConst_ne_top h2 ENNReal.ofReal_ne_top)) hKP)), fun S c v => ?_⟩
  have hp1 : 0 < p₁ := by linarith
  have hp2 : 0 < p₂ := by linarith
  have hp3 : 0 < p₃ := by linarith
  set G : E → ℝ≥0∞ := fun x => ∑ α, hlMaximal volume (⇑(dj α c)) x with hG
  have hGm : AEMeasurable G :=
    (Finset.measurable_sum _ fun α _ => measurable_hlMaximal volume _).aemeasurable
  have hκm : ∀ k : ℤ, Measurable fun z : E => ENNReal.ofReal (phiRad m C k ‖z‖) := fun k =>
    ENNReal.measurable_ofReal.comp ((measurable_phiRad _ k).comp measurable_norm)
  set cv : ℤ → E → ℝ≥0∞ := fun k x => convMaj volume
    (fun z => ENNReal.ofReal (phiRad m C k ‖z‖)) (fun y => ‖Pj k v y‖ₑ) x with hcv
  have hcvm : ∀ k, Measurable (cv k) := fun k =>
    measurable_convMaj volume (hκm k) (Pj k v).continuous.measurable.eNorm
  have hGLp : Lp' p₁ G ≤ CM * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume := by
    refine (Lp'_sum h1.le Finset.univ fun α => (measurable_hlMaximal volume _).aemeasurable).trans
      ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => Lp'_hlMaximal_le h1 _
  have hcvLp : Lp' p₂ (sqE S cv) ≤ V ^ (1 / p₂) * (KP * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) :=
    (vec_Lp' hm S hC0 (a := fun k y => ‖Pj k v y‖ₑ)
      (fun k => (Pj k v).continuous.measurable.eNorm) h2).trans (by gcongr; exact hLP S v)
  calc eLpNorm (⇑(∑ k ∈ S, termI ha k c v)) (ENNReal.ofReal p₃) volume
      ≤ Cc * Lp' p₃ (sqE S fun k x => ‖termI ha k c v x‖ₑ) :=
        hconv S _ fun k _ => FAnn_termI ha k c v
    _ ≤ Cc * Lp' p₃ (fun x => G x * sqE S cv x) := by
        gcongr
        refine Lp'_mono hp3 fun x => ?_
        rw [← sqE_mul_left]
        exact sqE_mono (fun k _ y => hpt k c v y) x
    _ ≤ Cc * (Lp' p₁ G * Lp' p₂ (sqE S cv)) := by
        gcongr
        exact Lp'_holder hp1 hp2 hp hGm (aemeasurable_sqE fun k => (hcvm k).aemeasurable)
    _ ≤ Cc * ((CM * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          (V ^ (1 / p₂) * (KP * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume))) := by
        gcongr
    _ = Cc * (CM * (V ^ (1 / p₂) * KP)) *
          (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
            eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by ring

end TermI

/-! ### Term II: `c` above `v` -/

section TermII

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma convMaj_mono_right {κ a b : E → ℝ≥0∞} (hab : ∀ y, a y ≤ b y) (x : E) :
    convMaj volume κ a x ≤ convMaj volume κ b x :=
  lintegral_mono fun y => by gcongr; exact hab y

lemma convMaj_phiRad_mul {C t : ℝ} (ht : 0 ≤ t) (k : ℤ) (a : E → ℝ≥0∞) (x : E) :
    convMaj volume (fun z => ENNReal.ofReal (phiRad m (C * t) k ‖z‖)) a x =
      convMaj volume (fun z => ENNReal.ofReal (phiRad m C k ‖z‖))
        (fun y => ENNReal.ofReal t * a y) x := by
  unfold convMaj
  refine lintegral_congr fun y => ?_
  have : phiRad m (C * t) k ‖x - y‖ = t * phiRad m C k ‖x - y‖ := by unfold phiRad; ring
  show ENNReal.ofReal (phiRad m (C * t) k ‖x - y‖) * a y =
    ENNReal.ofReal (phiRad m C k ‖x - y‖) * (ENNReal.ofReal t * a y)
  rw [this, ENNReal.ofReal_mul ht]; ring

/-- `|S_j v| ≤ C M v` pointwise. -/
lemma enorm_Sj_le (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (v : 𝓢(E, ℂ)) (y : E),
    ‖Sj j v y‖ₑ ≤ ENNReal.ofReal C * hlMaximal volume (⇑v) y := by
  obtain ⟨Bς, hBς0, hBς⟩ := (isCS_bumpC (m := m)).cpt.exists_bound_iteratedFDeriv
    isCS_bumpC.smooth (m + 1)
  have hsupp : Function.support (bumpC (m := m)) ⊆ closedBall 0 2 := fun η hη =>
    mem_closedBall_zero_iff.2 (bumpC_ne_zero_bound hη).le
  refine ⟨maj2Const m (m + 1) * 2 ^ m * Bς * phiL1 m, by
    have := maj2Const_nonneg (m := m) (m + 1); have := phiL1_nonneg (m := m); positivity,
    fun j v y => ?_⟩
  rw [Sj, smult_eq_kconv, IsCS.coe_toS]
  have h := maj3_lowpass hm (σ := bumpC) (R := 2) (B := Bς) (by norm_num) isCS_bumpC.smooth
    hsupp hBς (j := j) (k := j) le_rfl (f := ⇑v) v.continuous.aestronglyMeasurable y y
  simpa using h

/-- The square function of `2^j P_j c` is controlled by `∇c`: `2^j P_j = Σ_α ρ^α(2^{-j}D) ∂_α`. -/
lemma sqE_zpow_Pj_Lp (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (c : 𝓢(E, ℂ)),
      Lp' p (sqE S fun j y => ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ) ≤
        K * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p) volume := by
  have h := fun α : Fin m => sq_Lp' hm (isCS_rhoC α) (rhoC_annular α) hp
  choose K hK hsq using h
  refine ⟨∑ α, K α, ENNReal.sum_ne_top.2 fun α _ => hK α, fun S c => ?_⟩
  have hpt : ∀ j y, ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ ≤
      ∑ α, ‖smult ((isCS_rhoC α).dil j).toS (dj α c) y‖ₑ := fun j y => by
    have e := congrArg (fun f : 𝓢(E, ℂ) => f y) (zpow_smul_Pj_eq_sum j c)
    simp only [smul_apply, schwartz_sum_apply] at e
    calc ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ
        = ‖(((2 : ℝ) ^ j : ℝ) : ℂ) • Pj j c y‖ₑ := by
          rw [eNorm_smul, ← ofReal_norm (((2 : ℝ) ^ j : ℝ) : ℂ), Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
      _ = _ := by rw [e]
      _ ≤ _ := eNorm_sum_le _ _
  calc Lp' p (sqE S fun j y => ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ)
      ≤ Lp' p (fun x => ∑ α, sqE S (fun j y => ‖smult ((isCS_rhoC α).dil j).toS (dj α c) y‖ₑ) x) :=
        Lp'_mono (by linarith) fun x =>
          (sqE_mono (fun j _ y => hpt j y) x).trans (sqE_sum_le _ S _ x)
    _ ≤ ∑ α, Lp' p (sqE S fun j y => ‖smult ((isCS_rhoC α).dil j).toS (dj α c) y‖ₑ) :=
        Lp'_sum hp.le _ fun α => aemeasurable_sqE fun j =>
          (smult _ _).continuous.measurable.eNorm.aemeasurable
    _ ≤ ∑ α, K α * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p) volume :=
        Finset.sum_le_sum fun α _ => hsq α S (dj α c)
    _ ≤ ∑ α, (∑ β, K β) * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p) volume :=
        Finset.sum_le_sum fun α _ => by
          gcongr
          exact Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ α)
    _ = _ := by rw [Finset.mul_sum]

/-- **Term II, pointwise** (manuscript, Term II): with `w_j = 2^j |P_j c|`,
`|[𝒜₁, P_j c] S_{j-3} v(x)| ≤ (C Φ_{j,m+1} ∗ (C' M v · w_j))(x) + C'' M v(x) w_j(x)`. -/
lemma termII_pointwise (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) :
    ∃ CA C3 C4 : ℝ, 0 ≤ CA ∧ 0 ≤ C3 ∧ 0 ≤ C4 ∧ ∀ (J j : ℤ), 3 - J ≤ j → ∀ (c v : 𝓢(E, ℂ)),
      FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v → ∀ x : E,
      ‖termII ha J j c v x‖ₑ ≤
        convMaj volume (fun z => ENNReal.ofReal (phiRad m CA j ‖z‖))
          (fun y => ENNReal.ofReal C3 * hlMaximal volume (⇑v) y *
            (ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ)) x +
        ENNReal.ofReal C4 * hlMaximal volume (⇑v) x *
          (ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c x‖ₑ) := by
  obtain ⟨CA, hCA0, hCA⟩ := AS_enorm_le ha hhom
  obtain ⟨C3, hC30, hC3⟩ := enorm_Sj_le hm
  obtain ⟨C4, hC40, hC4⟩ := maj4_lowpass_bound hm ha hhom
  refine ⟨CA, C3, C4, hCA0, hC30, hC40, fun J j hj c v hv x => ?_⟩
  have h1 := opA_eq_AS ha (FAnn_mul_band' (fun y => smul2_apply _ _ y)
    (FBall_Sj_sub3 j v) (FAnn_Pj j c))
  rw [← bc_eq_termII ha hhom hj c hv x, bc, h1]
  refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
  · refine (hCA j _ x).trans ?_
    rw [convMaj_phiRad_mul (by positivity)]
    refine convMaj_mono_right (fun y => ?_) x
    rw [smul2_apply, eNorm_mul]
    calc ENNReal.ofReal ((2 : ℝ) ^ j) * (‖Pj j c y‖ₑ * ‖Sj (j - 3) v y‖ₑ)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ j) * (‖Pj j c y‖ₑ *
            (ENNReal.ofReal C3 * hlMaximal volume (⇑v) y)) := by gcongr; exact hC3 _ v y
      _ = _ := by ring
  · rw [eNorm_mul]
    calc ‖Pj j c x‖ₑ * ‖opA a₁ ⇑(Sj (j - 3) v) x‖ₑ
        ≤ ‖Pj j c x‖ₑ * (ENNReal.ofReal (C4 * 2 ^ (j - 3)) * hlMaximal volume (⇑v) x) := by
          gcongr; exact hC4 _ v x
      _ ≤ ‖Pj j c x‖ₑ * (ENNReal.ofReal C4 * ENNReal.ofReal ((2 : ℝ) ^ j) *
            hlMaximal volume (⇑v) x) := by
          gcongr
          rw [← ENNReal.ofReal_mul hC40]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ one_le_two (by omega)) hC40)
      _ = _ := by ring

/-- **Term II in `L^{p₃}`**: for `v` with Fourier support in `2^{-J} ≤ |ξ| ≤ 2^J`,
`‖Σ_{j∈S} [𝒜₁, P_j c] S_{j-3} v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}` (converse `lem:sq`,
`lem:vec` at `p₃`, Hölder, the maximal theorem, and `lem:sq` for `2^j P_j c`). -/
theorem termII_Lp (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (J : ℤ) (S : Finset ℤ), (∀ j ∈ S, 3 - J ≤ j) → ∀ (c v : 𝓢(E, ℂ)),
      FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v →
      eLpNorm (⇑(∑ j ∈ S, termII ha J j c v)) (ENNReal.ofReal p₃) volume ≤
        C * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨Cc, hCc, hconv⟩ := converse_Lp' hm h3
  obtain ⟨CA, C3, C4, hCA0, hC30, hC40, hpt⟩ := termII_pointwise hm ha hhom
  obtain ⟨KW, hKW, hW⟩ := sqE_zpow_Pj_Lp hm h1
  set V := vecConst m p₃ (ENNReal.ofReal (CA * phiL1 m)) with hV
  set CM := hlMaximalConst m (ENNReal.ofReal p₂) with hCM
  set D := V ^ (1 / p₃) * ENNReal.ofReal C3 + ENNReal.ofReal C4 with hD
  have hDtop : D ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (one_div_nonneg.2 (by linarith)) (vecConst_ne_top h3 ENNReal.ofReal_ne_top))
      ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨Cc * (D * (CM * KW)), ENNReal.mul_ne_top hCc (ENNReal.mul_ne_top hDtop
    (ENNReal.mul_ne_top (hlMaximalConst_ne_top h2) hKW)), fun J S hS c v hv => ?_⟩
  have hp1 : 0 < p₁ := by linarith
  have hp2 : 0 < p₂ := by linarith
  have hp3 : 0 < p₃ := by linarith
  set Mv : E → ℝ≥0∞ := hlMaximal volume (⇑v) with hMv
  have hMvm : Measurable Mv := measurable_hlMaximal volume _
  set w : ℤ → E → ℝ≥0∞ := fun j y => ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ with hw
  have hwm : ∀ j, Measurable (w j) := fun j =>
    measurable_const.mul (Pj j c).continuous.measurable.eNorm
  have hκm : ∀ k : ℤ, Measurable fun z : E => ENNReal.ofReal (phiRad m CA k ‖z‖) := fun k =>
    ENNReal.measurable_ofReal.comp ((measurable_phiRad _ k).comp measurable_norm)
  set A : ℤ → E → ℝ≥0∞ := fun j x => convMaj volume
    (fun z => ENNReal.ofReal (phiRad m CA j ‖z‖))
      (fun y => ENNReal.ofReal C3 * Mv y * w j y) x with hA
  have hAm : ∀ j, Measurable (A j) := fun j =>
    measurable_convMaj volume (hκm j) ((measurable_const.mul hMvm).mul (hwm j))
  set B : ℤ → E → ℝ≥0∞ := fun j x => ENNReal.ofReal C4 * Mv x * w j x with hB
  have hBm : ∀ j, Measurable (B j) := fun j => (measurable_const.mul hMvm).mul (hwm j)
  have hp' : 1 / p₃ = 1 / p₂ + 1 / p₁ := by rw [hp]; ring
  have hMLp : Lp' p₂ Mv ≤ CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := Lp'_hlMaximal_le h2 _
  have hWS := hW S c
  have hAL : Lp' p₃ (sqE S A) ≤ V ^ (1 / p₃) * ENNReal.ofReal C3 *
      ((CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) *
        (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume)) := by
    calc Lp' p₃ (sqE S A)
        ≤ V ^ (1 / p₃) * Lp' p₃ (sqE S fun j y => ENNReal.ofReal C3 * Mv y * w j y) :=
          vec_Lp' hm S hCA0 (fun j => (measurable_const.mul hMvm).mul (hwm j)) h3
      _ = V ^ (1 / p₃) * Lp' p₃ (fun x => (ENNReal.ofReal C3 * Mv x) * sqE S w x) := by
          congr 2; funext x; exact sqE_mul_left S (fun y => ENNReal.ofReal C3 * Mv y) w x
      _ ≤ V ^ (1 / p₃) * (Lp' p₂ (fun x => ENNReal.ofReal C3 * Mv x) * Lp' p₁ (sqE S w)) := by
          gcongr
          exact Lp'_holder hp2 hp1 hp' (measurable_const.mul hMvm).aemeasurable
            (aemeasurable_sqE fun j => (hwm j).aemeasurable)
      _ = V ^ (1 / p₃) * (ENNReal.ofReal C3 * Lp' p₂ Mv * Lp' p₁ (sqE S w)) := by
          rw [Lp'_const_mul hp2 _ hMvm.aemeasurable]
      _ ≤ V ^ (1 / p₃) * (ENNReal.ofReal C3 * (CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) *
            (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume)) := by gcongr
      _ = _ := by ring
  have hBL : Lp' p₃ (sqE S B) ≤ ENNReal.ofReal C4 *
      ((CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) *
        (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume)) := by
    calc Lp' p₃ (sqE S B)
        = Lp' p₃ (fun x => (ENNReal.ofReal C4 * Mv x) * sqE S w x) := by
          congr 1; funext x; exact sqE_mul_left S (fun y => ENNReal.ofReal C4 * Mv y) w x
      _ ≤ Lp' p₂ (fun x => ENNReal.ofReal C4 * Mv x) * Lp' p₁ (sqE S w) :=
          Lp'_holder hp2 hp1 hp' (measurable_const.mul hMvm).aemeasurable
            (aemeasurable_sqE fun j => (hwm j).aemeasurable)
      _ = ENNReal.ofReal C4 * Lp' p₂ Mv * Lp' p₁ (sqE S w) := by
          rw [Lp'_const_mul hp2 _ hMvm.aemeasurable]
      _ ≤ ENNReal.ofReal C4 * (CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) *
            (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) := by gcongr
      _ = _ := by ring
  calc eLpNorm (⇑(∑ j ∈ S, termII ha J j c v)) (ENNReal.ofReal p₃) volume
      ≤ Cc * Lp' p₃ (sqE S fun j x => ‖termII ha J j c v x‖ₑ) :=
        hconv S _ fun j _ => FAnn_termII ha J j c v
    _ ≤ Cc * Lp' p₃ (fun x => sqE S A x + sqE S B x) := by
        gcongr
        refine Lp'_mono hp3 fun x => (sqE_mono (fun j hj y => hpt J j (hS j hj) c v hv y) x).trans
          (sqE_add_le S A B x)
    _ ≤ Cc * (Lp' p₃ (sqE S A) + Lp' p₃ (sqE S B)) := by
        gcongr
        exact Lp'_add h3.le (aemeasurable_sqE fun j => (hAm j).aemeasurable)
          (aemeasurable_sqE fun j => (hBm j).aemeasurable)
    _ ≤ Cc * (V ^ (1 / p₃) * ENNReal.ofReal C3 *
          ((CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) *
            (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume)) +
          ENNReal.ofReal C4 * ((CM * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) *
            (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume))) := by gcongr
    _ = Cc * (D * (CM * KW)) * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by rw [hD]; ring

end TermII

/-! ### Term III: comparable frequencies -/

section TermIII

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma dj_sum {ι : Type*} (α : Fin m) (s : Finset ι) (g : ι → 𝓢(E, ℂ)) :
    dj α (∑ i ∈ s, g i) = ∑ i ∈ s, dj α (g i) :=
  schwartz_eq_of_fourier fun ξ => by
    rw [fourier_lineDeriv_apply, fourier_coe_sum, fourier_coe_sum, Finset.mul_sum]
    simp_rw [fourier_lineDeriv_apply]

lemma enorm_ofReal_mul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * z‖ₑ = ENNReal.ofReal r * ‖z‖ₑ := by
  rw [eNorm_mul, ← ofReal_norm (r : ℂ), Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Diagonal piece**: `‖Σ_{k∈S} P_{k+l}c · 2^k χ(2^{-k}D)v‖_{p₃} ≤ C ‖∇c‖_{p₁} ‖v‖_{p₂}` for
`l ≥ -2` and an annular `χ` (Cauchy–Schwarz in `k`, Hölder, and `lem:sq` twice). -/
lemma diag_piece_Lp (hm : 1 ≤ m) {χ : E → ℂ} (hχ : IsCS χ)
    (hχL : ∀ η, χ η ≠ 0 → (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) ≤ ‖η‖ ∧ ‖η‖ ≤ 2 ^ ((1 : ℕ) : ℤ))
    {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁) (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (S : Finset ℤ) (l : ℤ), -2 ≤ l → ∀ c v : 𝓢(E, ℂ),
      Lp' p₃ (fun x => ‖∑ k ∈ S, Pj (k + l) c x *
        ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult (hχ.dil k).toS v x)‖ₑ) ≤
        K * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨KW, hKW, hW⟩ := sqE_zpow_Pj_Lp hm h1
  obtain ⟨Kχ, hKχ, hχsq⟩ := sq_Lp' hm hχ hχL h2
  refine ⟨KW * (4 * Kχ), ENNReal.mul_ne_top hKW (ENNReal.mul_ne_top (by simp) hKχ),
    fun S l hl c v => ?_⟩
  have hp1 : 0 < p₁ := by linarith
  have hp2 : 0 < p₂ := by linarith
  have hp3 : 0 < p₃ := by linarith
  set u : ℤ → E → ℂ := fun k y => (((2 : ℝ) ^ (k + l) : ℝ) : ℂ) * Pj (k + l) c y with hu
  set w : ℤ → E → ℂ := fun k y => (((2 : ℝ) ^ (-l) : ℝ) : ℂ) * smult (hχ.dil k).toS v y with hw
  have hsplit : ∀ x k, Pj (k + l) c x * ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult (hχ.dil k).toS v x) =
      u k x * w k x := fun x k => by
    simp only [hu, hw]
    have : ((2 : ℝ) ^ k : ℝ) = (2 : ℝ) ^ (k + l) * (2 : ℝ) ^ (-l) := by
      rw [← zpow_add₀ two_ne_zero]; ring_nf
    rw [this]; push_cast; ring
  have hum : ∀ k, Measurable fun y => ‖u k y‖ₑ := fun k =>
    (continuous_const.mul (Pj (k + l) c).continuous).measurable.eNorm
  have hwm : ∀ k, Measurable fun y => ‖w k y‖ₑ := fun k =>
    (continuous_const.mul (smult _ v).continuous).measurable.eNorm
  have h4 : ENNReal.ofReal ((2 : ℝ) ^ (-l)) ≤ 4 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (-l) ≤ 2 ^ (2 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = 4 := by norm_num
  have hU : Lp' p₁ (sqE S fun k y => ‖u k y‖ₑ) ≤
      KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume := by
    have e : (sqE S fun k y => ‖u k y‖ₑ) = sqE (S.image (· + l))
        (fun j y => ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ) := funext fun x => by
      simp only [hu, enorm_ofReal_mul (zpow_pos two_pos _).le]
      exact sqE_shift S l (fun j y => ENNReal.ofReal ((2 : ℝ) ^ j) * ‖Pj j c y‖ₑ) x
    rw [e]; exact hW _ c
  have hWv : Lp' p₂ (sqE S fun k y => ‖w k y‖ₑ) ≤
      4 * (Kχ * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume) := by
    have e : (sqE S fun k y => ‖w k y‖ₑ) = fun x => ENNReal.ofReal ((2 : ℝ) ^ (-l)) *
        sqE S (fun k y => ‖smult (hχ.dil k).toS v y‖ₑ) x := funext fun x => by
      simp only [hw, enorm_ofReal_mul (zpow_pos two_pos _).le]
      exact sqE_mul_left S (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (-l)))
        (fun k y => ‖smult (hχ.dil k).toS v y‖ₑ) x
    rw [e, Lp'_const_mul hp2 _ (aemeasurable_sqE fun k =>
      (smult _ v).continuous.measurable.eNorm.aemeasurable)]
    gcongr
    exact hχsq S v
  calc Lp' p₃ (fun x => ‖∑ k ∈ S, Pj (k + l) c x *
        ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult (hχ.dil k).toS v x)‖ₑ)
      ≤ Lp' p₃ (fun x => sqE S (fun k y => ‖u k y‖ₑ) x * sqE S (fun k y => ‖w k y‖ₑ) x) := by
        refine Lp'_mono hp3 fun x => ?_
        simp_rw [hsplit x]
        exact enorm_sum_mul_le_sqE S u w x
    _ ≤ Lp' p₁ (sqE S fun k y => ‖u k y‖ₑ) * Lp' p₂ (sqE S fun k y => ‖w k y‖ₑ) :=
        Lp'_holder hp1 hp2 hp (aemeasurable_sqE fun k => (hum k).aemeasurable)
          (aemeasurable_sqE fun k => (hwm k).aemeasurable)
    _ ≤ (KW * ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          (4 * (Kχ * eLpNorm (⇑v) (ENNReal.ofReal p₂) volume)) := by gcongr
    _ = _ := by ring

/-- **Term III in `L^{p₃}`** (comparable frequencies, `l ≥ -2`):
`‖Σ_{k∈S} [𝒜₁, P_{k+l} c] P_k v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}`. The product
`Σ_k P_{k+l}c P_k v` is not frequency-localized away from `0`, so `𝒜₁` is estimated by its
Mikhlin bound on `∇`; each derivative then falls on a diagonal piece. -/
theorem termIII_Lp (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (l : ℤ), -2 ≤ l → ∀ c v : 𝓢(E, ℂ),
      eLpNorm (fun x => ∑ k ∈ S, bc a₁ (Pj (k + l) c) (Pj k v) x) (ENNReal.ofReal p₃) volume ≤
        C * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨CA, hCA0, hCA⟩ := opA_Lp hm ha hhom h3
  obtain ⟨KP1, hKP1, hP1⟩ := sq_Lp' hm isCS_lpPsiC (annular_of_lpPsiC fun _ h => h) h1
  obtain ⟨KP2, hKP2, hP2⟩ := sq_Lp' hm isCS_lpPsiC (annular_of_lpPsiC fun _ h => h) h2
  have hD := fun α : Fin m => diag_piece_Lp hm (isCS_chiD α) (chiD_annular α) h1 h2 h3 hp
  choose KD hKD hDb using hD
  obtain ⟨KA, hKA, hAb⟩ := diag_piece_Lp hm (isCS_chiA ha) (chiA_annular a₁) h1 h2 h3 hp
  set KDs := ∑ α, KD α with hKDs
  refine ⟨ENNReal.ofReal CA * (KP1 * KP2 + KDs) + KA, ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hKP1 hKP2, ENNReal.sum_ne_top.2 fun α _ => hKD α⟩), hKA⟩,
    fun S l hl c v => ?_⟩
  have hp1 : 0 < p₁ := by linarith
  have hp2 : 0 < p₂ := by linarith
  have hp3 : 0 < p₃ := by linarith
  set X := ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume with hX
  set Y := eLpNorm (⇑v) (ENNReal.ofReal p₂) volume with hY
  set F : 𝓢(E, ℂ) := ∑ k ∈ S, smul2 (Pj (k + l) c) (Pj k v) with hF
  set R : E → ℂ := fun x => ∑ k ∈ S, Pj (k + l) c x * opA a₁ ⇑(Pj k v) x with hR
  have hRe : ∀ x, R x = ∑ k ∈ S, Pj (k + l) c x *
      ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiA ha).dil k).toS v x) := fun x => by
    simp only [hR, opA_Pj_eq ha hhom, smul_apply, smul_eq_mul]
  have hRc : Continuous R := by
    rw [show R = fun x => ∑ k ∈ S, Pj (k + l) c x *
        ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiA ha).dil k).toS v x) from funext hRe]
    exact continuous_finsetSum _ fun k _ =>
      (Pj _ c).continuous.mul (continuous_const.mul (smult _ v).continuous)
  have hsplit : (fun x => ∑ k ∈ S, bc a₁ (Pj (k + l) c) (Pj k v) x) = opA a₁ ⇑F - R := by
    funext x
    simp only [bc, Pi.sub_apply, hR, hF]
    rw [opA_sum ha hhom, ← Finset.sum_sub_distrib]
  have hdjF : ∀ α x, ‖dj α F x‖ₑ ≤
      ‖∑ k ∈ S, Pj (k + l) (dj α c) x * Pj k v x‖ₑ +
        ‖∑ k ∈ S, Pj (k + l) c x *
          ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiD α).dil k).toS v x)‖ₑ := fun α x => by
    rw [hF, dj_sum, schwartz_sum_apply]
    have e : ∀ k, dj α (smul2 (Pj (k + l) c) (Pj k v)) x =
        Pj (k + l) (dj α c) x * Pj k v x + Pj (k + l) c x *
          ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiD α).dil k).toS v x) := fun k => by
      rw [dj_mul (fun y => smul2_apply _ _ y), dj_Pj, dj_Pj_eq, smul_apply, smul_eq_mul]
    simp_rw [e, Finset.sum_add_distrib]
    exact eNorm_add_le _ _
  have hdjLp : ∀ α, eLpNorm (⇑(dj α F)) (ENNReal.ofReal p₃) volume ≤
      KP1 * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume * (KP2 * Y) + KD α * X * Y := by
    intro α
    have hA1m : Measurable fun x => ‖∑ k ∈ S, Pj (k + l) (dj α c) x * Pj k v x‖ₑ :=
      (continuous_finsetSum _ fun k _ =>
        (Pj _ _).continuous.mul (Pj _ _).continuous).measurable.eNorm
    have hA2m : Measurable fun x => ‖∑ k ∈ S, Pj (k + l) c x *
        ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiD α).dil k).toS v x)‖ₑ :=
      (continuous_finsetSum _ fun k _ => (Pj _ _).continuous.mul
        (continuous_const.mul (smult _ v).continuous)).measurable.eNorm
    have hsh : Lp' p₁ (sqE S fun k y => ‖Pj (k + l) (dj α c) y‖ₑ) ≤
        KP1 * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume := by
      rw [show (sqE S fun k y => ‖Pj (k + l) (dj α c) y‖ₑ) =
        sqE (S.image (· + l)) (fun j y => ‖Pj j (dj α c) y‖ₑ) from
        funext fun x => sqE_shift S l (fun j y => ‖Pj j (dj α c) y‖ₑ) x]
      exact hP1 _ _
    calc eLpNorm (⇑(dj α F)) (ENNReal.ofReal p₃) volume
        ≤ Lp' p₃ (fun x => ‖∑ k ∈ S, Pj (k + l) (dj α c) x * Pj k v x‖ₑ +
            ‖∑ k ∈ S, Pj (k + l) c x *
              ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiD α).dil k).toS v x)‖ₑ) :=
          eLpNorm_le_Lp' hp3 (dj α F).continuous.aestronglyMeasurable (hdjF α)
      _ ≤ Lp' p₃ (fun x => ‖∑ k ∈ S, Pj (k + l) (dj α c) x * Pj k v x‖ₑ) +
          Lp' p₃ (fun x => ‖∑ k ∈ S, Pj (k + l) c x *
              ((((2 : ℝ) ^ k : ℝ) : ℂ) * smult ((isCS_chiD α).dil k).toS v x)‖ₑ) :=
          Lp'_add h3.le hA1m.aemeasurable hA2m.aemeasurable
      _ ≤ Lp' p₃ (fun x => sqE S (fun k y => ‖Pj (k + l) (dj α c) y‖ₑ) x *
            sqE S (fun k y => ‖Pj k v y‖ₑ) x) + KD α * X * Y := by
          gcongr
          · exact Lp'_mono hp3 fun x => enorm_sum_mul_le_sqE S _ _ x
          · exact hDb α S l hl c v
      _ ≤ Lp' p₁ (sqE S fun k y => ‖Pj (k + l) (dj α c) y‖ₑ) *
            Lp' p₂ (sqE S fun k y => ‖Pj k v y‖ₑ) + KD α * X * Y := by
          gcongr
          exact Lp'_holder hp1 hp2 hp
            (aemeasurable_sqE fun k => (Pj _ _).continuous.measurable.eNorm.aemeasurable)
            (aemeasurable_sqE fun k => (Pj _ _).continuous.measurable.eNorm.aemeasurable)
      _ ≤ KP1 * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume * (KP2 * Y) + KD α * X * Y := by
          gcongr
          exact hP2 S v
  have hR_Lp : eLpNorm R (ENNReal.ofReal p₃) volume ≤ KA * X * Y := by
    refine (eLpNorm_le_Lp' hp3 hRc.aestronglyMeasurable fun x => le_of_eq (by rw [hRe x])).trans ?_
    exact hAb S l hl c v
  rw [hsplit]
  calc eLpNorm (opA a₁ ⇑F - R) (ENNReal.ofReal p₃) volume
      ≤ eLpNorm (opA a₁ ⇑F) (ENNReal.ofReal p₃) volume + eLpNorm R (ENNReal.ofReal p₃) volume :=
        eLpNorm_sub_le (by simpa using h3.le)
    _ ≤ ENNReal.ofReal CA * ∑ α, (KP1 * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume *
          (KP2 * Y) + KD α * X * Y) + KA * X * Y := by
        refine add_le_add ((hCA F).trans ?_) hR_Lp
        gcongr with α
        exact hdjLp α
    _ = (ENNReal.ofReal CA * (KP1 * KP2 + KDs) + KA) * X * Y := by
        have e1 : ∑ α, KP1 * eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume * (KP2 * Y) =
            KP1 * KP2 * Y * X := by
          rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
        have e2 : ∑ α, KD α * X * Y = KDs * X * Y := by rw [hKDs, Finset.sum_mul, Finset.sum_mul]
        rw [Finset.sum_add_distrib, e1, e2]
        ring

end TermIII

/-! ### The band-limited Bony commutator estimate -/

section BandLimited

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The three-term decomposition as an identity of functions. -/
lemma bc_eq_terms {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {J : ℤ} (hJ : 0 ≤ J)
    {c v : 𝓢(E, ℂ)} (hc : FBall ((2 : ℝ) ^ J) c) (hv : FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v) :
    bc a₁ c v = ⇑(∑ k ∈ Finset.Icc (-J) (J + 2), termI ha k c v) +
      ⇑(∑ j ∈ Finset.Icc (3 - J) (J + 5), termII ha J j c v) +
      ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
        fun x => ∑ k ∈ Finset.Icc (-J) (J + 2), bc a₁ (Pj (k + l) c) (Pj k v) x := by
  funext x
  rw [bc_decomp ha hhom hJ hc hv x]
  simp only [Pi.add_apply, schwartz_sum_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun k _ => bc_eq_termI ha k c v x,
    Finset.sum_congr rfl fun j hj => bc_eq_termII ha hhom (Finset.mem_Icc.1 hj).1 c hv x]

/-- **Bony commutator estimate [M7], dyadic band form**: for `a₁` smooth off `0` and homogeneous
of degree one, `1 < p₁, p₂, p₃ < ∞` with `1/p₃ = 1/p₁ + 1/p₂`, and Schwartz `c`, `v` with `𝓕c`
supported in `|ξ| ≤ 2^J` and `𝓕v` in `2^{-J} ≤ |ξ| ≤ 2^J`,
`‖[𝒜₁, c] v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}`, with `C` independent of `J`, `c`, `v`. -/
theorem bony_commutator_M7_dyadic (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (J : ℤ), 0 ≤ J → ∀ c v : 𝓢(E, ℂ),
      FBall ((2 : ℝ) ^ J) c → FAnn ((2 : ℝ) ^ (-J)) ((2 : ℝ) ^ J) v →
      eLpNorm (bc a₁ c v) (ENNReal.ofReal p₃) volume ≤
        C * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨C1, hC1, hT1⟩ := termI_Lp hm ha hhom h1 h2 h3 hp
  obtain ⟨C2, hC2, hT2⟩ := termII_Lp hm ha hhom h1 h2 h3 hp
  obtain ⟨C3, hC3, hT3⟩ := termIII_Lp hm ha hhom h1 h2 h3 hp
  refine ⟨C1 + C2 + 5 * C3, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hC1, hC2⟩,
    ENNReal.mul_ne_top (by simp) hC3⟩, fun J hJ c v hc hv => ?_⟩
  have hp3 : 1 ≤ ENNReal.ofReal p₃ := by simpa using h3.le
  set X := ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume with hX
  set Y := eLpNorm (⇑v) (ENNReal.ofReal p₂) volume with hY
  rw [bc_eq_terms ha hhom hJ hc hv]
  refine (eLpNorm_add_le hp3).trans ?_
  have hsum : ∑ l ∈ Finset.Icc (-2 : ℤ) 2, C3 * X * Y = 5 * C3 * X * Y := by
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]; norm_num; ring
  calc eLpNorm (⇑(∑ k ∈ Finset.Icc (-J) (J + 2), termI ha k c v) +
        ⇑(∑ j ∈ Finset.Icc (3 - J) (J + 5), termII ha J j c v)) (ENNReal.ofReal p₃) volume +
      eLpNorm (∑ l ∈ Finset.Icc (-2 : ℤ) 2,
        fun x => ∑ k ∈ Finset.Icc (-J) (J + 2), bc a₁ (Pj (k + l) c) (Pj k v) x)
          (ENNReal.ofReal p₃) volume
      ≤ (C1 * X * Y + C2 * X * Y) + ∑ l ∈ Finset.Icc (-2 : ℤ) 2, C3 * X * Y := by
        gcongr
        · exact (eLpNorm_add_le hp3).trans (add_le_add (hT1 _ c v)
            (hT2 J _ (fun j hj => (Finset.mem_Icc.1 hj).1) c v hv))
        · exact (eLpNorm_sum_le hp3).trans (Finset.sum_le_sum fun l hl =>
            hT3 _ l (Finset.mem_Icc.1 hl).1 c v)
    _ = (C1 + C2 + 5 * C3) * X * Y := by rw [hsum]; ring

lemma exists_dyadic_band {R r : ℝ} (hr : 0 < r) :
    ∃ J : ℤ, 0 ≤ J ∧ R ≤ (2 : ℝ) ^ J ∧ (2 : ℝ) ^ (-J) ≤ r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max R (1 / r)) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, by positivity, ?_, ?_⟩
  · rw [zpow_natCast]; exact (le_max_left _ _).trans hn.le
  · rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) hr, ← one_div]
    exact (le_max_right _ _).trans hn.le

/-- **Bony commutator estimate [M7] for band-limited `c`, `v`** (manuscript §2.2,
`[M7]`): for `a₁` smooth off `0` and homogeneous of degree one, `1/p₃ = 1/p₁ + 1/p₂` with all
exponents in `(1, ∞)`, and Schwartz `c`, `v` with `𝓕c` compactly supported and `𝓕v` supported in
a compact annulus `r ≤ |ξ| ≤ R` (`r > 0`),
`‖[𝒜₁, c] v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}`; `C` depends only on `a₁`, `m`, `p_i`. -/
theorem bony_commutator_M7 (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (r R : ℝ) (c v : 𝓢(E, ℂ)), 0 < r → FBall R c → FAnn r R v →
      eLpNorm (bc a₁ c v) (ENNReal.ofReal p₃) volume ≤
        C * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨C, hC, hb⟩ := bony_commutator_M7_dyadic hm ha hhom h1 h2 h3 hp
  refine ⟨C, hC, fun r R c v hr hc hv => ?_⟩
  obtain ⟨J, hJ, hRJ, hrJ⟩ := exists_dyadic_band (R := R) hr
  exact hb J hJ c v (hc.mono hRJ) (hv.mono hrJ hRJ)

end BandLimited

/-! ### Approximation: all Schwartz `c`, `v`

`c_n = S_n c` and `v_n = S_n v − S_{-n} v` are band-limited, `‖∂c_n‖_{p₁} ≲ ‖∂c‖_{p₁}`,
`‖v_n‖_{p₂} ≲ ‖v‖_{p₂}` (maximal theorem), and `[𝒜₁, c_n] v_n → [𝒜₁, c] v` pointwise (dominated
convergence on the Fourier side, with the weighted convolution majorant
`|ξ| (|𝓕c| ∗ |𝓕v|)(ξ) ≤ (|·||𝓕c|) ∗ |𝓕v| + |𝓕c| ∗ (|·||𝓕v|)`); Fatou's lemma concludes. -/

section Approximation

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma norm_bumpC_le (η : E) : ‖bumpC η‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (lpBump m).nonneg]
  exact (lpBump m).le_one

lemma continuous_bumpC : Continuous (bumpC (m := m)) := isCS_bumpC.smooth.continuous

lemma tendsto_bumpC_dil (ζ : E) :
    Tendsto (fun n : ℕ => bumpC ((2 : ℝ) ^ (-(n : ℤ)) • ζ)) atTop (𝓝 1) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually_ge_atTop ‖ζ‖] with n hn
  refine (bumpC_eq_one ?_).symm
  rw [norm_dil, zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hn

/-- The annular cutoff `τ_n(ξ) = ϑ(2^{-n}ξ) − ϑ(2^n ξ)`. -/
def tau (n : ℕ) (ξ : E) : ℂ :=
  bumpC ((2 : ℝ) ^ (-(n : ℤ)) • ξ) - bumpC ((2 : ℝ) ^ (-(-(n : ℤ))) • ξ)

lemma continuous_bumpC_dil (k : ℤ) : Continuous fun ξ : E => bumpC ((2 : ℝ) ^ (-k) • ξ) :=
  continuous_bumpC.comp (continuous_const_smul ((2 : ℝ) ^ (-k)))

lemma continuous_tau (n : ℕ) : Continuous (tau (m := m) n) := by
  unfold tau
  exact (continuous_bumpC_dil (n : ℤ)).sub (continuous_bumpC_dil (-(n : ℤ)))

lemma norm_tau_le (n : ℕ) (ξ : E) : ‖tau n ξ‖ ≤ 1 := by
  rw [tau, bumpC, bumpC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
  have a1 := (lpBump m).nonneg (x := (2 : ℝ) ^ (-(n : ℤ)) • ξ)
  have a2 := (lpBump m).le_one (x := (2 : ℝ) ^ (-(n : ℤ)) • ξ)
  have b1 := (lpBump m).nonneg (x := (2 : ℝ) ^ (-(-(n : ℤ))) • ξ)
  have b2 := (lpBump m).le_one (x := (2 : ℝ) ^ (-(-(n : ℤ))) • ξ)
  constructor <;> linarith

lemma norm_dil_neg (n : ℕ) (ξ : E) : ‖(2 : ℝ) ^ (-(n : ℤ)) • ξ‖ = ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ := by
  rw [norm_dil, zpow_neg, zpow_natCast]

lemma norm_dil_pos (n : ℕ) (ξ : E) : ‖(2 : ℝ) ^ (-(-(n : ℤ))) • ξ‖ = (2 : ℝ) ^ n * ‖ξ‖ := by
  rw [norm_dil, neg_neg, zpow_natCast]

lemma tau_eq_zero_of_lt {n : ℕ} {ξ : E} (h : ‖ξ‖ < ((2 : ℝ) ^ n)⁻¹) : tau n ξ = 0 := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have ha : ‖(2 : ℝ) ^ (-(n : ℤ)) • ξ‖ ≤ 1 := by
    rw [norm_dil_neg]
    calc ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ ≤ 1 * 1 := by
          gcongr
          · exact inv_le_one_of_one_le₀ h1
          · exact h.le.trans (inv_le_one_of_one_le₀ h1)
      _ = 1 := by ring
  have hb : ‖(2 : ℝ) ^ (-(-(n : ℤ))) • ξ‖ ≤ 1 := by
    rw [norm_dil_pos]
    calc (2 : ℝ) ^ n * ‖ξ‖ ≤ 2 ^ n * ((2 : ℝ) ^ n)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [tau, bumpC_eq_one ha, bumpC_eq_one hb, sub_self]

lemma tau_eq_zero_of_ge {n : ℕ} {ξ : E} (h : 2 * 2 ^ n ≤ ‖ξ‖) : tau n ξ = 0 := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have ha : 2 ≤ ‖(2 : ℝ) ^ (-(n : ℤ)) • ξ‖ := by
    rw [norm_dil_neg, inv_mul_eq_div, le_div_iff₀ hpos]; linarith
  have hb : 2 ≤ ‖(2 : ℝ) ^ (-(-(n : ℤ))) • ξ‖ := by
    rw [norm_dil_pos]; nlinarith
  rw [tau, bumpC_eq_zero ha, bumpC_eq_zero hb, sub_self]

lemma tendsto_tau {ξ : E} (hξ : ξ ≠ 0) : Tendsto (fun n => tau (m := m) n ξ) atTop (𝓝 1) := by
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)
  have h0 : Tendsto (fun n : ℕ => bumpC ((2 : ℝ) ^ (-(-(n : ℤ))) • ξ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_ge_atTop (2 / ‖ξ‖)] with n hn
    refine (bumpC_eq_zero ?_).symm
    rw [norm_dil_pos]; rwa [div_le_iff₀ hξ0] at hn
  have h := (tendsto_bumpC_dil ξ).sub h0
  rw [sub_zero] at h
  exact h

/-- The band-limited approximants `v_n = S_n v − S_{-n} v`. -/
def vN (n : ℕ) (v : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := Sj n v - Sj (-(n : ℤ)) v

lemma fourier_vN (n : ℕ) (v : 𝓢(E, ℂ)) (ξ : E) : 𝓕 (⇑(vN n v)) ξ = tau n ξ * 𝓕 (⇑v) ξ := by
  rw [vN, fourier_coe_sub, fourier_Sj, fourier_Sj, tau, sub_mul]

lemma FAnn_vN (n : ℕ) (v : 𝓢(E, ℂ)) : FAnn (((2 : ℝ) ^ n)⁻¹) (2 * 2 ^ n) (vN n v) := fun ξ hξ => by
  rw [fourier_vN] at hξ
  have ht := left_ne_zero_of_mul hξ
  exact ⟨not_lt.1 fun h => ht (tau_eq_zero_of_lt h),
    (not_le.1 fun h => ht (tau_eq_zero_of_ge h)).le⟩

/-- `‖S_j f‖_p ≤ K ‖f‖_p` uniformly in `j` (`|S_j f| ≤ C M f` and the maximal theorem). -/
lemma eLpNorm_Sj_le (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (j : ℤ) (f : 𝓢(E, ℂ)),
      eLpNorm (⇑(Sj j f)) (ENNReal.ofReal p) volume ≤ K * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC0, hC⟩ := enorm_Sj_le hm
  refine ⟨ENNReal.ofReal C * hlMaximalConst m (ENNReal.ofReal p),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlMaximalConst_ne_top hp), fun j f => ?_⟩
  have hp0 : 0 < p := by linarith
  calc eLpNorm (⇑(Sj j f)) (ENNReal.ofReal p) volume
      ≤ Lp' p (fun x => ENNReal.ofReal C * hlMaximal volume (⇑f) x) :=
        eLpNorm_le_Lp' hp0 (Sj j f).continuous.aestronglyMeasurable (hC j f)
    _ = ENNReal.ofReal C * Lp' p (hlMaximal volume (⇑f)) :=
        Lp'_const_mul hp0 _ (measurable_hlMaximal volume _).aemeasurable
    _ ≤ ENNReal.ofReal C * (hlMaximalConst m (ENNReal.ofReal p) *
          eLpNorm (⇑f) (ENNReal.ofReal p) volume) := by gcongr; exact Lp'_hlMaximal_le hp _
    _ = _ := by ring

/-- Dominated convergence under `𝓕⁻¹`. -/
lemma tendsto_fourierInv_dominated {F : ℕ → E → ℂ} {G : E → ℂ} {bound : E → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hb : Integrable bound)
    (hle : ∀ n ξ, ‖F n ξ‖ ≤ bound ξ) (hlim : ∀ᵐ ξ, Tendsto (fun n => F n ξ) atTop (𝓝 (G ξ)))
    (x : E) : Tendsto (fun n => 𝓕⁻ (F n) x) atTop (𝓝 (𝓕⁻ G x)) := by
  simp_rw [Real.fourierInv_eq]
  refine tendsto_integral_of_dominated_convergence bound (fun n => ?_) hb
    (fun n => Eventually.of_forall fun ξ => ?_) ?_
  · exact (by fun_prop : Continuous fun ξ : E => Real.fourierChar ⟪ξ, x⟫).aestronglyMeasurable.smul
      (hF n)
  · rw [Circle.norm_smul]; exact hle n ξ
  · filter_upwards [hlim] with ξ hξ
    exact hξ.const_smul _

lemma tendsto_Sj_apply (f : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun n : ℕ => Sj n f x) atTop (𝓝 (f x)) := by
  have e : ∀ g : 𝓢(E, ℂ), g x = 𝓕⁻ (𝓕 (⇑g)) x := fun g =>
    (congrFun (fourierInv_fourier_schwartz g) x).symm
  rw [show (fun n : ℕ => Sj n f x) = fun n : ℕ => 𝓕⁻ (𝓕 (⇑(Sj n f))) x from
    funext fun n => e _, e f]
  have hc : ∀ g : 𝓢(E, ℂ), Continuous (𝓕 (⇑g)) := fun g => by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).continuous
  have hi : Integrable (𝓕 (⇑f)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable
  refine tendsto_fourierInv_dominated (bound := fun ξ => ‖𝓕 (⇑f) ξ‖)
    (fun n => (hc _).aestronglyMeasurable) hi.norm (fun n ξ => ?_)
    (Eventually.of_forall fun ξ => ?_) x
  · rw [fourier_Sj, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_bumpC_le _)
  · simp_rw [fourier_Sj]; simpa using (tendsto_bumpC_dil ξ).mul_const (𝓕 (⇑f) ξ)

lemma tendsto_opA_vN (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (v : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun n => opA a₁ ⇑(vN n v) x) atTop (𝓝 (opA a₁ ⇑v x)) := by
  have : Nontrivial E := nontrivial_euclidean hm
  show Tendsto (fun n => 𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * 𝓕 (⇑(vN n v)) ξ) x) atTop
    (𝓝 (𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * 𝓕 (⇑v) ξ) x))
  refine tendsto_fourierInv_dominated (bound := fun ξ => ‖I * (a₁ ξ : ℂ) * 𝓕 (⇑v) ξ‖)
    (fun n => (integrable_opA_symbol ha hhom _).aestronglyMeasurable)
    (integrable_opA_symbol ha hhom v).norm (fun n ξ => ?_) ?_ x
  · rw [fourier_vN, mul_left_comm, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_tau_le n ξ)
  · filter_upwards [Measure.ae_ne volume (0 : E)] with ξ hξ
    simp_rw [fourier_vN]
    simpa using ((tendsto_tau hξ).mul_const (𝓕 (⇑v) ξ)).const_mul (I * (a₁ ξ : ℂ))

lemma fourier_smul2_eq (f g : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(smul2 f g)) ξ = ∫ η, 𝓕 (⇑f) (ξ - η) * 𝓕 (⇑g) η := by
  rw [show ⇑(smul2 f g) = fun y => f y * g y from funext (smul2_apply f g), fourier_mul_schwartz,
    kconv_apply]

lemma integrable_conv_integrand (A B : 𝓢(E, ℂ)) (ξ : E) :
    Integrable (fun η => ‖A (ξ - η)‖ * ‖B η‖) :=
  B.integrable.norm.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 A)
    (A.continuous.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable
    (Eventually.of_forall fun η => by rw [norm_norm]; simpa using A.norm_le_seminorm ℝ (ξ - η))

/-- **Weighted convolution majorant**: `|ξ| (|A| ∗ |B|)(ξ)` is dominated by an integrable function. -/
lemma exists_weighted_conv_bound (A B : 𝓢(E, ℂ)) :
    ∃ D : E → ℝ, Integrable D ∧ ∀ ξ, ‖ξ‖ * ∫ η, ‖A (ξ - η)‖ * ‖B η‖ ≤ D ξ := by
  have hA1 : Integrable fun ζ : E => ‖ζ‖ * ‖A ζ‖ := by simpa using A.integrable_pow_mul volume 1
  have hB1 : Integrable fun ζ : E => ‖ζ‖ * ‖B ζ‖ := by simpa using B.integrable_pow_mul volume 1
  have hI1 : ∀ ξ : E, Integrable fun η => ‖B η‖ * (‖ξ - η‖ * ‖A (ξ - η)‖) := fun ξ =>
    B.integrable.norm.mul_bdd (c := SchwartzMap.seminorm ℝ 1 0 A)
      ((continuous_norm.comp (continuous_const.sub continuous_id)).mul
        (A.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
      (Eventually.of_forall fun η => by
        rw [Real.norm_of_nonneg (by positivity)]
        simpa using A.norm_pow_mul_le_seminorm ℝ 1 (ξ - η))
  have hI2 : ∀ ξ : E, Integrable fun η => ‖η‖ * ‖B η‖ * ‖A (ξ - η)‖ := fun ξ =>
    hB1.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 A)
      (A.continuous.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable
      (Eventually.of_forall fun η => by rw [norm_norm]; simpa using A.norm_le_seminorm ℝ (ξ - η))
  refine ⟨fun ξ => ∫ η, (‖B η‖ * (‖ξ - η‖ * ‖A (ξ - η)‖) + ‖η‖ * ‖B η‖ * ‖A (ξ - η)‖), ?_,
    fun ξ => ?_⟩
  · have h1 := B.integrable.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hA1
    have h2 := hB1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) A.integrable.norm
    refine (h1.add h2).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_add (hI1 ξ) (hI2 ξ)]
  · rw [← integral_const_mul]
    refine integral_mono ((integrable_conv_integrand A B ξ).const_mul _) ((hI1 ξ).add (hI2 ξ))
      fun η => ?_
    have h : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa using norm_add_le (ξ - η) η
    calc ‖ξ‖ * (‖A (ξ - η)‖ * ‖B η‖) ≤ (‖ξ - η‖ + ‖η‖) * (‖A (ξ - η)‖ * ‖B η‖) := by gcongr
      _ = _ := by ring

lemma tendsto_opA_smul2_approx (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (c v : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun n : ℕ => opA a₁ ⇑(smul2 (Sj n c) (vN n v)) x) atTop
      (𝓝 (opA a₁ ⇑(smul2 c v) x)) := by
  have : Nontrivial E := nontrivial_euclidean hm
  obtain ⟨Ca, hCa0, hCa⟩ := exists_bound_a₁ ha hhom
  set Fc : 𝓢(E, ℂ) := 𝓕 c with hFcdef
  set Fv : 𝓢(E, ℂ) := 𝓕 v with hFvdef
  have hFc : 𝓕 (⇑c) = ⇑Fc := (SchwartzMap.fourier_coe c).symm
  have hFv : 𝓕 (⇑v) = ⇑Fv := (SchwartzMap.fourier_coe v).symm
  obtain ⟨D, hDi, hD⟩ := exists_weighted_conv_bound Fc Fv
  have hrep : ∀ (n : ℕ) (ξ : E), 𝓕 (⇑(smul2 (Sj n c) (vN n v))) ξ =
      ∫ η, (bumpC ((2 : ℝ) ^ (-(n : ℤ)) • (ξ - η)) * Fc (ξ - η)) * (tau n η * Fv η) :=
    fun n ξ => by rw [fourier_smul2_eq]; simp_rw [fourier_Sj, fourier_vN, hFc, hFv]
  have hrep0 : ∀ ξ : E, 𝓕 (⇑(smul2 c v)) ξ = ∫ η, Fc (ξ - η) * Fv η := fun ξ => by
    rw [fourier_smul2_eq, hFc, hFv]
  have hinner : ∀ ξ, Tendsto (fun n : ℕ => 𝓕 (⇑(smul2 (Sj n c) (vN n v))) ξ) atTop
      (𝓝 (𝓕 (⇑(smul2 c v)) ξ)) := fun ξ => by
    simp_rw [hrep, hrep0]
    refine tendsto_integral_of_dominated_convergence (fun η => ‖Fc (ξ - η)‖ * ‖Fv η‖)
      (fun n => ?_) (integrable_conv_integrand Fc Fv ξ)
      (fun n => Eventually.of_forall fun η => ?_) ?_
    · have hb : Continuous fun η : E => bumpC ((2 : ℝ) ^ (-(n : ℤ)) • (ξ - η)) :=
        (continuous_bumpC_dil (n : ℤ)).comp (continuous_const.sub continuous_id)
      exact ((hb.mul (Fc.continuous.comp (continuous_const.sub continuous_id))).mul
        ((continuous_tau n).mul Fv.continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul]
      calc ‖bumpC ((2 : ℝ) ^ (-(n : ℤ)) • (ξ - η))‖ * ‖Fc (ξ - η)‖ * (‖tau n η‖ * ‖Fv η‖)
          ≤ (1 * ‖Fc (ξ - η)‖) * (1 * ‖Fv η‖) := by
            gcongr
            · exact norm_bumpC_le _
            · exact norm_tau_le n η
        _ = _ := by ring
    · filter_upwards [Measure.ae_ne volume (0 : E)] with η hη
      simpa using ((tendsto_bumpC_dil (ξ - η)).mul_const (Fc (ξ - η))).mul
        ((tendsto_tau hη).mul_const (Fv η))
  have hbound : ∀ (n : ℕ) (ξ : E),
      ‖I * (a₁ ξ : ℂ) * 𝓕 (⇑(smul2 (Sj n c) (vN n v))) ξ‖ ≤ Ca * D ξ := fun n ξ => by
    have hn : ‖𝓕 (⇑(smul2 (Sj n c) (vN n v))) ξ‖ ≤ ∫ η, ‖Fc (ξ - η)‖ * ‖Fv η‖ := by
      rw [hrep]
      refine norm_integral_le_of_norm_le (integrable_conv_integrand Fc Fv ξ)
        (Eventually.of_forall fun η => ?_)
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖bumpC ((2 : ℝ) ^ (-(n : ℤ)) • (ξ - η))‖ * ‖Fc (ξ - η)‖ * (‖tau n η‖ * ‖Fv η‖)
          ≤ (1 * ‖Fc (ξ - η)‖) * (1 * ‖Fv η‖) := by
            gcongr
            · exact norm_bumpC_le _
            · exact norm_tau_le n η
        _ = _ := by ring
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |a₁ ξ| * ‖𝓕 (⇑(smul2 (Sj n c) (vN n v))) ξ‖
        ≤ (Ca * ‖ξ‖) * ∫ η, ‖Fc (ξ - η)‖ * ‖Fv η‖ :=
          mul_le_mul (hCa ξ) hn (norm_nonneg _) (by positivity)
      _ = Ca * (‖ξ‖ * ∫ η, ‖Fc (ξ - η)‖ * ‖Fv η‖) := by ring
      _ ≤ Ca * D ξ := by gcongr; exact hD ξ
  show Tendsto (fun n : ℕ => 𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * 𝓕 (⇑(smul2 (Sj n c) (vN n v))) ξ) x)
    atTop (𝓝 (𝓕⁻ (fun ξ => I * (a₁ ξ : ℂ) * 𝓕 (⇑(smul2 c v)) ξ) x))
  exact tendsto_fourierInv_dominated (bound := fun ξ => Ca * D ξ)
    (fun n => (integrable_opA_symbol ha hhom _).aestronglyMeasurable) (hDi.const_mul Ca)
    hbound (Eventually.of_forall fun ξ => (hinner ξ).const_mul _) x

lemma continuous_bc {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (f g : 𝓢(E, ℂ)) :
    Continuous (bc a₁ f g) :=
  (continuous_opA ha hhom _).sub (f.continuous.mul (continuous_opA ha hhom g))

lemma tendsto_bc_approx (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) (c v : 𝓢(E, ℂ)) (x : E) :
    Tendsto (fun n : ℕ => bc a₁ (Sj n c) (vN n v) x) atTop (𝓝 (bc a₁ c v x)) :=
  (tendsto_opA_smul2_approx hm ha hhom c v x).sub
    ((tendsto_Sj_apply c x).mul (tendsto_opA_vN hm ha hhom v x))

/-- **Bony commutator estimate [M7] on Schwartz functions** (manuscript §2.2, `[M7]`): for
`a₁` smooth off `0` and homogeneous of degree one and `1 < p₁, p₂, p₃ < ∞` with
`1/p₃ = 1/p₁ + 1/p₂`, every Schwartz `c`, `v` (in particular every `C_c^∞` pair) satisfies
`‖[𝒜₁, c] v‖_{p₃} ≤ C Σ_α ‖∂_α c‖_{p₁} ‖v‖_{p₂}`. -/
theorem bony_commutator_M7_schwartz (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c v : 𝓢(E, ℂ),
      eLpNorm (bc a₁ c v) (ENNReal.ofReal p₃) volume ≤
        C * (∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑v) (ENNReal.ofReal p₂) volume := by
  obtain ⟨C, hC, hb⟩ := bony_commutator_M7 hm ha hhom h1 h2 h3 hp
  obtain ⟨K1, hK1, hS1⟩ := eLpNorm_Sj_le hm h1
  obtain ⟨K2, hK2, hS2⟩ := eLpNorm_Sj_le hm h2
  refine ⟨C * K1 * (2 * K2), ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hK1)
    (ENNReal.mul_ne_top (by simp) hK2), fun c v => ?_⟩
  set X := ∑ α, eLpNorm (⇑(dj α c)) (ENNReal.ofReal p₁) volume with hX
  set Y := eLpNorm (⇑v) (ENNReal.ofReal p₂) volume with hY
  have hp2 : 1 ≤ ENNReal.ofReal p₂ := by simpa using h2.le
  have hbound : ∀ n : ℕ, eLpNorm (bc a₁ (Sj n c) (vN n v)) (ENNReal.ofReal p₃) volume ≤
      C * K1 * (2 * K2) * X * Y := fun n => by
    have hball : FBall (2 * 2 ^ n) (Sj n c) := (FBall_Sj n c).mono (le_of_eq (by
      rw [zpow_add_one₀ two_ne_zero, zpow_natCast]; ring))
    refine (hb _ _ (Sj n c) (vN n v) (by positivity) hball (FAnn_vN n v)).trans ?_
    have hc' : ∑ α, eLpNorm (⇑(dj α (Sj n c))) (ENNReal.ofReal p₁) volume ≤ K1 * X := by
      rw [hX, Finset.mul_sum]
      exact Finset.sum_le_sum fun α _ => by rw [dj_Sj]; exact hS1 _ _
    have hv' : eLpNorm (⇑(vN n v)) (ENNReal.ofReal p₂) volume ≤ 2 * K2 * Y := by
      rw [vN, show ⇑(Sj n v - Sj (-(n : ℤ)) v) = ⇑(Sj n v) - ⇑(Sj (-(n : ℤ)) v) from rfl]
      refine (eLpNorm_sub_le hp2).trans ?_
      calc eLpNorm (⇑(Sj n v)) (ENNReal.ofReal p₂) volume +
            eLpNorm (⇑(Sj (-(n : ℤ)) v)) (ENNReal.ofReal p₂) volume ≤ K2 * Y + K2 * Y :=
            add_le_add (hS2 _ v) (hS2 _ v)
        _ = 2 * K2 * Y := by ring
    calc C * (∑ α, eLpNorm (⇑(dj α (Sj n c))) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑(vN n v)) (ENNReal.ofReal p₂) volume ≤ C * (K1 * X) * (2 * K2 * Y) := by
          gcongr
      _ = _ := by ring
  calc eLpNorm (bc a₁ c v) (ENNReal.ofReal p₃) volume
      ≤ liminf (fun n : ℕ => eLpNorm (bc a₁ (Sj n c) (vN n v)) (ENNReal.ofReal p₃) volume)
          atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (continuous_bc ha hhom _ _).aestronglyMeasurable)
          _ (continuous_bc ha hhom c v).aestronglyMeasurable
          (Eventually.of_forall (tendsto_bc_approx hm ha hhom c v))
    _ ≤ C * K1 * (2 * K2) * X * Y := Filter.liminf_le_of_le (by isBoundedDefault) fun b hb' =>
        let ⟨n, hn⟩ := hb'.exists
        hn.trans (hbound n)

end Approximation

/-! ### Real test functions and the localized estimate -/

section RealClass

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

lemma commut_realA_eq_bc {a₁ : E → ℝ} {c v : E → ℝ} (hc : c ∈ ccClass) (hv : v ∈ ccClass) :
    commut (realA a₁) c v =
      fun x => (bc a₁ (ccSchwartz hc.1 hc.2) (ccSchwartz hv.1 hv.2) x).re := by
  funext x
  have hcv : (fun y => ((c y * v y : ℝ) : ℂ)) =
      ⇑(smul2 (ccSchwartz hc.1 hc.2) (ccSchwartz hv.1 hv.2)) := funext fun y => by
    rw [smul2_apply, ccSchwartz_apply, ccSchwartz_apply]; push_cast; ring
  have hvv : (fun y => (v y : ℂ)) = ⇑(ccSchwartz hv.1 hv.2) := rfl
  simp only [commut, realA, bc]
  rw [hcv, hvv, ccSchwartz_apply, Complex.sub_re, Complex.re_ofReal_mul]

/-- **Bony commutator estimate [M7] on real test functions** (the `CommutatorEstimate` form of
the manuscript's `[M7]` on `C_c^∞`): for `a₁` smooth off `0` and homogeneous of degree one,
`‖[𝒜₁, c] v‖_{p₃} ≤ C ‖∂c‖_{p₁} ‖v‖_{p₂}` for all real `c, v ∈ C_c^∞`. -/
theorem bony_commutator_M7_cc (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ CommutatorEstimate volume (realA a₁) gradNorm (ENNReal.ofReal p₁)
      (ENNReal.ofReal p₂) (ENNReal.ofReal p₃) C ccClass := by
  obtain ⟨C, hC, hb⟩ := bony_commutator_M7_schwartz hm ha hhom h1 h2 h3 hp
  refine ⟨C * m, ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top m), fun c hc v hv => ?_⟩
  rw [commut_realA_eq_bc hc hv]
  calc eLpNorm (fun x => (bc a₁ (ccSchwartz hc.1 hc.2) (ccSchwartz hv.1 hv.2) x).re)
        (ENNReal.ofReal p₃) volume
      ≤ eLpNorm (bc a₁ (ccSchwartz hc.1 hc.2) (ccSchwartz hv.1 hv.2)) (ENNReal.ofReal p₃) volume :=
        eLpNorm_mono (Complex.continuous_re.comp (continuous_bc ha hhom _ _)).aestronglyMeasurable
          fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    _ ≤ C * (∑ α, eLpNorm (⇑(dj α (ccSchwartz hc.1 hc.2))) (ENNReal.ofReal p₁) volume) *
          eLpNorm (⇑(ccSchwartz hv.1 hv.2)) (ENNReal.ofReal p₂) volume := hb _ _
    _ ≤ C * (∑ _α : Fin m, eLpNorm (gradNorm c) (ENNReal.ofReal p₁) volume) *
          eLpNorm v (ENNReal.ofReal p₂) volume := by
        rw [eLpNorm_complexify (fun x => ccSchwartz_apply hv.1 hv.2 x)]
        gcongr with α
        exact eLpNorm_dj_le_gradNorm (fun x => ccSchwartz_apply hc.1 hc.2 x) α _
    _ = C * m * eLpNorm (gradNorm c) (ENNReal.ofReal p₁) volume *
          eLpNorm v (ENNReal.ofReal p₂) volume := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma continuous_commut_realA {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {c v : E → ℝ} (hc : c ∈ ccClass)
    (hv : v ∈ ccClass) : Continuous (commut (realA a₁) c v) := by
  rw [commut_realA_eq_bc hc hv]
  exact Complex.continuous_re.comp (continuous_bc ha hhom _ _)

/-- **Localized Bony estimate**: `‖[χ𝒜₁χ, c] v‖_{p₃} ≤ C ‖χ‖_∞² ‖∂c‖_{p₁} ‖v‖_{p₂}` for every
real cutoff `χ ∈ C_c^∞` with `|χ| ≤ B`, uniformly in `χ`. -/
theorem bony_commutator_M7_localized (hm : 1 ≤ m) {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ)
    (hhom : ∀ c : ℝ, 0 < c → ∀ ξ : E, a₁ (c • ξ) = c * a₁ ξ) {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁)
    (h2 : 1 < p₂) (h3 : 1 < p₃) (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {χ : E → ℝ}, χ ∈ ccClass → ∀ {B : ℝ≥0}, (∀ x, ‖χ x‖₊ ≤ B) →
      CommutatorEstimate volume (sandwich χ (realA a₁)) gradNorm (ENNReal.ofReal p₁)
        (ENNReal.ofReal p₂) (ENNReal.ofReal p₃) (B * B * C) ccClass := by
  obtain ⟨C, hC, hest⟩ := bony_commutator_M7_cc hm ha hhom h1 h2 h3 hp
  exact ⟨C, hC, fun hχ B hB => hest.sandwich volume hχ.1.continuous.aestronglyMeasurable hB
    (fun _ hv => ⟨hχ.1.mul hv.1, hχ.2.mul_right⟩)
    (fun _ hc _ hv => (continuous_commut_realA ha hhom hc hv).aestronglyMeasurable)
    (fun _ hv => hv.1.continuous.aestronglyMeasurable)⟩

end RealClass

/-! ### A nonlinear odd symbol with nonzero commutator -/

section Witness

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The odd, degree-one symbol `a₁(ξ) = ξ_{j₀}³/|ξ|²` (nonlinear once `m ≥ 2`). -/
def cubicSym (j₀ : Fin m) (ξ : E) : ℝ := ξ j₀ ^ 3 / ‖ξ‖ ^ 2

lemma contDiffOn_cubicSym (j₀ : Fin m) : ContDiffOn ℝ ∞ (cubicSym (m := m) j₀) {0}ᶜ := by
  have h1 : ContDiff ℝ ∞ fun ξ : E => ξ j₀ ^ 3 := by fun_prop
  exact h1.contDiffOn.div (contDiff_norm_sq ℝ).contDiffOn fun ξ hξ =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)

lemma cubicSym_hom (j₀ : Fin m) (t : ℝ) (ht : 0 < t) (ξ : E) :
    cubicSym j₀ (t • ξ) = t * cubicSym j₀ ξ := by
  simp only [cubicSym, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
  rcases eq_or_ne ‖ξ‖ 0 with h | h
  · simp [h]
  · have := ht.ne'
    field_simp

lemma cubicSym_neg (j₀ : Fin m) (ξ : E) : cubicSym j₀ (-ξ) = -cubicSym j₀ ξ := by
  simp only [cubicSym, PiLp.neg_apply, norm_neg]; ring

lemma abs_cubicSym_le (j₀ : Fin m) (ξ : E) : |cubicSym j₀ ξ| ≤ ‖ξ‖ := by
  rcases eq_or_ne ‖ξ‖ 0 with h | h
  · simp [cubicSym, h]
  have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have hj : |ξ j₀| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ j₀
  rw [cubicSym, abs_div, abs_pow, abs_of_pos (pow_pos hpos 2), div_le_iff₀ (pow_pos hpos 2)]
  calc |ξ j₀| ^ 3 ≤ ‖ξ‖ ^ 3 := by gcongr
    _ = ‖ξ‖ * ‖ξ‖ ^ 2 := by ring

/-- For `m ≥ 2`, `ξ₀³/|ξ|²` is not a linear functional. -/
theorem cubicSym_not_linear (hm2 : 2 ≤ m) :
    ¬ ∃ w : E, ∀ ξ : E, cubicSym (⟨0, by omega⟩ : Fin m) ξ = ⟪w, ξ⟫ := by
  rintro ⟨w, hw⟩
  set j₀ : Fin m := ⟨0, by omega⟩ with hj₀
  set j₁ : Fin m := ⟨1, by omega⟩ with hj₁
  have hne : j₀ ≠ j₁ := by simp [hj₀, hj₁, Fin.ext_iff]
  have h0 : cubicSym j₀ (coordDir j₀) = 1 := by simp [cubicSym, coordDir]
  have h1 : cubicSym j₀ (coordDir j₁) = 0 := by simp [cubicSym, coordDir, hne]
  have horth : ⟪coordDir j₀, coordDir j₁⟫ = (0 : ℝ) := by
    simp [coordDir, EuclideanSpace.inner_single_left, hne.symm]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsum : ‖coordDir j₀ + coordDir j₁‖ ^ 2 = 2 := by
    rw [sq, hsq]; simp [coordDir]; norm_num
  have h01 : cubicSym j₀ (coordDir j₀ + coordDir j₁) = 1 / 2 := by
    rw [cubicSym, hsum]; simp [coordDir, hne]
  have := hw (coordDir j₀ + coordDir j₁)
  rw [inner_add_right, ← hw, ← hw, h0, h1, h01] at this
  norm_num at this

lemma integrable_fourier_conv (A B : 𝓢(E, ℂ)) (ξ : E) :
    Integrable (fun η => 𝓕 (⇑A) (ξ - η) * 𝓕 (⇑B) η) := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  exact (𝓕 B).integrable.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 (𝓕 A))
    ((𝓕 A).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun η => by simpa using (𝓕 A).norm_le_seminorm ℝ (ξ - η))

lemma fourier_AS {a₁ : E → ℝ} (ha : ContDiffOn ℝ ∞ a₁ {0}ᶜ) (k : ℤ) (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (⇑(AS ha k f)) ξ = I * (a₁ ξ : ℂ) * dtilC ((2 : ℝ) ^ (-k) • ξ) * 𝓕 (⇑f) ξ := by
  rw [AS, fourier_smult]; rfl

/-- **A nonlinear odd symbol with a nonzero commutator**: for `a₁(ξ) = ξ₀³/|ξ|²` (smooth off `0`,
homogeneous of degree one, odd; nonlinear for `m ≥ 2` by `cubicSym_not_linear`) and the explicit
Schwartz function `c = v = 𝓕⁻¹φ`, `φ` a bump at `e₀` of radius `1/2`, `[𝒜₁, c] v ≠ 0` in every
`L^p`: its Fourier transform at `2e₀` is `i ∫ φ(η)² (2 − a₁(η)) dη ≠ 0`, since `a₁ ≤ |η| < 3/2` on
`supp φ`. So `(M7)` is not vacuous beyond linear symbols. -/
theorem bony_m7_nonlinear_odd_witness (hm : 1 ≤ m) :
    ∃ (a₁ : E → ℝ) (c v : 𝓢(E, ℂ)), (∀ ξ : E, a₁ ξ = ξ ⟨0, hm⟩ ^ 3 / ‖ξ‖ ^ 2) ∧
      ContDiffOn ℝ ∞ a₁ {0}ᶜ ∧ (∀ t : ℝ, 0 < t → ∀ ξ : E, a₁ (t • ξ) = t * a₁ ξ) ∧
      (∀ ξ : E, a₁ (-ξ) = -a₁ ξ) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → 0 < eLpNorm (bc a₁ c v) p volume := by
  set j₀ : Fin m := ⟨0, hm⟩ with hj₀
  have ha : ContDiffOn ℝ ∞ (cubicSym j₀) {0}ᶜ := contDiffOn_cubicSym j₀
  set e : E := coordDir j₀ with hedef
  have he : ‖e‖ = 1 := by simp [hedef, coordDir]
  set φ : ContDiffBump e := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ with hφdef
  set σ : E → ℂ := fun ξ => ((φ ξ : ℝ) : ℂ) with hσdef
  have hσ : IsCS σ := ⟨ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero⟩
  set c : 𝓢(E, ℂ) := 𝓕⁻ hσ.toS with hcdef
  have hFc : 𝓕 (⇑c) = σ := by
    rw [← SchwartzMap.fourier_coe, hcdef, FourierTransform.fourier_fourierInv_eq]; rfl
  have hφsupp : ∀ η, φ η ≠ 0 → ‖η - e‖ < 1 / 2 := fun η hη => by
    have h : η ∈ Function.support (⇑φ) := hη
    rw [φ.support_eq, mem_ball, dist_eq_norm] at h
    exact h
  have hφnorm : ∀ η, φ η ≠ 0 → 1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 3 / 2 := fun η hη => by
    have h := hφsupp η hη
    have a := norm_sub_norm_le e η
    have b := norm_sub_norm_le η e
    rw [norm_sub_rev e η] at a
    constructor <;> linarith
  have hσ0 : ∀ η, σ η ≠ 0 → φ η ≠ 0 := fun η h h' => h (by simp [hσdef, h'])
  have hFannc : FAnn ((2 : ℝ) ^ ((0 : ℤ) - 3)) ((2 : ℝ) ^ ((0 : ℤ) + 3)) c := fun ξ hξ => by
    rw [hFc] at hξ
    obtain ⟨h1, h2⟩ := hφnorm ξ (hσ0 ξ hξ)
    constructor <;> norm_num <;> linarith
  set ξ₀ : E := e + e with hξ₀def
  have hξ₀ : ‖ξ₀‖ = 2 := by rw [hξ₀def, ← two_smul ℝ e, norm_smul, he]; norm_num
  have hFanncc : FAnn ((2 : ℝ) ^ ((0 : ℤ) - 3)) ((2 : ℝ) ^ ((0 : ℤ) + 3)) (smul2 c c) :=
    fun ξ hξ => by
      rw [show ⇑(smul2 c c) = fun x => c x * c x from funext (smul2_apply c c)] at hξ
      obtain ⟨η, h1, h2⟩ := exists_of_fourier_mul_ne_zero c c hξ
      rw [hFc] at h1 h2
      have a1 := hφsupp _ (hσ0 _ h1)
      have a2 := hφsupp _ (hσ0 _ h2)
      have hb : ‖ξ - ξ₀‖ < 1 := by
        calc ‖ξ - ξ₀‖ = ‖((ξ - η) - e) + (η - e)‖ := by rw [hξ₀def]; congr 1; abel
          _ ≤ ‖(ξ - η) - e‖ + ‖η - e‖ := norm_add_le _ _
          _ < 1 := by linarith
      have a := norm_sub_norm_le ξ ξ₀
      have b := norm_sub_norm_le ξ₀ ξ
      rw [norm_sub_rev ξ₀ ξ] at b
      constructor <;> norm_num <;> linarith
  set W : 𝓢(E, ℂ) := AS ha 0 (smul2 c c) - smul2 c (AS ha 0 c) with hWdef
  have hbcW : bc (cubicSym j₀) c c = ⇑W := by
    funext x
    simp only [bc, hWdef, sub_apply, smul2_apply]
    rw [opA_eq_AS ha hFanncc, opA_eq_AS ha hFannc]
  have ha₀ : cubicSym j₀ ξ₀ = 2 := by
    rw [cubicSym, hξ₀]
    simp [hξ₀def, hedef, coordDir, hj₀]
    norm_num
  have hsym : ∀ η, φ (ξ₀ - η) = φ η := fun η => by
    calc φ (ξ₀ - η) = φ (e + (e - η)) := by rw [hξ₀def]; congr 1; abel
      _ = φ (e - (e - η)) := (φ.sub _).symm
      _ = φ η := by rw [sub_sub_cancel]
  have hdt : ∀ η, φ η ≠ 0 → dtilC ((2 : ℝ) ^ (-(0 : ℤ)) • η) = 1 := fun η hη => by
    obtain ⟨h1, h2⟩ := hφnorm η hη
    exact dtilC_dil_eq_one (by norm_num; linarith) (by norm_num; linarith)
  have hdt₀ : dtilC ((2 : ℝ) ^ (-(0 : ℤ)) • ξ₀) = 1 :=
    dtilC_dil_eq_one (by rw [hξ₀]; norm_num) (by rw [hξ₀]; norm_num)
  have hW : 𝓕 (⇑W) ξ₀ = I * ((∫ η, φ η * φ η * (2 - cubicSym j₀ η) : ℝ) : ℂ) := by
    rw [hWdef, fourier_coe_sub, fourier_AS, fourier_smul2_eq, fourier_smul2_eq,
      ← integral_const_mul, ← integral_sub ((integrable_fourier_conv c c ξ₀).const_mul _)
        (integrable_fourier_conv c (AS ha 0 c) ξ₀), ← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext η
    rw [fourier_AS, hFc, hdt₀, ha₀]
    simp only [hσdef]
    by_cases hη : φ η = 0
    · simp [hη]
    · rw [hdt η hη, hsym]; push_cast; ring
  -- positivity of `∫ φ² (2 − a₁)`
  have hpp : Continuous fun η => φ η * φ η := φ.continuous.mul φ.continuous
  have hppc : HasCompactSupport fun η => φ η * φ η := φ.hasCompactSupport.mul_right
  have hppi : Integrable fun η => φ η * φ η := hpp.integrable_of_hasCompactSupport hppc
  have hgm : AEStronglyMeasurable (fun η => φ η * φ η * (2 - cubicSym j₀ η)) volume :=
    hpp.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub (measurable_a₁ ha).aestronglyMeasurable)
  have hgi : Integrable fun η => φ η * φ η * (2 - cubicSym j₀ η) := by
    refine Integrable.mono' (hppi.const_mul 4) hgm (Eventually.of_forall fun η => ?_)
    by_cases hη : φ η = 0
    · simp [hη]
    have hb := abs_le.1 (abs_cubicSym_le j₀ η)
    have h3 := (hφnorm η hη).2
    have h4 : |2 - cubicSym j₀ η| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    rw [norm_mul, Real.norm_of_nonneg (mul_self_nonneg _), Real.norm_eq_abs]
    calc φ η * φ η * |2 - cubicSym j₀ η| ≤ φ η * φ η * 4 := by
          gcongr; exact mul_self_nonneg _
      _ = 4 * (φ η * φ η) := by ring
  have hlow : ∀ η, (1 / 2 : ℝ) * (φ η * φ η) ≤ φ η * φ η * (2 - cubicSym j₀ η) := fun η => by
    by_cases hη : φ η = 0
    · simp [hη]
    have hb := abs_le.1 (abs_cubicSym_le j₀ η)
    have h3 := (hφnorm η hη).2
    have h5 : (1 / 2 : ℝ) ≤ 2 - cubicSym j₀ η := by linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (mul_self_nonneg _)
  have he1 : φ e = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
  have hpos : 0 < ∫ η, (1 / 2 : ℝ) * (φ η * φ η) :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := e)
      (continuous_const.mul hpp) hppc.mul_left
      (fun η => mul_nonneg (by norm_num) (mul_self_nonneg _)) (by simp [he1])
  have hint : 0 < ∫ η, φ η * φ η * (2 - cubicSym j₀ η) :=
    hpos.trans_le (integral_mono (hppi.const_mul _) hgi hlow)
  have hWne : 𝓕 (⇑W) ξ₀ ≠ 0 := by
    rw [hW]; exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.2 hint.ne')
  refine ⟨cubicSym j₀, c, c, fun ξ => rfl, ha, fun t ht ξ => cubicSym_hom j₀ t ht ξ,
    fun ξ => cubicSym_neg j₀ ξ, fun p hp => ?_⟩
  rw [hbcW, pos_iff_ne_zero]
  intro hz
  rw [eLpNorm_eq_zero_iff hp] at hz
  have hfun := (W.continuous.ae_eq_iff_eq volume continuous_zero).1 hz
  rw [hfun] at hWne
  simp [Real.fourier_eq] at hWne

end Witness

end VacuumTransport
