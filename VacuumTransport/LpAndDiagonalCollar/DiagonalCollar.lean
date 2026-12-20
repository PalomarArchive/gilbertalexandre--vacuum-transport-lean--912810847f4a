module

public import VacuumTransport.SeparatedSubprincipal

/-!
# The diagonal collar (Theorem diag, Section 6.3)

* **Euler and the two diagonals** (`euler_homogeneous_ray`, `sigma_diag_eq_zero`,
  `sigma_antidiag_eq_zero`, `sigma_eq_taylor_remainder`): for positively `1`-homogeneous `a₁`
  (homogeneity along the ray of `n` suffices), `Da₁(n)n = a₁(n)`, so `σ(n, n) = 0`; for odd `a₁` also
  `σ(−n, n) = 0`; and `σ(e, n) = a₁(e) − a₁(n) − Da₁(n)(e − n)` is a Taylor remainder.
* **The collar bound** (`sigma_collar_quadratic`, `sigma_collar_le`): for odd `a₁ ∈ C²(ℝ^m ∖ 0)`,
  `|σ(e, n)| ≤ M ‖e ∓ n‖²` near `e = ±n`, hence `|σ| ≤ 4Mδ² ≤ 4Mδ` on the support of `χ_δ`.
* **Bounded overlap** (`card_le_of_separated`, `collar_partner_count`): a Haar-volume packing bound;
  among `δ`-separated cap centres at most `2 · 13^m` lie within `6δ` of `±ω`, independently of `δ`.
* **Theorem diag** (`DiagonalCollarInputs.diag_bound`): Lemma caploc(2), the `O(δ)` factor,
  `xyz ≤ (x³ + y³ + z³)/3`, bounded overlap and `(M13)` for the three cap families give
  `|T_{i,K}(χ_δΨ)| ≤ C_diag δ^{1−(m−1)/(q−2)}` once `2^{3−K} ≤ δ ≤ 1`.
* **Discharging `FlatBandInputs.diag_cap`** (`FlatBandInputs.ofCollar`,
  `flat_cubic_tendsto_zero_of_collar`).

Hypotheses (fields of `DiagonalCollarInputs`): Lemma caploc(2) itself (Fourier-series expansion in
rescaled angular coordinates), the `δ`-rescaled `C^{N₀}` bound `‖Φ_{γγ'}‖_{δ,N₀} ≤ C_σ δ` (whose
zeroth-order part is `sigma_collar_le`), `(M13)` for each cap family (proved in `L³` form by
`M13_capSum_le` from a Riesz–Thorin bound), and the partner bound (proved for `δ`-separated centres by
`collar_partner_count`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Filter Topology Set Metric MeasureTheory Module
open scoped ENNReal

noncomputable section

namespace VacuumTransport

/-! ### Euler's relation and the vanishing of `σ` on both diagonals -/

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Euler's relation**: a positively `1`-homogeneous function differentiable at `n` satisfies
`Da₁(n) n = a₁(n)`. -/
theorem euler_homogeneous_ray {a₁ : E → ℝ} {n : E} (hd : DifferentiableAt ℝ a₁ n)
    (hhom : ∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n) : fderiv ℝ a₁ n n = a₁ n := by
  have hd1 : HasFDerivAt a₁ (fderiv ℝ a₁ n) ((1 : ℝ) • n) := by
    rw [one_smul]; exact hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => a₁ (t • n)) (fderiv ℝ a₁ n ((1 : ℝ) • n)) 1 :=
    hd1.comp_hasDerivAt (x := (1 : ℝ)) ((hasDerivAt_id (1 : ℝ)).smul_const n)
  have hlin : HasDerivAt (fun t : ℝ => t * a₁ n) (1 * a₁ n) 1 :=
    (hasDerivAt_id (1 : ℝ)).mul_const (a₁ n)
  have heq : (fun t : ℝ => a₁ (t • n)) =ᶠ[𝓝 1] fun t => t * a₁ n := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hhom t ht
  have := hcomp.unique (hlin.congr_of_eventuallyEq heq)
  rwa [one_smul, one_mul] at this

/-- **`σ` vanishes on the same-sign diagonal**: `σ(n, n) = a₁(n) − Da₁(n)n = 0`. -/
theorem sigma_diag_eq_zero {a₁ : E → ℝ} {n : E} (hd : DifferentiableAt ℝ a₁ n)
    (hhom : ∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n) : a₁ n - fderiv ℝ a₁ n n = 0 := by
  rw [euler_homogeneous_ray hd hhom, sub_self]

/-- **`σ` vanishes on the opposite-sign diagonal** for odd `a₁`: `σ(−n, n) = 0`. -/
theorem sigma_antidiag_eq_zero {a₁ : E → ℝ} {n : E} (hd : DifferentiableAt ℝ a₁ n)
    (hhom : ∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n) (hodd : ∀ x, a₁ (-x) = -a₁ x) :
    a₁ (-n) - fderiv ℝ a₁ n (-n) = 0 := by
  rw [hodd, map_neg, euler_homogeneous_ray hd hhom]; ring

/-- **`σ` is a Taylor remainder (Theorem diag)**: by Euler's relation,
`σ(e, n) = a₁(e) − a₁(n) − Da₁(n)(e − n)`. -/
theorem sigma_eq_taylor_remainder {a₁ : E → ℝ} {n : E} (hd : DifferentiableAt ℝ a₁ n)
    (hhom : ∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n) (e : E) :
    a₁ e - fderiv ℝ a₁ n e = a₁ e - a₁ n - fderiv ℝ a₁ n (e - n) := by
  rw [map_sub, euler_homogeneous_ray hd hhom]; ring

end Euler

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Second-order vanishing of `σ` on both diagonals**: for an odd, positively `1`-homogeneous
`a₁ ∈ C²(ℝ^m ∖ 0)` there is `M` with `|σ(e, n)| ≤ M ‖e − n‖²` and `|σ(e, n)| ≤ M ‖e + n‖²` for unit
`n` and `‖e ∓ n‖ ≤ 1/2`. -/
theorem sigma_collar_quadratic {a₁ : E → ℝ} (hC2 : ContDiffOn ℝ 2 a₁ {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : E), 0 < t → a₁ (t • x) = t * a₁ x) (hodd : ∀ x, a₁ (-x) = -a₁ x) :
    ∃ M, 0 ≤ M ∧ ∀ n e : E, ‖n‖ = 1 →
      (‖e - n‖ ≤ 1 / 2 → |a₁ e - fderiv ℝ a₁ n e| ≤ M * ‖e - n‖ ^ 2) ∧
      (‖e + n‖ ≤ 1 / 2 → |a₁ e - fderiv ℝ a₁ n e| ≤ M * ‖e + n‖ ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := taylor_two_unit hC2
  refine ⟨M, hM0, fun n e hn => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have hd : DifferentiableAt ℝ a₁ n :=
      (hC2.differentiableOn (by norm_num) n hn0).differentiableAt (isOpen_ne.mem_nhds hn0)
    rw [sigma_eq_taylor_remainder hd (fun t ht => hhom t n ht)]
    have := hM n (e - n) hn he
    rwa [add_sub_cancel] at this
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have hd : DifferentiableAt ℝ a₁ n :=
      (hC2.differentiableOn (by norm_num) n hn0).differentiableAt (isOpen_ne.mem_nhds hn0)
    have hodd' : a₁ e - fderiv ℝ a₁ n e = -(a₁ (-e) - fderiv ℝ a₁ n (-e)) := by
      rw [hodd, map_neg]; ring
    have hv : ‖-e - n‖ = ‖e + n‖ := by rw [← norm_neg]; congr 1; abel
    rw [hodd', abs_neg, sigma_eq_taylor_remainder hd (fun t ht => hhom t n ht)]
    have := hM n (-e - n) hn (by rwa [hv])
    rwa [add_sub_cancel, hv] at this

/-- **The collar bound `|σ| = O(δ)`** (indeed `O(δ²)`): on the support `‖e − n‖ ≤ 2δ` or
`‖e + n‖ ≤ 2δ` of `χ_δ`, with `δ ≤ 1/4`, `|σ(e, n)| ≤ 4M δ² ≤ 4M δ`. -/
theorem sigma_collar_le {a₁ : E → ℝ} (hC2 : ContDiffOn ℝ 2 a₁ {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : E), 0 < t → a₁ (t • x) = t * a₁ x) (hodd : ∀ x, a₁ (-x) = -a₁ x) :
    ∃ Cσ, 0 ≤ Cσ ∧ ∀ (δ : ℝ) (n e : E), 0 ≤ δ → δ ≤ 1 / 4 → ‖n‖ = 1 →
      (‖e - n‖ ≤ 2 * δ ∨ ‖e + n‖ ≤ 2 * δ) →
        |a₁ e - fderiv ℝ a₁ n e| ≤ Cσ * δ ^ 2 ∧ |a₁ e - fderiv ℝ a₁ n e| ≤ Cσ * δ := by
  obtain ⟨M, hM0, hM⟩ := sigma_collar_quadratic hC2 hhom hodd
  refine ⟨4 * M, by positivity, fun δ n e hδ0 hδ hn hcol => ?_⟩
  have hsq : |a₁ e - fderiv ℝ a₁ n e| ≤ 4 * M * δ ^ 2 := by
    rcases hcol with h | h
    · refine ((hM n e hn).1 (by linarith)).trans ?_
      have : ‖e - n‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith
    · refine ((hM n e hn).2 (by linarith)).trans ?_
      have : ‖e + n‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith
  refine ⟨hsq, hsq.trans ?_⟩
  have : δ ^ 2 ≤ δ := by nlinarith
  nlinarith

end Collar

/-- `σ = sepWeight` on covectors: the same-sign diagonal value vanishes. -/
theorem sepWeight_diag_eq_zero {m : ℕ} {a₁ : Cov m → ℝ} {n : Cov m}
    (hd : DifferentiableAt ℝ a₁ n) (hhom : ∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n) :
    sepWeight a₁ n n = 0 :=
  sigma_diag_eq_zero hd hhom

/-- `σ = sepWeight` on covectors: the opposite-sign diagonal value vanishes for odd `a₁`. -/
theorem sepWeight_antidiag_eq_zero {m : ℕ} {a₁ : Cov m → ℝ} {n : Cov m}
    (hd : DifferentiableAt ℝ a₁ n) (hhom : ∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n)
    (hodd : ∀ x, a₁ (-x) = -a₁ x) : sepWeight a₁ (-n) n = 0 :=
  sigma_antidiag_eq_zero hd hhom hodd

/-! ### Bounded overlap of matched caps: a Haar-volume packing bound -/

section Packing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Packing bound**: a `δ`-separated finite set inside the closed ball of radius `R` about `x₀`
has at most `((2R + δ)/δ)^{dim E}` points (disjoint balls of radius `δ/2`, Haar volume). -/
theorem card_le_of_separated {s : Finset E} {x₀ : E} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ dist y z) (hball : ∀ y ∈ s, dist y x₀ ≤ R) :
    (s.card : ℝ) ≤ ((2 * R + δ) / δ) ^ finrank ℝ E := by
  set μ : Measure E := Measure.addHaar
  have hδ2 : 0 < δ / 2 := by positivity
  have hdisj : (s : Set E).PairwiseDisjoint fun y => ball y (δ / 2) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr fun w hwy hwz => ?_
    have h1 := hsep y hy z hz hyz
    have h2 : dist y z < δ := by
      calc dist y z ≤ dist y w + dist w z := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by
          rw [mem_ball] at hwy hwz
          rw [dist_comm] at hwy
          exact add_lt_add hwy hwz
        _ = δ := by ring
    linarith
  have hsub : (⋃ y ∈ s, ball y (δ / 2)) ⊆ ball x₀ (R + δ / 2) := by
    intro w hw
    simp only [Set.mem_iUnion, mem_ball] at hw
    obtain ⟨y, hy, hwy⟩ := hw
    rw [mem_ball]
    calc dist w x₀ ≤ dist w y + dist y x₀ := dist_triangle _ _ _
      _ < δ / 2 + R := add_lt_add_of_lt_of_le hwy (hball y hy)
      _ = R + δ / 2 := by ring
  have hvol := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hvol
  simp_rw [Measure.addHaar_ball_of_pos μ _ hδ2, Measure.addHaar_ball_of_pos μ _ (by positivity :
    0 < R + δ / 2), Finset.sum_const, nsmul_eq_mul] at hvol
  have hB0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBtop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have h1 := (ENNReal.mul_le_mul_iff_left hB0 hBtop).mp hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hd : (0 : ℝ) < (δ / 2) ^ finrank ℝ E := by positivity
  rw [← le_div_iff₀ hd, ← div_pow] at h1
  calc (s.card : ℝ) ≤ ((R + δ / 2) / (δ / 2)) ^ finrank ℝ E := h1
    _ = ((2 * R + δ) / δ) ^ finrank ℝ E := by congr 1; field_simp

/-- **Bounded number of active partners (Theorem diag)**: among `δ`-separated cap centres, at most
`2 · 13^{dim E}` lie within `6δ` of `+ω` or of `−ω`, independently of `δ`. -/
theorem collar_partner_count {s : Finset E} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ dist y z) (ω : E) :
    (s.filter fun y => dist y ω ≤ 6 * δ ∨ dist y (-ω) ≤ 6 * δ).card ≤ 2 * 13 ^ finrank ℝ E := by
  classical
  have hcount : ∀ x₀ : E, (s.filter fun y => dist y x₀ ≤ 6 * δ).card ≤ 13 ^ finrank ℝ E := by
    intro x₀
    have h := card_le_of_separated (s := s.filter fun y => dist y x₀ ≤ 6 * δ) (x₀ := x₀) hδ
      (by positivity : (0 : ℝ) ≤ 6 * δ)
      (fun y hy z hz hyz => hsep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz)
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have h13 : (2 * (6 * δ) + δ) / δ = 13 := by field_simp; ring
    rw [h13] at h
    exact_mod_cast h
  rw [Finset.filter_or]
  calc _ ≤ (s.filter fun y => dist y ω ≤ 6 * δ).card
        + (s.filter fun y => dist y (-ω) ≤ 6 * δ).card := Finset.card_union_le _ _
    _ ≤ 13 ^ finrank ℝ E + 13 ^ finrank ℝ E := add_le_add (hcount ω) (hcount (-ω))
    _ = 2 * 13 ^ finrank ℝ E := by ring

/-- The partner count in the sphere's ambient space `EuclideanSpace ℝ (Fin m)`: `≤ 2 · 13^m`. -/
theorem collar_partner_count_euclidean {m : ℕ} {s : Finset (EuclideanSpace ℝ (Fin m))} {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ dist y z) (ω : EuclideanSpace ℝ (Fin m)) :
    (s.filter fun y => dist y ω ≤ 6 * δ ∨ dist y (-ω) ≤ 6 * δ).card ≤ 2 * 13 ^ m := by
  simpa using collar_partner_count hδ hsep ω

end Packing

/-! ### The cap-sum assembly of Theorem diag -/

/-- **AM–GM for three nonnegative reals**: `xyz ≤ (x³ + y³ + z³)/3`. -/
lemma mul3_le_cube_avg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

/-- Summing a function of the first index over the active pairs costs at most the partner bound. -/
lemma sum_pairs_fst_le {ι : Type*} [DecidableEq ι] {S : Finset ι} {P : Finset (ι × ι)}
    (hP : P ⊆ S ×ˢ S) {f : ι → ℝ} (hf : ∀ γ, 0 ≤ f γ) {M : ℕ}
    (hM : ∀ γ, (P.filter fun pr => pr.1 = γ).card ≤ M) :
    ∑ pr ∈ P, f pr.1 ≤ M * ∑ γ ∈ S, f γ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S)
    (fun pr hpr => (Finset.mem_product.mp (hP hpr)).1), Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f γ) (fun pr hpr => by
    rw [(Finset.mem_filter.mp hpr).2]), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM γ) (hf γ)

/-- Summing a function of the second index over the active pairs. -/
lemma sum_pairs_snd_le {ι : Type*} [DecidableEq ι] {S : Finset ι} {P : Finset (ι × ι)}
    (hP : P ⊆ S ×ˢ S) {f : ι → ℝ} (hf : ∀ γ, 0 ≤ f γ) {M : ℕ}
    (hM : ∀ γ, (P.filter fun pr => pr.2 = γ).card ≤ M) :
    ∑ pr ∈ P, f pr.2 ≤ M * ∑ γ ∈ S, f γ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := S)
    (fun pr hpr => (Finset.mem_product.mp (hP hpr)).2), Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f γ) (fun pr hpr => by
    rw [(Finset.mem_filter.mp hpr).2]), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM γ) (hf γ)

/-- **The inputs of Theorem diag** for the collar `T_{i,K}(χ_δΨ) = Σ_{(γ,γ')} T_{i,K}(Φ_{γγ'})`.
`caploc` is Lemma caploc(2) (with the enlarged opposite third cap); `Bnorm_le` is the `δ`-rescaled
`C^{N₀}` bound `‖Φ_{γγ'}‖_{δ,N₀} ≤ C_σ δ` coming from the second-order vanishing of `σ` on both
diagonals (`sigma_collar_le` proves its zeroth-order part); `M13_a`–`M13_c` are `(M13)` for the three
cap families; `partners_fst`/`partners_snd` are the bounded overlap (`collar_partner_count`). -/
structure DiagonalCollarInputs (m : ℕ) (q : ℝ) (ι : Type*) [DecidableEq ι] where
  /-- The collar pairing `T_{i,K}(χ_δΨ)`. -/
  Diag : ℕ → ℕ → ℝ → ℝ
  /-- The caps `Γ_δ` and the active pairs `|ω_γ ∓ ω_{γ'}| ≤ 6δ`. -/
  caps : ℝ → Finset ι
  pairs : ℝ → Finset (ι × ι)
  pairs_sub : ∀ δ, pairs δ ⊆ caps δ ×ˢ caps δ
  Mov : ℕ
  partners_fst : ∀ δ γ, ((pairs δ).filter fun pr => pr.1 = γ).card ≤ Mov
  partners_snd : ∀ δ γ, ((pairs δ).filter fun pr => pr.2 = γ).card ≤ Mov
  /-- `T_{i,K}(Φ_{γγ'})`. -/
  T : ℕ → ℕ → ℝ → ι → ι → ℝ
  diag_eq : ∀ i K δ, Diag i K δ = ∑ pr ∈ pairs δ, T i K δ pr.1 pr.2
  /-- `‖χ♯_γ(D̂)u_i‖₃`, `‖χ♯_{γ'}(D̂)u_i‖₃`, `‖χ♭_{γ'}(D̂)u_i‖₃`. -/
  a : ℕ → ℝ → ι → ℝ
  b : ℕ → ℝ → ι → ℝ
  c : ℕ → ℝ → ι → ℝ
  a_nonneg : ∀ i δ γ, 0 ≤ a i δ γ
  b_nonneg : ∀ i δ γ, 0 ≤ b i δ γ
  c_nonneg : ∀ i δ γ, 0 ≤ c i δ γ
  Cloc : ℝ
  Cloc_nonneg : 0 ≤ Cloc
  /-- The `δ`-rescaled `C^{N₀}` norm `𝔅` of `Φ_{γγ'}`. -/
  Bnorm : ℝ → ι → ι → ℝ
  caploc : ∀ i K δ, 0 < δ → δ ≤ 1 → 8 * (1 / 2 : ℝ) ^ K ≤ δ → ∀ pr ∈ pairs δ,
    |T i K δ pr.1 pr.2| ≤ Cloc * Bnorm δ pr.1 pr.2 * a i δ pr.1 * b i δ pr.2 * c i δ pr.2
  Cσ : ℝ
  Cσ_nonneg : 0 ≤ Cσ
  Bnorm_le : ∀ δ γ γ', 0 < δ → δ ≤ 1 → 0 ≤ Bnorm δ γ γ' ∧ Bnorm δ γ γ' ≤ Cσ * δ
  Cq : ℝ
  Cq_nonneg : 0 ≤ Cq
  /-- `sup_i ‖u_i‖₃`. -/
  U : ℝ
  M13_a : ∀ i δ, 0 < δ → δ ≤ 1 → ∑ γ ∈ caps δ, a i δ γ ^ 3 ≤ Cq * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3
  M13_b : ∀ i δ, 0 < δ → δ ≤ 1 → ∑ γ ∈ caps δ, b i δ γ ^ 3 ≤ Cq * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3
  M13_c : ∀ i δ, 0 < δ → δ ≤ 1 → ∑ γ ∈ caps δ, c i δ γ ^ 3 ≤ Cq * δ ^ (-((m : ℝ) - 1) / (q - 2)) * U ^ 3

namespace DiagonalCollarInputs

variable {m : ℕ} {q : ℝ} {ι : Type*} [DecidableEq ι]

/-- The constant `C_diag = C_loc C_σ M_ov C_q U³` of Theorem diag. -/
def Cdiag (D : DiagonalCollarInputs m q ι) : ℝ := D.Cloc * D.Cσ * D.Mov * D.Cq * D.U ^ 3

/-- **Theorem diag (`thm:diag`), the collar estimate**: whenever `2^{3−K} ≤ δ ≤ 1`,
`|T_{i,K}(χ_δΨ)| ≤ C_diag δ^{1−(m−1)/(q−2)}`, uniformly in `i`. Lemma caploc(2), the `O(δ)` factor of
`σ`, `xyz ≤ (x³ + y³ + z³)/3`, the bounded overlap and `(M13)` for the three cap families. -/
theorem diag_bound (D : DiagonalCollarInputs m q ι) (i K : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 8 * (1 / 2 : ℝ) ^ K ≤ δ) :
    |D.Diag i K δ| ≤ D.Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2)) := by
  set L := δ ^ (-((m : ℝ) - 1) / (q - 2)) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg hδ0.le _
  have hpow : δ ^ (1 - ((m : ℝ) - 1) / (q - 2)) = δ * L := by
    rw [hL, sub_eq_add_neg, Real.rpow_add hδ0, Real.rpow_one, neg_div]
  set K₀ := D.Cloc * (D.Cσ * δ)
  have hK₀ : 0 ≤ K₀ := mul_nonneg D.Cloc_nonneg (mul_nonneg D.Cσ_nonneg hδ0.le)
  have hterm : ∀ pr ∈ D.pairs δ, |D.T i K δ pr.1 pr.2|
      ≤ K₀ / 3 * (D.a i δ pr.1 ^ 3 + D.b i δ pr.2 ^ 3 + D.c i δ pr.2 ^ 3) := fun pr hpr => by
    refine (D.caploc i K δ hδ0 hδ1 hK pr hpr).trans ?_
    obtain ⟨hB0, hB⟩ := D.Bnorm_le δ pr.1 pr.2 hδ0 hδ1
    have ha := D.a_nonneg i δ pr.1
    have hb := D.b_nonneg i δ pr.2
    have hc := D.c_nonneg i δ pr.2
    have hamgm := mul3_le_cube_avg ha hb hc
    calc D.Cloc * D.Bnorm δ pr.1 pr.2 * D.a i δ pr.1 * D.b i δ pr.2 * D.c i δ pr.2
        = D.Cloc * D.Bnorm δ pr.1 pr.2 * (D.a i δ pr.1 * D.b i δ pr.2 * D.c i δ pr.2) := by ring
      _ ≤ K₀ * ((D.a i δ pr.1 ^ 3 + D.b i δ pr.2 ^ 3 + D.c i δ pr.2 ^ 3) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB D.Cloc_nonneg) hamgm (by positivity) hK₀
      _ = _ := by ring
  have hsum : ∑ pr ∈ D.pairs δ, (D.a i δ pr.1 ^ 3 + D.b i δ pr.2 ^ 3 + D.c i δ pr.2 ^ 3)
      ≤ 3 * D.Mov * (D.Cq * L * D.U ^ 3) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := sum_pairs_fst_le (D.pairs_sub δ) (f := fun γ => D.a i δ γ ^ 3)
      (fun γ => pow_nonneg (D.a_nonneg i δ γ) 3) (D.partners_fst δ)
    have h2 := sum_pairs_snd_le (D.pairs_sub δ) (f := fun γ => D.b i δ γ ^ 3)
      (fun γ => pow_nonneg (D.b_nonneg i δ γ) 3) (D.partners_snd δ)
    have h3 := sum_pairs_snd_le (D.pairs_sub δ) (f := fun γ => D.c i δ γ ^ 3)
      (fun γ => pow_nonneg (D.c_nonneg i δ γ) 3) (D.partners_snd δ)
    have hMov : (0 : ℝ) ≤ D.Mov := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left (D.M13_a i δ hδ0 hδ1) hMov
    have e2 := mul_le_mul_of_nonneg_left (D.M13_b i δ hδ0 hδ1) hMov
    have e3 := mul_le_mul_of_nonneg_left (D.M13_c i δ hδ0 hδ1) hMov
    linarith
  rw [D.diag_eq, hpow]
  calc |∑ pr ∈ D.pairs δ, D.T i K δ pr.1 pr.2| ≤ ∑ pr ∈ D.pairs δ, |D.T i K δ pr.1 pr.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ pr ∈ D.pairs δ, K₀ / 3 * (D.a i δ pr.1 ^ 3 + D.b i δ pr.2 ^ 3 + D.c i δ pr.2 ^ 3) :=
        Finset.sum_le_sum hterm
    _ = K₀ / 3 * ∑ pr ∈ D.pairs δ, (D.a i δ pr.1 ^ 3 + D.b i δ pr.2 ^ 3 + D.c i δ pr.2 ^ 3) := by
        rw [Finset.mul_sum]
    _ ≤ K₀ / 3 * (3 * D.Mov * (D.Cq * L * D.U ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = D.Cdiag * (δ * L) := by simp only [K₀, Cdiag]; ring

end DiagonalCollarInputs

/-- **`FlatBandInputs` with the diagonal collar discharged by Theorem diag**: the comparable-band,
separated-split and off-diagonal fields are supplied; `Diag` and `diag_cap` come from a
`DiagonalCollarInputs` record. -/
def FlatBandInputs.ofCollar {m : ℕ} {q : ℝ} {ι : Type*} [DecidableEq ι]
    (D : DiagonalCollarInputs m q ι) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off : ℕ → ℕ → ℝ → ℝ)
    (Ccomp : ℕ → ℝ) (Cdir : ℝ)
    (comp_cap : ∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
      LimsupLE (fun i => |Comp i K|) (Ccomp K * δ ^ (2 - ((m : ℝ) - 1) / (q - 2))))
    (sep_split : ∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
      LimsupLE (fun i => |I i - Comp i K - (Off i K δ + D.Diag i K δ)|) (Cdir * (1 / 2) ^ K))
    (off_ideal : ∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      LimsupLE (fun i => |Off i K δ|) ε) : FlatBandInputs m q where
  I := I
  Comp := Comp
  Off := Off
  Diag := D.Diag
  Ccomp := Ccomp
  Cdir := Cdir
  Cdiag := D.Cdiag
  comp_cap := comp_cap
  sep_split := sep_split
  off_ideal := off_ideal
  diag_cap K _ hδ0 hδ1 hK i := D.diag_bound i K hδ0 hδ1 hK

/-- **The flat lemma with the collar from Theorem diag**: `I_i → 0` for `q > m + 1`. -/
theorem flat_cubic_tendsto_zero_of_collar {m : ℕ} {q : ℝ} {ι : Type*} [DecidableEq ι]
    (hm : 1 ≤ m) (hq : (m : ℝ) + 1 < q) (D : DiagonalCollarInputs m q ι) (I : ℕ → ℝ)
    (Comp : ℕ → ℕ → ℝ) (Off : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir : ℝ)
    (comp_cap : ∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
      LimsupLE (fun i => |Comp i K|) (Ccomp K * δ ^ (2 - ((m : ℝ) - 1) / (q - 2))))
    (sep_split : ∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
      LimsupLE (fun i => |I i - Comp i K - (Off i K δ + D.Diag i K δ)|) (Cdir * (1 / 2) ^ K))
    (off_ideal : ∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      LimsupLE (fun i => |Off i K δ|) ε) : Tendsto I atTop (𝓝 0) :=
  flat_cubic_tendsto_zero hm hq
    (FlatBandInputs.ofCollar D I Comp Off Ccomp Cdir comp_cap sep_split off_ideal)

/-! ### Non-vacuity -/

section Witnesses

/-- **Euler's relation, non-degenerately**: the coordinate `a₁(ξ) = ξ₀` at `n = e₀` gives
`Da₁(n)n = a₁(n) = 1`. -/
theorem exists_euler_witness (m : ℕ) [NeZero m] :
    ∃ (a₁ : Cov m → ℝ) (n : Cov m), DifferentiableAt ℝ a₁ n ∧
      (∀ t : ℝ, 0 < t → a₁ (t • n) = t * a₁ n) ∧ fderiv ℝ a₁ n n = 1 := by
  have hd : DifferentiableAt ℝ (fun x : Cov m => x 0) (Pi.single 0 1) := by fun_prop
  have hhom : ∀ t : ℝ, 0 < t → (fun x : Cov m => x 0) (t • Pi.single 0 1)
      = t * (fun x : Cov m => x 0) (Pi.single 0 1) := fun t _ => by simp
  refine ⟨fun x => x 0, Pi.single 0 1, hd, hhom, ?_⟩
  rw [euler_homogeneous_ray hd hhom]; simp

/-- **The packing bound is non-vacuous**: two `1`-separated points in the unit ball of `ℝ⁴`. -/
theorem exists_separated_witness :
    ∃ s : Finset (EuclideanSpace ℝ (Fin 4)), s.card = 2 ∧
      (∀ y ∈ s, ∀ z ∈ s, y ≠ z → 1 ≤ dist y z) ∧ (∀ y ∈ s, dist y 0 ≤ 1) := by
  set v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  refine ⟨{0, v}, Finset.card_pair hv0.symm, fun y hy z hz hyz => ?_, fun y hy => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hyz
    · rw [dist_comm, dist_zero_right, hv]
    · rw [dist_zero_right, hv]
    · exact absurd rfl hyz
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp
    · rw [dist_zero_right, hv]

/-- A one-cap collar record with `T_{i,K}(Φ) = δ 2^{−K}` (`m = 4`, `q = 6`). -/
def collarWitness : DiagonalCollarInputs 4 6 ℕ where
  Diag _ K δ := δ * (1 / 2) ^ K
  caps _ := {0}
  pairs _ := {(0, 0)}
  pairs_sub _ := by simp
  Mov := 1
  partners_fst _ _ := (Finset.card_filter_le _ _).trans (by simp)
  partners_snd _ _ := (Finset.card_filter_le _ _).trans (by simp)
  T _ K δ _ _ := δ * (1 / 2) ^ K
  diag_eq _ _ _ := by simp
  a _ _ _ := 1
  b _ _ _ := 1
  c _ _ _ := 1
  a_nonneg _ _ _ := zero_le_one
  b_nonneg _ _ _ := zero_le_one
  c_nonneg _ _ _ := zero_le_one
  Cloc := 1
  Cloc_nonneg := zero_le_one
  Bnorm δ _ _ := δ
  caploc _ K δ hδ0 _ _ _ _ := by
    rw [abs_of_nonneg (by positivity)]
    have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  Cσ := 1
  Cσ_nonneg := zero_le_one
  Bnorm_le _ _ _ hδ0 _ := ⟨hδ0.le, by rw [one_mul]⟩
  Cq := 1
  Cq_nonneg := zero_le_one
  U := 1
  M13_a _ δ hδ0 hδ1 := by
    simp only [Finset.sum_singleton, one_pow, one_mul, mul_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by norm_num)
  M13_b _ δ hδ0 hδ1 := by
    simp only [Finset.sum_singleton, one_pow, one_mul, mul_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by norm_num)
  M13_c _ δ hδ0 hδ1 := by
    simp only [Finset.sum_singleton, one_pow, one_mul, mul_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by norm_num)

/-- **`DiagonalCollarInputs` is satisfiable with a nonzero collar**: `Diag 0 0 (1/2) = 1/2`. -/
theorem exists_DiagonalCollarInputs_witness :
    ∃ D : DiagonalCollarInputs 4 6 ℕ, D.Diag 0 0 (1 / 2) = 1 / 2 :=
  ⟨collarWitness, by simp [collarWitness]⟩

/-- **The flat lemma through Theorem diag is non-vacuous**: the hypotheses of
`flat_cubic_tendsto_zero_of_collar` hold for `I_i = 1/(i+1)` with the collar `δ 2^{−K}`. -/
theorem exists_flat_collar_witness :
    ∃ (D : DiagonalCollarInputs 4 6 ℕ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off : ℕ → ℕ → ℝ → ℝ)
      (Ccomp : ℕ → ℝ) (Cdir : ℝ), I 0 = 1 ∧
      (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 → LimsupLE (fun i => |Comp i K|)
        (Ccomp K * δ ^ (2 - (((4 : ℕ) : ℝ) - 1) / (6 - 2)))) ∧
      (∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
        LimsupLE (fun i => |I i - Comp i K - (Off i K δ + D.Diag i K δ)|) (Cdir * (1 / 2) ^ K)) ∧
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, LimsupLE (fun i => |Off i K δ|) ε) := by
  refine ⟨collarWitness, fun i => 1 / ((i : ℝ) + 1), fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, 1,
    by simp, fun _ _ _ _ _ ε hε => Eventually.of_forall fun _ => by simp; linarith,
    fun K _ δ hδ0 hδ1 ε hε => ?_, fun _ _ _ ε hε => ⟨0, fun _ _ ε' hε' =>
      Eventually.of_forall fun _ => by simp; linarith⟩⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat).eventually (ge_mem_nhds hε)] with i hi
  simp only [collarWitness, sub_zero, zero_add, one_mul]
  have h0 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by positivity
  have hK : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  have hδK : δ * (1 / 2) ^ K ≤ (1 / 2) ^ K := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

end Witnesses

end VacuumTransport

end
