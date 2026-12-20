module

public import Mathlib

/-!
# `L²(ℝ^m)` operators for microlocal defect measures

* **Complete continuity** (`WeaklyNull`, `IsCC`): an operator on a complex Hilbert space is
  *completely continuous* if it maps bounded weakly null sequences to norm-null sequences (on a
  Hilbert space this is compactness). The class is a two-sided ideal (`IsCC.comp_left`,
  `IsCC.comp_right`), closed under sums and norm limits (`IsCC.of_approx`) and under adjoints
  (`IsCC.adjoint`); quadratic forms of such operators vanish on weakly null sequences
  (`IsCC.inner_tendsto`).
* **Multiplication operators** (`mulOp`): multiplication by an essentially bounded function on
  `L²(ℝ^m; ℂ)`, with its pointwise formula, operator-norm bound, algebra laws and adjoint.
* **Fourier multipliers** (`fmult`): `a(D) = 𝓕⁻¹ ∘ a ∘ 𝓕` through Mathlib's `L²` Fourier transform
  (Plancherel), with the same algebra, the bound `‖a(D)‖ ≤ sup |a|`, the adjoint `a(D)* = ā(D)` and
  positivity `⟨u, a(D)u⟩ ≥ 0` for `a ≥ 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology FourierTransform ComplexConjugate
open scoped ENNReal

noncomputable section

namespace VacuumTransport.Microlocal

/-! ### Completely continuous operators -/

section CC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded, weakly null sequence. -/
def WeaklyNull (u : ℕ → H) : Prop :=
  (∃ C, ∀ k, ‖u k‖ ≤ C) ∧ ∀ v : H, Tendsto (fun k => inner ℂ v (u k)) atTop (𝓝 0)

/-- **Complete continuity**: weakly null sequences are mapped to norm-null sequences. -/
def IsCC (T : H →L[ℂ] H) : Prop :=
  ∀ u : ℕ → H, WeaklyNull u → Tendsto (fun k => T (u k)) atTop (𝓝 0)

lemma WeaklyNull.map {u : ℕ → H} (hu : WeaklyNull u) (T : H →L[ℂ] H) :
    WeaklyNull (fun k => T (u k)) := by
  obtain ⟨⟨C, hC⟩, hw⟩ := hu
  refine ⟨⟨‖T‖ * C, fun k => (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))⟩, fun v => ?_⟩
  simpa [ContinuousLinearMap.adjoint_inner_left] using hw (ContinuousLinearMap.adjoint T v)

lemma WeaklyNull.comp {u : ℕ → H} (hu : WeaklyNull u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeaklyNull (u ∘ φ) :=
  ⟨⟨hu.1.choose, fun k => hu.1.choose_spec (φ k)⟩,
    fun v => (hu.2 v).comp hφ.tendsto_atTop⟩

lemma WeaklyNull.add {u w : ℕ → H} (hu : WeaklyNull u) (hw : WeaklyNull w) :
    WeaklyNull (fun k => u k + w k) := by
  obtain ⟨⟨C, hC⟩, hu'⟩ := hu
  obtain ⟨⟨D, hD⟩, hw'⟩ := hw
  refine ⟨⟨C + D, fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hD k))⟩, fun v => ?_⟩
  simpa [inner_add_right] using (hu' v).add (hw' v)

lemma WeaklyNull.smul {u : ℕ → H} (hu : WeaklyNull u) (c : ℂ) :
    WeaklyNull (fun k => c • u k) := by
  obtain ⟨⟨C, hC⟩, hu'⟩ := hu
  refine ⟨⟨‖c‖ * C, fun k => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)⟩, fun v => ?_⟩
  simpa [inner_smul_right] using (hu' v).const_mul c

lemma WeaklyNull.sub_of_tendsto {u w : ℕ → H} (hu : WeaklyNull u)
    (hw : Tendsto (fun k => u k - w k) atTop (𝓝 0)) : WeaklyNull w := by
  obtain ⟨⟨C, hC⟩, hu'⟩ := hu
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw) 1 one_pos
  refine ⟨⟨max (C + 1) (Finset.sup' (Finset.range (N + 1)) Finset.nonempty_range_add_one
      fun k => ‖w k‖), fun k => ?_⟩, fun v => ?_⟩
  · rcases le_or_gt N k with hk | hk
    · refine le_max_of_le_left ?_
      have h1 := hN k hk
      rw [dist_zero_right] at h1
      calc ‖w k‖ = ‖u k - (u k - w k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖u k‖ + ‖u k - w k‖ := norm_sub_le _ _
        _ ≤ C + 1 := add_le_add (hC k) h1.le
    · exact le_max_of_le_right (Finset.le_sup' (fun k => ‖w k‖)
        (Finset.mem_range.mpr (by omega)))
  · have h2 : Tendsto (fun k => inner ℂ v (u k - w k)) atTop (𝓝 0) := by
      have hc : Continuous fun w : H => inner ℂ v w := continuous_const.inner continuous_id
      have := (hc.tendsto (0 : H)).comp hw
      rw [inner_zero_right] at this
      exact this
    have := (hu' v).sub h2
    simpa [inner_sub_right] using this

lemma WeaklyNull.norm_le {u : ℕ → H} (hu : WeaklyNull u) : ∃ C, 0 ≤ C ∧ ∀ k, ‖u k‖ ≤ C :=
  ⟨max hu.1.choose 0, le_max_right _ _, fun k => le_max_of_le_left (hu.1.choose_spec k)⟩

lemma isCC_zero : IsCC (0 : H →L[ℂ] H) := fun _ _ => by simp

lemma IsCC.add {S T : H →L[ℂ] H} (hS : IsCC S) (hT : IsCC T) : IsCC (S + T) :=
  fun u hu => by simpa using (hS u hu).add (hT u hu)

lemma IsCC.neg {T : H →L[ℂ] H} (hT : IsCC T) : IsCC (-T) :=
  fun u hu => by simpa using (hT u hu).neg

lemma IsCC.sub {S T : H →L[ℂ] H} (hS : IsCC S) (hT : IsCC T) : IsCC (S - T) :=
  fun u hu => by simpa using (hS u hu).sub (hT u hu)

lemma IsCC.smul {T : H →L[ℂ] H} (hT : IsCC T) (c : ℂ) : IsCC (c • T) :=
  fun u hu => by simpa using (hT u hu).const_smul c

lemma isCC_sum {ι : Type*} (s : Finset ι) {T : ι → H →L[ℂ] H} (hT : ∀ i ∈ s, IsCC (T i)) :
    IsCC (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCC_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hT a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

/-- Composition on the left with a bounded operator. -/
lemma IsCC.comp_left {T : H →L[ℂ] H} (hT : IsCC T) (B : H →L[ℂ] H) : IsCC (B ∘L T) :=
  fun u hu => by
    have h := (B.continuous.tendsto 0).comp (hT u hu)
    rw [map_zero] at h
    exact h

/-- Composition on the right with a bounded operator. -/
lemma IsCC.comp_right {T : H →L[ℂ] H} (hT : IsCC T) (B : H →L[ℂ] H) : IsCC (T ∘L B) :=
  fun _ hu => hT _ (hu.map B)

/-- **Norm limits** of completely continuous operators are completely continuous. -/
lemma IsCC.of_approx {T : H →L[ℂ] H} (h : ∀ ε > 0, ∃ S, IsCC S ∧ ‖T - S‖ ≤ ε) : IsCC T := by
  intro u hu
  obtain ⟨C, hC0, hC⟩ := hu.norm_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS, hTS⟩ := h (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hS u hu) (ε / 2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [dist_zero_right] at h1 ⊢
  have h2 : ‖(T - S) (u k)‖ ≤ ε / (2 * (C + 1)) * C :=
    ((T - S).le_opNorm _).trans (mul_le_mul hTS (hC k) (norm_nonneg _) (by positivity))
  have h3 : ε / (2 * (C + 1)) * C < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖T (u k)‖ = ‖(T - S) (u k) + S (u k)‖ := by simp
    _ ≤ ‖(T - S) (u k)‖ + ‖S (u k)‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The **adjoint** of a completely continuous operator is completely continuous:
`‖T*u‖² = ⟨u, TT*u⟩ ≤ ‖u‖ ‖T(T*u)‖` and `T*u` is again weakly null. -/
lemma IsCC.adjoint {T : H →L[ℂ] H} (hT : IsCC T) : IsCC (ContinuousLinearMap.adjoint T) := by
  intro u hu
  obtain ⟨C, hC0, hC⟩ := hu.norm_le
  have h1 := hT _ (hu.map (ContinuousLinearMap.adjoint T))
  have hb : ∀ k, ‖ContinuousLinearMap.adjoint T (u k)‖ ≤
      Real.sqrt (C * ‖T (ContinuousLinearMap.adjoint T (u k))‖) := by
    intro k
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
  have h3 := (tendsto_norm_zero.comp h1).const_mul C
  rw [mul_zero] at h3
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  exact squeeze_zero_norm hb h4

/-- Quadratic forms of completely continuous operators vanish on weakly null sequences. -/
lemma IsCC.inner_tendsto {T : H →L[ℂ] H} (hT : IsCC T) {u : ℕ → H} (hu : WeaklyNull u) :
    Tendsto (fun k => inner ℂ (u k) (T (u k))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hu.norm_le
  have h1 := (tendsto_norm_zero.comp (hT u hu)).const_mul C
  rw [mul_zero] at h1
  exact squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) h1

end CC

/-! ### `L²(ℝ^m)` -/

/-- Position and frequency space `ℝ^m`. -/
abbrev Rm (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- `L²(ℝ^m; ℂ)` with Lebesgue measure. -/
abbrev L2 (m : ℕ) := ↥(Lp ℂ 2 (volume : Measure (Rm m)))

variable {m : ℕ}

/-- `g` is a (pointwise) bounded, a.e. strongly measurable function. -/
def Bdd (g : Rm m → ℂ) : Prop :=
  AEStronglyMeasurable g volume ∧ ∃ C, ∀ x, ‖g x‖ ≤ C

namespace Bdd

variable {g g₁ g₂ : Rm m → ℂ}

lemma memLp (hg : Bdd g) : MemLp g ∞ volume :=
  memLp_top_of_bound hg.1 hg.2.choose (Filter.Eventually.of_forall hg.2.choose_spec)

lemma of_bound (hg : AEStronglyMeasurable g volume) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) : Bdd g :=
  ⟨hg, C, hC⟩

lemma const (c : ℂ) : Bdd (fun _ : Rm m => c) :=
  ⟨aestronglyMeasurable_const, ‖c‖, fun _ => le_rfl⟩

lemma mul (h₁ : Bdd g₁) (h₂ : Bdd g₂) : Bdd (fun x => g₁ x * g₂ x) := by
  obtain ⟨hm₁, C₁, hC₁⟩ := h₁
  obtain ⟨hm₂, C₂, hC₂⟩ := h₂
  refine ⟨hm₁.mul hm₂, C₁ * C₂, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ x))

lemma add (h₁ : Bdd g₁) (h₂ : Bdd g₂) : Bdd (fun x => g₁ x + g₂ x) := by
  obtain ⟨hm₁, C₁, hC₁⟩ := h₁
  obtain ⟨hm₂, C₂, hC₂⟩ := h₂
  exact ⟨hm₁.add hm₂, C₁ + C₂, fun x => (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩

lemma neg (h : Bdd g) : Bdd (fun x => -g x) :=
  ⟨h.1.neg, h.2.choose, fun x => by rw [norm_neg]; exact h.2.choose_spec x⟩

lemma sub (h₁ : Bdd g₁) (h₂ : Bdd g₂) : Bdd (fun x => g₁ x - g₂ x) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

lemma smul (h : Bdd g) (c : ℂ) : Bdd (fun x => c * g x) :=
  (const c).mul h

lemma cconj (h : Bdd g) : Bdd (fun x => conj (g x)) :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable h.1, h.2.choose,
    fun x => by rw [Complex.norm_conj]; exact h.2.choose_spec x⟩

lemma sum {ι : Type*} (s : Finset ι) {g : ι → Rm m → ℂ} (h : ∀ i ∈ s, Bdd (g i)) :
    Bdd (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Bdd

/-! ### Multiplication operators -/

open Classical in
/-- **Multiplication** by an essentially bounded `g` on `L²(ℝ^m)` (zero if `g ∉ L^∞`). -/
def mulOp (g : Rm m → ℂ) : L2 m →L[ℂ] L2 m :=
  if hg : MemLp g ∞ volume then
    LinearMap.mkContinuous
      { toFun := fun f => (hg.toLp g : Lp ℂ ∞ (volume : Measure (Rm m))) • f
        map_add' := fun f₁ f₂ => Lp.add_smul _ _ _
        map_smul' := fun c f => by
          simp only [RingHom.id_apply]
          exact (Lp.smul_comm c (hg.toLp g) f).symm }
      ‖hg.toLp g‖ (fun f => Lp.norm_smul_le _ _)
  else 0

lemma mulOp_apply {g : Rm m → ℂ} (hg : MemLp g ∞ volume) (f : L2 m) :
    mulOp g f = (hg.toLp g : Lp ℂ ∞ (volume : Measure (Rm m))) • f := by
  rw [mulOp, dite_eq_left hg]
  rfl

/-- The pointwise formula `(g f)(x) = g(x) f(x)`. -/
lemma coeFn_mulOp {g : Rm m → ℂ} (hg : MemLp g ∞ volume) (f : L2 m) :
    (mulOp g f : Rm m → ℂ) =ᵐ[volume] fun x => g x * f x := by
  rw [mulOp_apply hg]
  filter_upwards [Lp.coeFn_lpSMul (p := ∞) (q := 2) (r := 2) (hg.toLp g) f, hg.coeFn_toLp]
    with x h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

lemma mulOp_ext {T : L2 m →L[ℂ] L2 m} {g : Rm m → ℂ} (hg : MemLp g ∞ volume)
    (h : ∀ f : L2 m, (T f : Rm m → ℂ) =ᵐ[volume] fun x => g x * f x) : mulOp g = T := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp hg f, h f] with x h1 h2
  rw [h1, h2]

/-- `‖g f‖ ≤ C ‖f‖` for `|g| ≤ C`. -/
lemma norm_mulOp_apply_le {g : Rm m → ℂ} (hg : Bdd g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C)
    (f : L2 m) : ‖mulOp g f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulOp hg.memLp f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

lemma norm_mulOp_le {g : Rm m → ℂ} (hg : Bdd g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) :
    ‖mulOp g‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (norm_mulOp_apply_le hg hC)

lemma mulOp_congr_ae {g₁ g₂ : Rm m → ℂ} (h₁ : MemLp g₁ ∞ volume) (h : g₁ =ᵐ[volume] g₂) :
    mulOp g₁ = mulOp g₂ := by
  have h₂ : MemLp g₂ ∞ volume := h₁.ae_eq h
  refine (mulOp_ext h₂ fun f => ?_).symm
  filter_upwards [coeFn_mulOp h₁ f, h] with x h1 h2
  rw [h1, h2]

lemma mulOp_mul {g₁ g₂ : Rm m → ℂ} (h₁ : Bdd g₁) (h₂ : Bdd g₂) :
    mulOp (fun x => g₁ x * g₂ x) = mulOp g₁ ∘L mulOp g₂ := by
  refine mulOp_ext (h₁.mul h₂).memLp fun f => ?_
  filter_upwards [coeFn_mulOp h₁.memLp (mulOp g₂ f), coeFn_mulOp h₂.memLp f] with x hx1 hx2
  rw [ContinuousLinearMap.comp_apply, hx1, hx2, mul_assoc]

lemma mulOp_add {g₁ g₂ : Rm m → ℂ} (h₁ : Bdd g₁) (h₂ : Bdd g₂) :
    mulOp (fun x => g₁ x + g₂ x) = mulOp g₁ + mulOp g₂ := by
  refine mulOp_ext (h₁.add h₂).memLp fun f => ?_
  filter_upwards [coeFn_mulOp h₁.memLp f, coeFn_mulOp h₂.memLp f,
    Lp.coeFn_add (mulOp g₁ f) (mulOp g₂ f)] with x hx1 hx2 hx3
  rw [add_apply, hx3, Pi.add_apply, hx1, hx2, add_mul]

lemma mulOp_sub {g₁ g₂ : Rm m → ℂ} (h₁ : Bdd g₁) (h₂ : Bdd g₂) :
    mulOp (fun x => g₁ x - g₂ x) = mulOp g₁ - mulOp g₂ := by
  refine mulOp_ext (h₁.sub h₂).memLp fun f => ?_
  filter_upwards [coeFn_mulOp h₁.memLp f, coeFn_mulOp h₂.memLp f,
    Lp.coeFn_sub (mulOp g₁ f) (mulOp g₂ f)] with x hx1 hx2 hx3
  rw [sub_apply, hx3, Pi.sub_apply, hx1, hx2, sub_mul]

lemma mulOp_const (c : ℂ) : mulOp (fun _ : Rm m => c) = c • ContinuousLinearMap.id ℂ (L2 m) := by
  refine mulOp_ext (Bdd.const c).memLp fun f => ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq]
  rw [hx, Pi.smul_apply, smul_eq_mul]

lemma mulOp_one : mulOp (fun _ : Rm m => (1 : ℂ)) = ContinuousLinearMap.id ℂ (L2 m) := by
  rw [mulOp_const, one_smul]

lemma mulOp_smul {g : Rm m → ℂ} (h : Bdd g) (c : ℂ) :
    mulOp (fun x => c * g x) = c • mulOp g := by
  rw [mulOp_mul (Bdd.const c) h, mulOp_const]
  ext1 f
  simp

lemma mulOp_sum {ι : Type*} (s : Finset ι) {g : ι → Rm m → ℂ} (h : ∀ i ∈ s, Bdd (g i)) :
    mulOp (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, mulOp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using mulOp_const (m := m) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [mulOp_add (h a (Finset.mem_insert_self a s))
      (Bdd.sum s fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- The `L²` pairing of a multiplication operator. -/
lemma inner_mulOp_left {g : Rm m → ℂ} (hg : MemLp g ∞ volume) (f h : L2 m) :
    inner ℂ (mulOp g f) h = ∫ x, conj (g x * f x) * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hg f] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

lemma inner_mulOp_right {g : Rm m → ℂ} (hg : MemLp g ∞ volume) (f h : L2 m) :
    inner ℂ f (mulOp g h) = ∫ x, conj (f x) * (g x * h x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hg h] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- **The adjoint** of multiplication by `g` is multiplication by `ḡ`. -/
lemma adjoint_mulOp {g : Rm m → ℂ} (hg : Bdd g) :
    ContinuousLinearMap.adjoint (mulOp g) = mulOp (fun x => conj (g x)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [inner_mulOp_left hg.cconj.memLp, inner_mulOp_right hg.memLp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

/-- For real `g ≥ 0`, `⟨f, g f⟩ = ∫ g |f|² ≥ 0`. -/
lemma inner_mulOp_self_eq {g : Rm m → ℝ} (hg : Bdd (fun x => (g x : ℂ))) (f : L2 m) :
    inner ℂ f (mulOp (fun x => (g x : ℂ)) f) = ((∫ x, g x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_mulOp_right hg.memLp, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← Complex.mul_conj', mul_comm (f x)]
  ring

lemma re_inner_mulOp_nonneg {g : Rm m → ℝ} (hg : Bdd (fun x => (g x : ℂ)))
    (h0 : ∀ x, 0 ≤ g x) (f : L2 m) :
    0 ≤ RCLike.re (inner ℂ f (mulOp (fun x => (g x : ℂ)) f)) := by
  rw [inner_mulOp_self_eq hg, RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _)

lemma im_inner_mulOp_eq_zero {g : Rm m → ℝ} (hg : Bdd (fun x => (g x : ℂ))) (f : L2 m) :
    RCLike.im (inner ℂ f (mulOp (fun x => (g x : ℂ)) f)) = 0 := by
  rw [inner_mulOp_self_eq hg, RCLike.im_to_complex, Complex.ofReal_im]

/-! ### Fourier multipliers -/

/-- The `L²` Fourier transform (Plancherel). -/
abbrev FT (m : ℕ) : L2 m ≃ₗᵢ[ℂ] L2 m := Lp.fourierTransformₗᵢ (Rm m) ℂ

/-- `𝓕` as a bounded operator. -/
abbrev FTL (m : ℕ) : L2 m →L[ℂ] L2 m := (FT m).toContinuousLinearEquiv.toContinuousLinearMap

/-- `𝓕⁻¹` as a bounded operator. -/
abbrev FTiL (m : ℕ) : L2 m →L[ℂ] L2 m := (FT m).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma FTiL_FTL (u : L2 m) : FTiL m (FTL m u) = u := (FT m).symm_apply_apply u

lemma FTL_FTiL (u : L2 m) : FTL m (FTiL m u) = u := (FT m).apply_symm_apply u

lemma adjoint_FTL : ContinuousLinearMap.adjoint (FTL m) = FTiL m :=
  LinearIsometryEquiv.adjoint_eq_symm (FT m)

lemma adjoint_FTiL : ContinuousLinearMap.adjoint (FTiL m) = FTL m := by
  rw [← adjoint_FTL, ContinuousLinearMap.adjoint_adjoint]

lemma inner_FTL_FTL (u v : L2 m) : inner ℂ (FTL m u) (FTL m v) = inner ℂ u v :=
  (FT m).inner_map_map u v

lemma inner_FTiL_right (u v : L2 m) : inner ℂ u (FTiL m v) = inner ℂ (FTL m u) v := by
  rw [← inner_FTL_FTL, FTL_FTiL]

/-- **The Fourier multiplier** `a(D) = 𝓕⁻¹ a 𝓕` on `L²(ℝ^m)`. -/
def fmult (a : Rm m → ℂ) : L2 m →L[ℂ] L2 m := FTiL m ∘L mulOp a ∘L FTL m

lemma fmult_apply (a : Rm m → ℂ) (u : L2 m) : fmult a u = FTiL m (mulOp a (FTL m u)) := rfl

lemma FTL_fmult (a : Rm m → ℂ) (u : L2 m) : FTL m (fmult a u) = mulOp a (FTL m u) :=
  FTL_FTiL _

lemma norm_fmult_le {a : Rm m → ℂ} (ha : Bdd a) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖a x‖ ≤ C) :
    ‖fmult a‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u => ?_
  show ‖(FT m).symm (mulOp a (FT m u))‖ ≤ C * ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_mulOp_apply_le ha hC _).trans ?_
  rw [LinearIsometryEquiv.norm_map]

lemma fmult_mul {a b : Rm m → ℂ} (ha : Bdd a) (hb : Bdd b) :
    fmult (fun x => a x * b x) = fmult a ∘L fmult b := by
  ext1 u
  simp only [fmult_apply, ContinuousLinearMap.comp_apply, FTL_FTiL, mulOp_mul ha hb]

lemma fmult_add {a b : Rm m → ℂ} (ha : Bdd a) (hb : Bdd b) :
    fmult (fun x => a x + b x) = fmult a + fmult b := by
  ext1 u
  simp only [fmult_apply, mulOp_add ha hb, add_apply, map_add]

lemma fmult_sub {a b : Rm m → ℂ} (ha : Bdd a) (hb : Bdd b) :
    fmult (fun x => a x - b x) = fmult a - fmult b := by
  ext1 u
  simp only [fmult_apply, mulOp_sub ha hb, sub_apply, map_sub]

lemma fmult_const (c : ℂ) : fmult (fun _ : Rm m => c) = c • ContinuousLinearMap.id ℂ (L2 m) := by
  ext1 u
  simp [fmult_apply, mulOp_const]

lemma fmult_one : fmult (fun _ : Rm m => (1 : ℂ)) = ContinuousLinearMap.id ℂ (L2 m) := by
  rw [fmult_const, one_smul]

lemma fmult_smul {a : Rm m → ℂ} (ha : Bdd a) (c : ℂ) :
    fmult (fun x => c * a x) = c • fmult a := by
  ext1 u
  simp [fmult_apply, mulOp_smul ha]

lemma fmult_congr_ae {a b : Rm m → ℂ} (ha : MemLp a ∞ volume) (h : a =ᵐ[volume] b) :
    fmult a = fmult b := by
  simp only [fmult, mulOp_congr_ae ha h]

lemma fmult_sum {ι : Type*} (s : Finset ι) {a : ι → Rm m → ℂ} (h : ∀ i ∈ s, Bdd (a i)) :
    fmult (fun x => ∑ i ∈ s, a i x) = ∑ i ∈ s, fmult (a i) := by
  ext1 u
  simp only [fmult_apply, mulOp_sum s h, FunLike.coe_sum, Finset.sum_apply, map_sum]

/-- **The adjoint** of `a(D)` is `ā(D)`. -/
lemma adjoint_fmult {a : Rm m → ℂ} (ha : Bdd a) :
    ContinuousLinearMap.adjoint (fmult a) = fmult (fun x => conj (a x)) := by
  simp only [fmult, ContinuousLinearMap.adjoint_comp, adjoint_FTL, adjoint_FTiL, adjoint_mulOp ha,
    ContinuousLinearMap.comp_assoc]

/-- `⟨u, a(D) u⟩ = ⟨𝓕u, a 𝓕u⟩`. -/
lemma inner_fmult_right (a : Rm m → ℂ) (u v : L2 m) :
    inner ℂ u (fmult a v) = inner ℂ (FTL m u) (mulOp a (FTL m v)) := by
  rw [fmult_apply, inner_FTiL_right]

/-- **Positivity of Fourier multipliers**: for real `a ≥ 0`, `Re ⟨u, a(D) u⟩ ≥ 0` (and the pairing
is real). -/
lemma re_inner_fmult_nonneg {a : Rm m → ℝ} (ha : Bdd (fun x => (a x : ℂ)))
    (h0 : ∀ x, 0 ≤ a x) (u : L2 m) :
    0 ≤ RCLike.re (inner ℂ u (fmult (fun x => (a x : ℂ)) u)) := by
  rw [inner_fmult_right]
  exact re_inner_mulOp_nonneg ha h0 _

lemma im_inner_fmult_eq_zero {a : Rm m → ℝ} (ha : Bdd (fun x => (a x : ℂ))) (u : L2 m) :
    RCLike.im (inner ℂ u (fmult (fun x => (a x : ℂ)) u)) = 0 := by
  rw [inner_fmult_right]
  exact im_inner_mulOp_eq_zero ha _

/-- Real multiplication operators are self-adjoint: `⟨u, g v⟩ = ⟨g u, v⟩`. -/
lemma inner_mulOp_real_swap {g : Rm m → ℝ} (hg : Bdd (fun x => (g x : ℂ))) (u v : L2 m) :
    inner ℂ u (mulOp (fun x => (g x : ℂ)) v) = inner ℂ (mulOp (fun x => (g x : ℂ)) u) v := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_mulOp hg]
  simp only [Complex.conj_ofReal]

end VacuumTransport.Microlocal
