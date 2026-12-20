module

public import VacuumTransport.HarmonicAnalysis.LowpassInsertion

/-!
# Comparable symbols from ordinary coordinate derivative hypotheses

The normalized derivatives are proved by expanding each multilinear argument
in the Cartesian bases. The zero extension of the cutoff product retains the
prescribed differentiability across both frequency axes. Only first/second comparability is used here.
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

local notation "Ax" => (Fin m ⊕ Fin m)

/-- An ordinary Cartesian direction in one of the two frequency slots. -/
def mixAxis : Ax → E × E
  | Sum.inl i => (EuclideanSpace.single i 1, 0)
  | Sum.inr j => (0, EuclideanSpace.single j 1)

def mixWeight (ξ η : E) : Ax → ℝ
  | Sum.inl _ => ‖ξ‖
  | Sum.inr _ => ‖η‖

/-- Coordinate partial derivatives in arbitrary orders. Each derivative is
charged the length of the corresponding frequency. -/
def MixedSymbolBounds (σ : E → E → ℂ) (N : ℕ) (A : ℝ) : Prop :=
  ∀ i ≤ N, ∀ ξ η, ξ ≠ 0 → η ≠ 0 → ∀ α : Fin i → Ax,
    (∏ j, mixWeight ξ η (α j)) *
      ‖iteratedFDeriv ℝ i (Function.uncurry σ) (ξ,η) (fun j => mixAxis (α j))‖ ≤ A

/-- The first two ratios suffice. Lemma 17(1) includes the same support
condition also for the third frequency. -/
structure ComparableSymbol (σ : E → E → ℂ) (L : ℕ) (A : ℝ) : Prop where
  smooth : ContDiffOn ℝ (triOrder m) (Function.uncurry σ) ({0}ᶜ ×ˢ {0}ᶜ)
  support : ∀ ξ η, σ ξ η ≠ 0 → ξ ≠ 0 ∧ η ≠ 0 ∧
    ‖ξ‖ ≤ 2 ^ L * ‖η‖ ∧ ‖η‖ ≤ 2 ^ L * ‖ξ‖
  mixed : MixedSymbolBounds σ (triOrder m) A

def blockScale (r s : ℝ) : E2 →L[ℝ] E × E := (r • jointFst).prod (s • jointSnd)

lemma blockScale_apply (r s : ℝ) (z : E2) : blockScale r s z = (r • pr₁ z, s • pr₂ z) := rfl

def mixCoeff (r s : ℝ) (z : E2) : Ax → ℝ
  | Sum.inl i => r * pr₁ z i
  | Sum.inr j => s * pr₂ z j

lemma euclidean_sum_axes (x : E) : ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x

lemma blockScale_expansion (r s : ℝ) (z : E2) :
    blockScale r s z = ∑ i : Ax, mixCoeff r s z i • mixAxis i := by
  rw [blockScale_apply, Fintype.sum_sum_type]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, mixCoeff, mixAxis, smul_zero,
      Finset.sum_const_zero, add_zero, mul_smul, ← Finset.smul_sum, euclidean_sum_axes]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, mixCoeff, mixAxis, smul_zero,
      Finset.sum_const_zero, zero_add, mul_smul, ← Finset.smul_sum, euclidean_sum_axes]

lemma mixCoeff_bound (r s : ℝ) {z : E2} (hz₁ : pr₁ z ∈ coreAnnulus)
    (hz₂ : pr₂ z ∈ coreAnnulus) (x : E2) (i : Ax) :
    ‖mixCoeff r s x i‖ ≤ 2 * ‖x‖ * mixWeight (r • pr₁ z) (s • pr₂ z) i := by
  cases i with
  | inl i =>
    rw [mixCoeff, norm_mul, mixWeight, norm_smul]
    have h₁ := (PiLp.norm_apply_le (pr₁ x) i).trans (pr₁_norm_le x)
    exact calc
      _ ≤ ‖r‖ * ‖x‖ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
      _ = 2 * ‖x‖ * (‖r‖ * (1/2)) := by ring
      _ ≤ _ := by gcongr; exact hz₁.1
  | inr i =>
    rw [mixCoeff, norm_mul, mixWeight, norm_smul]
    have h₂ := (PiLp.norm_apply_le (pr₂ x) i).trans (pr₂_norm_le x)
    exact calc
      _ ≤ ‖s‖ * ‖x‖ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
      _ = 2 * ‖x‖ * (‖s‖ * (1/2)) := by ring
      _ ≤ _ := by gcongr; exact hz₂.1

lemma MixedSymbolBounds.nonneg {σ : E → E → ℂ} {N : ℕ} {A : ℝ}
    (h : MixedSymbolBounds σ N A) {ξ η : E} (hξ : ξ ≠ 0) (hη : η ≠ 0) : 0 ≤ A := by
  have h0 := h 0 (Nat.zero_le _) ξ η hξ hη Fin.elim0
  rw [Finset.prod_of_isEmpty, one_mul] at h0
  exact (norm_nonneg _).trans h0

lemma scaled_pair_ne {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {z : E2}
    (hz₁ : pr₁ z ∈ coreAnnulus) (hz₂ : pr₂ z ∈ coreAnnulus) :
    r • pr₁ z ≠ 0 ∧ s • pr₂ z ≠ 0 :=
  ⟨smul_ne_zero hr.ne' (coreAnnulus_ne_zero hz₁), smul_ne_zero hs.ne' (coreAnnulus_ne_zero hz₂)⟩

lemma MixedSymbolBounds.coordinate_term {σ : E → E → ℂ} {N i : ℕ} {A : ℝ}
    (h : MixedSymbolBounds σ N A) (hi : i ≤ N) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {z : E2}
    (hz₁ : pr₁ z ∈ coreAnnulus) (hz₂ : pr₂ z ∈ coreAnnulus)
    (x : Fin i → E2) (α : Fin i → Ax) :
    ‖iteratedFDeriv ℝ i (Function.uncurry σ) (blockScale r s z)
      (fun j => mixCoeff r s (x j) (α j) • mixAxis (α j))‖ ≤ 2 ^ i * A * ∏ j, ‖x j‖ := by
  rw [blockScale_apply, ContinuousMultilinearMap.map_smul_univ _ (fun j => mixCoeff r s (x j) (α j))
    (fun j => mixAxis (α j)), norm_smul, norm_prod]
  obtain ⟨hξ, hη⟩ := scaled_pair_ne hr hs hz₁ hz₂
  have hα := h i hi _ _ hξ hη α
  have h' := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun j _ => mixCoeff_bound r s hz₁ hz₂ (x j) (α j))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h'
  refine (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hα (by positivity :
    0 ≤ (2 : ℝ) ^ i * ∏ j, ‖x j‖)).trans_eq (by ring)

/-- Expand the multilinear argument in the two Cartesian bases. There are
`(2m)^i` terms and each scaled coordinate costs a factor of at most two. -/
theorem MixedSymbolBounds.block_norm {σ : E → E → ℂ} {N i : ℕ} {A : ℝ}
    (h : MixedSymbolBounds σ N A) (hi : i ≤ N) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {z : E2}
    (hz₁ : pr₁ z ∈ coreAnnulus) (hz₂ : pr₂ z ∈ coreAnnulus) :
    ‖(iteratedFDeriv ℝ i (Function.uncurry σ) (blockScale r s z)).compContinuousLinearMap
      (fun _ => blockScale r s)‖ ≤ ((m + m : ℕ) : ℝ) ^ i * 2 ^ i * A := by
  obtain ⟨hξ,hη⟩ := scaled_pair_ne hr hs hz₁ hz₂
  have hA := h.nonneg hξ hη
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro x
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let D := iteratedFDeriv ℝ i (Function.uncurry σ) (blockScale r s z)
  have he : (fun j => blockScale r s (x j)) =
      fun j => ∑ a : Ax, mixCoeff r s (x j) a • mixAxis a :=
    funext fun j => blockScale_expansion _ _ _
  rw [he, D.map_sum (α := fun _ => Ax) (fun j a => mixCoeff r s (x j) a • mixAxis a)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun α _ =>
    h.coordinate_term hi hr hs hz₁ hz₂ x α)).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  ring

def corePair : Set E2 := {z | pr₁ z ∈ coreAnnulus ∧ pr₂ z ∈ coreAnnulus}

lemma corePair_closed : IsClosed (corePair (m := m)) :=
  (coreAnnulus_closed.preimage continuous_pr₁).inter
    (coreAnnulus_closed.preimage continuous_pr₂)

lemma corePair_scales {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    corePair (m := m) ⊆ (blockScale r s) ⁻¹' ({0}ᶜ ×ˢ {0}ᶜ) :=
  fun _ hz => scaled_pair_ne hr hs hz.1 hz.2

lemma ComparableSymbol.nonneg (hm : 1 ≤ m) {σ : E → E → ℂ} {L : ℕ} {A : ℝ}
    (h : ComparableSymbol σ L A) : 0 ≤ A := by
  have hξ : e0 hm ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_e0]; exact one_ne_zero)
  exact h.mixed.nonneg hξ hξ

/-- Uniform ordinary derivatives in the independently rescaled coordinates. -/
theorem ComparableSymbol.rescaled (hm : 1 ≤ m) {σ : E → E → ℂ} {L : ℕ} {A : ℝ}
    (h : ComparableSymbol σ L A) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (i : ℕ) (hi : i ≤ triOrder m) (z : E2) (hz : z ∈ corePair) :
    ‖iteratedFDeriv ℝ i (Function.uncurry σ ∘ (blockScale r s)) z‖ ≤
      (((m + m : ℕ) : ℝ) ^ triOrder m * 2 ^ triOrder m) * A := by
  have hu : IsOpen (({0}ᶜ ×ˢ {0}ᶜ) : Set (E × E)) :=
    isOpen_compl_singleton.prod isOpen_compl_singleton
  have hv := hu.preimage (blockScale r s).continuous
  have hmem : blockScale r s z ∈ ({0}ᶜ ×ˢ {0}ᶜ) := corePair_scales hr hs hz
  have he := (blockScale r s).iteratedFDerivWithin_comp_right h.smooth hu.uniqueDiffOn
    hv.uniqueDiffOn hmem (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hv (show z ∈ _ from hmem),
    iteratedFDerivWithin_of_isOpen i hu hmem] at he
  rw [he]
  have hA := h.nonneg hm
  have hm' : (1 : ℝ) ≤ ((m+m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m+m by omega)
  exact (h.mixed.block_norm hi hr hs hz.1 hz.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hm' hi)
      (pow_le_pow_right₀ one_le_two hi) (by positivity) (by positivity)) hA)

lemma cutoff_product_core {s : Set E2} (hs : IsOpen s) (hk : corePair ⊆ s)
    {f g : E2 → ℂ} {N : ℕ} (hf : ContDiffOn ℝ N f s) (hg : ContDiff ℝ N g)
    (hsupp : Function.support g ⊆ corePair) :
    ContDiff ℝ N (fun z => f z * g z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ corePair
  · exact (hf.contDiffAt (hs.mem_nhds (hk hz))).mul hg.contDiffAt
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [corePair_closed.isOpen_compl.mem_nhds hz] with y hy
  have hy' : g y = 0 := by
    by_contra h
    exact hy (hsupp h)
  rw [hy', mul_zero]

lemma cutoff_product_bound {s : Set E2} (hs : IsOpen s) (hk : corePair ⊆ s)
    {f g : E2 → ℂ} {N : ℕ} (hf : ContDiffOn ℝ N f s) (hg : ContDiff ℝ N g)
    (hsupp : Function.support g ⊆ corePair) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i ≤ N, ∀ z ∈ corePair, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hb : ∀ i ≤ N, ∀ z ∈ corePair, ‖iteratedFDeriv ℝ i g z‖ ≤ B)
    (n : ℕ) (hn : n ≤ N) (z : E2) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) z‖ ≤ 2 ^ N * A * B := by
  rcases eq_or_ne (iteratedFDeriv ℝ n (fun y => f y * g y) z) 0 with h | h
  · rw [h, norm_zero]; positivity
  have hfg : Function.support (fun y => f y * g y) ⊆ corePair := by
    intro y hy
    exact hsupp (show g y ≠ 0 from fun h' => hy (by dsimp; rw [h', mul_zero]))
  have hz : z ∈ corePair := closure_minimal hfg corePair_closed
    (support_iteratedFDeriv_subset (𝕜 := ℝ) _ h)
  have hz' := hk hz
  rw [← iteratedFDerivWithin_of_isOpen n hs hz']
  refine (norm_iteratedFDerivWithin_mul_le hf hg.contDiffOn hs.uniqueDiffOn hz'
    (by exact_mod_cast hn)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hs hz', iteratedFDerivWithin_of_isOpen (n-i) hs hz']
      gcongr
      · exact ha i (hi'.trans hn) z hz
      · exact hb _ ((Nat.sub_le _ _).trans hn) z hz
    _ = 2 ^ n * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

def comparableCutoff (z : E2) : ℂ := lpPsiC (pr₁ z) * lpPsiC (pr₂ z)

lemma comparableCutoff_support : Function.support (comparableCutoff (m := m)) ⊆ corePair := by
  intro z hz
  change lpPsiC (pr₁ z) * lpPsiC (pr₂ z) ≠ 0 at hz
  exact ⟨lpPsiC_core (left_ne_zero_of_mul hz), lpPsiC_core (right_ne_zero_of_mul hz)⟩

lemma corePair_ball : corePair (m := m) ⊆ closedBall 0 3 := by
  intro z hz
  have he := norm_jn_sq (pr₁ z) (pr₂ z)
  rw [jn_pr] at he
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg (pr₁ z), norm_nonneg (pr₂ z), hz.1.2, hz.2.2]

lemma comparableCutoff_cs : IsCS (comparableCutoff (m := m)) :=
  ⟨(isCS_lpPsiC.smooth.comp pr₁_contDiff).mul (isCS_lpPsiC.smooth.comp pr₂_contDiff),
    hasCompactSupport_of_support_subset_closedBall (comparableCutoff_support.trans corePair_ball)⟩

def comparableProfile (σ : E → E → ℂ) (r s : ℝ) (z : E2) : ℂ :=
  (Function.uncurry σ ∘ (blockScale r s)) z * comparableCutoff z

/-- The mixed partial derivative hypothesis and support suffice to obtain
uniform finite-order normalized profiles at any positive pair of scales. -/
theorem comparableProfile_bound (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : E → E → ℂ} {L : ℕ} {A : ℝ}, ComparableSymbol σ L A →
      ∀ {r s : ℝ}, 0 < r → 0 < s → DoubleAnnulus (comparableProfile σ r s) (C * A) := by
  let V := ((m + m : ℕ) : ℝ) ^ triOrder m * 2 ^ triOrder m
  obtain ⟨B,hB,hb⟩ := comparableCutoff_cs.cpt.exists_bound_iteratedFDeriv
    (comparableCutoff_cs (m := m)).smooth (triOrder m)
  have hv : 0 ≤ V := by unfold V; positivity
  refine ⟨2 ^ triOrder m * V * B, by positivity, fun {σ L A} h {r s} hr hs => ?_⟩
  have hA := h.nonneg hm
  have hu : IsOpen (({0}ᶜ ×ˢ {0}ᶜ) : Set (E × E)) :=
    isOpen_compl_singleton.prod isOpen_compl_singleton
  have hT := (blockScale (m := m) r s).contDiff (n := triOrder m)
  have ht := hu.preimage hT.continuous
  have hf := h.smooth.comp hT.contDiffOn (mapsTo_preimage _ _)
  have hg : ContDiff ℝ (triOrder m) (@comparableCutoff m) :=
    (comparableCutoff_cs (m := m)).smooth.of_le (by simp)
  refine ⟨(cutoff_product_core ht (corePair_scales hr hs) hf hg comparableCutoff_support).of_le
    (by exact_mod_cast packetOrder_le m),
    fun u v hne => ?_, fun n hn z => ?_⟩
  · have h' := comparableCutoff_support (show comparableCutoff (jn u v) ≠ 0 from
      fun h0 => hne (by rw [comparableProfile, h0, mul_zero]))
    change pr₁ (jn u v) ∈ coreAnnulus ∧ pr₂ (jn u v) ∈ coreAnnulus at h'
    rw [pr₁_jn, pr₂_jn] at h'
    exact h'
  · rw [show 2 ^ triOrder m * V * B * A = 2 ^ triOrder m * (V * A) * B by ring]
    exact cutoff_product_bound ht (corePair_scales hr hs) hf hg comparableCutoff_support
      (mul_nonneg hv hA) hB (h.rescaled hm hr hs) (fun i hi y _ => hb i hi y) n
      (hn.trans (packetOrder_le _)) z

end VacuumTransport
end
