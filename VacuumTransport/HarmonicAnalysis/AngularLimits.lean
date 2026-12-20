module

public import VacuumTransport.HarmonicAnalysis.AngularAction

/-!
# Iterated extraction and the diagonal theorem

For any ultrafilters on the sequence and gap indices, boundedness of the actual
Fourier forms puts every scalar net in a compact ball. First take the limit in
the fields with the gap fixed. Only then take the limit in the gap. The small
aperture limit is taken after both. The diagonal argument does not require
normal derivatives of a distribution to vanish.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m

private theorem angular_ultralimit {α : Type*} (U : Ultrafilter α)
    (φ : α → AngularFn m → ℂ)
    (hb : ∀ Ψ, ∃ C : ℝ, ∀ i, ‖φ i Ψ‖ ≤ C)
    (ha : ∀ i Ψ Φ, φ i (Ψ + Φ) = φ i Ψ + φ i Φ)
    (hs : ∀ i (c : ℝ) Ψ, φ i (c • Ψ) = c • φ i Ψ) :
    ∃ T : AngularFn m →ₗ[ℝ] ℂ, ∀ Ψ, Tendsto (fun i => φ i Ψ) (↑U) (𝓝 (T Ψ)) := by
  have hlim (Ψ : AngularFn m) : ∃ z, Tendsto (fun i => φ i Ψ) (↑U) (𝓝 z) := by
    obtain ⟨C, hC⟩ := hb Ψ
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds'
      (U.map fun i => φ i Ψ) (show ∀ᶠ i in (U : Filter α), φ i Ψ ∈ closedBall (0:ℂ) C from
        Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr (hC i))
    exact ⟨z, hz⟩
  choose t ht using hlim
  have hadd (Ψ Φ) : t (Ψ + Φ) = t Ψ + t Φ :=
    tendsto_nhds_unique (ht (Ψ + Φ)) (((ht Ψ).add (ht Φ)).congr fun i => (ha i Ψ Φ).symm)
  have hsmul (c : ℝ) (Ψ) : t (c • Ψ) = c • t Ψ :=
    tendsto_nhds_unique (ht (c • Ψ))
      (((ht Ψ).const_smul c).congr fun i => (hs i c Ψ).symm)
  exact ⟨{ toFun := t, map_add' := hadd, map_smul' := hsmul }, ht⟩

/-- A pair of successive weak limits of scalar angular pairings. The inner
and outer limits have distinct index filters. The existence theorem below
constructs them without any extraction assumptions. -/
structure AngularExtraction (D : SepBands m) (u : ℕ → ι → L)
    (I : Filter ℕ) (G : Filter ℤ) where
  inner : ℤ → ι → ι → ι → AngularFn m →ₗ[ℝ] ℂ
  outer : ι → ι → ι → AngularFn m →ₗ[ℝ] ℂ
  first : ∀ K A B C Ψ, Tendsto
    (fun i => D.action K Ψ (u i A) (u i B) (u i C)) I (𝓝 (inner K A B C Ψ))
  second : ∀ A B C Ψ, Tendsto (fun K => inner K A B C Ψ) G (𝓝 (outer A B C Ψ))

theorem norm_tri_bound {T : L3Tri m} {A M : ℝ} (hT : ‖T‖ ≤ A)
    {f g h : L} (hf : ‖f‖ ≤ M) (hg : ‖g‖ ≤ M) (hh : ‖h‖ ≤ M) :
    ‖T f g h‖ ≤ A * M ^ 3 := by
  have hM := (norm_nonneg _).trans hf
  have hA := (norm_nonneg _).trans hT
  refine (norm_tri_apply_le T f g h).trans ?_
  rw [show A * M ^ 3 = A * M * M * M by ring]
  gcongr

/-- Every bounded field sequence admits both successive extractions
simultaneously on all smooth tests for every pair of ultrafilters. -/
theorem angular_extraction_exists (D : SepBands m) {u : ℕ → ι → L}
    {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M) (I : Ultrafilter ℕ) (G : Ultrafilter ℤ) :
    Nonempty (AngularExtraction D u (↑I) (↑G)) := by
  let φ (K : ℤ) (A B C : ι) (i : ℕ) (Ψ : AngularFn m) :=
    D.action K Ψ (u i A) (u i B) (u i C)
  have hb (Ψ : AngularFn m) : ∃ C : ℝ, ∀ K A B C' i, ‖φ K A B C' i Ψ‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := D.action_bound Ψ
    exact ⟨C * M ^ 3, fun K A B C' i => norm_tri_bound (hC K) (hu i A) (hu i B) (hu i C')⟩
  have h₁ (K A B C) := angular_ultralimit I (φ K A B C)
    (fun Ψ => ⟨_, (hb Ψ).choose_spec K A B C⟩)
    (fun i Ψ Φ => by simp only [φ, map_add, add_apply])
    (fun i c Ψ => by simp only [φ, map_smul, smul_apply])
  choose t ht using h₁
  have h₂ (A B C) := angular_ultralimit G (fun K Ψ => t K A B C Ψ)
    (fun Ψ => ⟨_, fun K => le_of_tendsto' (ht K A B C Ψ).norm ((hb Ψ).choose_spec K A B C)⟩)
    (fun K Ψ Φ => map_add _ _ _) (fun K c Ψ => map_smul _ _ _)
  choose T hT using h₂
  exact ⟨⟨t, T, ht, hT⟩⟩

lemma two_zpow_neg_tendsto_zero : Tendsto (fun K : ℤ => (2:ℝ) ^ (-K)) atTop (𝓝 0) := by
  have ht : Tendsto (fun K : ℤ => (2:ℝ) ^ K) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop b)).exists
    filter_upwards [eventually_ge_atTop (n:ℤ)] with K hk
    exact hn.trans ((zpow_natCast (2:ℝ) n).symm.trans_le
      (zpow_le_zpow_right₀ one_le_two hk))
  simp only [zpow_neg]
  exact tendsto_inv_atTop_zero.comp ht

lemma eventually_gap_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K : ℤ in atTop, (2:ℝ) ^ (3-K) ≤ δ := by
  have ht := two_zpow_neg_tendsto_zero.const_mul ((2:ℝ) ^ (3:ℤ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hδ)] with K hK
  rwa [sub_eq_add_neg, zpow_add₀ two_ne_zero]

namespace AngularExtraction

variable {D : SepBands m} {u : ℕ → ι → L3Field m} {I : Filter ℕ} {G : Filter ℤ}
variable (X : AngularExtraction D u I G)

/-- Pass a uniform bound through both filters. It is needed at fixed gap for
all input indices, but only eventually in the gap. -/
theorem bound [I.NeBot] [G.NeBot] {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M)
    (A B C : ι) (Ψ : AngularFn m) {R : ℝ} (hb : ∀ᶠ K in G, ‖D.action K Ψ‖ ≤ R) :
    ‖X.outer A B C Ψ‖ ≤ R * M ^ 3 := by
  refine le_of_tendsto (X.second A B C Ψ).norm ?_
  filter_upwards [hb] with K hK
  exact le_of_tendsto' (X.first K A B C Ψ).norm fun i =>
    norm_tri_bound hK (hu i A) (hu i B) (hu i C)

/-- The order of each component distribution is controlled by `triOrder m`. -/
theorem order_bound [I.NeBot] [G.NeBot] {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i A, ‖u i A‖ ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (A B C : ι) (Ψ : AngularFn m) (r : ℝ),
      JointProfile (angularExtension Ψ.val) (triOrder m) r → ‖X.outer A B C Ψ‖ ≤ R * r := by
  obtain ⟨R, hR, hb⟩ := D.action_seminorm
  refine ⟨R * M ^ 3, by positivity, fun A B C Ψ r h => ?_⟩
  exact (X.bound hu A B C Ψ (Eventually.of_forall fun K => hb K Ψ r h)).trans_eq (by ring)

/-- Decay after the limits in the input index and the dyadic gap. -/
theorem collar_tendsto [I.NeBot] [G.NeBot] (hG : G ≤ atTop)
    {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M) (A B C : ι) (Ψ : AngularFn m)
    {R : ℝ} (hR : 0 ≤ R)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ.val u v| ≤ R * δ) :
    Tendsto (fun δ => X.outer A B C (Ψ.collar δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let q : ℝ := m + 2
  have hm : 1 ≤ m := le_trans (by norm_num : 1 ≤ (3:ℕ)) D.dim
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hq : 3 ≤ q := by unfold q; linarith
  let α : ℝ := 1 - ((m:ℝ)-1) / (q-2)
  have hα : 0 < α := cap_exponent_pos (by unfold q; linarith) hm
  obtain ⟨V, _, hv⟩ := D.collar_bound hq Ψ hR hnear
  have ht : Tendsto (fun δ : ℝ => V * δ ^ α * M ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.const_mul V).mul_const
      (M ^ 3)
    rw [Real.zero_rpow hα.ne', mul_zero, zero_mul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num))] with δ hδ hd
  refine X.bound hu _ _ _ _ ?_
  filter_upwards [(eventually_gap_le hδ).filter_mono hG] with K hK
  exact hv δ hδ hd.le K hK

/-- Three independent component labels are summed only after all components
have been extracted using the same two filters. -/
def pairing [Fintype ι] (Ψ : ι → ι → ι → AngularFn m) : ℂ :=
  ∑ A, ∑ B, ∑ C, X.outer A B C (Ψ A B C)

theorem pairing_sub [Fintype ι] (Ψ Φ : ι → ι → ι → AngularFn m) :
    X.pairing (Ψ - Φ) = X.pairing Ψ - X.pairing Φ := by
  simp only [pairing, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem pairing_add [Fintype ι] (Ψ Φ : ι → ι → ι → AngularFn m) :
    X.pairing (Ψ + Φ) = X.pairing Ψ + X.pairing Φ := by
  simp only [pairing, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem pairing_tendsto [Fintype ι] (Ψ : ι → ι → ι → AngularFn m) :
    ∃ t : ℤ → ℂ, (∀ K, Tendsto (fun i =>
      ∑ A, ∑ B, ∑ C, D.action K (Ψ A B C) (u i A) (u i B) (u i C)) I (𝓝 (t K))) ∧
      Tendsto t G (𝓝 (X.pairing Ψ)) := by
  refine ⟨fun K => ∑ A, ∑ B, ∑ C, X.inner K A B C (Ψ A B C), fun K => ?_, ?_⟩
  · exact tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ =>
      tendsto_finsetSum _ fun C _ => X.first K A B C _
  · exact tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ =>
      tendsto_finsetSum _ fun C _ => X.second A B C _

/-- **Tensor diagonal theorem.** Only the tensor sum on the complement needs
to vanish. It is not required that individual components vanish there. -/
theorem diagonal [I.NeBot] [G.NeBot] [Fintype ι] (hG : G ≤ atTop)
    {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M) (Ψ : ι → ι → ι → AngularFn m)
    (hnear : ∀ A B C, ∃ R : ℝ, 0 ≤ R ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
        (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |(Ψ A B C).val u v| ≤ R * δ)
    (hoff : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 →
      X.pairing (fun A B C => (Ψ A B C).exterior δ) = 0) : X.pairing Ψ = 0 := by
  have ht (A B C : ι) : Tendsto (fun δ => X.outer A B C ((Ψ A B C).collar δ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    obtain ⟨R, hR, hr⟩ := hnear A B C
    exact X.collar_tendsto hG hu A B C _ hR hr
  have hsum : Tendsto (fun δ => X.pairing (fun A B C => (Ψ A B C).collar δ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [pairing, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun A _ => tendsto_finsetSum Finset.univ fun B _ =>
        tendsto_finsetSum Finset.univ fun C _ => ht A B C)
  refine tendsto_nhds_unique tendsto_const_nhds (hsum.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num))] with δ hδ hd
  exact (sub_eq_zero.mp ((X.pairing_sub Ψ (fun A B C => (Ψ A B C).collar δ)).symm.trans
    (hoff δ hδ hd.le))).symm

theorem diagonal_M15 [I.NeBot] [G.NeBot] [Fintype ι] [NeZero m]
    (hG : G ≤ atTop) {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M)
    (b : LorentzMetric m) {a : Cov m → ℝ} (hs : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) (V : ι → Mat m)
    (hoff : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 →
      X.pairing (fun A B C => (m15Test b hs hhom hodd (V A) (V B) (V C)).exterior δ) = 0) :
    X.pairing (fun A B C => m15Test b hs hhom hodd (V A) (V B) (V C)) = 0 :=
  X.diagonal hG hu _ (fun A B C => (psiAngular_bounds b hs hhom hodd (V A) (V B) (V C)).2) hoff

end AngularExtraction

/-- Recover ordinary convergence from (BA1) and vanishing of the iterated
pairings. This tests *every* ultrafilter refining the original sequence. -/
theorem angular_tendsto_of_BA1 [Fintype ι] (D : SepBands m) {u : ℕ → ι → L}
    {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M) (Ψ : ι → ι → ι → AngularFn m) {J : ℕ → ℂ}
    {R : ℝ} (hBA : ∀ K : ℤ, 8 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ‖J i - Complex.I * (∑ A, ∑ B, ∑ C, D.action K (Ψ A B C) (u i A) (u i B) (u i C))‖ ≤
        R * (2:ℝ) ^ (-K) + ε)
    (hz : ∀ (I : Ultrafilter ℕ) (G : Ultrafilter ℤ), (I : Filter ℕ) ≤ atTop →
      (G : Filter ℤ) ≤ atTop → ∀ X : AngularExtraction D u (↑I) (↑G), X.pairing Ψ = 0) :
    Tendsto J atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro I hI
  obtain ⟨G, hG⟩ := Ultrafilter.exists_le (atTop : Filter ℤ)
  obtain ⟨X⟩ := angular_extraction_exists D hu I G
  obtain ⟨t, ht, hT⟩ := X.pairing_tendsto Ψ
  rw [hz I G hI hG X] at hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  have hsmall := (two_zpow_neg_tendsto_zero.const_mul R)
  rw [mul_zero] at hsmall
  obtain ⟨K, hK, hK', hK''⟩ := (((eventually_ge_atTop (8:ℤ)).filter_mono hG).and
    (((hsmall.eventually (gt_mem_nhds hε')).filter_mono hG).and
      ((Metric.tendsto_nhds.mp hT) _ hε'))).exists
  filter_upwards [(hBA K hK _ hε').filter_mono hI,
    (Metric.tendsto_nhds.mp (ht K)) _ hε'] with i hi hi'
  let z := ∑ A, ∑ B, ∑ C, D.action K (Ψ A B C) (u i A) (u i B) (u i C)
  have hz : ‖z‖ < ε / 2 := by
    have htri := dist_triangle z (t K) 0
    change dist z (t K) < ε / 4 at hi'
    rw [dist_zero_right] at htri
    linarith
  change ‖J i - Complex.I * z‖ ≤ R * (2:ℝ)^(-K) + ε/4 at hi
  have htri := norm_add_le (J i - Complex.I * z) (Complex.I * z)
  rw [sub_add_cancel, norm_mul, Complex.norm_I, one_mul] at htri
  rw [dist_zero_right]
  linarith

end VacuumTransport
