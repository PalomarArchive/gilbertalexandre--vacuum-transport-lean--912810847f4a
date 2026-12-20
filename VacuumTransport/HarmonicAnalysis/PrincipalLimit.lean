module

public import VacuumTransport.HarmonicAnalysis.PrincipalSymbol
public import VacuumTransport.HarmonicAnalysis.MixedM19

/-!
# From (M9) to the normalized principal equation (M12)

For a fixed scale the low-frequency and error terms decay. The high-frequency
forcing is uniformly small at exponent `q/2`, with `q = min p 4`. We interpolate
the whole residual against its uniform `L^q` bound. Finite measure is used only
for the common support of the fields, their derivatives and the forcing.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Principal

open Microlocal SchwartzPDE Mixed

variable {m : ℕ} [NeZero m]

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "J" => (Fin m × FI m)


lemma op_sum_tendsto {ι : Type*} [Fintype ι] {σ : ι → E → ℂ} (hσ : ∀ j, Admissible (σ j))
    {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 < r) (v : ℕ → ι → 𝓢(E, ℂ))
    (hv : ∀ j, Tendsto (fun n => sn p (v n j)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (∑ j, op r (σ j) (v n j)) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using hp.le
  choose C hC h using fun j => (hσ j).dilation_bound hm hp
  have ht : Tendsto (fun n => ∑ j, C j * sn p (v n j)) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum Finset.univ fun j _ =>
      ENNReal.Tendsto.const_mul (a := C j) (hv j) (Or.inr (hC j))
    simpa only [mul_zero, Finset.sum_const_zero] using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    (fun n => (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ => h j r hr (v n j)))

/-- At any exponent `1<s<∞` at which the forcing is bounded, the residual converges to zero
as soon as both the fields and the error flux vanish in `L^s`. -/
theorem residual_tendsto (b : LorentzMetric m) {s : ℝ} (hs : 1 < s)
    (B : ℕ → J → J → 𝓢(E, ℂ)) (w : ℕ → FI m → 𝓢(E, ℂ))
    (hsymm : ∀ n a c, w n (a,c) = w n (c,a))
    (hw : ∀ Q, Tendsto (fun n => sn s (w n Q)) atTop (𝓝 0)) (P : FI m)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hF : ∀ n, sn s (forcing (frozen b) (B n) (w n) P) ≤ M)
    (hG : ∀ α, Tendsto (fun n => sn s (errorFlux (B n) (w n) (α,P))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (residual b (w n) P) (ENNReal.ofReal s) volume)
      atTop (𝓝 0) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hs1 : 1 ≤ ENNReal.ofReal s := by simpa using hs.le
  obtain ⟨C, hC, hc⟩ := (admissible_high (m := m)).dilation_bound hm hs
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hsmall : Tendsto (fun r : ℝ => ENNReal.ofReal r * (C * M)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr (ENNReal.mul_ne_top hC hM))
  obtain ⟨r, hr, hrε⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.eventually (gt_mem_nhds hε))).exists
  have h0 := op_sum_tendsto (admissible_lowEntry b P) hs hr w hw
  have h0' := ENNReal.Tendsto.const_mul (a := ‖(r : ℂ)⁻¹‖ₑ) h0 (Or.inr eNorm_ne_top)
  have h2 := op_sum_tendsto admissible_fluxSym hs hr
    (fun n α => errorFlux (B n) (w n) (α,P)) hG
  have ht := (h0'.add (tendsto_const_nhds (x := ENNReal.ofReal r * (C * M)))).add h2
  rw [mul_zero, zero_add, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hrε)] with n hn
  rw [residual_split b (B n) _ (hsymm n) P hr]
  refine (eLpNorm_add_le hs1).trans ((add_le_add_left ?_ _).trans hn.le)
  refine (eLpNorm_add_le hs1).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eNorm_neg, ← ofReal_norm (r : ℂ),
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((hc r hr _).trans (mul_le_mul_of_nonneg_left (hF n) zero_le)) zero_le) _

/-- Uniform control at the original wave exponent, independently of the intermediate
cutoff scale. -/
lemma residual_bound (b : LorentzMetric m) {q : ℝ} (hq : 1 < q) (P : FI m)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ w : FI m → 𝓢(E, ℂ), (∀ Q, grad q (w Q) ≤ M) →
      eLpNorm (residual b w P) (ENNReal.ofReal q) volume ≤ K := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq1 : 1 ≤ ENNReal.ofReal q := by simpa using hq.le
  choose A hA hσ using fun Q : FI m => mikhlinSymbol_PopLin b P.1 P.2 Q.1 Q.2
  obtain ⟨C, _, hC⟩ := lamDensity_Lp hm hq
  refine ⟨∑ Q, ENNReal.ofReal (mikhlinConst m q * A Q) * (ENNReal.ofReal C * M),
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM), fun w hw => ?_⟩
  let f := fun (Q : FI m) ξ => matEntry (PopLin b) P.1 P.2 Q.1 Q.2 ξ * lamDensity (w Q) ξ
  have hi : ∀ Q, Integrable (f Q) := fun Q =>
    Admissible.integrable (mikhlinSymbol_PopLin b P.1 P.2 Q.1 Q.2) (integrable_lamDensity _)
  rw [residual_eq_inverse, show density b w P = fun ξ => ∑ Q, f Q ξ from rfl,
    inverse_sum f hi]
  refine (eLpNorm_sum_le hq1).trans (Finset.sum_le_sum fun Q _ => ?_)
  refine (mikhlin_fourierInv_Lp hm (hA Q) (hσ Q) hq (integrable_lamDensity (w Q))).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((hC _).trans (mul_le_mul_of_nonneg_left (hw Q) zero_le)) zero_le

omit [NeZero m] in
lemma tendsto_three_of_half (u : ℕ → E → ℂ) {q : ℝ} (hq : 3 < q) (hq6 : q < 6)
    (h0 : Tendsto (fun n => eLpNorm (u n) (ENNReal.ofReal (q / 2)) volume) atTop (𝓝 0))
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (h1 : ∀ n, eLpNorm (u n) (ENNReal.ofReal q) volume ≤ K) :
    Tendsto (fun n => eLpNorm (u n) 3 volume) atTop (𝓝 0) := by
  obtain ⟨hθ, hθ1, hrel⟩ := m12_interpolation_exponent hq hq6
  have hpos : 0 < 1 - (q / 3 - 1) := sub_pos.2 hθ1
  have h := ENNReal.Tendsto.mul_const (h0.ennrpow_const (q / 3 - 1))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hpos.le hK))
  rw [ENNReal.zero_rpow_of_pos hθ, zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun n => ?_)
  have hm : MemLp (u n) (ENNReal.ofReal q) volume := lt_of_le_of_lt (h1 n) (lt_top_iff_ne_top.2 hK)
  rw [ennreal_three_eq]
  exact (eLpNorm_le_interpolate hm.aestronglyMeasurable (by linarith) (by norm_num)
    (by linarith) hθ.le hθ1.le hrel).trans
      (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (h1 n) hpos.le) zero_le)

section Source

omit [NeZero m]

/-- The forcing is supported on the wave supports even when no support condition
is imposed on its coefficients. -/
lemma forcing_support {C : J → J → ℂ} {B : J → J → 𝓢(E, ℂ)}
    {w : FI m → 𝓢(E, ℂ)} {S : Set E} (hw : ∀ Q, tsupport (⇑(w Q)) ⊆ S)
    (P : FI m) : Function.support (⇑(forcing C B w P)) ⊆ S := by
  intro x hx
  by_contra h
  have hd : ∀ᶠ y in 𝓝 x, ∀ j : J, Mixed.slope w j y = 0 := by
    refine eventually_all.2 fun j => ?_
    have he : (⇑(w j.2)) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hz => h (hw _ hz)
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    rw [Mixed.slope, dj_apply, hy]
    simp
  have hf (α : Fin m) : (⇑(∑ j, flux C B w (α,P) j)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hd] with y hy
    rw [schwartz_sum_apply]
    simp [flux, smul2_apply, hy]
  apply hx
  rw [forcing, schwartz_sum_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [dj_apply, (hf α).fderiv_eq]
  simp

lemma forcing_bound {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)} {w : ℕ → FI m → 𝓢(E, ℂ)}
    (H : M9Sequence p C B w) (P : FI m) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ n, sn (q / 2) (forcing C (B n) (w n) P) ≤ L := by
  have hq' : 0 < q / 2 := by linarith
  have hp' : 0 < p / 2 := by linarith
  have hqp' : q / 2 ≤ p / 2 := by linarith
  refine ⟨H.M * volume H.S ^ (1 / (q / 2) - 1 / (p / 2)), ENNReal.mul_ne_top H.bound
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq' hqp'))
      H.finite), fun n => ?_⟩
  have hs := forcing_support (C := C) (B := B n) (H.supported n) P
  have hm := (forcing C (B n) (w n) P).continuous.aestronglyMeasurable
    (μ := (volume : Measure E))
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp')
    (hm.restrict (s := H.S))
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq'.le, ENNReal.toReal_ofReal hp'.le,
    eLpNorm_restrict_eq_of_support_subset hm hs,
    eLpNorm_restrict_eq_of_support_subset hm hs] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((H.system n).rhs P) zero_le)

lemma errorFlux_tendsto {p s : ℝ} (hs : 1 < s) (hsp : s ≤ p)
    {C : J → J → ℂ} {B : ℕ → J → J → 𝓢(E, ℂ)} {w : ℕ → FI m → 𝓢(E, ℂ)}
    (H : M9Sequence p C B w) (i : J) :
    Tendsto (fun n => sn s (errorFlux (B n) (w n) i)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hw⟩ := H.grad_bound (zero_lt_one.trans hs) hsp
  have hs1 : 1 ≤ ENNReal.ofReal s := by simpa using hs.le
  have ht : Tendsto (fun n => ∑ _ : J, H.U n * L) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset J) fun _ _ =>
      ENNReal.Tendsto.mul_const H.coeff_small (Or.inr hL)
    simpa only [zero_mul, Finset.sum_const_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => ?_)
  have he : (⇑(errorFlux (B n) (w n) i)) =
      ∑ j, (⇑(smul2 (B n i j) (Mixed.slope (w n) j))) := by
    funext x
    rw [errorFlux, schwartz_sum_apply, Finset.sum_apply]
  rw [sn, he]
  refine (eLpNorm_sum_le hs1).trans (Finset.sum_le_sum fun j _ => ?_)
  have hg : sn s (Mixed.slope (w n) j) ≤ L := by
    exact (Finset.single_le_sum
      (f := fun α => eLpNorm (⇑(dj α (w n j.2))) (ENNReal.ofReal s) volume)
      (fun _ _ => zero_le) (Finset.mem_univ j.1)).trans (hw n j.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (zero_le : 0 ≤ H.U n))
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
    (smul2 _ _).continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [smul2_apply, eNorm_mul]
  exact mul_le_mul_of_nonneg_right ((H.system n).coeff i j x) zero_le

end Source

/-- **Proposition (M12).** The actual normalized principal equation converges in
`L³(ℝᵐ)` for every `p > 3`, including `p ≥ 6`. No assumption on a Fourier splitting,
no higher integrability of the forcing and no finite ambient measure enter. -/
theorem M12 (b : LorentzMetric m) {p : ℝ} (hp : 3 < p)
    {B : ℕ → J → J → 𝓢(E, ℂ)} {w : ℕ → FI m → 𝓢(E, ℂ)}
    (H : M9Sequence p (frozen b) B w) (hsymm : ∀ n a c, w n (a,c) = w n (c,a))
    (P : FI m) :
    Tendsto (fun n => eLpNorm (residual b (w n) P) 3 volume) atTop (𝓝 0) := by
  let q := min p 4
  have hq : 3 < q := lt_min hp (by norm_num)
  have hq6 : q < 6 := (min_le_right _ _).trans_lt (by norm_num)
  have hqp : q ≤ p := min_le_left _ _
  have hs : 1 < q / 2 := by linarith
  have hsp : q / 2 ≤ p := by linarith
  obtain ⟨M, hM, hw⟩ := H.grad_bound (by linarith : 0 < q) hqp
  obtain ⟨K, hK, hk⟩ := residual_bound b (by linarith : 1 < q) P hM
  refine tendsto_three_of_half _ hq hq6 ?_ hK (fun n => hk _ (hw n))
  obtain ⟨L, hL, hf⟩ := forcing_bound (by linarith : 0 < q) hqp H P
  refine residual_tendsto b hs B w hsymm ?_ P hL hf (fun α =>
    errorFlux_tendsto hs hsp H (α,P))
  intro Q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (H.sn_small (zero_lt_one.trans hs)) (fun _ => zero_le) (fun n =>
      le_iSup (fun Q => sn (q / 2) (w n Q)) Q)

/-- Proposition 22, Step 2 on the same sequence, now without a separate (M12)
hypothesis. -/
theorem projected_ricci_of_M9 (b : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2)
    {p : ℝ} (hp : 3 < p) {B : ℕ → J → J → 𝓢(E, ℂ)} {w : ℕ → FI m → 𝓢(E, ℂ)}
    (H : M9Sequence p (frozen b) B w) (hsymm : ∀ n a c, w n (a,c) = w n (c,a))
    (P : FI m) :
    Tendsto (fun n => eLpNorm (matInvOp (qRL_g b) (lamArray (w n)) P.1 P.2) 3 volume)
      atTop (𝓝 0) := by
  rw [ennreal_three_eq]
  refine tendsto_qR_of_M12 b hm2 (by norm_num : (1 : ℝ) < 3) (fun n => lamArray (w n))
    (fun n => integrable_lamArray _) (fun e f => ?_) P.1 P.2
  rw [← ennreal_three_eq]
  exact M12 b hp H hsymm (e,f)

end VacuumTransport.Principal
