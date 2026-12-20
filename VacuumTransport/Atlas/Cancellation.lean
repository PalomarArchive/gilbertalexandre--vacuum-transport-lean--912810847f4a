module

public import VacuumTransport.Atlas.Generated

/-!
# Elimination of a positive angular denominator

On any fixed compact support, the multiplier `1 - ‖Jᵀξ‖²/C` is
contractive for sufficiently large `C`. Iteration removes the extra
factor from the curl relation. The error is measured by the source
matrix defect itself.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable [NeZero m] {T : Transition m} {S : Source m}
  {F F' G G' : Xs m → ℝ} {u v u' v' : ℕ → L2 m} {P Q : FI m}

def Bounded (u : ℕ → L2 m) : Prop := ∃ C, ∀ k, ‖u k‖ ≤ C

omit [NeZero m] in
lemma Bounded.map (h : Bounded u) (L : L2 m →L[ℂ] L2 m) : Bounded (fun k => L (u k)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨‖L‖ * C, fun k =>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))⟩

omit [NeZero m] in
lemma ip_le (u v : L2 m) : |ip u v| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

omit [NeZero m] in
lemma ip_asym (h : Bounded u) (he : AsymEq v v') :
    Tendsto (fun k => ip (u k) (v k) - ip (u k) (v' k)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h
  refine squeeze_zero_norm (fun k => ?_) (show Tendsto (fun k => C * ‖v k - v' k‖)
    atTop (𝓝 0) by simpa using he.const_mul C)
  rw [Real.norm_eq_abs, ip, ip, ← Complex.sub_re, ← inner_sub_right]
  exact (ip_le _ _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))

lemma PairLimit.replace_right (h : PairLimit S P Q F G u v)
    (hu : Bounded u) (he : AsymEq v' v) : PairLimit S P Q F G u v' := by
  simpa [PairLimit] using (ip_asym hu he).add h

lemma PairLimit.sub (h : PairLimit S P Q F G u v) (h' : PairLimit S P Q F G' u v')
    (hf : T.Supported F) (hg : T.Supported G) (hg' : T.Supported G') :
    PairLimit S P Q F (fun z => G z - G' z) u (fun k => v k - v' k) := by
  unfold PairLimit
  simp only [ip, inner_sub_right, Complex.sub_re, mul_sub, sub_mul]
  rw [integral_sub ((hf.mul hg.cont.continuousOn).int S P Q)
    ((hf.mul hg'.cont.continuousOn).int S P Q)]
  exact Tendsto.sub h h'

lemma Supported.damp (hf : T.Supported F) (S : Source m) (P Q : FI m)
    {q : Xs m → ℝ} (hc : ContinuousOn q (Prod.fst ⁻¹' T.e.target))
    (hq : ∀ z, F z ≠ 0 → 0 ≤ q z ∧ q z < 1) :
    Tendsto (fun n : ℕ => ∫ z, F z * q z ^ n * S.D P Q z ∂S.τ) atTop (𝓝 0) := by
  let B := fun z => ‖F z * S.D P Q z‖
  have hB : Integrable B S.τ := (hf.int S P Q).norm
  suffices Tendsto (fun n : ℕ => ∫ z, F z * q z ^ n * S.D P Q z ∂S.τ)
      atTop (𝓝 (∫ _ : Xs m, (0 : ℝ) ∂S.τ)) by simpa using this
  refine tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (z : Xs m) => F z * q z ^ n * S.D P Q z) (f := fun _ => 0)
    B (fun n => ((hf.mul (hc.pow n)).int S P Q).aestronglyMeasurable) hB ?_ ?_
  · intro n
    filter_upwards with z
    by_cases hz : F z = 0
    · simp [B, hz]
    obtain ⟨h0,h1⟩ := hq z hz
    simp only [B, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1.le)) (abs_nonneg _)
  · filter_upwards with z
    by_cases hz : F z = 0
    · simp [hz]
    obtain ⟨h0,h1⟩ := hq z hz
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (F z)).mul_const (S.D P Q z)

lemma PairLimit.from_damped (hf : T.Supported F) (hg : T.Generated S Q G v)
    (hu : Bounded u) {q : Xs m → ℝ} (hc : ContinuousOn q (Prod.fst ⁻¹' T.e.target))
    (hq : ∀ z, G z ≠ 0 → 0 ≤ q z ∧ q z < 1)
    (h : ∀ n : ℕ, ∃ w, T.Generated S Q (fun z => G z * q z ^ n) w ∧
      PairLimit S P Q F (fun z => G z - G z * q z ^ n) u (fun k => v k - w k)) :
    PairLimit S P Q F G u v := by
  obtain ⟨C,hC⟩ := hu
  let L (g : Xs m → ℝ) := ∫ z, F z * g z * S.D P Q z ∂S.τ
  let W (n : ℕ) (z : Xs m) := G z * q z ^ n
  let N (n : ℕ) := Real.sqrt (∫ z, W n z * W n z * S.D Q Q z ∂S.τ)
  have hp := hg.supported
  have hL : Tendsto (fun n => L (W n)) atTop (𝓝 0) := by
    have hl := (hf.mul hp.cont.continuousOn).damp S P Q hc
      (fun z h => hq z (right_ne_zero_of_mul h))
    simpa only [L, W, mul_assoc (F _)] using hl
  have hN : Tendsto N atTop (𝓝 0) := by
    have hn := (hp.mul hp.cont.continuousOn).damp S Q Q (hc.pow 2)
      (fun z h => by
        obtain ⟨h0,h1⟩ := hq z (right_ne_zero_of_mul h)
        exact ⟨sq_nonneg _, pow_lt_one₀ h0 h1 (by decide)⟩)
    simpa only [N, W, Pi.pow_apply, mul_mul_mul_comm (G _) _ (G _) _, ← sq,
      ← pow_mul, Nat.mul_comm _ 2, Real.sqrt_zero] using hn.sqrt
  have hb : Tendsto (fun n => C * N n + |L (W n)|) atTop (𝓝 0) := by
    simpa using (hN.const_mul C).add hL.abs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw,hl⟩ := h n
  have hi : L G = L (fun z => G z - W n z) + L (W n) := by
    simp only [L, mul_sub, sub_mul]
    rw [integral_sub ((hf.mul hp.cont.continuousOn).int S P Q)
      ((hf.mul hw.supported.cont.continuousOn).int S P Q), sub_add_cancel]
  have hsmall : Tendsto (fun k => |ip (u k) (v k - w k) - L (fun z => G z - W n z)| +
      C * ‖w k‖ + |L (W n)|) atTop (𝓝 (C * N n + |L (W n)|)) := by
    change Tendsto (fun k => ip (u k) (v k - w k)) atTop
      (𝓝 (L (fun z => G z - W n z))) at hl
    have he := (Tendsto.sub hl (tendsto_const_nhds (x := L (fun z => G z - W n z)))).abs
    simpa only [sub_self, abs_zero, zero_add] using!
      ((he.add (hw.norm_limit.const_mul C)).add_const |L (W n)|)
  filter_upwards [hsmall.eventually (gt_mem_nhds hn)] with k hk
  rw [Real.dist_eq]
  change |ip (u k) (v k) - L G| < ε
  rw [hi]
  have hip : |ip (u k) (w k)| ≤ C * ‖w k‖ :=
    (ip_le _ _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
  have he : ip (u k) (v k - w k) = ip (u k) (v k) - ip (u k) (w k) := by
    simp only [ip, inner_sub_right, Complex.sub_re]
  rw [he] at hk
  rw [abs_lt]
  constructor <;> linarith [le_abs_self (ip (u k) (w k)), neg_le_abs (ip (u k) (w k)),
    le_abs_self (L (W n)), neg_le_abs (L (W n)),
    le_abs_self (ip (u k) (v k) - ip (u k) (w k) - L (fun z => G z - W n z)),
    neg_le_abs (ip (u k) (v k) - ip (u k) (w k) - L (fun z => G z - W n z))]

/-- Cancellation for the nonconstant length factor. Only values on the
compact support of the test enter the polynomial approximation. -/
theorem PairLimit.cancel_r (hf : T.Supported F) (hg : T.Generated S Q G v)
    (hu : Bounded u)
    (h : ∀ H w, T.Generated S Q H w → ∃ t, T.Generated S Q (fun z => H z * T.r z) t ∧
      PairLimit S P Q F (fun z => H z * T.r z) u t) :
    PairLimit S P Q F G u v := by
  have hp := hg.supported
  obtain ⟨B,hB⟩ := hp.compact.isCompact.exists_bound_of_continuousOn
    (T.r_continuous.mono hp.sub)
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let q (z : Xs m) := 1 - C⁻¹ * T.r z
  have hc : ContinuousOn q (Prod.fst ⁻¹' T.e.target) :=
    continuousOn_const.sub (continuousOn_const.mul T.r_continuous)
  have hq : ∀ z, G z ≠ 0 → 0 ≤ q z ∧ q z < 1 := by
    intro z hz
    have hz' := subset_tsupport G hz
    have hr := T.r_pos (hp.sub hz')
    have hle : T.r z ≤ C := (le_abs_self _).trans ((hB z hz').trans (le_max_left _ _))
    exact ⟨sub_nonneg.mpr ((inv_mul_le_iff₀ hC).mpr (by simpa)), sub_lt_self _ (by positivity)⟩
  refine PairLimit.from_damped hf hg hu hc hq ?_
  intro n
  induction n with
  | zero =>
    refine ⟨v, by simpa using hg, ?_⟩
    simpa only [pow_zero, mul_one, sub_self] using
      (PairLimit.zero (S := S) (P := Q) (Q := P) (G := F) (v := u)).flip
  | succ n ih =>
    obtain ⟨w,hw,hl⟩ := ih
    obtain ⟨t,ht,hlt⟩ := h _ _ hw
    let t' (k : ℕ) := ((C⁻¹ : ℝ) : ℂ) • t k
    have hd := ht.scale C⁻¹
    have hs := hl.flip.add (hlt.flip.scale C⁻¹) (hg.sub hw).supported hd.supported hf
    let H (z : Xs m) := G z * q z ^ n
    have he : (fun z => G z * q z ^ (n+1)) =
        fun z => H z - C⁻¹ * (H z * T.r z) := by
      funext z
      simp only [pow_succ, H, q]
      ring
    refine ⟨fun k => w k - t' k, ?_, ?_⟩
    · rw [he]
      exact hw.sub hd
    · have hd' (z : Xs m) := congrFun he z
      simp only [hd']
      rw [show (fun z => G z - (H z - C⁻¹ * (H z * T.r z))) =
        (fun z => (G z - H z) + C⁻¹ * (H z * T.r z)) by funext z; ring,
        show (fun k => v k - (w k - t' k)) =
        (fun k => (v k - w k) + t' k) by funext k; abel]
      exact hs.flip

end Transition

end VacuumTransport.Atlas
