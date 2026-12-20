module

public import VacuumTransport.Atlas.PullDifferential
public import VacuumTransport.Atlas.Cancellation
public import VacuumTransport.Atlas.EvenPoly

/-!
# Transformation of Fourier angular tests

The normalized cotangent map acts on even symbols through the
quadratic curl identity. Polynomial approximation and the L² multiplier
bound extend the conclusion to every continuous even test.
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
  {F G : Xs m → ℝ} {u v : ℕ → L2 m} {P Q : FI m}

/-- Pairing with every realized source symbol. -/
structure Acts (T : Transition m) (S : Source m) (P : FI m)
    (F : Xs m → ℝ) (u : ℕ → L2 m) : Prop where
  supp : T.Supported F
  bounded : Bounded u
  test : ∀ {Q G v}, T.Generated S Q G v → PairLimit S P Q F G u v

lemma Generated.acts (h : T.Generated S P F u) : T.Acts S P F u :=
  ⟨h.supported, h.bounded, h.limit⟩

namespace Acts

lemma add {F' : Xs m → ℝ} {u' : ℕ → L2 m}
    (h : T.Acts S P F u) (h' : T.Acts S P F' u') :
    T.Acts S P (fun z => F z + F' z) (fun k => u k + u' k) := by
  refine ⟨h.supp.add h'.supp, ?_, fun hw =>
    (h.test hw).add (h'.test hw) h.supp h'.supp hw.supported⟩
  obtain ⟨A,hA⟩ := h.bounded
  obtain ⟨B,hB⟩ := h'.bounded
  exact ⟨A+B, fun k => (norm_add_le _ _).trans (add_le_add (hA k) (hB k))⟩

lemma scale (h : T.Acts S P F u) (c : ℝ) :
    T.Acts S P (fun z => c * F z) (fun k => (c : ℂ) • u k) := by
  refine ⟨h.supp.scale c, ?_, fun hw => (h.test hw).scale c⟩
  obtain ⟨A,hA⟩ := h.bounded
  refine ⟨‖(c : ℂ)‖ * A, fun k => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hA k) (norm_nonneg _)

lemma quadratic (h : T.Acts S P F u) (i j : Fin m) :
    T.Acts S P (fun z => T.n z i * (T.n z j * F z))
      (fun k => R i (R j (u k))) := by
  have hi : ContinuousOn (fun z => T.n z i) (Prod.fst ⁻¹' T.e.target) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn T.n_continuous
  have hj : ContinuousOn (fun z => T.n z j) (Prod.fst ⁻¹' T.e.target) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn T.n_continuous
  have hs : T.Supported (fun z => T.n z i * (T.n z j * F z)) := by
    rw [show (fun z => T.n z i * (T.n z j * F z)) =
      (fun z => F z * (T.n z i * T.n z j)) by funext z; ring]
    exact h.supp.mul (hi.mul hj)
  have hb := (h.bounded.map (R j)).map (R i)
  refine ⟨hs, hb, ?_⟩
  intro Q G v hv
  apply PairLimit.cancel_r hs hv hb
  intro H w hw
  obtain ⟨a,b,ha,hb',he⟩ := hw.quadratic i j
  refine ⟨a,ha,?_⟩
  have hlim := (h.test hb').replace_right h.bounded he
  have ha' (k : ℕ) : ip (R i (R j (u k))) (a k) = ip (u k) (R i (R j (a k))) := by
    unfold ip R
    rw [ang_inner (lane_cont i), ang_inner (lane_cont j), ang_comm (lane_cont j) (lane_cont i)]
  have hb'' (z : Xs m) : T.n z i * (T.n z j * F z) * (H z * T.r z) =
      F z * (H z * (T.A z i * T.A z j)) := by
    by_cases hz : F z = 0
    · simp [hz]
    rw [← T.n_mul (h.supp.sub (subset_tsupport F hz)) i j]
    ring
  unfold PairLimit
  simp_rw [ha', hb'']
  exact hlim

lemma polynomial (h : T.Acts S P F u) {s : Rm m → ℝ} (hs : EvenPoly s) :
    T.Acts S P (fun z => s (T.n z) * F z) (fun k => ang s (u k)) := by
  induction hs with
  | const c =>
    have hc : ang (fun _ : Rm m => c) = (c : ℂ) • ContinuousLinearMap.id ℂ (L2 m) := by
      simpa only [mul_one, ang_one] using
        ang_scale (continuous_const (y := (1 : ℝ)) (X := Rm m)) c
    rw [hc]
    exact h.scale c
  | add hf hg ihf ihg =>
    rw [ang_add hf.cont hg.cont]
    simp only [add_mul]
    exact ihf.add ihg
  | @step i j f hf ih =>
    have he : ang (fun x : Rm m => x i * (x j * f x)) = R i ∘L R j ∘L ang f := by
      rw [show R j ∘L ang f = ang (fun x => lane j x * f x) from
        (ang_mul (lane_cont j) hf.cont).symm]
      exact ang_mul (lane_cont i) ((lane_cont j).mul hf.cont)
    rw [he]
    simpa only [mul_assoc] using! ih.quadratic i j

end Acts

omit [NeZero m] in
lemma Supported.angular (h : T.Supported F) {s : Rm m → ℝ} (hs : Continuous s) :
    T.Supported (fun z => s (T.n z) * F z) := by
  simp_rw [mul_comm (s _) (F _)]
  exact h.mul (hs.comp_continuousOn T.n_continuous)

omit [NeZero m] in
lemma angular_bound {s t : Rm m → ℝ} (hs : Continuous s) (ht : Continuous t)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ w ∈ sphere (0 : Rm m) 1, |s w - t w| < δ) :
    ‖ang s - ang t‖ ≤ δ := by
  refine (norm_fmult_homExt_sub_le (continuous_ofReal_comp hs)
    (continuous_ofReal_comp ht)).trans (supS_le hd fun w hw => ?_)
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    (he w (mem_sphere_zero_iff_norm.mpr hw)).le

lemma angular_integral_bound (h : T.Supported F)
    (S : Source m) (P Q : FI m) {s t : Rm m → ℝ} (hs : Continuous s) (ht : Continuous t)
    {δ : ℝ} (he : ∀ w ∈ sphere (0 : Rm m) 1, |s w - t w| < δ) :
    |(∫ z, s (T.n z) * F z * S.D P Q z ∂S.τ) -
      ∫ z, t (T.n z) * F z * S.D P Q z ∂S.τ| ≤
      δ * ∫ z, ‖F z * S.D P Q z‖ ∂S.τ := by
  rw [← Real.norm_eq_abs, ← integral_sub ((h.angular hs).int S P Q) ((h.angular ht).int S P Q),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.int S P Q).norm.const_mul δ) ?_
  filter_upwards with z
  by_cases hz : F z = 0
  · simp [hz]
  have hw := he _ (T.n_mem (h.sub (subset_tsupport F hz)))
  rw [← sub_mul, ← sub_mul, mul_assoc, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)

/-- Continuous even angular tests act by the normalized cotangent map. -/
theorem Acts.angular (h : T.Acts S P F u) {s : Rm m → ℝ}
    (hs : Continuous s) (hp : ∀ x, s (-x) = s x) :
    T.Acts S P (fun z => s (T.n z) * F z) (fun k => ang s (u k)) := by
  refine ⟨h.supp.angular hs, h.bounded.map _, ?_⟩
  intro Q G v hv
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨N,hN⟩ := hv.bounded
  let B := ∫ z, ‖F z * G z * S.D P Q z‖ ∂S.τ
  let L (t : Rm m → ℝ) := ∫ z, t (T.n z) * F z * G z * S.D P Q z ∂S.τ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Tendsto (fun n => δn n * M * N + δn n * B) atTop (𝓝 0) := by
    simpa using ((tendsto_δn.mul_const M).mul_const N).add (tendsto_δn.mul_const B)
  obtain ⟨n,hn⟩ := (hc.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨p, hpoly, hnear⟩ := approx_even hs hp (δn_pos n)
  have hop := angular_bound hpoly.cont hs (δn_pos n).le hnear
  have hi : |L p - L s| ≤ δn n * B := by
    simpa only [L, B, mul_assoc] using angular_integral_bound
      (h.supp.mul hv.supported.cont.continuousOn) S P Q hpoly.cont hs hnear
  have hh := (h.polynomial hpoly).test hv
  filter_upwards [Metric.tendsto_nhds.mp hh _ (half_pos hε)] with k hk
  have hu : |ip (ang p (u k)) (v k) - ip (ang s (u k)) (v k)| ≤ δn n * M * N := by
    rw [ip, ip, ← Complex.sub_re, ← inner_sub_left, ← sub_apply]
    refine (ip_le _ _).trans ?_
    have hM' := (norm_nonneg _).trans (hM k)
    exact (mul_le_mul_of_nonneg_right ((ang p - ang s).le_opNorm _) (norm_nonneg _)).trans
      (mul_le_mul (mul_le_mul hop (hM k) (norm_nonneg _) (δn_pos n).le) (hN k)
        (norm_nonneg _) (mul_nonneg (δn_pos n).le hM'))
  rw [Real.dist_eq] at hk ⊢
  change |ip (ang p (u k)) (v k) - L p| < ε / 2 at hk
  change |ip (ang s (u k)) (v k) - L s| < ε
  rw [abs_le] at hi hu
  rw [abs_lt] at hk ⊢
  constructor <;> linarith

/-- Angular Egorov law for every pair of represented fields of the
extracted sequence. -/
theorem angular_transfer (hu : T.Generated S P F u) (hv : T.Generated S Q G v)
    {s : Rm m → ℝ} (hs : Continuous s) (hp : ∀ x, s (-x) = s x) :
    Tendsto (fun k => ip (ang s (u k)) (v k)) atTop
      (𝓝 (∫ z, s (T.n z) * F z * G z * S.D P Q z ∂S.τ)) :=
  (hu.acts.angular hs hp).test hv

end Transition

end VacuumTransport.Atlas
