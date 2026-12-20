module

public import VacuumTransport.VacuumSequence.Variation
public import VacuumTransport.VacuumSequence.Weak

/-!
# Einstein stress from the vacuum equation

A limit of actual weak Euler–Lagrange equations identifies the defect
stress with the Einstein tensor, first against scalar smooth tests, then
against compactly supported continuous symmetric tensor tests.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

variable [NeZero m]

namespace Family

variable {S : Family m} {u v : ℕ → Rm m → ℝ} {K : Set (Rm m)} {d : ℕ}

lemma Bound.abs (h : S.Bound K d u) : S.Bound K d (fun k x => |u k x|) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun k x hx => by simpa only [abs_abs] using h k x hx⟩

lemma Bound.neg (h : S.Bound K d u) : S.Bound K d (fun k x => -u k x) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun k x hx => by simpa only [abs_neg] using h k x hx⟩

lemma Bound.sub (h : S.Bound K d u) (h' : S.Bound K d v) :
    S.Bound K d (fun k x => u k x - v k x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Bound.test_cont {χ : Cut m} (h : S.Bound (tsupport χ.fn) d u) (hd : d ≤ 3) (hu : Vanishes u)
    {f : Rm m → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun k => ∫ x, f x * (χ x * u k x)) atTop (𝓝 0) := by
  have hb := ((S.bound_fixed χ.compact χ.smooth.continuous).mul h).abs
  obtain ⟨M,hM⟩ := hb.integral_bound (by simpa using hd) χ.compact
    (fun k => (χ.smooth.continuous.mul (hu.cont k)).abs)
    (fun _ _ hx => by rw [Cut.zero hx, zero_mul, abs_zero])
  have h1 : 0 < |M| + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (|M| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ψ,hψ,_,hψδ⟩ := exists_smooth_approx hf hc hδ
  have ht := hu.test (χ.mul hψ)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with k hk
  rw [Real.dist_eq, sub_zero] at hk ⊢
  have ha := χ.left (hu.cont k)
  have hi : Integrable (fun x => f x * (χ x * u k x)) :=
    (hf.mul (χ.smooth.continuous.mul (hu.cont k))).integrable_of_hasCompactSupport hc.mul_right
  have hj := (χ.mul hψ).left (hu.cont k)
  have herr : |(∫ x, f x * (χ x * u k x)) - ∫ x, (χ.mul hψ) x * u k x| ≤ ε / 2 := by
    rw [← integral_sub hi hj, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, δ * |χ x * u k x| := by
        refine integral_mono (hi.sub hj).norm (ha.abs.const_mul _) fun x => ?_
        change ‖f x * (χ x * u k x) - χ x * ψ x * u k x‖ ≤ _
        rw [Real.norm_eq_abs, show f x * (χ x * u k x) - χ x * ψ x * u k x =
            (f x - ψ x) * (χ x * u k x) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψδ x) (abs_nonneg _)
      _ ≤ δ * (|M| + 1) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hM k).trans (by linarith [le_abs_self M])) hδ.le
      _ = ε / 2 := div_mul_cancel₀ _ h1.ne'
  exact (abs_add_le _ _ |>.trans_lt (add_lt_add_of_le_of_lt herr hk) |>
    fun h => by simpa only [sub_add_cancel, add_halves] using h)

variable (S)

/-- The actual degree-two term before localization of the perturbations. -/
def quadratic (P : FI m) (k : ℕ) (x : Rm m) :=
  dCform (S.g x).mat (symPart (Eu P)) (S.Y k x) (S.Y k x) / 2

lemma smooth_quadratic (P : FI m) (k : ℕ) : Smooth (S.quadratic P k) :=
  (smooth_dCform (H := fun _ => symPart (Eu P)) S.smooth_g
    (fun x => (S.g x).det_mat_neg.ne) (fun _ _ => contDiff_const)
    (S.smooth_Y k) (S.smooth_Y k)).div_const _

lemma bound_quadratic (hK : IsCompact K) (P : FI m) :
    S.Bound K 2 (S.quadratic P) := by
  unfold quadratic
  simp only [div_eq_mul_inv]
  refine Bound.mul (e := 0) ?_ (S.bound_fixed hK continuous_const)
  conv => arg -1; ext k x; rw [dCform_sum]
  exact Bound.sum fun Q => Bound.sum fun a => Bound.sum fun R => Bound.sum fun b =>
    (S.bound_Y K a Q.1 Q.2).mul ((S.bound_Y K b R.1 R.2).mul (S.bound_fixed hK
      (smooth_dC_entry S.smooth_g (fun x => (S.g x).det_mat_neg.ne)
        (symPart (Eu P)) _ _).continuous))

theorem weak_stress (P : FI m) :
    Vanishes fun k x => S.quadratic P k x - einstein S.g P x := by
  refine ⟨fun k => ((S.smooth_quadratic P k).sub (smooth_einstein S.reg P)).continuous, fun χ => ?_⟩
  have hR : Vanishes fun k x => reaction (S.G k) P x - reaction S.g P x - S.quadratic P k x :=
    ((S.weak_dC (symPart (Eu P))).mul (contDiff_const (c := (1 / 2 : ℝ)))).congr fun k x => by
      simp only [reaction, quadratic, U, X]
      ring
  have hF : ∀ a, Vanishes fun k x => flux (S.G k) (chart (S.G k)) a P x -
      flux S.g (chart S.g) a P x :=
    fun a => S.weak_flux (testArr a P)
  have ht := ((hR.test χ).add (tendsto_finsetSum (s := univ) fun a _ =>
    (hF a).test (χ.diff a))).neg
  simp only [sum_const_zero, add_zero, neg_zero] at ht
  refine ht.congr fun k => ?_
  have hg := integrated_variation S.reg P χ
  have hG := integrated_variation (S.regG k) P χ
  simp only [einstein_vacuum, mul_zero, integral_zero, neg_zero] at hG
  have h1 := χ.left (smooth_reaction (S.regG k) P).continuous
  have h2 := χ.left (smooth_reaction S.reg P).continuous
  have h3 := χ.left (S.smooth_quadratic P k).continuous
  have h4 := χ.left (smooth_einstein S.reg P).continuous
  have h5 : ∀ a, (∫ x, (χ.diff a) x * (flux (S.G k) (chart (S.G k)) a P x -
      flux S.g (chart S.g) a P x)) = (∫ x, D a χ x * flux (S.G k) (chart (S.G k)) a P x) -
      ∫ x, D a χ x * flux S.g (chart S.g) a P x := fun a => by
    simp only [mul_sub]
    exact integral_sub ((χ.diff a).left (smooth_flux (S.regG k) (S.regG k) a P).continuous)
      ((χ.diff a).left (smooth_flux S.reg S.reg a P).continuous)
  simp only [h5, sum_sub_distrib]
  simp only [mul_sub]
  rw [integral_sub (h1.sub' h2) h3, integral_sub h1 h2, integral_sub h3 h4]
  linarith


omit [NeZero m] in
lemma test_integrable (χ : Cut m) {f g : Rm m → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable fun x => f x * (χ x * g x) :=
  (hf.mul (χ.smooth.continuous.mul hg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact χ.compact fun x hx => by
      by_contra h
      exact hx (by simp only [Pi.mul_apply, Cut.zero h, zero_mul, mul_zero]))

lemma scalar_stress (χ : Cut m) {f : Rm m → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (P : FI m) :
    Tendsto (fun k => ∫ x, f x * (χ x * S.quadratic P k x)) atTop
      (𝓝 (∫ x, f x * (χ x * einstein S.g P x))) := by
  have h := ((S.bound_quadratic χ.compact P).sub
    ((S.bound_fixed χ.compact (smooth_einstein S.reg P).continuous).up
      (Nat.zero_le 2))).test_cont (by decide) (S.weak_stress P) hf hc
  have ht := h.add_const (∫ x, f x * (χ x * einstein S.g P x))
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  simp only [mul_sub]
  rw [integral_sub (test_integrable χ hf (S.smooth_quadratic P k).continuous)
    (test_integrable χ hf (smooth_einstein S.reg P).continuous), sub_add_cancel]

end Family

omit [NeZero m] in
lemma sum_symmetric_contraction {V : Mat m} (hV : IsSymmM V) (B : FI m → ℝ) :
    ∑ P : FI m, V P.1 P.2 * ((B P + B P.swap) / 2) =
      ∑ P : FI m, V P.1 P.2 * B P := by
  have h : ∑ P : FI m, V P.1 P.2 * B P.swap = ∑ P : FI m, V P.1 P.2 * B P := by
    refine Eq.trans ?_ ((Equiv.prodComm (Fin m) (Fin m)).sum_comp
      (fun P => V P.1 P.2 * B P))
    exact sum_congr rfl fun P _ => by rw [hV P.1 P.2]; rfl
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, h]
  ring

lemma dC_sym_sum (A : Mat m) {V : Mat m} (hV : IsSymmM V) (X Y : Arr m) :
    ∑ P : FI m, V P.1 P.2 * dCform A (symPart (Eu P)) X Y = dCform A V X Y := by
  rw [dC_dir_sum A V]
  refine Eq.trans ?_ (sum_symmetric_contraction hV (fun P => dCform A (Eu P) X Y))
  refine sum_congr rfl fun P _ => ?_
  rw [SymGaugeFreeData.symPart_Eu, dCform_smul_dir, dCform_add_dir]
  ring

lemma einstein_sum (g : Rm m → LorentzMetric m) (x : Rm m) {V : Mat m}
    (hV : IsSymmM V) :
    ∑ P : FI m, V P.1 P.2 * einstein g P x =
      (∑ a, ∑ b, EinUpF (chart g) (coord m x) a b * V a b) * jF (chart g) (coord m x) := by
  let B := fun P : FI m => EinUpF (chart g) (coord m x) P.1 P.2 * jF (chart g) (coord m x)
  refine Eq.trans ?_ ((sum_symmetric_contraction hV B).trans ?_)
  · exact sum_congr rfl fun P _ => by simp only [einstein, B, Prod.swap]; ring
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun b _ => by simp only [B]; ring

omit [NeZero m] in
lemma matrix_entry {v : Rm m → Mat m} (hv : Continuous v) (P : FI m) :
    Continuous fun x => v x P.1 P.2 :=
  (continuous_apply_apply P.1 P.2).comp hv

omit [NeZero m] in
lemma matrix_entry_compact {v : Rm m → Mat m} (hc : HasCompactSupport v) (P : FI m) :
    HasCompactSupport fun x => v x P.1 P.2 :=
  hc.comp_left (g := fun X : Mat m => X P.1 P.2) rfl

def localTest (χ : Cut m) (v : Rm m → Mat m) : Field m :=
  fun y => χ ((coord m).symm y) ^ 2 • v ((coord m).symm y)

omit [NeZero m] in
lemma integral_coord (f : (Fin m → ℝ) → ℝ) :
    ∫ x : Rm m, f (coord m x) = ∫ y, f y :=
  (PiLp.volume_preserving_ofLp (Fin m)).integral_comp
    (coord m).toHomeomorph.measurableEmbedding f

lemma coordinate_identity {g : Rm m → LorentzMetric m} (hg : Reg (chart g)) (χ : Cut m)
    {v : Rm m → Mat m} (hv : Continuous v) (hs : ∀ x, IsSymmM (v x)) :
    coordEinsteinFunc (chart g) (localTest χ v) =
      ∑ P : FI m, ∫ x, v x P.1 P.2 * ((χ.mul χ.smooth) x * einstein g P x) := by
  rw [coordEinsteinFunc, ← integral_coord, ← integral_finsetSum _ (fun P _ =>
    Family.test_integrable _ (matrix_entry hv P) (smooth_einstein hg P).continuous)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [localTest, ContinuousLinearEquiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (χ x ^ 2) * ((∑ a, ∑ b, EinUpF (chart g) (coord m x) a b * v x a b) *
        jF (chart g) (coord m x)) := by
      rw [← mul_assoc, Finset.mul_sum]
      simp only [Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = _ := by
      rw [← einstein_sum g x (hs x), Finset.mul_sum]
      exact sum_congr rfl fun P _ => by
        change _ = v x P.1 P.2 * (χ x * χ x * _)
        ring

namespace Family

variable (S : Family m)

theorem stress (χ : Cut m) {v : Rm m → Mat m} (hv : Continuous v)
    (hc : HasCompactSupport v) (hs : ∀ x, IsSymmM (v x)) :
    Tendsto (fun k => ∫ x, χ x ^ 2 * (dCform (S.g x).mat (v x) (S.Y k x) (S.Y k x) / 2))
      atTop (𝓝 (coordEinsteinFunc (chart S.g) (localTest χ v))) := by
  rw [coordinate_identity S.reg χ hv hs]
  refine (tendsto_finsetSum (s := univ) fun P _ => S.scalar_stress (χ.mul χ.smooth)
    (matrix_entry hv P) (matrix_entry_compact hc P) P).congr fun k => ?_
  rw [← integral_finsetSum _ (fun P _ => test_integrable _
    (matrix_entry hv P) (S.smooth_quadratic P k).continuous)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← dC_sym_sum _ (hs x), Finset.sum_div, Finset.mul_sum]
  exact sum_congr rfl fun P _ => by
    simp only [quadratic, Cut.mul]
    ring

end Family

/-- The coordinate-side pairing really is integrable for every continuous,
compactly supported symmetric test. -/
theorem integrable_coordinate {g : Rm m → LorentzMetric m} (hg : Reg (chart g))
    {v : Rm m → Mat m} (hv : Continuous v) (hc : HasCompactSupport v)
    (hs : ∀ x, IsSymmM (v x)) :
    Integrable (fun y => (∑ a, ∑ b, EinUpF (chart g) y a b * v ((coord m).symm y) a b) *
      jF (chart g) y) := by
  have h : Integrable (fun x => ∑ P : FI m, v x P.1 P.2 * einstein g P x) :=
    integrable_finsetSum _ fun P _ =>
      ((matrix_entry hv P).mul (smooth_einstein hg P).continuous).integrable_of_hasCompactSupport
        (matrix_entry_compact hc P).mul_right
  have he : MeasurePreserving ((coord m).symm) := PiLp.volume_preserving_toLp (Fin m)
  refine (he.integrable_comp_of_integrable h).congr ?_
  refine Eventually.of_forall fun y => ?_
  dsimp only [Function.comp_apply]
  have h' := einstein_sum g ((coord m).symm y) (hs ((coord m).symm y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h'
  exact h'

lemma integrable_localTest {g : Rm m → LorentzMetric m} (hg : Reg (chart g)) (χ : Cut m)
    {v : Rm m → Mat m} (hv : Continuous v) (hc : HasCompactSupport v)
    (hs : ∀ x, IsSymmM (v x)) :
    Integrable (fun y => (∑ a, ∑ b, EinUpF (chart g) y a b * localTest χ v y a b) *
      jF (chart g) y) :=
  by
    unfold localTest
    have h1 : Continuous (fun x => χ x ^ 2 • v x) := (χ.smooth.continuous.pow 2).smul hv
    have h2 : HasCompactSupport (fun x => χ x ^ 2 • v x) :=
      hc.smul_left (f := fun x => χ x ^ 2)
    have h3 : ∀ x, IsSymmM (χ x ^ 2 • v x) := fun x i j => by
      exact congrArg (fun z : ℝ => (χ x ^ 2) * z) (hs x i j)
    exact integrable_coordinate (g := g) (v := fun x => χ x ^ 2 • v x) hg h1 h2 h3
end VacuumTransport.Microlocal.VacuumSequence
