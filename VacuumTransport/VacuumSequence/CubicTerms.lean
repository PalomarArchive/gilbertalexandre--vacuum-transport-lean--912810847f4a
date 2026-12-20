module

public import VacuumTransport.VacuumSequence.CubicPoincare
public import VacuumTransport.VacuumSequence.Coefficients

/-!
# Trilinear control with variable variational coefficients
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

local notation "E" => Rm m

open Mixed

namespace Cubic

local notation "J" => (FI m × Fin m)


/-- Scalar summand in the cyclic variation. -/
def term (c a : E → ℝ) (t u v : Cut m) (x : E) : ℝ :=
  t.A a x * ((u x * c x) * v x) +
    (t x * c x) * (u x * v.A a x + v x * u.A a x)

lemma term_sub (c d a : E → ℝ) (t u v : Cut m) (x : E) :
    term c a t u v x - term d a t u v x = term (c - d) a t u v x := by
  simp only [term, Pi.sub_apply]
  ring

lemma first_integrable {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {c : E → ℝ} (hc : Smooth c) (t u v : Cut m) :
    Integrable (fun x => t.A a x * ((u x * c x) * v x)) := by
  have hi := ((u.mul hc).mul v.smooth).integrable_pair (Cut.continuous_A ha hh t)
  exact hi.congr (Eventually.of_forall fun x => mul_comm _ _)

lemma term_integrable {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {c : E → ℝ} (hc : Smooth c) (t u v : Cut m) : Integrable (term c a t u v) :=
  (first_integrable ha hh hc t u v).add (Cut.paired_integrable ha hh (t.mul hc) u v)

/-- Estimate for a single scalar summand, uniform in the coefficient and fields. -/
theorem term_bound [NeZero m] {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {c : E → ℝ} {K G : ℝ≥0∞}, Smooth c →
      (∀ x ∈ box m 1, ‖c x‖ₑ ≤ K) → (∀ α, ∀ x ∈ box m 1, ‖D α c x‖ₑ ≤ K) →
      ∀ t u v : Cut m, tsupport t.fn ⊆ box m 1 → tsupport u.fn ⊆ box m 1 →
      grad 3 t.sch ≤ G → sn 3 u.sch ≤ G → sn 3 v.sch ≤ G →
      ‖∫ x, term c a t u v x‖ₑ ≤ C * K * G ^ 3 := by
  obtain ⟨C₁, hC₁, h₁⟩ := Cut.A_Lp ha hh (by norm_num : (1 : ℝ) < 3)
  obtain ⟨C₂, hC₂, h₂⟩ := Cut.paired_bound ha hh ho
  refine ⟨C₁ + C₂ * m * 4, by finiteness, fun {c K G} hc hk hd t u v ht hu htg hug hvg => ?_⟩
  have hf : (fun x => term c a t u v x) = fun x =>
      t.A a x * ((u x * c x) * v x) +
        (t.mul hc x) * (u x * v.A a x + v x * u.A a x) := rfl
  rw [hf, integral_add (first_integrable ha hh hc t u v)
    (Cut.paired_integrable ha hh (t.mul hc) u v)]
  refine (eNorm_add_le _ _).trans ?_
  have hA : eLpNorm (t.A a) 3 volume ≤ C₁ * G := by
    simpa only [ENNReal.ofReal_ofNat] using
      (h₁ t).trans (mul_le_mul_of_nonneg_left htg zero_le)
  have hu' : eLpNorm (u.mul hc).fn 3 volume ≤ K * G := by
    have h := (u.mul_bound hu hc hk).trans (mul_le_mul_of_nonneg_left hug zero_le)
    rwa [Cut.sn_eq, ENNReal.ofReal_ofNat] at h
  have hv' : eLpNorm v.fn 3 volume ≤ G := by
    rwa [Cut.sn_eq, ENNReal.ofReal_ofNat] at hvg
  have hfirst : ‖∫ x, t.A a x * ((u x * c x) * v x)‖ₑ ≤ C₁ * G * (K * G * G) := by
    exact (real_integral_holder (Cut.continuous_A ha hh t)
      ((u.mul hc).smooth.continuous.mul v.smooth.continuous)).trans
        (mul_le_mul' hA ((real_product_holder _ _).trans (mul_le_mul' hu' hv')))
  have hgrad : grad 3 (t.mul hc).sch ≤ m * (4 * K * G) :=
    (t.grad_mul_bound ht hc hk hd).trans (by gcongr)
  refine (add_le_add hfirst ((h₂ (t.mul hc) u v).trans
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hgrad) hug) hvg))).trans ?_
  exact le_of_eq (by ring)

/-- Coefficients of the directional derivative of the actual metric tensor in
the first and the two paired derivative slots. -/
def coeff (g : E → Mat m) (Q : FI m) (i j : J) (x : E) :=
  dCform (g x) (Eu Q) (unitArr i.2 i.1.1 i.1.2) (unitArr j.2 j.1.1 j.1.2)

def X (w : FI m → Cut m) (i : J) := (w i.1).diff i.2

def cyclic (K : FI m → J → J → E → ℝ) (a : E → ℝ) (w : FI m → Cut m) (x : E) :=
  ∑ Q : FI m, ∑ i : J, ∑ j : J, term (K Q i j) a (w Q) (X w i) (X w j) x

lemma dC_expand (g : E → Mat m) (x : E) (V : Mat m) (Y Z : Arr m) :
    dCform (g x) V Y Z =
      ∑ Q : FI m, ∑ i : J, ∑ j : J, V Q.1 Q.2 *
        (Y i.2 i.1.1 i.1.2 * (Z j.2 j.1.1 j.1.2 * coeff g Q i j x)) := by
  rw [dC_dir_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [dCform_sum]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, coeff]

lemma density_eq_cyclic (g : E → Mat m) (a : E → ℝ) (w : FI m → Cut m) :
    cubicDensity g a w = cyclic (coeff g) a w := by
  have he (A H : Mat m) (Y Z : Arr m) :
      2 * dCform A H Y Z = dCform A H Y Z + dCform A H Z Y := by
    rw [dCform_comm A H Z Y, two_mul]
  funext x
  let V : Mat m := fun i j => (w (i,j)).A a x
  let Z : Arr m := fun α i j => ((w (i,j)).diff α).A a x
  change dCform (g x) V (gradAt w x) (gradAt w x) +
    2 * dCform (g x) (wAt w x) (gradAt w x) Z = _
  rw [he, dC_expand, dC_expand, dC_expand, cyclic]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [term, X, gradAt, wAt, V, Z]
  ring

lemma cyclic_sub (K L : FI m → J → J → E → ℝ) (a : E → ℝ) (w : FI m → Cut m) :
    cyclic K a w - cyclic L a w = cyclic (K - L) a w := by
  funext x
  simp only [Pi.sub_apply, cyclic, ← Finset.sum_sub_distrib, term_sub]

lemma cyclic_integrable {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {K : FI m → J → J → E → ℝ} (hk : ∀ Q i j, Smooth (K Q i j)) (w : FI m → Cut m) :
    Integrable (cyclic K a w) := by
  unfold cyclic
  exact integrable_finsetSum _ fun Q _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => term_integrable ha hh (hk Q i j) _ _ _

/-- Finite-dimensional contraction of the scalar trilinear estimate. This controls
both the cubic and differences under a change of coefficients. -/
theorem cyclic_bound [NeZero m] {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {K : FI m → J → J → E → ℝ} {L : ℝ≥0∞},
      (∀ Q i j, Smooth (K Q i j)) →
      (∀ Q i j, ∀ x ∈ box m 1, ‖K Q i j x‖ₑ ≤ L) →
      (∀ Q i j α, ∀ x ∈ box m 1, ‖D α (K Q i j) x‖ₑ ≤ L) →
      ∀ w : FI m → Cut m, (∀ Q, tsupport (w Q).fn ⊆ box m 1) →
      ‖∫ x, cyclic K a w x‖ₑ ≤ C * L * (∑ Q, grad 3 (w Q).sch) ^ 3 := by
  obtain ⟨C, hC, h⟩ := term_bound ha hh ho
  refine ⟨∑ _ : FI m, ∑ _ : J, ∑ _ : J, C, ENNReal.sum_ne_top.2
    (fun _ _ => ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => hC)),
    fun {K L} hsm hk hd w hw => ?_⟩
  let G := ∑ Q, grad 3 (w Q).sch
  have hwg (Q : FI m) : grad 3 (w Q).sch ≤ G :=
    Finset.single_le_sum (f := fun Q => grad 3 (w Q).sch)
      (fun _ _ => zero_le) (Finset.mem_univ Q)
  have hX (i : J) : sn 3 (X w i).sch ≤ G := ((w i.1).diff_le_grad 3 i.2).trans (hwg _)
  let f := fun Q i j => term (K Q i j) a (w Q) (X w i) (X w j)
  have hi : ∀ Q i j, Integrable (f Q i j) :=
    fun Q i j => term_integrable ha hh (hsm Q i j) _ _ _
  have h2 : ∀ Q i, Integrable (fun x => ∑ j, f Q i j x) :=
    fun Q i => integrable_finsetSum _ fun j _ => hi Q i j
  have h1 : ∀ Q, Integrable (fun x => ∑ i, ∑ j, f Q i j x) :=
    fun Q => integrable_finsetSum _ fun i _ => h2 Q i
  simp only [Finset.sum_mul]
  refine (eNorm_integral_sum_le (fun Q x => ∑ i, ∑ j, f Q i j x) h1).trans ?_
  refine Finset.sum_le_sum fun Q _ => (eNorm_integral_sum_le
    (fun i x => ∑ j, f Q i j x) (h2 Q)).trans ?_
  refine Finset.sum_le_sum fun i _ => (eNorm_integral_sum_le (f Q i) (hi Q i)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  exact h (hsm Q i j) (hk Q i j) (hd Q i j) _ _ _ (hw Q)
    (((w i.1).diff_tsupport i.2).trans (hw _)) (hwg Q) (hX i) (hX j)

lemma smooth_coeff {g : E → Mat m} (hg : ∀ i j, Smooth fun x => g x i j)
    (hne : ∀ x, (g x).det ≠ 0) (Q : FI m) (i j : J) : Smooth (coeff g Q i j) :=
  smooth_dC_entry hg hne _ _ _

theorem integrable_density {g : E → Mat m} (hg : ∀ i j, Smooth fun x => g x i j)
    (hne : ∀ x, (g x).det ≠ 0)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) (w : FI m → Cut m) :
    Integrable (cubicDensity g a w) := by
  rw [density_eq_cyclic]
  exact cyclic_integrable ha hh (smooth_coeff hg hne) w

lemma cubic_sub_eq {g h : E → Mat m} (hg : ∀ Q i j, Smooth (coeff g Q i j))
    (hf : ∀ Q i j, Smooth (coeff h Q i j))
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) (w : FI m → Cut m) :
    cubic g a w - cubic h a w = ∫ x, cyclic (coeff g - coeff h) a w x := by
  rw [cubic, cubic, density_eq_cyclic, density_eq_cyclic,
    ← integral_sub (cyclic_integrable ha hh hg w) (cyclic_integrable ha hh hf w),
    ← cyclic_sub]
  rfl

end Cubic

end VacuumTransport.Microlocal.VacuumSequence
