module

public import VacuumTransport.VacuumSequence.CubicEstimate

/-!
# Skewness and the trilinear commutator estimate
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


lemma Cut.A_pair_fourier {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) (u v : Cut m) :
    (∫ x, u x * v.A a x) = (∫ ξ, 𝓕 (⇑u.sch) (-ξ) *
      (Complex.I * (a ((2 * Real.pi) • ξ) : ℂ) * 𝓕 (⇑v.sch) ξ)).re := by
  obtain ⟨hsm, hhom⟩ := scaled_degreeOne ha hh
  let g := fun ξ => Complex.I * (a ((2 * Real.pi) • ξ) : ℂ) * 𝓕 (⇑v.sch) ξ
  have hg : Integrable g := integrable_opA_symbol hsm hhom v.sch
  have hL : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := (innerSL ℝ).continuous₂.neg
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume)
    Real.continuous_fourierChar hL u.sch.integrable hg
  rw [hflip] at h
  change (∫ ξ, 𝓕⁻ (⇑u.sch) ξ * g ξ) = ∫ x, u.sch x * physicalA a v.sch x at h
  simp_rw [Real.fourierInv_eq_fourier_neg] at h
  rw [h]
  have hc : Continuous (physicalA a v.sch) := continuous_opA hsm hhom v.sch
  have hi : Integrable (fun x => u.sch x * physicalA a v.sch x) :=
    (u.sch.continuous.mul hc).integrable_of_hasCompactSupport
      ((hasCompactSupport_ofReal_comp u.compact).mul_right)
  rw [← RCLike.re_to_complex, ← integral_re hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [RCLike.re_to_complex, Cut.sch_apply, Cut.A]

/-- The real operator is skew on compact real fields for an odd symbol. -/
theorem Cut.skew_A {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) (u v : Cut m) :
    (∫ x, u x * v.A a x) = -∫ x, v x * u.A a x := by
  rw [Cut.A_pair_fourier ha hh u v, Cut.A_pair_fourier ha hh v u, ← Complex.neg_re,
    ← integral_neg]
  apply congrArg Complex.re
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [neg_neg, smul_neg, ho, Complex.ofReal_neg]
  ring

lemma Cut.integrable_pair (u : Cut m) {v : E → ℝ} (hv : Continuous v) :
    Integrable (fun x => u x * v x) :=
  (u.smooth.continuous.mul hv).integrable_of_hasCompactSupport u.compact.mul_right

lemma real_integral_holder {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v) :
    ‖∫ x, u x * v x‖ₑ ≤ eLpNorm u 3 volume * eLpNorm v (ENNReal.ofReal (3 / 2)) volume := by
  have : ENNReal.HolderTriple 3 (ENNReal.ofReal (3 / 2)) 1 := by
    simpa using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num)
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hm : AEStronglyMeasurable (fun x => u x * v x) volume := (hu.mul hv).aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_eNorm hm]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := u) (f := v) (by norm_num)

lemma real_product_holder (u v : E → ℝ) :
    eLpNorm (fun x => u x * v x) (ENNReal.ofReal (3 / 2)) volume ≤
      eLpNorm u 3 volume * eLpNorm v 3 volume := by
  have : ENNReal.HolderTriple 3 3 (ENNReal.ofReal (3 / 2)) := by
    simpa using holderTriple_ofReal (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := u) (f := v)
    (ENNReal.ofReal_pos.2 (by norm_num))

/-- The two differentiated slots are exactly a commutator after skewness. -/
lemma Cut.paired_identity {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) (c u v : Cut m) :
    (∫ x, c x * (u x * v.A a x + v x * u.A a x)) =
      -∫ x, u x * Cut.comm a c v x := by
  let q := c.mul v.smooth
  have he : (fun x => c x * (u x * v.A a x + v x * u.A a x)) =
      fun x => (q x * u.A a x + u x * q.A a x) - u x * Cut.comm a c v x := by
    funext x
    rw [Cut.comm]
    change _ = (c x * v x * u.A a x + u x * q.A a x) - u x * (q.A a x - c x * v.A a x)
    ring
  have h1 := q.integrable_pair (Cut.continuous_A ha hh u)
  have h2 := u.integrable_pair (Cut.continuous_A ha hh q)
  have h3 := u.integrable_pair (Cut.continuous_comm ha hh c v)
  have h12 : Integrable (fun x => q x * u.A a x + u x * q.A a x) := h1.add h2
  rw [he, integral_sub h12 h3, integral_add h1 h2, Cut.skew_A ha hh ho q u,
    neg_add_cancel, zero_sub]

/-- The scalar form of the bound for the two differentiated slots of the cubic. -/
theorem Cut.paired_bound [NeZero m] {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c u v : Cut m,
      ‖∫ x, c x * (u x * v.A a x + v x * u.A a x)‖ₑ ≤
        C * grad 3 c.sch * sn 3 u.sch * sn 3 v.sch := by
  obtain ⟨C, hC, h⟩ := Cut.M7 ha hh (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (1 : ℝ) < 3) (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num)
  refine ⟨C, hC, fun c u v => ?_⟩
  rw [Cut.paired_identity ha hh ho, eNorm_neg]
  refine (real_integral_holder u.smooth.continuous (Cut.continuous_comm ha hh c v)).trans ?_
  have hu : eLpNorm u.fn 3 volume = sn 3 u.sch := by rw [Cut.sn_eq, ENNReal.ofReal_ofNat]
  rw [hu]
  exact (mul_le_mul_of_nonneg_left (h c v) zero_le).trans (le_of_eq (by ring))

/-- Sum after integrating each term. The hypotheses explicitly give integrability. -/
lemma eNorm_integral_sum_le {ι : Type*} [Fintype ι] (f : ι → E → ℝ)
    (hf : ∀ i, Integrable (f i)) :
    ‖∫ x, ∑ i, f i x‖ₑ ≤ ∑ i, ‖∫ x, f i x‖ₑ := by
  rw [integral_finsetSum _ (fun i _ => hf i)]
  exact eNorm_sum_le _ _

lemma Cut.paired_integrable {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) (c u v : Cut m) :
    Integrable (fun x => c x * (u x * v.A a x + v x * u.A a x)) :=
  c.integrable_pair ((u.smooth.continuous.mul (Cut.continuous_A ha hh v)).add
    (v.smooth.continuous.mul (Cut.continuous_A ha hh u)))

/-- Pair the two slots using symmetry of the coefficient under the exchange of
the full derivative and field indices. -/
lemma Cut.paired_sum {ι : Type*} [Fintype ι] (a : E → ℝ)
    (c : ι → ι → Cut m) (hc : ∀ i j x, c i j x = c j i x) (X : ι → Cut m) (x : E) :
    2 * (∑ i, ∑ j, X i x * ((X j).A a x * c i j x)) =
      ∑ i, ∑ j, c i j x * (X i x * (X j).A a x + X j x * (X i).A a x) := by
  simp only [two_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
    ring

theorem Cut.system_bound [NeZero m] {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    (ho : ∀ ξ, a (-ξ) = -a ξ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ι : Type} [Fintype ι] (c : ι → ι → Cut m),
      (∀ i j x, c i j x = c j i x) → ∀ X : ι → Cut m,
      ‖∫ x, 2 * (∑ i, ∑ j, X i x * ((X j).A a x * c i j x))‖ₑ ≤
        ∑ i, ∑ j, C * grad 3 (c i j).sch * sn 3 (X i).sch * sn 3 (X j).sch := by
  obtain ⟨C, hC, h⟩ := Cut.paired_bound ha hh ho
  refine ⟨C, hC, fun {ι} _ c hc X => ?_⟩
  simp_rw [Cut.paired_sum a c hc X]
  let f := fun i j x => c i j x * (X i x * (X j).A a x + X j x * (X i).A a x)
  have hi : ∀ i j, Integrable (f i j) := fun i j => Cut.paired_integrable ha hh _ _ _
  refine (eNorm_integral_sum_le (fun i x => ∑ j, f i j x)
    (fun i => integrable_finsetSum _ (fun j _ => hi i j))).trans ?_
  refine Finset.sum_le_sum fun i _ => (eNorm_integral_sum_le (f i) (hi i)).trans ?_
  exact Finset.sum_le_sum fun j _ => h _ _ _

end VacuumTransport.Microlocal.VacuumSequence
