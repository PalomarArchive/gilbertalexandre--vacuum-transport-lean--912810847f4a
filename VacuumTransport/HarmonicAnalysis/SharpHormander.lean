module

public import VacuumTransport.HarmonicAnalysis.SharpModulation

/-!
# Scale-invariant Hörmander estimates and summation over dyadic levels
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {N : ℕ} {R B : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℂ}

def far (u : E) : Set E := {x | 2 * ‖u‖ ≤ ‖x‖}

lemma measurable_far (u : E) : MeasurableSet (far u) :=
  measurableSet_le measurable_const measurable_norm

def variation (K : E → ℂ) (u : E) := ∫⁻ x in far u, ‖K (x-u) - K x‖ₑ

lemma far_translate {K : E → ℂ} (u : E) :
    (∫⁻ x in far u, ‖K (x-u)‖ₑ) ≤ ∫⁻ x in {x | ‖u‖ ≤ ‖x‖}, ‖K x‖ₑ := by
  rw [← lintegral_indicator (measurable_far u),
    ← lintegral_indicator (measurableSet_le measurable_const measurable_norm),
    ← lintegral_sub_right_eq_self
      ({x : E | ‖u‖ ≤ ‖x‖}.indicator fun y => ‖K y‖ₑ) u]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ far u
  · have hz : ‖u‖ ≤ ‖x-u‖ := by
      change 2 * ‖u‖ ≤ ‖x‖ at hx
      linarith [norm_sub_norm_le x u]
    rw [indicator_of_mem hx, indicator_of_mem (show x-u ∈ {y | ‖u‖ ≤ ‖y‖} from hz)]
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- A scalar majorant summable on the logarithmic scale. -/
def cost (r : ℝ) := if r ≤ 1 then r else (Real.sqrt r)⁻¹

lemma cost_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cost r := by
  unfold cost
  split_ifs <;> positivity

def variationConst (m N : ℕ) (R : ℝ) :=
  max (translationConst m N R) (2 * 2 ^ N * kernelConst m N R)

lemma variationConst_nonneg (m N : ℕ) (R : ℝ) : 0 ≤ variationConst m N R :=
  (translationConst_nonneg _ _ _).trans (le_max_left _ _)

theorem Profile.variation_bound (hf : Profile f N R B) (hm : 1 ≤ m) (hN : m < 2 * N)
    (u : E) :
    variation (𝓕⁻ f) u ≤ ENNReal.ofReal (variationConst m N R * B * cost ‖u‖) := by
  have hB := hf.nonneg
  rw [variation, cost]
  split_ifs with hu
  · refine (setLIntegral_le_lintegral (far u) _).trans
      ((hf.kernel_translation hm hN hu).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
    exact le_max_left _ _
  · have h₁ := hf.kernel_tail hm hN (le_of_not_ge hu)
    have h₂ : (∫⁻ x in far u, ‖𝓕⁻ f x‖ₑ) ≤ ∫⁻ x in {x | ‖u‖ ≤ ‖x‖}, ‖𝓕⁻ f x‖ₑ := by
      apply lintegral_mono_set
      intro x hx
      change 2 * ‖u‖ ≤ ‖x‖ at hx
      exact (by linarith [norm_nonneg u] : ‖u‖ ≤ ‖x‖)
    have hK := (inverse_continuous hf.integrable).measurable
    refine (lintegral_mono fun x => eNorm_sub_le).trans ?_
    rw [lintegral_add_right _ hK.eNorm]
    refine (add_le_add ((far_translate u).trans h₁) (h₂.trans h₁)).trans ?_
    have hk := kernelConst_nonneg m N R
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ = 2 * 2 ^ N * kernelConst m N R * B * (Real.sqrt ‖u‖)⁻¹ := by ring
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _

def dilation (r : ℝ) (K : E → ℂ) (x : E) := (r ^ m) • K (r • x)

lemma variation_dilation {r : ℝ} (hr : 0 < r) (K : E → ℂ) (u : E) :
    variation (dilation r K) u = variation K (r • u) := by
  let F := (far (r • u)).indicator (fun x => ‖K (x-r • u) - K x‖ₑ)
  have he : (far u).indicator (fun x => ‖dilation r K (x-u) - dilation r K x‖ₑ) =
      fun x => ENNReal.ofReal (r ^ m) * F (r • x) := by
    funext x
    have hfar : r • x ∈ far (r • u) ↔ x ∈ far u := by
      change 2 * ‖r • u‖ ≤ ‖r • x‖ ↔ 2 * ‖u‖ ≤ ‖x‖
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_left_comm,
        mul_le_mul_iff_right₀ hr]
    by_cases hx : x ∈ far u
    · rw [indicator_of_mem hx, show F (r • x) = _ from indicator_of_mem (hfar.mpr hx) _,
        dilation, dilation, smul_sub, ← smul_sub, eNorm_smul, ← ofReal_norm,
        Real.norm_of_nonneg (by positivity)]
    · rw [indicator_of_notMem hx, show F (r • x) = 0 from
        indicator_of_notMem (mt hfar.mp hx) _, mul_zero]
  rw [variation, ← lintegral_indicator (measurable_far _), he,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_smul_euclidean hr.ne' F,
    abs_of_pos hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul,
    variation, ← lintegral_indicator (measurable_far _)]

def geometric (j : ℤ) := (Real.sqrt 2)⁻¹ ^ j.natAbs

lemma summable_geometric : Summable geometric := by
  have hs : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h := summable_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)
    (inv_lt_one_of_one_lt₀ hs)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [geometric, Int.natAbs_neg, Int.natAbs_natCast] using h

def dyadicConst := 2 * ∑' j : ℤ, geometric j

lemma dyadicConst_nonneg : 0 ≤ dyadicConst :=
  mul_nonneg two_pos.le (tsum_nonneg fun j => by unfold geometric; positivity)

lemma cost_le_geometric {r : ℝ} {k : ℤ}
    (h : r ∈ Ico ((2 : ℝ) ^ k) (2 ^ (k+1))) :
    cost r ≤ 2 * geometric k := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hn : (2 : ℝ) ^ n ≤ r := by simpa using h.1
    have hr : 1 ≤ r := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hn
    have hc : cost r = (Real.sqrt r)⁻¹ := by
      unfold cost
      split_ifs with hr'
      · rw [hr'.antisymm hr]
        norm_num
      · rfl
    rw [hc, geometric, Int.natAbs_natCast, inv_pow]
    refine (inv_anti₀ (by positivity) (show Real.sqrt 2 ^ n ≤ Real.sqrt r from ?_)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, Nat.mul_comm,
      pow_mul, Real.sq_sqrt (by positivity)]
    exact hn
  · have h2 : 2 ^ (k+1) ≤ (1 : ℝ) := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    rw [cost, ite_eq_left (h.2.le.trans h2)]
    refine h.2.le.trans ?_
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    have he : k = -(k.natAbs : ℤ) := by omega
    rw [geometric, inv_pow]
    conv_lhs => rw [he, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_le_iff]; norm_num) _)

lemma sum_cost_le (F : Finset ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ j ∈ F, cost ((2 : ℝ) ^ j * r) ≤ dyadicConst := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa [cost] using dyadicConst_nonneg
  obtain ⟨n,hn⟩ := exists_mem_Ico_zpow hr one_lt_two
  have hinj : Set.InjOn (fun j => j + n) (F : Set ℤ) :=
    fun _ _ _ _ h => add_right_cancel h
  refine (Finset.sum_le_sum (g := fun j => 2 * geometric (j+n)) (fun j _ =>
    cost_le_geometric ?_)).trans ?_
  · rw [Set.mem_Ico, add_assoc, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨mul_le_mul_of_nonneg_left hn.1 (by positivity),
      mul_lt_mul_of_pos_left hn.2 (by positivity)⟩
  · rw [← Finset.mul_sum, ← Finset.sum_image hinj, dyadicConst]
    exact mul_le_mul_of_nonneg_left (summable_geometric.sum_le_tsum _
      (fun _ _ => by unfold geometric; positivity)) two_pos.le

lemma variation_sum (F : Finset ℤ) (K : ℤ → E → ℂ) (hK : ∀ j, Continuous (K j))
    (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) (u : E) :
    variation (fun x => ∑ j ∈ F, c j * K j x) u ≤ ∑ j ∈ F, variation (K j) u := by
  have hm (j : ℤ) : Measurable fun x => ‖K j (x-u) - K j x‖ₑ :=
    (((hK j).comp (continuous_id.sub continuous_const)).sub (hK j)).measurable.eNorm
  unfold variation
  rw [← lintegral_finsetSum F (f := fun j x => ‖K j (x-u) - K j x‖ₑ) (fun j _ => hm j)]
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, eNorm_mul]
  exact mul_le_of_le_one_left' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hc j))

def kernel (p : ℤ → E → ℂ) (F : Finset ℤ) (c : ℤ → ℂ) (x : E) :=
  ∑ j ∈ F, c j * dilation ((2 : ℝ) ^ j) (𝓕⁻ (p j)) x

def hormanderConst (m N : ℕ) (R : ℝ) := variationConst m N R * dyadicConst

lemma hormanderConst_nonneg (m N : ℕ) (R : ℝ) : 0 ≤ hormanderConst m N R :=
  mul_nonneg (variationConst_nonneg m N R) dyadicConst_nonneg

/-- Arbitrary uniformly controlled dyadic profiles give the same integral
Hörmander constant for every signed partial sum. -/
theorem hormander (hm : 1 ≤ m) (hN : m < 2 * N)
    {p : ℤ → E → ℂ} (hp : ∀ j, Profile (p j) N R B)
    (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) :
    HormanderCondition (kernel p F c) (ENNReal.ofReal (hormanderConst m N R * B)) := by
  intro u
  have hb := (hp 0).nonneg
  have hv := variationConst_nonneg m N R
  have hk (j : ℤ) : Continuous (dilation ((2 : ℝ) ^ j) (𝓕⁻ (p j))) := by
    have h := inverse_continuous (hp j).integrable
    unfold dilation
    fun_prop
  refine (variation_sum F _ hk c hc u).trans ?_
  refine (Finset.sum_le_sum (g := fun j => ENNReal.ofReal
    (variationConst m N R * B * cost ((2 : ℝ)^j * ‖u‖))) (fun j _ => ?_)).trans ?_
  · rw [variation_dilation (by positivity)]
    simpa only [norm_zpow_smul] using (hp j).variation_bound hm hN ((2 : ℝ) ^ j • u)
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (mul_nonneg hv hb)
        (cost_nonneg (by positivity))), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    rw [hormanderConst, mul_right_comm (variationConst m N R) dyadicConst]
    exact mul_le_mul_of_nonneg_left (sum_cost_le F (norm_nonneg _)) (mul_nonneg hv hb)

end VacuumTransport.Sharp
