module

public import VacuumTransport.HarmonicAnalysis.SharpMikhlin

/-!
# Translated square functions at finite differentiability
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.Sharp

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {L N : ℕ} {B q : ℝ}

def squareConst (q : ℝ) := ENNReal.ofReal (2 ^ (q + 1) * khinLowConst q)

lemma khin_lower {n : ℕ} (hq : 0 < q) (z : Fin n → ℂ) :
    (∑ i, ‖z i‖ₑ ^ 2) ^ (q / 2) ≤ squareConst q *
      (((2 : ℝ≥0∞)^n)⁻¹ * ∑ ε : Fin n → Bool, ‖∑ i, (rad (ε i) : ℂ) * z i‖ₑ ^ q) := by
  rw [← ofReal_sqrt_sum_rpow _ z hq]
  refine (ENNReal.ofReal_le_ofReal (khintchine_lower_complex z hq)).trans_eq ?_
  have hx : 0 ≤ 2 ^ (q + 1) * khinLowConst q :=
    mul_nonneg (by positivity) khinLowConst_nonneg
  rw [radAvg, ENNReal.ofReal_mul hx, ENNReal.ofReal_mul (show 0 ≤ ((2 : ℝ)^n)⁻¹ by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), squareConst]
  congr 2
  exact Finset.sum_congr rfl fun ε _ => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

lemma khin_integral {n : ℕ} (hq : 0 < q) (F : Fin n → E → ℂ)
    (hm : ∀ i, AEStronglyMeasurable (F i) volume) {C : ℝ≥0∞}
    (hs : ∀ ε : Fin n → Bool, (∫⁻ x, ‖∑ i, (rad (ε i) : ℂ) * F i x‖ₑ ^ q) ≤ C) :
    (∫⁻ x, (∑ i, ‖F i x‖ₑ ^ 2) ^ (q / 2)) ≤ squareConst q * C := by
  have h₀ : ((2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h₁ : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hm' (ε : Fin n → Bool) : AEStronglyMeasurable
      (fun x => ∑ i, (rad (ε i) : ℂ) * F i x) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hm i).const_mul _
  refine (lintegral_mono fun x => khin_lower hq (fun i => F i x)).trans ?_
  rw [lintegral_const_mul' _ _ (show squareConst q ≠ ⊤ from ENNReal.ofReal_ne_top),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h₀),
    lintegral_finsetSum' _ (fun ε _ => (hm' ε).eNorm.pow_const q)]
  refine mul_le_mul_right ?_ _
  refine (mul_le_mul_right (Finset.sum_le_sum (fun ε _ => hs ε)) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show (Fintype.card (Fin n → Bool) : ℝ≥0∞) = 2 ^ n by simp,
    ← mul_assoc, ENNReal.inv_mul_cancel h₀ h₁, one_mul]

lemma finite_square (hq : 0 < q) (f : ℤ → E → ℂ)
    (hm : ∀ j, AEStronglyMeasurable (f j) volume) {C : ℝ≥0∞} (F : Finset ℤ)
    (hs : ∀ c : ℤ → ℂ, (∀ j, ‖c j‖ ≤ 1) →
      (∫⁻ x, ‖∑ j ∈ F, c j * f j x‖ₑ ^ q) ≤ C) :
    (∫⁻ x, (∑ j ∈ F, ‖f j x‖ₑ ^ 2) ^ (q / 2)) ≤ squareConst q * C := by
  let e := F.equivFin
  have hr {D : Type} [AddCommMonoid D] (g : ℤ → D) :
      ∑ i, g (e.symm i : ℤ) = ∑ j ∈ F, g j :=
    (Equiv.sum_comp e.symm (fun j : F => g j)).trans (Finset.sum_coe_sort F g)
  have h := khin_integral hq (fun i => f (e.symm i)) (fun i => hm _) (C := C)
  have he (x : E) : ∑ j ∈ F, ‖f j x‖ₑ ^ 2 = ∑ i, ‖f (e.symm i) x‖ₑ ^ 2 :=
    (hr fun j => ‖f j x‖ₑ ^ 2).symm
  simp_rw [he]
  apply h
  intro ε
  let c := fun j : ℤ => if h : j ∈ F then (rad (ε (e ⟨j,h⟩)) : ℂ) else 0
  have hc (j : ℤ) : ‖c j‖ ≤ 1 := by
    unfold c
    split
    · exact rad_norm_le_one _
    · simp
  refine le_trans (b := ∫⁻ x, ‖∑ j ∈ F, c j * f j x‖ₑ ^ q) ?_ (hs c hc)
  refine lintegral_mono fun x => ?_
  rw [← hr (fun j => c j * f j x)]
  simp [c]

lemma countable_square (hq : 0 < q) (f : ℤ → E → ℂ)
    (hm : ∀ j, AEStronglyMeasurable (f j) volume) {C : ℝ≥0∞}
    (hs : ∀ (F : Finset ℤ) (c : ℤ → ℂ), (∀ j, ‖c j‖ ≤ 1) →
      (∫⁻ x, ‖∑ j ∈ F, c j * f j x‖ₑ ^ q) ≤ C) :
    (∫⁻ x, (∑' j, ‖f j x‖ₑ ^ 2) ^ (q / 2)) ≤ squareConst q * C := by
  let G := fun (J : ℕ) (x : E) =>
    (∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖f j x‖ₑ ^ 2) ^ (q / 2)
  have hpt (x : E) : (∑' j, ‖f j x‖ₑ ^ 2) ^ (q / 2) = liminf (fun J => G J x) atTop := by
    have ht : Tendsto (fun J => G J x) atTop (𝓝 ((∑' j, ‖f j x‖ₑ ^ 2) ^ (q / 2))) :=
      ((ENNReal.continuous_rpow_const (y := q / 2)).tendsto _).comp
        (tendsto_sum_Icc_tsum fun j => ‖f j x‖ₑ ^ 2)
    exact ht.liminf_eq.symm
  have hGm (J : ℕ) : AEMeasurable (G J) volume :=
    (Finset.aemeasurable_fun_sum _ fun j _ => (hm j).eNorm.pow_const 2).pow_const _
  simp_rw [hpt]
  exact (lintegral_liminf_le' hGm).trans (liminf_le_of_frequently_le' (Frequently.of_forall
    fun J => finite_square hq f hm (Finset.Icc (-(J : ℤ)) J) (hs _)))

variable {p : ℤ → EuclideanSpace ℝ (Fin m) → ℂ}

/-- All nonzero frequency pieces live in translates of a fixed dyadic annulus. -/
def Annulus (f : E → ℂ) (L : ℕ) : Prop :=
  ∀ ξ, f ξ ≠ 0 → (2 : ℝ) ^ (-(L : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ L

lemma Annulus.indices {f : E → ℂ} (h : Annulus f L) {n j : ℤ} {ξ : E}
    (hx : ‖ξ‖ ∈ Ico ((2 : ℝ) ^ n) (2 ^ (n+1))) (hf : f ((2 : ℝ) ^ (-j) • ξ) ≠ 0) :
    j ∈ Finset.Icc (n - L) (n + L) := by
  obtain ⟨ha,hb⟩ := h _ hf
  rw [norm_zpow_smul] at ha hb
  have ha' := ha.trans_lt (mul_lt_mul_of_pos_left hx.2 (by positivity))
  have hb' := (mul_le_mul_of_nonneg_left hx.1 (by positivity)).trans hb
  rw [← zpow_add₀ two_ne_zero, zpow_lt_zpow_iff_right₀ one_lt_two] at ha'
  rw [← zpow_add₀ two_ne_zero, ← zpow_natCast, zpow_le_zpow_iff_right₀ one_lt_two] at hb'
  rw [Finset.mem_Icc]
  omega

lemma multiplier_norm (hp : ∀ j, Profile (p j) N (2 ^ L) B)
    (ha : ∀ j, Annulus (p j) L) (F : Finset ℤ) (c : ℤ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    (ξ : E) : ‖multiplier p F c ξ‖ ≤ B * (2 * L + 1) := by
  have hB := (hp 0).nonneg
  by_cases hξ : ξ = 0
  · have hz (j : ℤ) : p j 0 = 0 := by
      by_contra h
      have := (ha j 0 h).1
      rw [norm_zero] at this
      exact (not_le.mpr (by positivity)) this
    simp only [multiplier, hξ, smul_zero, hz, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  obtain ⟨n,hn⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hξ) one_lt_two
  let S := F ∩ Finset.Icc (n - L) (n + L)
  have hcard : S.card ≤ 2 * L + 1 := by
    refine (Finset.card_le_card (Finset.inter_subset_right (s₁ := F)
      (s₂ := Finset.Icc (n - L) (n + L)))).trans ?_
    rw [Int.card_Icc]
    omega
  unfold multiplier
  rw [← Finset.sum_subset (show S ⊆ F from Finset.inter_subset_left) (by
    intro j hj he
    have hz : p j ((2 : ℝ) ^ (-j) • ξ) = 0 := by
      by_contra h
      exact he (Finset.mem_inter.mpr ⟨hj, (ha j).indices hn h⟩)
    rw [hz, mul_zero])]
  refine (norm_sum_le _ _).trans ?_
  have hpt (j : ℤ) : ‖c j * p j ((2 : ℝ) ^ (-j) • ξ)‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans ((hp j).norm_le _)
  refine (Finset.sum_le_sum (fun j _ => hpt j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hB

def piece (f : E → ℂ) (j : ℤ) := dilation ((2 : ℝ)^j) (𝓕⁻ f)

lemma Profile.piece_integrable {f : E → ℂ} {R : ℝ} (hf : Profile f N R B)
    (hm : 1 ≤ m) (hN : m < 2 * N) (j : ℤ) :
    Integrable (piece f j) :=
  ((hf.kernel_integrable hm hN).comp_smul (zpow_ne_zero j two_ne_zero)).smul
    (((2 : ℝ) ^ j) ^ m)

lemma kconv_kernel (hm : 1 ≤ m) (hN : m < 2 * N) {R : ℝ} (hp : ∀ j, Profile (p j) N R B)
    (F : Finset ℤ) (c : ℤ → ℂ) (hq : 1 < q) {g : E → ℂ} (hg : MemLp g (ENNReal.ofReal q) volume) :
    kconv (kernel p F c) g =ᵐ[volume] fun x => ∑ j ∈ F, c j * kconv (piece (p j) j) g x := by
  have h : ∀ᵐ x, ∀ j, ConvolutionExistsAt g (piece (p j) j) x (ContinuousLinearMap.mul ℂ ℂ) volume :=
    ae_all_iff.mpr fun j => convGood_of_memLp ((hp j).piece_integrable hm hN j) hq.le hg
  filter_upwards [h] with x hx
  have hint (j : ℤ) (_ : j ∈ F) : Integrable (fun y => c j * (piece (p j) j (x - y) * g y)) :=
    ((hx j).congr (Eventually.of_forall fun y => by simp [mul_comm])).const_mul _
  rw [kconv_apply]
  simp only [kernel, Finset.sum_mul, mul_assoc]
  unfold piece at hint
  rw [integral_finsetSum F hint]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, kconv_apply, piece]

/-- Countably many independent annular symbols with a common order-`N` bound,
allowing all `1 < q < ∞` and all integers `N > m/2`. -/
theorem square_family (hm : 1 ≤ m) (hN : m < 2 * N) (hp : ∀ j, Profile (p j) N (2 ^ L) B)
    (ha : ∀ j, Annulus (p j) L) (hq : 1 < q) {g : E → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    (∫⁻ x, (∑' j, ‖kconv (piece (p j) j) g x‖ₑ ^ 2) ^ (q / 2)) ≤
      squareConst q * (ENNReal.ofReal ((operatorConst m N (2^L) (2*L+1) q * B)^q) *
        ∫⁻ x, ‖g x‖ₑ ^ q) := by
  have hq₀ := zero_lt_one.trans hq
  have hi j := (hp j).piece_integrable hm hN j
  refine countable_square hq₀ (fun j => kconv (piece (p j) j) g)
    (fun j => aestronglyMeasurable_kconv (hi j).1 hg.aestronglyMeasurable) ?_
  intro F c hc
  have hconv := kconv_kernel hm hN hp F c hq hg
  have he : (∫⁻ x, ‖∑ j ∈ F, c j * kconv (piece (p j) j) g x‖ₑ ^ q) =
      ∫⁻ x, ‖kconv (kernel p F c) g x‖ₑ ^ q := by
    exact lintegral_congr_ae (hconv.symm.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ₑ ^ q) hx)
  rw [he]
  exact lintegral_rpow_le_of_eLpNorm_le hq₀
    (mul_nonneg (operatorConst_pos _ _ _ _ _).le (hp 0).nonneg)
    (aestronglyMeasurable_kconv (kernel_integrable hm hN hp F c).1 hg.aestronglyMeasurable) hg.aestronglyMeasurable
    (kernel_Lp hm hN hp F c hc (by positivity) (multiplier_norm hp ha F c hc) hq hg)

end VacuumTransport.Sharp
