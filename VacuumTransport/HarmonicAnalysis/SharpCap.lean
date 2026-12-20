module

public import VacuumTransport.HarmonicAnalysis.SharpMikhlin
public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13

/-!
# Sharp derivative count in the cap gain

The cap and its vanishing factor are smooth, as in Lemma 18. Their
constants use only the first κ and κ+k derivatives respectively, where
κ is the least integer exceeding m/2. The proof uses the finite-order
Mikhlin theorem on the fixed rescaled cone.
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

/-- The chart profile with only the first κ derivatives charged. -/
structure SharpCap (ρ : E → ℂ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  support : Function.support ρ ⊆ closedBall 0 capR
  bound : ∀ i ≤ m / 2 + 1, ∀ z, ‖iteratedFDeriv ℝ i ρ z‖ ≤ B

lemma CapProfile.sharp {ρ : E → ℂ} {B : ℝ} (hρ : CapProfile ρ B) : SharpCap ρ B :=
  ⟨hρ.smooth, hρ.support, fun i hi z => hρ.bound i (by omega) z⟩

namespace SharpCap
variable {ρ : EuclideanSpace ℝ (Fin m) → ℂ} {B : ℝ}

lemma profile (hρ : SharpCap ρ B) : Sharp.Profile ρ (m / 2 + 1) capR B :=
  ⟨hρ.smooth.of_le (by simp), hρ.support, hρ.bound⟩

lemma nonneg (hρ : SharpCap ρ B) : 0 ≤ B := hρ.profile.nonneg

lemma norm_le {δ : ℝ} {ν : E} (hρ : SharpCap ρ B) (ξ : E) : ‖capSym δ ν ρ ξ‖ ≤ B := by
  rw [capSym]
  split
  · exact hρ.profile.norm_le _
  · rw [norm_zero]; exact hρ.nonneg

lemma comp_isometry (hρ : SharpCap ρ B) (R : E ≃ₗᵢ[ℝ] E) : SharpCap (ρ ∘ R) B where
  smooth := hρ.smooth.comp R.contDiff
  support u hu := by
    have := hρ.support (show R u ∈ Function.support ρ from hu)
    simpa [R.norm_map] using this
  bound k hk u := by
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]; exact hρ.bound k hk _

lemma symbol (hm : 1 ≤ m) (hρ : SharpCap ρ B) :
    Sharp.Symbol (capSym 1 (e0 hm) ρ) (m / 2 + 1) (capMikhlin hm * B) where
  nonneg := mul_nonneg (capMikhlin_pos hm).le hρ.nonneg
  smooth := (contDiffOn_capSym one_pos _ hρ.smooth hρ.support).of_le (by simp)
  bound k hk ξ hξ := by
    have hk' : k ≤ m + 2 := by omega
    have hsm := contDiffOn_capSym one_pos (e0 hm) hρ.smooth hρ.support
    have hhom : ∀ c : ℝ, 0 < c → ∀ η : E, η ≠ 0 →
        capSym 1 (e0 hm) ρ (c • η) = ((c ^ (0 : ℝ) : ℝ) : ℂ) * capSym 1 (e0 hm) ρ η :=
      fun c hc η _ => by rw [Real.rpow_zero, Complex.ofReal_one, one_mul, capSym_smul _ _ _ hc]
    rw [norm_iteratedFDeriv_homogeneous hsm hhom k hξ, Real.rpow_zero, one_mul]
    set η := ‖ξ‖⁻¹ • ξ with hηdef
    have hη : ‖η‖ = 1 := by
      rw [hηdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
    have hB := hρ.nonneg
    have hC := (capMikhlin_pos hm).le
    by_cases hfar : η ∈ capFar 1 (e0 hm)
    · have hev := capSym_eventuallyEq_zero one_pos (e0 hm) hρ.support hfar
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      by_cases hk0 : k = 0
      · subst hk0
        rw [norm_iteratedFDeriv_zero, norm_zero]
        positivity
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
        positivity
    · have hK := mem_capK_of_not_far hm hη hfar
      set S : Set E := {ξ | 0 < ⟪ξ, e0 hm⟫} with hS
      have hSo : IsOpen S := isOpen_capPos _
      have hηS : η ∈ S := capK_subset hm hK
      have heq : EqOn (capSym 1 (e0 hm) ρ) (ρ ∘ capChart (e0 hm)) S := fun y hy => by
        simp only [capSym, show 0 < ⟪y, e0 hm⟫ from hy, ↓reduceIte, inv_one, one_smul,
          Function.comp_apply]
      rw [← iteratedFDerivWithin_of_isOpen k hSo hηS, iteratedFDerivWithin_congr heq hηS]
      have hfdb := norm_iteratedFDerivWithin_comp_le (g := ρ) (f := capChart (e0 hm)) (n := k)
        (s := S) (t := univ) (x := η) (N := ∞) hρ.smooth.contDiffOn (contDiffOn_capChart _)
        (by exact_mod_cast le_top) uniqueDiffOn_univ hSo.uniqueDiffOn (mapsTo_univ _ _) hηS
        (C := B) (D := capD hm)
        (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hρ.bound i (hi.trans hk) _)
        (fun i hi1 hi2 => (exists_capChart_bound hm).choose_spec.2 i hi1 (hi2.trans hk') η hK)
      refine hfdb.trans ?_
      have hD1 := one_le_capD (m := m) hm
      unfold capMikhlin
      have hf : (k.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hk'
      have hp : capD hm ^ k ≤ capD hm ^ (m + 2) := pow_le_pow_right₀ hD1 hk'
      calc (k.factorial : ℝ) * B * capD hm ^ k
          ≤ ((m + 2).factorial : ℝ) * B * capD hm ^ (m + 2) := by gcongr
        _ = ((m + 2).factorial : ℝ) * capD hm ^ (m + 2) * B := by ring

def constant (hm : 1 ≤ m) (p : ℝ) :=
  Sharp.mikhlinConst m (m / 2 + 1) p * capMikhlin hm

lemma constant_pos (hm : 1 ≤ m) (p : ℝ) : 0 < constant (m := m) hm p :=
  mul_pos (Sharp.mikhlinConst_pos _ _ _) (capMikhlin_pos hm)

/-- Lemma 18 at the finite Mikhlin threshold. -/
theorem multiplier (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {ν : E} (hν : ‖ν‖ = 1)
    (hρ : SharpCap ρ B) {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (capSym δ ν ρ) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (constant hm p * B) * eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  obtain ⟨R, hR⟩ := exists_isometry_e0 hm ν hν
  have hr := hρ.comp_isometry R
  have hb := Sharp.mikhlin_Lp hm (by omega : m < 2 * (m / 2 + 1)) (hr.symbol hm) hp
  have h := symbolOp_transfer_cap hδ R (measurable_capSym 1 _ hr.smooth.continuous)
    hr.norm_le hb f
  rw [show (fun ξ => capSym 1 (e0 hm) (ρ ∘ R) ((aniso hδ.ne').symm (R.symm ξ)))
    = capSym δ ν ρ from funext fun ξ => (capSym_eq_rescaled hm hδ ν ρ R hR ξ).symm] at h
  rwa [constant, mul_assoc]


/-- Taylor's theorem at the chart zero supplies the gain for each scaled
derivative used by the multiplier theorem. -/
lemma scaled_gain {δ M : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) {G : E → ℂ}
    (hG : ContDiff ℝ ∞ G) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {θ : E} (hθ : ‖θ‖ ≤ capR * δ) (hvan : ∀ j < k, iteratedFDeriv ℝ j G θ = 0)
    (hM : ∀ j ≤ m / 2 + 1 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M)
    (i : ℕ) (hi : i ≤ m / 2 + 1) (z : E) (hz : z ∈ closedBall 0 capR) :
    ‖iteratedFDeriv ℝ i (fun u : E => G (δ • u)) z‖ ≤ (2 * capR) ^ 2 * M * δ ^ k := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  have hR : 1 ≤ 2 * capR := by norm_num [capR]
  refine (norm_iteratedFDeriv_comp_smul_le' hG hδ.le i z).trans ?_
  rcases le_or_gt k i with h | h
  · refine (mul_le_mul (pow_le_pow_of_le_one hδ.le hd h)
      (hM i (by omega) _) (norm_nonneg _) (pow_nonneg hδ.le _)).trans ?_
    rw [mul_comm (δ ^ k)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM₀ (one_le_pow₀ hR)) (by positivity)
  · have hdist : ‖δ • z - θ‖ ≤ 2 * capR * δ := by
      rw [mem_closedBall_zero_iff] at hz
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      linarith [mul_le_mul_of_nonneg_left hz hδ.le]
    have hb := norm_iteratedFDeriv_le_of_vanishing hG hk hvan
      (fun j hj x => hM j (by omega) x) h (δ • z)
    calc
      _ ≤ δ ^ i * (M * (2 * capR * δ) ^ (k - i)) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hdist _) hM₀)) (pow_nonneg hδ.le _)
      _ = (2 * capR) ^ (k-i) * M * (δ ^ i * δ ^ (k-i)) := by rw [mul_pow]; ring
      _ = (2 * capR) ^ (k-i) * M * δ ^ k := by rw [← pow_add, Nat.add_sub_cancel' h.le]
      _ ≤ _ := by gcongr; omega

theorem vanishing (hρ : SharpCap ρ B)
    {δ M : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) {G : E → ℂ}
    (hG : ContDiff ℝ ∞ G) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {θ : E} (hθ : ‖θ‖ ≤ capR * δ) (hvan : ∀ j < k, iteratedFDeriv ℝ j G θ = 0)
    (hM : ∀ j ≤ m / 2 + 1 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M) :
    SharpCap (fun u => ρ u * G (δ • u)) (δ ^ k * (vanConst m * M * B)) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  have hB := hρ.nonneg
  have hg : ContDiff ℝ ∞ (fun u => G (δ • u)) := hG.comp (contDiff_const_smul δ)
  have hf := hρ.profile.product (hg.of_le (by simp))
    (by positivity : 0 ≤ (2 * capR) ^ 2 * M * δ ^ k) (scaled_gain hδ hd hG hk hθ hvan hM)
  refine ⟨hρ.smooth.mul hg, hf.supp, fun i hi z => (hf.bound i hi z).trans ?_⟩
  rw [vanConst, show δ ^ k * (2 ^ (m + 2) * (2 * capR) ^ 2 * M * B)
    = 2 ^ (m + 2) * B * ((2 * capR) ^ 2 * M * δ ^ k) by ring]
  gcongr <;> first | exact one_le_two | omega

lemma capSym_product {δ : ℝ} (hδ : 0 < δ) (ν : E) (ρ G : E → ℂ) :
    (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ) =
      capSym δ ν (fun u => ρ u * G (δ • u)) := by
  funext ξ
  simp only [capSym]
  split
  · rw [smul_inv_smul₀ hδ.ne', mul_comm]
  · rw [mul_zero]

/-- Vanishing-factor multiplier with quantitative dependence on κ+k
derivatives of the chart function for every 1 < p < ∞. -/
theorem vanishing_multiplier (hm : 1 ≤ m) {δ M : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 1) {ν : E} (hν : ‖ν‖ = 1) (hρ : SharpCap ρ B)
    {G : E → ℂ} (hG : ContDiff ℝ ∞ G) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {θ : E} (hθ : ‖θ‖ ≤ capR * δ) (hvan : ∀ j < k, iteratedFDeriv ℝ j G θ = 0)
    (hM : ∀ j ≤ m / 2 + 1 + k, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ M)
    {p : ℝ} (hp : 1 < p) (f : 𝓢(E, ℂ)) :
    eLpNorm (symbolOp (fun ξ => G (capChart ν ξ) * capSym δ ν ρ ξ) f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (constant hm p * (δ ^ k * (vanConst m * M * B))) *
        eLpNorm (⇑f) (ENNReal.ofReal p) volume := by
  rw [capSym_product hδ]
  exact multiplier hm hδ hν (hρ.vanishing hδ hd hG hk hθ hvan hM) hp f

end SharpCap


end VacuumTransport
end
