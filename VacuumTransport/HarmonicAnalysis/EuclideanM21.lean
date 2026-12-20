module

public import VacuumTransport.SeparatedSubprincipal

/-!
# The standalone subprincipal expansion with Euclidean radii

For (M21) the radii and angular derivatives live on the Euclidean
frequency space while the matrix symbol sees coordinate covectors.
The proof allows any bounded linear passage between these spaces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

variable [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (b : LorentzMetric m) (J : E →L[ℝ] Cov m)

theorem linear_M21_symmetrization {r₁ : E → ℝ} (hodd : ∀ x, r₁ (-x) = -r₁ x) (ν l : E)
    (U₂ U₃ : Mat m) :
    (1 / 2) * (r₁ (-(ν + l)) * Pform_g b (J ν) U₃ U₂ + r₁ ν * Pform_g b (J (-(ν + l))) U₂ U₃)
      = (1 / 2) * (Pform_g b (J (ν + l)) U₂ U₃ * r₁ ν - Pform_g b (J ν) U₂ U₃ * r₁ (ν + l)) := by
  rw [hodd, map_neg, Pform_g_neg, Pform_g, PformI_symm b.jb (J ν) b.inv_symM U₃ U₂, ← Pform_g]
  ring

theorem linear_M21_zeroth_order_cancel (r₁ : E → ℝ) (ν l : E) (U₂ U₃ : Mat m) :
    (1 / 2) * (Pform_g b (J (ν + l)) U₂ U₃ * r₁ ν - Pform_g b (J ν) U₂ U₃ * r₁ (ν + l))
      = (1 / 2) * ((dP_g b (J ν) (J l) U₂ U₃ + Pform_g b (J l) U₂ U₃) * r₁ ν
        - Pform_g b (J ν) U₂ U₃ * (r₁ (ν + l) - r₁ ν)) := by
  rw [map_add,Pform_g_add]; ring

variable [FiniteDimensional ℝ E]

theorem linear_M21_expansion {r₁ : E → ℝ} (hC2 : ContDiffOn ℝ 2 r₁ {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : E), 0 < t → r₁ (t • x) = t * r₁ x)
    (U₂ U₃ : Mat m) :
    ∃ C, 0 ≤ C ∧ ∀ l ν : E, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
      |(1 / 2) * (Pform_g b (J (ν + l)) U₂ U₃ * r₁ ν - Pform_g b (J ν) U₂ U₃ * r₁ (ν + l))
          / (‖l‖ * ‖ν‖ * ‖ν + l‖)
        - (1 / 2) * (dP_g b (J (‖ν‖⁻¹ • ν)) (J (‖l‖⁻¹ • l)) U₂ U₃ * r₁ (‖ν‖⁻¹ • ν)
          - Pform_g b (J (‖ν‖⁻¹ • ν)) U₂ U₃ * fderiv ℝ r₁ (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l))|
        ≤ C * (‖l‖ / ‖ν‖) := by
  obtain ⟨M, hM0, hM⟩ := taylor_two_unit hC2
  obtain ⟨A, hA, hAb⟩ := unit_sphere_bounds hC2
  have hf := isBilin_dP_g b U₂ U₃
  obtain ⟨c, hc, hbc⟩ := hf.bound
  set C := c * ‖J‖ * ‖J‖
  have hc' (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      |dP_g b (J x) (J y) U₂ U₃| ≤ C := by
    refine le_trans (hbc (J x) (J y)) ?_
    have hx' : ‖J x‖ ≤ ‖J‖ := by simpa only [hx,mul_one] using J.le_opNorm x
    have hy' : ‖J y‖ ≤ ‖J‖ := by simpa only [hy,mul_one] using J.le_opNorm y
    unfold C
    gcongr
  set B := max A C
  refine ⟨3 * B ^ 2 + B * M, by positivity, fun l ν hl hν hlν => ?_⟩
  set a := ‖l‖
  set N := ‖ν‖
  have ha : 0 < a := norm_pos_iff.mpr hl
  have hN : 0 < N := norm_pos_iff.mpr hν
  set e := a⁻¹ • l
  set n := N⁻¹ • ν
  set v := N⁻¹ • l
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm hl
  have hn1 : ‖n‖ = 1 := norm_smul_inv_norm hν
  have hv : ‖v‖ = a / N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), inv_mul_eq_div]
  have hv2 : ‖v‖ ≤ 1 / 2 := by rw [hv, div_le_iff₀ hN]; linarith
  have hl_eq : l = a • e := (smul_inv_smul₀ ha.ne' l).symm
  have hν_eq : ν = N • n := (smul_inv_smul₀ hN.ne' ν).symm
  have hsum_eq : ν + l = N • (n + v) := by
    simp only [smul_add, n, v, smul_inv_smul₀ hN.ne']
  have hve : v = (a / N) • e := by
    simp only [v, e, smul_smul]; congr 1; field_simp
  -- homogeneity
  have hdP : dP_g b (J ν) (J l) U₂ U₃ = N * a * dP_g b (J n) (J e) U₂ U₃ := by
    rw [hν_eq, hl_eq, J.map_smul N n, J.map_smul a e]
    exact hf.smul_smul N a (J n) (J e)
  have hPl : Pform_g b (J l) U₂ U₃ = a ^ 2 * Pform_g b (J e) U₂ U₃ := by
    rw [hl_eq, map_smul, Pform_g_smul]
  have hPν : Pform_g b (J ν) U₂ U₃ = N ^ 2 * Pform_g b (J n) U₂ U₃ := by
    rw [hν_eq, map_smul, Pform_g_smul]
  have hrν : r₁ ν = N * r₁ n := by rw [hν_eq, hhom N n hN]
  have hDv : fderiv ℝ r₁ n v = a / N * fderiv ℝ r₁ n e := by
    rw [hve, map_smul, smul_eq_mul]
  have hrsum : r₁ (ν + l) - r₁ ν = N * (a / N * fderiv ℝ r₁ n e
      + (r₁ (n + v) - r₁ n - fderiv ℝ r₁ n v)) := by
    rw [hsum_eq, hhom N _ hN, hrν, ← hDv]; ring
  -- bounds on unit vectors
  have hB_A : A ≤ B := le_max_left _ _
  have hB_c : C ≤ B := le_max_right _ _
  have hBnn : 0 ≤ B := le_trans hA hB_A
  have hdPb : |dP_g b (J n) (J e) U₂ U₃| ≤ B := by
    exact (hc' n e hn1 he1).trans hB_c
  have hPunit : ∀ x : E, ‖x‖ = 1 → |Pform_g b (J x) U₂ U₃| ≤ B := fun x hx => by
    rw [Pform_g_eq_half_dP, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := (hc' x x hx hx).trans hB_c
    linarith
  obtain ⟨hrb, hDrb⟩ := hAb n e hn1 he1
  have hrnb : |r₁ n| ≤ B := (hAb n n hn1 hn1).1.trans hB_A
  have hdiff : |N - ‖ν + l‖| ≤ a := by
    have := abs_norm_sub_norm_le ν (ν + l)
    rwa [show ν - (ν + l) = -l by abel, norm_neg] at this
  have hs : N / 2 ≤ ‖ν + l‖ := by have := (abs_le.mp hdiff).2; linarith
  have hT : |r₁ (n + v) - r₁ n - fderiv ℝ r₁ n v| ≤ M * (a / N) ^ 2 := by
    have := hM n v hn1 hv2; rwa [hv] at this
  rw [linear_M21_zeroth_order_cancel, hrsum, hdP, hPl, hPν, hrν]
  exact m21_scalar hN ha hs hdiff hBnn hM0 hdPb (hPunit e he1) (hPunit n hn1) hrnb
    (hDrb.trans hB_A) hT

local notation "Eu" => EuclideanSpace ℝ (Fin m)

/-- Symmetrization of the actual Euclidean plane-wave coefficient. -/
theorem Euclidean_M21_symmetrization {r₁ : Eu → ℝ} (hodd : ∀ x, r₁ (-x) = -r₁ x) (ν l : Eu)
    (U₂ U₃ : Mat m) :
    (1 / 2) * (r₁ (-(ν + l)) * Pform_g b ν U₃ U₂ + r₁ ν * Pform_g b (-(ν + l)) U₂ U₃)
      = (1 / 2) * (Pform_g b (ν + l) U₂ U₃ * r₁ ν - Pform_g b ν U₂ U₃ * r₁ (ν + l)) := by
  exact linear_M21_symmetrization b (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    hodd ν l U₂ U₃

/-- Uniform Euclidean high-low expansion with the sharp first-order gain. -/
theorem Euclidean_M21_expansion {r₁ : Eu → ℝ} (hC2 : ContDiffOn ℝ 2 r₁ {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Eu), 0 < t → r₁ (t • x) = t * r₁ x)
    (U₂ U₃ : Mat m) :
    ∃ C, 0 ≤ C ∧ ∀ l ν : Eu, l ≠ 0 → ν ≠ 0 → ‖l‖ ≤ ‖ν‖ / 2 →
      |(1 / 2) * (Pform_g b (ν + l) U₂ U₃ * r₁ ν - Pform_g b ν U₂ U₃ * r₁ (ν + l))
          / (‖l‖ * ‖ν‖ * ‖ν + l‖)
        - (1 / 2) * (dP_g b (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l) U₂ U₃ * r₁ (‖ν‖⁻¹ • ν)
          - Pform_g b (‖ν‖⁻¹ • ν) U₂ U₃ * fderiv ℝ r₁ (‖ν‖⁻¹ • ν) (‖l‖⁻¹ • l))|
        ≤ C * (‖l‖ / ‖ν‖) := by
  exact linear_M21_expansion b (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    hC2 hhom U₂ U₃

end VacuumTransport
