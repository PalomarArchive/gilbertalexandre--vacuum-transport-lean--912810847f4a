module

public import VacuumTransport.RescaledVacuum
public import VacuumTransport.CubicGrid
public import VacuumTransport.VacuumSequence.Estimates

/-!
# Uniform bounds for the rescaled equation

The cutoff terms in the divergence use two derivatives of the cutoff and one
derivative of the metric difference. After multiplication by the radius, they
have at most linear growth in the metric gradient. The genuine vacuum force
has quadratic growth. All constants below are independent of the cell and the
index in the sequence.
-/

@[expose] public section

set_option autoImplicit false
open Finset Set Filter Topology
open scoped ContDiff
noncomputable section

namespace VacuumTransport.Microlocal.Rescaling

variable {m : ℕ} {ρ D R δ : ℝ} {g h G : Field m} {ψ : Point m → ℝ} {x : Point m}

/-- Scaled two-jet estimates, before changing variables. -/
structure CutBounds (ρ D : ℝ) (ψ : Point m → ℝ) (x : Point m) : Prop where
  value : |ψ x| ≤ D
  first : ∀ a, ρ * |pdv a ψ x| ≤ D
  second : ∀ a b, ρ ^ 2 * |pdv a (pdv b ψ) x| ≤ D

/-- Bounds for the unscaled background and the varying metric, on a fixed compact set. -/
structure Control (R δ : ℝ) (g G : Field m) (x : Point m) : Prop where
  entries : ‖toArr (G x)‖ ≤ R
  det : δ ≤ |(G x).det|
  first : arrAbs (dgF g x) ≤ R
  second : ∀ a, arrAbs (ddgF g x a) ≤ R

lemma Control.invertible (hc : Control R δ g G x) (hδ : 0 < δ) : (G x).det ≠ 0 :=
  abs_pos.mp (hδ.trans_le hc.det)

lemma matAbs_smul (r : ℝ) (M : Mat m) : matAbs (r • M) = |r| * matAbs M := by
  simp only [matAbs, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

lemma matAbs_add (M N : Mat m) : matAbs (M + N) ≤ matAbs M + matAbs N := by
  simp only [matAbs, Matrix.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_add_le _ _

lemma arrAbs_smul (r : ℝ) (X : Arr m) : arrAbs (r • X) = |r| * arrAbs X := by
  simp only [arrAbs, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Differentiate the part of the jet in which a derivative landed on the cutoff. -/
def cutJetDeriv (ψ : Point m → ℝ) (h : Field m) (a : Fin m) (x : Point m) : Arr m :=
  fun b => pdv a (pdv b ψ) x • h x + pdv b ψ x • dgF h x a

theorem cutFlux_derivative (hG : ∀ i j, ContDiff ℝ 2 fun z => G z i j)
    (hh : ∀ i j, ContDiff ℝ 2 fun z => h z i j) (hψ : ContDiff ℝ 2 ψ)
    (hx : (G x).det ≠ 0) (a : Fin m) (E : Fin m × Fin m) :
    pdv a (cutFlux G h ψ a E) x =
      dCform (G x) (dgF G x a) (unitArr a E.1 E.2) (cutJet ψ h x) +
      Cform (G x) (unitArr a E.1 E.2) (cutJetDeriv ψ h a x) := by
  have h₀ : ((fun t : ℝ => G (x + t • Pi.single a 1)) 0).det ≠ 0 := by simpa using hx
  have hW : ∀ b, HasMatDeriv (fun t : ℝ => cutJet ψ h (x + t • Pi.single a 1) b)
      (cutJetDeriv ψ h a x b) := by
    intro b i j
    have hp := hasDerivAt_line_of_differentiableAt (differentiable_pdv hψ b x)
      (Pi.single a 1)
    rw [← pdv_eq_fderiv (differentiable_pdv hψ b x) a] at hp
    have H := hp.fun_mul (hasMatDeriv_g_line (x := x) hh a i j)
    simp only [zero_smul, add_zero] at H
    exact H
  have hd := hasDerivAt_Cform_arrPath (Wp := fun t : ℝ => cutJet ψ h (x + t • Pi.single a 1))
    (W' := cutJetDeriv ψ h a x) (hasMatDeriv_g_line (x := x) hG a) h₀ hW (unitArr a E.1 E.2)
  simp only [zero_smul, add_zero] at hd
  exact hd.deriv

lemma cutJet_bound (hc : CutBounds ρ D ψ x) (hh : matAbs (h x) ≤ ρ) :
    arrAbs (cutJet ψ h x) ≤ m * D := by
  change ∑ b, matAbs (pdv b ψ x • h x) ≤ _
  have hb (b : Fin m) : matAbs (pdv b ψ x • h x) ≤ D := by
    rw [matAbs_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (hc.first b)
  simpa [nsmul_eq_mul] using (sum_le_card_nsmul univ _ D fun b _ => hb b)

lemma cutJetDeriv_bound (hr : 0 < ρ) (hc : CutBounds ρ D ψ x) (hh : matAbs (h x) ≤ ρ)
    (a : Fin m) :
    ρ * arrAbs (cutJetDeriv ψ h a x) ≤ m * (D * (1 + arrAbs (dgF h x))) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hc.value
  have hb (b : Fin m) :
      ρ * matAbs (cutJetDeriv ψ h a x b) ≤ D * (1 + arrAbs (dgF h x)) := by
    refine (mul_le_mul_of_nonneg_left (matAbs_add _ _) hr.le).trans ?_
    rw [matAbs_smul, matAbs_smul, mul_add, mul_add D, mul_one]
    refine add_le_add ?_ ?_
    · calc
        _ ≤ ρ * (|pdv a (pdv b ψ) x| * ρ) := by gcongr
        _ = ρ ^ 2 * |pdv a (pdv b ψ) x| := by ring
        _ ≤ D := hc.second a b
    · rw [← mul_assoc]
      exact mul_le_mul (hc.first b) (matAbs_le_arrAbs _ _) (matAbs_nonneg _) hD
  change ρ * ∑ b, matAbs (cutJetDeriv ψ h a x b) ≤ _
  rw [mul_sum]
  simpa [nsmul_eq_mul] using (sum_le_card_nsmul univ _ _ fun b _ => hb b)

theorem wave_jet_bound (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hh : ∀ i j, ContDiff ℝ 2 fun z => h z i j) {c y : Point m}
    (hc : CutBounds ρ D ψ (chart c ρ y)) (hs : matAbs (h (chart c ρ y)) ≤ ρ) :
    arrAbs (dgF (wave c ρ ψ h) y) ≤
      (D + m * D) * (1 + arrAbs (dgF h (chart c ρ y))) := by
  rw [wave_jet hr hψ hh]
  refine (arrAbs_add_le _ _).trans ?_
  rw [arrAbs_smul, add_mul]
  have hD := (abs_nonneg _).trans hc.value
  have hY := arrAbs_nonneg (dgF h (chart c ρ y))
  exact add_le_add (mul_le_mul hc.value (le_add_of_nonneg_left zero_le_one) hY hD)
    ((cutJet_bound hc hs).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right hY)))

private lemma scaled_product_le {u v A B : ℝ} (hr : 0 < ρ)
    (hu : ρ * |u| ≤ A) (hv : |v| ≤ B) : ρ * |u * v| ≤ A * B := by
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul hu hv (abs_nonneg _) ((mul_nonneg hr.le (abs_nonneg _)).trans hu)

/-- The radius removes the whole loss in the two product-rule terms. -/
theorem cutoffError_bound (m : ℕ) (hR : 0 ≤ R) (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ρ : ℝ} {g h : Field m} {ψ : Point m → ℝ} {x : Point m},
      0 < ρ → ρ ≤ 1 → (∀ i j, ContDiff ℝ 2 fun z => g z i j) →
      (∀ i j, ContDiff ℝ 2 fun z => h z i j) → ContDiff ℝ 2 ψ →
      Control R δ g (g+h) x → CutBounds ρ D ψ x → matAbs (h x) ≤ ρ →
      ∀ E, ρ * |cutoffError (g+h) h ψ E x| ≤ K * (1 + arrAbs (dgF h x)) := by
  obtain ⟨A, hA, ha⟩ := Cform_uniform_bound (m := m) R δ hδ
  obtain ⟨B, hB, hb⟩ := dCform_uniform_bound (m := m) R δ hδ
  let K := D * A + (B * (R + 1) * (m * D) + A * (m * D))
  refine ⟨m * K, by unfold K; positivity, ?_⟩
  intro ρ g h ψ x hr hr1 hg hh hψ hC hc hs E
  let G := g + h
  let W := 1 + arrAbs (dgF h x)
  have hw : 0 ≤ arrAbs (dgF h x) := arrAbs_nonneg _
  have hw1 : 1 ≤ W := le_add_of_nonneg_right hw
  have hw0 : 0 ≤ W := zero_le_one.trans hw1
  specialize ha (toArr (G x)) hC.entries hC.det
  specialize hb (toArr (G x)) hC.entries hC.det
  have hd (a : Fin m) : matAbs (dgF G x a) ≤ (R+1) * W := by
    refine (matAbs_le_arrAbs _ a).trans ?_
    rw [show G = g+h from rfl, dgF_add hg hh]
    exact (arrAbs_add_le _ _).trans (by unfold W; nlinarith [hC.first])
  have hpiece (a : Fin m) : ρ * |pdv a ψ x * coordFlux G h a E x +
      pdv a (cutFlux G h ψ a E) x| ≤ K * W := by
    let U := unitArr a E.1 E.2
    have hu : arrAbs U = 1 := arrAbs_unitArr _ _ _
    have ha' (Y : Arr m) : |Cform (G x) U Y| ≤ A * arrAbs Y := by
      have hy := ha U Y
      rw [hu, mul_one] at hy
      exact hy
    have hb' : |dCform (G x) (dgF G x a) U (cutJet ψ h x)| ≤ B * (R+1) * (m * D) * W := by
      refine (hb _ U _).trans ?_
      rw [hu, mul_one]
      calc
        _ ≤ B * ((R+1)*W) * (m*D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hd a) hB) (cutJet_bound hc hs)
            (arrAbs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr.le).trans ?_
    unfold K
    rw [mul_add, add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact scaled_product_le hr (hc.first a) ((ha' (dgF h x)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hA))
    · rw [cutFlux_derivative (contDiff_add_entries hg hh) hh hψ (hC.invertible hδ)]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr.le).trans ?_
      rw [mul_add, add_mul]
      refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hr1).trans hb') ?_
      refine (mul_le_mul_of_nonneg_left (ha' _) hr.le).trans ?_
      rw [mul_left_comm ρ, mul_assoc A, mul_assoc (m:ℝ)]
      exact mul_le_mul_of_nonneg_left (cutJetDeriv_bound hr hc hs a) hA
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr.le).trans ?_
  rw [mul_sum, mul_assoc]
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_card_nsmul univ _ (K * W) fun a _ => hpiece a

/-- The full rescaled force, with both cutoff errors and the nonlinear source. -/
theorem force_bound (m : ℕ) (hR : 0 ≤ R) (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ρ : ℝ} {g h : Field m} {ψ : Point m → ℝ} {c y : Point m},
      0 < ρ → ρ ≤ 1 → (∀ i j, ContDiff ℝ 2 fun z => g z i j) →
      (∀ i j, ContDiff ℝ 2 fun z => h z i j) → ContDiff ℝ 2 ψ →
      Control R δ g (g+h) (chart c ρ y) → CutBounds ρ D ψ (chart c ρ y) →
      matAbs (h (chart c ρ y)) ≤ ρ →
      ∀ E, |force c ρ g h ψ E y| ≤ K * (1 + arrAbs (dgF h (chart c ρ y))) ^ 2 := by
  obtain ⟨A, hA, ha⟩ := cutoffError_bound m hR hδ hD
  obtain ⟨B, hB, hb⟩ := Fpt_uniform_bound (m := m) R δ hδ
  refine ⟨D * B + A, by positivity, ?_⟩
  intro ρ g h ψ c y hr hr1 hg hh hψ hC hc hs E
  let x := chart c ρ y
  have hY := arrAbs_nonneg (dgF h x)
  have hF : |coordF (g+h) g E x| ≤ B * (1 + arrAbs (dgF h x) ^ 2) := by
    rw [coordF_eq_Fpt hg hh (hC.invertible hδ)]
    exact hb _ _ _ _ E hC.entries hC.det hC.first hC.second
  change |ρ * (ψ x * coordF (g+h) g E x + cutoffError (g+h) h ψ E x)| ≤ _
  rw [abs_mul, abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr.le).trans ?_
  rw [mul_add, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc D]
    exact scaled_product_le hr ((mul_le_of_le_one_left (abs_nonneg _) hr1).trans hc.value)
      (hF.trans (mul_le_mul_of_nonneg_left (by nlinarith) hB))
  · exact (ha hr hr1 hg hh hψ hC hc hs E).trans
      (mul_le_mul_of_nonneg_left (by unfold x at hY; nlinarith) hA)

end VacuumTransport.Microlocal.Rescaling
