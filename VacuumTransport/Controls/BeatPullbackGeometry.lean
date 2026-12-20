module

public import VacuumTransport.Controls.BeatPullbackLead

/-!
# Uniform derivative estimates and global invertibility

The real displacement and its first derivative tend uniformly to zero
at orders `N⁻²` and `N⁻¹`. The quadratic tensor and the full difference
from the cosine packet satisfy the same estimates with bounded second
Fréchet derivatives. Global invertibility follows by contraction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


variable {f : Sequence} {d : ℤ}

lemma basis_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ a : Fin 4, ‖L (ev a)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun v => ?_)
  have he : ∑ a, v a • (ev a : E) = v := by
    ext i
    simp [ev,Pi.single_apply]
  rw [← he]
  conv_rhs => rw [he]
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)

lemma op_bound (h : Jet d f 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖fderiv ℝ (f j) x‖ ≤ M * N j ^ (d+1) := by
  choose L hL hb using fun a => (h.diff a).uniform.2
  refine ⟨∑ a, L a,Finset.sum_nonneg fun i _ => hL i,fun j x => ?_⟩
  rw [Finset.sum_mul]
  refine (basis_bound _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Real.norm_eq_abs]
  exact hb a j x

lemma D2_eq {u : E → ℝ} (hu : Smooth u) (x : E) (a c : Fin 4) :
    fderiv ℝ (fderiv ℝ u) x (ev a) (ev c) = D a (D c u) x := by
  have h := ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  unfold D
  rw [(h.clm_apply (hasFDerivAt_const (ev c) x)).fderiv]
  simp

lemma op2_bound (h : Jet d f 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x,
      ‖fderiv ℝ (fderiv ℝ (f j)) x‖ ≤ M * N j ^ (d+1+1) := by
  choose L hL hb using fun a c => ((h.diff c).diff a).uniform.2
  refine ⟨∑ a, ∑ c, L a c, Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun c _ => hL a c,fun j x => ?_⟩
  rw [Finset.sum_mul]
  refine (basis_bound _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (basis_bound _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Real.norm_eq_abs,D2_eq (h.uniform.1 j)]
  exact hb a c j x

def SecondOrder (f : Sequence) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, |f j x| ≤ M * (N j)⁻¹ ^ 2 ∧
    ‖fderiv ℝ (f j) x‖ ≤ M * (N j)⁻¹ ∧ ‖fderiv ℝ (fderiv ℝ (f j)) x‖ ≤ M

lemma secondOrder (h : Jet (-2) f 2) : SecondOrder f := by
  obtain ⟨M,hM,hm⟩ := h.uniform.2
  obtain ⟨L,hL,hl⟩ := op_bound h.drop
  obtain ⟨R,hR,hr⟩ := op2_bound h
  refine ⟨M+L+R,by positivity,fun j x => ⟨?_,?_,?_⟩⟩
  · apply (hm j x).trans
    rw [zpow_neg,zpow_ofNat,inv_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg _))
  · apply (hl j x).trans
    rw [show (-2:ℤ)+1 = -1 by decide,zpow_neg_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr (N_pos _)).le
  apply (hr j x).trans
  rw [show (-2:ℤ)+1+1 = 0 by decide,zpow_zero,mul_one]
  linarith

variable (χ : Cut 4) (t : ℝ) (P : FI 4)

theorem displacement_bounds : SecondOrder (fun j => (displacement χ t j).fn) :=
  secondOrder (jet_displacement χ t 2)

theorem quadratic_bounds : SecondOrder (fun j => (quadratic (displacement χ t j) P).fn) :=
  secondOrder (jet_quadratic χ t P 2)

theorem remainder_bounds : SecondOrder (fun j => (error χ t P j).fn) :=
  secondOrder (jet_error χ t P 2)

def changeOfCoordinates (j : ℕ) := Endpoint.shift 2 (displacement χ t j)

theorem near_identity : ∃ M : ℝ, 0 ≤ M ∧ ∀ j x,
    ‖changeOfCoordinates χ t j x - x‖ ≤ M * (N j)⁻¹ ^ 2 ∧
    ‖fderiv ℝ (changeOfCoordinates χ t j) x - ContinuousLinearMap.id ℝ E‖ ≤ M * (N j)⁻¹ := by
  obtain ⟨M,hM,hm⟩ := displacement_bounds χ t
  refine ⟨M,hM,fun j x => ?_⟩
  obtain ⟨h₀,h₁,-⟩ := hm j x
  constructor
  · rw [changeOfCoordinates,Endpoint.shift,add_sub_cancel_left,norm_smul,Endpoint.unit_ev,
      mul_one,Real.norm_eq_abs]
    exact h₀
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hM (inv_pos.mpr (N_pos j)).le) (fun v => ?_)
  rw [_root_.sub_apply,ContinuousLinearMap.id_apply,changeOfCoordinates,
    Endpoint.shift_deriv,add_sub_cancel_left,norm_smul,Endpoint.unit_ev,mul_one]
  exact ((fderiv ℝ _ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg v))

theorem eventually_small : ∀ᶠ j in atTop, Endpoint.Small (displacement χ t j) := by
  obtain ⟨M,_,hM⟩ := displacement_bounds χ t
  have ht := N_large.inv_tendsto_atTop.const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj
  exact fun x => ((hM j x).2.1).trans hj.le

/-- Discard a finite prefix to obtain genuine Lorentz metrics everywhere. -/
structure Tail (χ : Cut 4) (t : ℝ) where
  start : ℕ
  small : ∀ j, Endpoint.Small (displacement χ t (start+j))

theorem tail_exists : Nonempty (Tail χ t) := by
  obtain ⟨j₀,h⟩ := eventually_atTop.1 (eventually_small χ t)
  exact ⟨⟨j₀,fun j => h _ (Nat.le_add_right _ j)⟩⟩

variable {χ t}

namespace Tail

variable (T : Tail χ t) (j : ℕ)

def pullback : E → LorentzMetric 4 :=
  Endpoint.metric 2 (displacement χ t (T.start+j)) (T.small j)

theorem diffeomorphism : ContDiff ℝ ∞ (changeOfCoordinates χ t (T.start+j)) ∧
    ∃ Ψ : E → E, ContDiff ℝ ∞ Ψ ∧
      Function.LeftInverse Ψ (changeOfCoordinates χ t (T.start+j)) ∧
      Function.RightInverse Ψ (changeOfCoordinates χ t (T.start+j)) :=
  ⟨Endpoint.shift_smooth _ _,(T.small j).smooth_inverse 2⟩

def jacobian (x : E) : Mat 4 :=
  Matrix.of fun i a => fderiv ℝ (changeOfCoordinates χ t (T.start+j)) x (ev a) i

theorem pullback_eq (x : E) :
    (T.pullback j x).mat = (T.jacobian j x).transpose * bmat * T.jacobian j x := rfl

theorem orientation (x : E) : 0 < (T.jacobian j x).det := by
  change 0 < (Endpoint.frame 2 (displacement χ t (T.start+j)) x).det
  rw [Endpoint.frame_det]
  exact (T.small j).positive x _

theorem delta (x : E) :
    (T.pullback j x).mat P.1 P.2 - bmat P.1 P.2 =
      difference (displacement χ t (T.start+j)) P x := by
  exact Complex.ofReal_injective (wave_metric χ t _ P x (T.small j)).symm

theorem wave_eq (x : E) :
    wave χ t (T.start+j) P x = (((T.pullback j x).mat P.1 P.2 - bmat P.1 P.2 : ℝ) : ℂ) :=
  wave_metric χ t _ P x (T.small j)

theorem curvature (x : E) (i a b c : Fin 4) :
    Endpoint.curvatureTerm (chart (T.pullback j)) ((coord 4) x) i a b c =
      Endpoint.curvatureTerm (chart (T.pullback j)) ((coord 4) x) i c b a :=
  by
    have ha : (2:Fin 4) ≠ 0 := by decide
    rw [pullback,Endpoint.curvature_flat ha,Endpoint.curvature_term ha,
      Endpoint.curvature_term ha]
    have hu := (displacement χ t (T.start+j)).smooth
    rw [show D a (D b (displacement χ t (T.start+j))) =
      D b (D a (displacement χ t (T.start+j))) from funext (Endpoint.D2_symm hu _ _)]

theorem vacuum (x : Fin 4 → ℝ) (b c : Fin 4) :
    RicF (chart (T.pullback j)) x b c = 0 :=
  Endpoint.vacuum (by decide) (T.small j) x b c

end Tail

end VacuumTransport.Beats.Exchange
