module

public import VacuumTransport.Controls.BeatPullbackGauge
public import VacuumTransport.Controls.BeatPullbackLead
public import VacuumTransport.HarmonicAnalysis.PrincipalLimit

/-!
# A uniform mixed-system bound on the actual compactly supported waves

Use no variable flux correction. The only surviving part of the frozen
divergence of the exact pullback is the second derivative of a quadratic
expression. It is bounded pointwise and has fixed compact support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open Mixed Principal

local notation "J" => (Fin 4 × FI 4)
local notation "S" => 𝓢(E, ℂ)

variable (χ : Cut 4) (t : ℝ) (P : FI 4) (b : LorentzMetric 4)

lemma quad_second (Q : FI 4) (a c : Fin 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖dj a (dj c (quad (displacement χ t j) Q)) x‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := (((jet_quadratic χ t Q 2).diff c).diff a).uniform.bound
  refine ⟨M,hM,fun j x => ?_⟩
  let q := quadratic (displacement χ t j) Q
  have hh : dj c q.sch = (q.diff c).sch := by ext1 y; exact dj_cut c q y
  rw [show quad (displacement χ t j) Q = q.sch from rfl,hh]
  rw [dj_cut,Complex.norm_real,Real.norm_eq_abs]
  exact h j x

theorem uniform_forcing :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖forcing (frozen b) 0 (wave χ t j) P x‖ ≤ M := by
  choose M hm h using quad_second χ t
  let L := ∑ a : Fin 4, ∑ q : J, ‖frozen b (a,P) q‖ * M q.2 a q.1
  have hl : 0 ≤ L := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (norm_nonneg _) (hm _ _ _)
  refine ⟨L,hl,fun j x => ?_⟩
  rw [wave_forcing,fixed_forcing,schwartz_sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [schwartz_sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [_root_.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ _ _ j x) (norm_nonneg _)

variable {p : ℝ}

lemma bounded_sn {w : ℕ → S} (hp : 0 < p)
    (hs : ∀ j, tsupport (⇑(w j)) ⊆ tsupport χ.fn)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖w j x‖ ≤ M) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ j, sn p (w j) ≤ L := by
  obtain ⟨M,_,hM⟩ := hb
  refine ⟨ENNReal.ofReal M * volume (tsupport χ.fn) ^ p⁻¹,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) (volume_finite χ)),fun j =>
    supported_sn (hs j) (fun x => ?_) hp⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM j x)

lemma bounded_source (hp : 0 < p) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ j, sn (p/2) (forcing (frozen b) 0 (wave χ t j) P) ≤ L :=
  bounded_sn χ (half_pos hp)
    (fun j => closure_minimal (forcing_support (fun Q => wave_support χ t Q j) P)
      (isClosed_tsupport χ.fn)) (uniform_forcing χ t P b)

lemma bounded_derivative (a : Fin 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖dj a (wave χ t j P) x‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := ((jet_difference χ t P 1).diff a).uniform.bound
  refine ⟨M,hM,fun j x => ?_⟩
  rw [wave,dj_cut,Complex.norm_real,Real.norm_eq_abs]
  exact h j x

lemma bounded_grad (hp : 0 < p) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ j, grad p (wave χ t j P) ≤ L := by
  choose L hL h using fun a => bounded_sn χ hp
    (w := fun j => dj a (wave χ t j P))
    (fun j => (dj_support _).trans (wave_support χ t P j)) (bounded_derivative χ t P a)
  exact ⟨∑ a, L a, ENNReal.sum_ne_top.mpr fun a _ => hL a,
    fun j => Finset.sum_le_sum fun a _ => h a j⟩

lemma bounded_wave :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j P x, ‖wave χ t j P x‖ ≤ M * (N j)⁻¹ := by
  choose M hM h using wave_bound χ t
  refine ⟨∑ P, M P,Finset.sum_nonneg fun i _ => hM i,fun j P x => (h _ _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := M) (fun Q _ => hM Q) (Finset.mem_univ P)) (inv_pos.mpr (N_pos j)).le

lemma zero_grad (p : ℝ) : grad p (0 : S) = 0 := by
  simp [grad,dj]

/-- The entire sequence obeys (M9), even before discarding the finitely
many low frequencies where the displacement may fail to be invertible.
Here the matrix perturbation in the system is identically zero. -/
theorem mixed_exists (hp : 0 < p) :
    Nonempty (M9Sequence p (frozen b) 0 (wave χ t)) := by
  choose F hF h₁ using fun P => bounded_source χ t P b hp
  choose G hG h₂ using fun P => bounded_grad χ t P hp
  obtain ⟨U,_,hU⟩ := bounded_wave χ t
  let M := ∑ P, (F P + G P)
  have hm (P : FI 4) : F P + G P ≤ M :=
    Finset.single_le_sum (f := fun P => F P + G P) (fun _ _ => zero_le) (Finset.mem_univ _)
  have ht := ENNReal.tendsto_ofReal (N_large.inv_tendsto_atTop.const_mul U)
  rw [mul_zero,ENNReal.ofReal_zero] at ht
  refine ⟨⟨tsupport χ.fn,volume_finite χ,fun j P => wave_support χ t P j,M,
    ENNReal.sum_ne_top.mpr (fun P _ => ENNReal.add_ne_top.mpr ⟨hF P,hG P⟩),
    fun _ => 0,fun _ => ENNReal.zero_ne_top,tendsto_const_nhds,_,?_,ht,?_⟩⟩
  · intro j P x
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hU _ _ _)
  intro j
  refine ⟨fun _ _ => rfl,fun _ _ _ => by simp,fun _ _ => ?_,
    fun P => (h₂ P j).trans (le_add_self.trans (hm P)),
    fun P => (h₁ P j).trans (le_self_add.trans (hm P))⟩
  change grad p (0:S) ≤ M
  rw [zero_grad]
  exact zero_le

def mixed (hp : 0 < p) : M9Sequence p (frozen b) 0 (wave χ t) :=
  Classical.choice (mixed_exists χ t b hp)

end VacuumTransport.Beats.Exchange
