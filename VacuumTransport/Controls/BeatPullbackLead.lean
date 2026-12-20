module

public import VacuumTransport.Controls.BeatPullbackBounds
public import VacuumTransport.Controls.WaveLinearity
public import VacuumTransport.HarmonicAnalysis.MixedM19

/-!
# The gradient and Fourier error in the beat example

The lower-order part is supported on a fixed compact set and has
first derivatives of size `O(N⁻¹)`. This gives a strong `L³` error in
each normalized slot, using the same operator as the trilinear limits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open Mixed

variable {d : ℤ} {f : Sequence}

lemma Uniform.bound (h : Uniform 0 f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, |f j x| ≤ M := by
  obtain ⟨M,hM,hb⟩ := h.2
  exact ⟨M,hM,fun j x => by simpa using hb j x⟩

lemma Uniform.decay (h : Uniform (-1) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, |f j x| ≤ M * (N j)⁻¹ := by
  obtain ⟨M,hM,hb⟩ := h.2
  exact ⟨M,hM,fun j x => by simpa using hb j x⟩

lemma diff_support {u : Cut 4} (a : Fin 4) :
    tsupport (D a u) ⊆ tsupport u.fn := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply support_fderiv_subset ℝ
  intro he
  exact hx (by rw [D,he]; rfl)

lemma dj_support {u : 𝓢(E, ℂ)} (a : Fin 4) :
    tsupport (⇑(dj a u)) ⊆ tsupport (⇑u) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply support_fderiv_subset ℝ
  intro he
  exact hx (by rw [dj,SchwartzMap.lineDerivOp_apply,
    u.differentiableAt.lineDeriv_eq_fderiv,he]; rfl)

lemma dj_cut (a : Fin 4) (u : Cut 4) (x : E) :
    dj a u.sch x = (D a u x : ℂ) := u.dS_apply a x

variable (χ : Cut 4) (t : ℝ) (P : FI 4)

lemma displacement_support (j : ℕ) :
    tsupport (displacement χ t j).fn ⊆ tsupport χ.fn := by
  refine closure_mono fun x hx he => hx ?_
  rw [displacement_apply,he,mul_zero,zero_mul]

lemma difference_support (u : Cut 4) :
    tsupport (difference u P).fn ⊆ tsupport u.fn := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra he
  have hz (a : Fin 4) : D a u x = 0 := by
    by_contra hn
    exact he (diff_support a (subset_tsupport (D a u) hn))
  apply hx
  simp [difference,linear,quadratic,Cut.diff,Cut.mul,hz]

lemma wave_support (j : ℕ) : tsupport (⇑(wave χ t j P)) ⊆ tsupport χ.fn := by
  refine Subset.trans ?_ ((difference_support P _).trans (displacement_support χ t j))
  refine closure_mono fun x hx he => hx ?_
  rw [wave,Cut.sch_apply,he,Complex.ofReal_zero]

lemma lead_support (j : ℕ) : tsupport (⇑(lead χ t j P)) ⊆ tsupport χ.fn := by
  refine closure_mono fun x hx he => hx ?_
  rw [lead_apply,he,mul_zero,zero_mul,Complex.ofReal_zero]

def error (j : ℕ) : Cut 4 :=
  let u := difference (displacement χ t j) P
  let v := main χ t j P
  ⟨fun x => u x - v x,u.smooth.sub v.smooth,u.compact.sub v.compact⟩

lemma error_sch (j : ℕ) : (error χ t P j).sch = wave χ t j P - lead χ t j P := by
  ext x
  simp [error,Cut.sch_apply,wave,lead]

lemma error_support (j : ℕ) : tsupport (⇑(error χ t P j).sch) ⊆ tsupport χ.fn := by
  rw [error_sch]
  exact (tsupport_sub _ _).trans
    (union_subset (wave_support χ t P _) (lead_support χ t P _))

lemma volume_finite : volume (tsupport χ.fn) ≠ ⊤ := χ.compact.measure_lt_top.ne

lemma sn_tends_zero {w : ℕ → 𝓢(E, ℂ)} {p : ℝ} (hp : 0 < p)
    (hs : ∀ j, tsupport (⇑(w j)) ⊆ tsupport χ.fn)
    {M : ℝ} (hb : ∀ j x, ‖w j x‖ ≤ M * (N j)⁻¹) :
    Tendsto (fun j => sn p (w j)) atTop (𝓝 0) := by
  have hm := ENNReal.tendsto_ofReal (N_large.inv_tendsto_atTop.const_mul M)
  rw [mul_zero,ENNReal.ofReal_zero] at hm
  have ht := ENNReal.Tendsto.mul_const hm
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) (volume_finite χ)))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun j => supported_sn (hs j) ?_ hp)
  intro x
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hb _ _)

lemma grad_error {p : ℝ} (hp : 0 < p) :
    Tendsto (fun j => grad p (error χ t P j).sch) atTop (𝓝 0) := by
  have h (a : Fin 4) : Tendsto
      (fun j => sn p (dj a (error χ t P j).sch)) atTop (𝓝 0) := by
    obtain ⟨M,_,hb⟩ := ((jet_error χ t P 1).diff a).uniform.decay
    refine sn_tends_zero χ hp (fun j => (dj_support a).trans (error_support χ t P j))
      (M := M) ?_
    intro j x
    rw [dj_cut,Complex.norm_real,Real.norm_eq_abs]
    exact hb j x
  simpa only [grad,sn,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun a _ => h a)

theorem lambda_error :
    Tendsto (fun j => ‖LambdaL3 (wave χ t j P) - LambdaL3 (lead χ t j P)‖ₑ)
      atTop (𝓝 0) := by
  obtain ⟨L,hL,hb⟩ := LambdaL3_bound (by decide : 1 ≤ 4)
  have ht := ENNReal.Tendsto.const_mul (grad_error χ t P (by norm_num : (0:ℝ) < 3))
    (Or.inr hL)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun j => ?_)
  change ‖lambdaOp _ - lambdaOp _‖ₑ ≤ _
  rw [← map_sub,← error_sch]
  exact hb _

theorem lambda_error_norm :
    Tendsto (fun j => ‖LambdaL3 (wave χ t j P) - LambdaL3 (lead χ t j P)‖)
      atTop (𝓝 0) := by
  simpa only [Function.comp_def,toReal_eNorm,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (lambda_error χ t P)

theorem lambda_error_strong :
    Tendsto (fun j => LambdaL3 (wave χ t j P) - LambdaL3 (lead χ t j P))
      atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (lambda_error_norm χ t P)

end VacuumTransport.Beats.Exchange
