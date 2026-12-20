module

public import VacuumTransport.Controls.BeatPullbackVacuum
public import VacuumTransport.Controls.BeatPullbackModes

/-!
# The six signed modes of the pullback in square norm

Both the differentiated fields and the normalized fields admit the
same six-mode expansion, with an error tending strongly to zero.
No projection onto the characteristic cone is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open scoped ComplexConjugate

namespace SquareModes

variable {t : ℝ} (χ : Cut 4)

def base (t : ℝ) (i : Fin 3) := ![A t,B,C t] i

abbrev Label := Fin 3 × Bool

def freq (t : ℝ) (i : Label) := if i.2 then base t i.1 else -(base t i.1)

lemma ne_zero (ht : t ≠ 0) (i : Label) : freq t i ≠ 0 := by
  intro h
  have h₁ := congrArg (fun u : E => u 1) h
  have h₂ := congrArg (fun u : E => u 2) h
  rcases i with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [freq,base,A,B,C,ev,ht] at h₁ h₂

lemma injective (ht : t ≠ 0) : Function.Injective (freq t) := by
  intro i l h
  have h₁ := congrArg (fun u : E => u 1) h
  have h₂ := congrArg (fun u : E => u 2) h
  rcases i with ⟨i,b⟩
  rcases l with ⟨l,c⟩
  fin_cases i <;> fin_cases l <;> cases b <;> cases c <;>
    simp [freq,base,A,B,C,ev,ht] at h₁ h₂ ⊢ <;> grind

def cyclic (j : ℕ) : ℝ := (2:ℝ)^j

lemma cyclic_large : Tendsto cyclic atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

lemma cycle (j : ℕ) : 2 * Real.pi * cyclic j * (N j)⁻¹ = 1 := mul_inv_cancel₀ (N_pos j).ne'

def packet (v : E) (P : FI 4) (j : ℕ) :=
  (polar v P : ℂ) • (((N j)⁻¹ : ℝ) : ℂ) • cosWave χ.sch (cyclic j • v)

lemma packet_apply (v : E) (P : FI 4) (j : ℕ) (x : E) :
    packet χ v P j x = ((polar v P * (N j)⁻¹ * Real.cos (phase j v x) * χ x : ℝ) : ℂ) := by
  have he : 2 * Real.pi * inner ℝ x (cyclic j • v) = phase j v x := by
    rw [inner_smul_right,phase,← mul_assoc]
    rfl
  simp only [packet,_root_.smul_apply,smul_eq_mul,cosWave_apply,he,Cut.sch_apply]
  push_cast
  ring

lemma lead_eq (t : ℝ) (P : FI 4) (j : ℕ) :
    lead χ t j P = packet χ (A t) P j + packet χ B P j + packet χ (C t) P j := by
  ext1 x
  simp only [lead_apply,_root_.add_apply,packet_apply]
  push_cast
  ring

lemma negligible (t : ℝ) (P : FI 4) (a : Fin 4) :
    AsymEq (fun j => (dS (wave χ t j P) a).toLp 2 volume)
      (fun j => (dS (lead χ t j P) a).toLp 2 volume) := by
  let X := fun j => dS (error χ t P j).sch a
  have hl : Tendsto (fun j => ‖((X j).toLp 2 : L2 4)‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (grad_error χ t P (by norm_num : (0:ℝ) < 2)) (fun _ => zero_le) (fun j => ?_)
    rw [Lp.eNorm_def,eLpNorm_congr_ae ((X j).coeFn_toLp 2 _),Mixed.grad,ENNReal.ofReal_ofNat]
    exact Finset.single_le_sum (f := fun i =>
      eLpNorm (⇑(dj i (error χ t P j).sch)) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ a)
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  simp only [Function.comp_def,toReal_eNorm,ENNReal.toReal_zero] at h
  refine h.congr fun j => ?_
  have he : wave χ t j P = (error χ t P j).sch + lead χ t j P := by rw [error_sch,sub_add_cancel]
  simp only [he,dS_add,toLp_add_schwartz,add_sub_cancel_right,X]

lemma negligible_lam (t : ℝ) (P : FI 4) :
    AsymEq (fun j => lam (wave χ t j P)) (fun j => lam (lead χ t j P)) := by
  unfold lam
  exact AsymEq.sum _ fun a _ => (negligible χ t P a).map _

def coeffD (v : E) (P : FI 4) (a : Fin 4) : ℂ :=
  (polar v P : ℂ) * (Complex.I * (v a : ℂ) / 2)

def coeffL (v : E) (P : FI 4) : ℂ := (polar v P : ℂ) * ((‖v‖ : ℂ) / 2)

lemma packet_D (v : E) (P : FI 4) (a : Fin 4) :
    AsymEq (fun j => (dS (packet χ v P j) a).toLp 2 volume)
      (fun j => coeffD v P a • modePlus χ.sch cyclic v j +
        (-(coeffD v P a)) • modeMinus χ.sch cyclic v j) := by
  have h := (asymEq_dS_cosWave χ.sch v cycle N_large.inv_tendsto_atTop a).smul (polar v P : ℂ)
  simpa only [packet,dS_smul,toLp_smul_schwartz,smul_add,smul_smul,mul_neg,coeffD] using h

lemma packet_L {v : E} (hv : v ≠ 0) (P : FI 4) :
    AsymEq (fun j => lam (packet χ v P j))
      (fun j => coeffL v P • modePlus χ.sch cyclic v j +
        coeffL v P • modeMinus χ.sch cyclic v j) := by
  have h := (asymEq_lam_cosWave χ.sch hv cyclic_large cycle N_large.inv_tendsto_atTop).smul
    (polar v P : ℂ)
  simpa only [packet,lam_smul,smul_add,smul_smul,coeffL] using h

def weightsD (t : ℝ) (P : FI 4) (a : Fin 4) (i : Label) : ℂ :=
  if i.2 then coeffD (base t i.1) P a else -coeffD (base t i.1) P a

def weightsL (t : ℝ) (P : FI 4) (i : Label) : ℂ := coeffL (base t i.1) P

theorem wave_D (t : ℝ) (P : FI 4) (a : Fin 4) :
    AsymEq (fun j => (dS (wave χ t j P) a).toLp 2 volume)
      (bundle χ.sch cyclic (freq t) (weightsD t P a)) := by
  refine (negligible χ t P a).trans ?_
  unfold bundle
  have h := ((packet_D χ (A t) P a).add (packet_D χ B P a)).add (packet_D χ (C t) P a)
  simpa only [lead_eq,dS_add,toLp_add_schwartz,Fintype.sum_prod_type,
    Fin.sum_univ_three,Fintype.sum_bool,weightsD,freq,base,Bool.false_eq_true,ite_true,
    ite_false,modePlus,modeMinus] using! h

theorem wave_L (ht : t ≠ 0) (P : FI 4) :
    AsymEq (fun j => lam (wave χ t j P))
      (bundle χ.sch cyclic (freq t) (weightsL t P)) := by
  refine (negligible_lam χ t P).trans ?_
  have hn (i : Fin 3) : base t i ≠ 0 := ne_zero ht (i,true)
  unfold bundle
  have h := ((packet_L χ (hn 0) P).add (packet_L χ (hn 1) P)).add (packet_L χ (hn 2) P)
  simpa only [lead_eq,lam_add,Fintype.sum_prod_type,Fin.sum_univ_three,
    Fintype.sum_bool,weightsL,freq,base,Bool.false_eq_true,ite_true,ite_false,
    modePlus,modeMinus] using! h

variable {σ ψ : E → ℂ}

/-- Full derivative defect, before the Einstein contraction. -/
theorem derivative_defect (ht : t ≠ 0) (P Q : FI 4) (a c : Fin 4)
    (hψ : Bdd ψ) (hσ : Continuous σ) :
    Tendsto (fun j => sf ((dS (wave χ t j P) a).toLp 2 volume)
      ((dS (wave χ t j Q) c).toLp 2 volume) ψ σ) atTop
      (𝓝 (∑ i, conj (weightsD t P a i) * weightsD t Q c i *
        (σ (‖freq t i‖⁻¹ • freq t i) * bumpMass χ.sch ψ))) :=
  defect χ.sch (injective ht) (ne_zero ht) cyclic_large hψ hσ
    (wave_D χ t P a) (wave_D χ t Q c)

/-- Full angular matrix defect of the normalized waves. -/
theorem normalized_defect (ht : t ≠ 0) (P Q : FI 4) (hψ : Bdd ψ) (hσ : Continuous σ) :
    Tendsto (fun j => sf (lam (wave χ t j P)) (lam (wave χ t j Q)) ψ σ) atTop
      (𝓝 (∑ i, conj (weightsL t P i) * weightsL t Q i *
        (σ (‖freq t i‖⁻¹ • freq t i) * bumpMass χ.sch ψ))) :=
  defect χ.sch (injective ht) (ne_zero ht) cyclic_large hψ hσ
    (wave_L χ ht P) (wave_L χ ht Q)

end SquareModes

end VacuumTransport.Beats.Exchange
