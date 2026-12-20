module

public import VacuumTransport.Controls.AntipodalCurrent

/-!
# The four symbol relations and the null-contraction law for the control
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open scoped ContDiff

namespace VacuumTransport.Control3

open scoped ComplexConjugate


def Killed (Φ : TensorTest) : Prop :=
  Φ ∈ tests ∧ ∀ h : Φ ∈ tests, current ⟨Φ,h⟩ = 0

lemma killed_by_germ {Φ : TensorTest} {f : Plane → ℂ} (h : lobes Φ =ᶠ[𝓝 0] f)
    (hf : ContDiffAt ℝ 4 f 0) (h₀ : harmonic f = 0) : Killed Φ := by
  refine ⟨hf.congr_of_eventuallyEq h,fun _ => ?_⟩
  rw [current_apply]
  dsimp only
  rw [harmonic_congr h,h₀,mul_zero]

def signed (a : Bool) (x : Cov 4) := if a then -x else x

lemma signed_low (a : Bool) {z : Plane} (h : rho z < 1) :
    qb (signed a (low z)) = 0 ∧ Pop (signed a (low z)) (wave z) = 0 := by
  cases a
  · exact ⟨low_null h,low_kernel h⟩
  have hq : qb (-low z) = 0 := by simp [qb,show bdot (low z) (low z) = 0 from low_null h]
  refine ⟨hq,?_⟩
  ext i j
  simp [signed,Pop,transverse h,trace_free h,hq]

lemma signed_high (a : Bool) :
    qb (signed a north) = 0 ∧ Pop (signed a north) plus = 0 := by
  cases a
  · exact ⟨north_null,high_kernel⟩
  exact ⟨by simp [signed,qb,show bdot north north = 0 from north_null],south_kernel⟩

lemma killed_on_kernel {Φ : TensorTest} (h : ∀ e n U V W,
    qb e = 0 → qb n = 0 → IsSymmM U → IsSymmM V → IsSymmM W →
    Pop e U = 0 → Pop n V = 0 → Pop n W = 0 → Φ e n U V W = 0) : Killed Φ := by
  apply killed_by_germ (f := fun _ => 0) _ contDiffAt_const
  · simp [harmonic,rayJet]
  filter_upwards [inside] with z hz
  have h' (a b : Bool) : Φ (signed a (low z)) (signed b north) (wave z) plus plus = 0 :=
    h _ _ _ _ _ (signed_low a hz).1 (signed_high b).1 (wave_symmetric z)
      plus_symmetric plus_symmetric (signed_low a hz).2 (signed_high b).2 (signed_high b).2
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk]
  have h₁ := h' false false
  have h₂ := h' false true
  have h₃ := h' true false
  have h₄ := h' true true
  simp [signed] at h₁ h₂ h₃ h₄
  simp [h₁,h₂,h₃,h₄]

open Spec

theorem constraints (F : Cov 4 → Cov 4 → Tri 4)
    (h : ∀ e n, qb e = 0 → qb n = 0 →
      IdealJ₁ e (F e n) ∨ IdealJ₂ n (F e n) ∨ IdealJ₃ n (F e n)) :
    Killed (fun e n U V W => F e n U V W) := by
  apply killed_on_kernel
  intro e n U V W he hn _ _ _ hU hV hW
  rcases h e n he hn with ⟨T,ht⟩ | ⟨T,ht⟩ | ⟨T,ht⟩ <;> simp [ht,hU,hV,hW]

def sample (Φ : TensorTest) (a b : Bool) (z : Plane) :=
  Φ (signed a (low z)) (signed b north) (wave z) plus plus

def Smooth (Φ : TensorTest) : Prop :=
  ∀ a b, ContDiffAt ℝ 4 (sample Φ a b) 0

lemma radial_factor {Φ : TensorTest} {f : Plane → ℂ}
    (hf : ContDiffAt ℝ 4 f 0)
    (h : lobes Φ =ᶠ[𝓝 0] fun z => rho z • f z) : Killed Φ :=
  killed_by_germ h ((show ContDiffAt ℝ 4 rho 0 by unfold rho; fun_prop).smul hf)
    (harmonic_radial hf)

theorem mixed_contraction {Φ : TensorTest} (hf : Smooth Φ) :
    Killed (fun e n U V W => bdot e n • Φ e n U V W) := by
  let f := fun z => sample Φ false false z - sample Φ false true z +
    sample Φ true false z - sample Φ true true z
  have hc : ContDiffAt ℝ 4 f 0 :=
    (((hf _ _).sub (hf _ _)).add (hf _ _)).sub (hf _ _)
  have hd : ContDiffAt ℝ 4 d 0 := (smooth_d (z := 0) (by norm_num [rho])).of_le (by simp)
  apply radial_factor (f := fun z => (-d z / 2) • f z) ((hd.neg.div_const 2).smul hc)
  filter_upwards [inside] with z hz
  have he : bdot (low z) north = rho z * (-d z / 2) := by
    rw [pair_north]
    linarith only [d_rho hz]
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk,bdot_neg_left,bdot_neg_right,he,
    neg_neg,sample,f,signed,Bool.false_eq_true,↓reduceIte,mul_smul,neg_smul,smul_sub,smul_add]
  abel

theorem mixed_symbol {Φ : TensorTest} (hf : Smooth Φ) :
    Killed (fun e n U V W => dP n e V W • Φ e n U V W) := by
  let Ψ : TensorTest := fun e n U V W => (-2:ℝ) • Φ e n U V W
  have hc : Smooth Ψ := fun a b => (contDiffAt_const (c := (-2:ℝ))).smul (hf a b)
  have h := mixed_contraction hc
  let T : TensorTest := fun e n U V W => bdot e n • Ψ e n U V W
  have hT : T ∈ tests := h.1
  apply killed_by_germ (f := lobes T) _ hT
  · have he := h.2 hT
    rw [current_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (by simp)
  filter_upwards with z
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk,T,Ψ,dP_neg_base,high_derivative,
    bdot_comm north,bdot_neg_right,← mul_smul]
  simp only [neg_mul,mul_neg,neg_neg,mul_comm (-2:ℝ)]

end VacuumTransport.Control3

end
