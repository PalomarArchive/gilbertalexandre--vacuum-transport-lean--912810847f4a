module

public import VacuumTransport.VacuumSequence.LpGrowth

/-!
# L³ estimates for compact perturbations

Small amplitudes with uniformly bounded gradients are stable under
fixed smooth compact cutoffs. The order-one probe is bounded in L³,
while its commutator with a fixed cutoff converges to zero there.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset Mixed

lemma Cut.grad_eq (u : Cut m) (p : ℝ) :
    grad p u.sch = ∑ r, eLpNorm (u.diff r).fn (ENNReal.ofReal p) volume := by
  unfold grad
  exact sum_congr rfl fun r _ => by rw [← u.diff_sch r]; exact Cut.sn_eq _ _

lemma Cut.grad_three (u : Cut m) :
    grad 3 u.sch = ∑ r, eLpNorm (u.diff r).fn p3 volume := by
  simpa [p3] using u.grad_eq 3

/-- Componentwise estimates satisfied by every localized perturbation. -/
structure Controlled (u : ℕ → Cut m) : Prop where
  small : ∀ {p : ℝ≥0∞}, 0 < p → LNull p fun k => (u k).fn
  deriv : ∀ r, LBound p3 fun k => ((u k).diff r).fn

lemma Family.controlled [NeZero m] (S : Family m) (χ : Cut m) (P : FI m) :
    Controlled (fun k => S.comp χ k P) :=
  ⟨fun hp => S.comp_lp χ P hp, S.comp_gradient χ P⟩

variable {u v : ℕ → Cut m}

lemma grad_bound (h : ∀ r, LBound p3 (fun k => ((u k).diff r).fn)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ k, grad 3 (u k).sch ≤ C := by
  choose C hC h using h
  refine ⟨∑ r, C r, ENNReal.sum_ne_top.mpr fun r _ => hC r, fun k => ?_⟩
  rw [Cut.grad_three]
  exact sum_le_sum fun r _ => h r k

lemma grad_vanish (h : ∀ r, LNull p3 (fun k => ((u k).diff r).fn)) :
    Tendsto (fun k => grad 3 (u k).sch) atTop (𝓝 0) := by
  simp only [Cut.grad_three]
  simpa using tendsto_finsetSum (s := univ) fun r _ => (h r).zero

variable [NeZero m]

lemma A_bound (a : Angular m) (h : ∀ r, LBound p3 (fun k => ((u k).diff r).fn)) :
    LBound p3 (fun k => (u k).A a) := by
  obtain ⟨C,hC,h⟩ := grad_bound h
  obtain ⟨M,hM,hA⟩ := Cut.A_Lp a.smooth a.hom (p := 3) (by norm_num)
  refine ⟨M*C, ENNReal.mul_ne_top hM hC, fun k => ?_⟩
  simpa [p3] using (hA (u k)).trans (mul_le_mul_of_nonneg_left (h k) bot_le)

lemma A_vanish (a : Angular m) (h : ∀ r, LNull p3 (fun k => ((u k).diff r).fn)) :
    LNull p3 (fun k => (u k).A a) := by
  obtain ⟨M,hM,hA⟩ := Cut.A_Lp a.smooth a.hom (p := 3) (by norm_num)
  refine ⟨A_bound a (fun r => (h r).bound), ?_⟩
  have ht := ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
    (grad_vanish h) (Or.inr hM)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  exact fun k => by simpa [p3] using hA (u k)

/-- The commutator estimate at (3,3,3/2) with the actual gradient of its coefficient. -/
lemma comm_bound (a : Angular m) (c : Cut m) (hu : LBound p3 (fun k => (u k).fn)) :
    LBound dual3 (fun k => Cut.comm a c (u k)) := by
  obtain ⟨M,hM,h⟩ := Cut.M7 a.smooth a.hom (p₁ := 3) (p₂ := 3) (p₃ := 3/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hu.by_estimate (ENNReal.mul_ne_top hM (grad_ne_top 3 c.sch)) fun k => ?_
  simpa [p3,dual3,Cut.sn_eq] using h c (u k)

lemma comm_vanish (a : Angular m) (c : Cut m) (hu : LNull p6 (fun k => (u k).fn)) :
    LNull p3 (fun k => Cut.comm a c (u k)) := by
  obtain ⟨M,hM,h⟩ := Cut.M7 a.smooth a.hom (p₁ := 6) (p₂ := 6) (p₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hu.by_estimate (ENNReal.mul_ne_top hM (grad_ne_top 6 c.sch)) fun k => ?_
  simpa [p3,p6,Cut.sn_eq] using h c (u k)

lemma coeff_comm_vanish (a : Angular m)
    (hc : ∀ r, LNull p3 fun k => ((v k).diff r).fn) (hu : LBound p3 (fun k => (u k).fn)) :
    LNull dual3 (fun k => Cut.comm a (v k) (u k)) := by
  obtain ⟨M,hM,h⟩ := Cut.M7 a.smooth a.hom (p₁ := 3) (p₂ := 3) (p₃ := 3/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C,hC,hc'⟩ := grad_bound (fun r => (hc r).bound)
  obtain ⟨N,hN,hN'⟩ := hu
  have h1 : ∀ k, eLpNorm (Cut.comm a (v k) (u k)) dual3 volume ≤
      M * grad 3 (v k).sch * N := fun k => by
    have h' := h (v k) (u k)
    simp only [Cut.sn_eq, ENNReal.ofReal_ofNat] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (hN' k) bot_le)
  refine ⟨⟨M*C*N, ENNReal.mul_ne_top (ENNReal.mul_ne_top hM hC) hN, fun k =>
    (h1 k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc' k) bot_le) bot_le)⟩,?_⟩
  have ht := ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
    (grad_vanish hc) (Or.inr hM)
  rw [mul_zero] at ht
  have ht' := ENNReal.Tendsto.mul ht (Or.inr hN) tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le) h1

namespace Controlled

variable (hu : Controlled u)
include hu

omit [NeZero m] in
lemma sup : LNull ∞ (fun k => (u k).fn) := hu.small (by simp)
omit [NeZero m] in
lemma three : LNull p3 (fun k => (u k).fn) := hu.small (by norm_num [p3])
omit [NeZero m] in
lemma six : LNull p6 (fun k => (u k).fn) := hu.small (by norm_num [p6])
omit [NeZero m] in
lemma dual : LNull dual3 (fun k => (u k).fn) := hu.small (by norm_num [dual3])

lemma A (a : Angular m) : LBound p3 fun k => (u k).A a :=
  A_bound a hu.deriv

lemma comm (a : Angular m) (c : Cut m) : LNull p3 fun k => Cut.comm a c (u k) :=
  comm_vanish a c hu.six

omit [NeZero m] in
lemma mul (c : Cut m) : Controlled fun k => c.mul (u k).smooth := by
  refine ⟨fun {p} hp => (LBound.cut c ∞).mul_null (hu.small hp) hp, fun r => ?_⟩
  refine (((LBound.cut (c.diff r) ∞).mul hu.three.bound).add
    ((LBound.cut c ∞).mul (hu.deriv r))).congr fun k x => ?_
  exact (D_mul c.smooth (u k).smooth r x).symm

end Controlled
end VacuumTransport.Microlocal.VacuumSequence
