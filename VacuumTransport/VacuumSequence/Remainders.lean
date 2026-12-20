module

public import VacuumTransport.VacuumSequence.SkewProbe

/-!
# Integrated remainders

A remainder is an integrable sequence whose integral tends to zero.
Strong L¹ errors are sufficient, but here integration by parts and
skewness also give small integrals without pointwise absolute bounds.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

structure Remainder (f : ℕ → Rm m → ℝ) : Prop where
  integrable : ∀ k, Integrable (f k)
  limit : Tendsto (fun k => ∫ x, f k x) atTop (𝓝 0)

variable {f g : ℕ → Rm m → ℝ}

lemma LNull.rem (h : LNull 1 f) : Remainder f := ⟨h.bound.integral, h.integral⟩

namespace Remainder

lemma congr (hf : Remainder f) (h : ∀ k x, f k x = g k x) : Remainder g :=
  funext (fun k => funext (h k)) ▸ hf

lemma of_integral {f g : ℕ → Rm m → ℝ} (hf : Remainder f) (hgi : ∀ k, Integrable (g k))
    (h : ∀ k, (∫ x, f k x) = ∫ x, g k x) : Remainder g := ⟨hgi,hf.limit.congr h⟩

lemma add (hf : Remainder f) (hg : Remainder g) :
    Remainder fun k x => f k x + g k x := by
  refine ⟨fun k => (hf.integrable k).add (hg.integrable k), ?_⟩
  have ht := hf.limit.add hg.limit
  rw [add_zero] at ht
  exact ht.congr fun k => (integral_add (hf.integrable k) (hg.integrable k)).symm

lemma sub (hf : Remainder f) (hg : Remainder g) :
    Remainder fun k x => f k x - g k x := by
  refine ⟨fun k => (hf.integrable k).sub (hg.integrable k), ?_⟩
  have ht := hf.limit.sub hg.limit
  rw [sub_zero] at ht
  exact ht.congr fun k => (integral_sub (hf.integrable k) (hg.integrable k)).symm

lemma scale (hf : Remainder f) (c : ℝ) : Remainder fun k x => c * f k x := by
  refine ⟨fun k => (hf.integrable k).const_mul _, ?_⟩
  have ht := hf.limit.const_mul c
  rw [mul_zero] at ht
  exact ht.congr fun _ => (integral_const_mul _ _).symm

lemma sum {ι : Type*} [Fintype ι] {u : ι → ℕ → Rm m → ℝ}
    (h : ∀ i, Remainder (u i)) : Remainder fun k x => ∑ i, u i k x := by
  refine ⟨fun k => integrable_finsetSum _ (fun i _ => (h i).integrable k), ?_⟩
  have ht := tendsto_finsetSum (s := univ) fun i _ => (h i).limit
  rw [sum_const_zero] at ht
  exact ht.congr fun k => (integral_finsetSum _ (fun i _ => (h i).integrable k)).symm

lemma limit_sub (hf : ∀ k, Integrable (f k)) (hg : ∀ k, Integrable (g k))
    (h : Remainder fun k x => f k x - g k x) :
    Tendsto (fun k => (∫ x, f k x) - ∫ x, g k x) atTop (𝓝 0) :=
  h.limit.congr fun k => integral_sub (hf k) (hg k)

end Remainder

variable [NeZero m]

namespace Controlled

variable {u v w : ℕ → Cut m} (hu : Controlled u) (a : Angular m) (c : Cut m)

include hu

/-- Commuting the fixed cutoff past the differentiated multiplier costs a
bounded term in the dual space. -/
lemma A_mul_error (r : Fin m) :
    LBound dual3 fun k x => ((c.mul (u k).smooth).diff r).A a x -
      c x * ((u k).diff r).A a x := by
  have h1 := comm_bound a (c.diff r) hu.three.bound
  have h2 := (LBound.cut (c.diff r) p3).mul (r := dual3) (hu.A a)
  have h3 := comm_bound a c (u := fun k => (u k).diff r) (hu.deriv r)
  refine ((h1.add h2).add h3).congr fun k x => ?_
  rw [Cut.A_mul_diff]
  simp only [Cut.comm]
  ring

omit [NeZero m] in
lemma cut_deriv (r : Fin m) :
    LNull p3 fun k x => D r (c.mul (u k).smooth) x - c x * D r (u k) x := by
  refine ((LBound.cut (c.diff r) ∞).mul_null (r := p3) hu.three).congr fun k x => ?_
  change D r c x * _ = D r (fun y => c y * u k y) x - _
  rw [D_mul c.smooth (u k).smooth]
  ring

/-- A slot with no derivative acting on the probe. -/
lemma first_slot (hv : Controlled v) (hw : Controlled w) (r s : Fin m) :
    LNull 1 fun k x =>
      (c.mul (u k).smooth).A a x * D r (c.mul (v k).smooth) x * D s (c.mul (w k).smooth) x -
      c x ^ 3 * ((u k).A a x * D r (v k) x * D s (w k) x) := by
  have hcu := (LBound.cut c ∞).mul (r := p3) (hu.A a)
  have hcv := (LBound.cut c ∞).mul (r := p3) (hv.deriv r)
  have h1 := ((hu.comm a c).mul (r := dual3) ((hv.mul c).deriv r)).mul (r := 1)
    ((hw.mul c).deriv s)
  have h2 := (hcu.mul_null (r := dual3) (hv.cut_deriv c r)).mul (r := 1) ((hw.mul c).deriv s)
  have h3 := (hcu.mul (r := dual3) hcv).mul_null (r := 1) (hw.cut_deriv c s)
  refine ((h1.add h2).add h3).congr fun k x => ?_
  simp only [Cut.comm, Cut.diff]
  ring

/-- Integration by parts in the term with two undifferentiated
perturbations. It avoids any second derivative bound on the sequence. -/
lemma two_amplitudes (hv : Controlled v) (hw : Controlled w) (r : Fin m) :
    Remainder fun k x => c x * u k x * v k x * ((w k).diff r).A a x := by
  let z := fun k => (c.mul (u k).smooth).mul (v k).smooth
  have h1 := ((LBound.cut (c.diff r) p3).mul_null (r := dual3) hu.three).mul (r := dual3)
    hv.sup.bound
  have h2 := ((LBound.cut c p3).mul (r := dual3) (hu.deriv r)).mul_null (r := dual3) hv.sup
  have h3 := ((LBound.cut c p3).mul_null (r := p3) hu.sup).mul (r := dual3) (hv.deriv r)
  have hz : LNull dual3 (fun k x => D r (z k) x) := by
    refine ((h1.add h2).add h3).congr fun k x => ?_
    simp only [z, Cut.mul, Cut.diff, D_mul (c.smooth.mul (u k).smooth) (v k).smooth,
      D_mul c.smooth (u k).smooth]
    ring
  refine (((hz.mul (hw.A a)).rem.scale (-1))).of_integral
    (fun k => (z k).left (((w k).diff r).smooth_A a).continuous) (fun k => ?_)
  have he := (z k).ibp ((w k).smooth_A a) r
  simp only [Cut.A_diff] at he
  rw [integral_const_mul, neg_one_mul, ← he]
  rfl


lemma second_slot (hv : Controlled v) (hw : Controlled w) (b : Cut m) (r s : Fin m) :
    Remainder fun k x => b x *
      ((c.mul (u k).smooth) x * D r (c.mul (v k).smooth) x *
        ((c.mul (w k).smooth).diff s).A a x -
        c x ^ 3 * (u k x * D r (v k) x * ((w k).diff s).A a x)) := by
  let z := b.mul ((c.smooth.mul c.smooth).mul (c.diff r).smooth)
  have h1 := hu.two_amplitudes a z hv hw s
  have h2 := ((hu.mul c).sup.mul (r := p3) ((hv.mul c).deriv r)).mul (r := 1)
    (hw.A_mul_error a c s)
  refine (h1.add ((LBound.cut b ∞).mul_null h2).rem).congr fun k x => ?_
  simp only [Cut.diff, z, Cut.mul, D_mul c.smooth (v k).smooth]
  ring

lemma skew_slots (hv : Controlled v) (hw : Controlled w) (φ : Cut m) (r s : Fin m) :
    LNull 1 fun k x =>
      (skew a c φ (u k) x * D r (v k) x * D s (w k) x +
        2 * (u k x * D r (v k) x * D s (skew a c φ (w k)) x)) -
      (c x * φ x) * ((u k).A a x * D r (v k) x * D s (w k) x +
        2 * (u k x * D r (v k) x * ((w k).diff s).A a x)) := by
  have h1 := ((hu.skew_error a c φ).mul (r := dual3) (hv.deriv r)).mul (r := 1) (hw.deriv s)
  have h2 := (hu.sup.mul (r := p3) (hv.deriv r)).mul (r := 1) (hw.derivative_error a c φ s)
  refine (h1.add ((LBound.const 2).mul_null (r := 1) h2)).congr fun k x => ?_
  simp only [Cut.diff]
  ring

end Controlled
end VacuumTransport.Microlocal.VacuumSequence
