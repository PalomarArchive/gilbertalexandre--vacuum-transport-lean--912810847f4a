module

public import VacuumTransport.Controls.BeatPullbackKernel
public import VacuumTransport.HarmonicAnalysis.AngularPrincipal
public import VacuumTransport.VacuumSequence.CubeDifference

/-!
# Angular isolation of a fixed-gap beat

The tests are smooth ambient functions. Their supports can be made
arbitrarily small around the two positive axial directions while avoiding
the nearby mixed direction and all unwanted signed packets.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open Microlocal Microlocal.VacuumSequence FlatCubic

local notation "E" => Rm 4
local notation "S" => 𝓢(E, ℂ)

variable {t r : ℝ}


open SquareModes

local notation "ω" => SquareModes.freq

lemma ev_unit (a : Fin 4) : ‖(ev a : E)‖ = 1 := by simp [ev]

lemma dir_A (ht : 0 < t) : dirN (A t) = ev 2 := by
  rw [A,dirN_smul ht,dirN,ev_unit,inv_one,one_smul]

lemma dir_B : dirN B = B := by rw [B,dirN,ev_unit,inv_one,one_smul]

private lemma identify {i : Label} (ht : 0 < t) (a : Fin 4)
    (h : dirN (ω t i) = ev a) :
    ω t i = ‖ω t i‖ • (ev a : E) := by
  rw [← h,dirN,smul_inv_smul₀ (norm_ne_zero_iff.mpr (ne_zero ht.ne' i))]

private lemma identify_A (ht : 0 < t) (i : Label)
    (h : dirN (ω t i) = ev 2) : i = (0,true) := by
  have he := identify ht 2 h
  have hz := congrArg (fun v : E => v 1) he
  have hp : 0 < ω t i 2 := by
    rw [he]
    simpa [ev] using norm_pos_iff.mpr (ne_zero ht.ne' i)
  rcases i with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [SquareModes.freq,base,A,B,C,ev] at hz hp ⊢
  linarith

private lemma identify_B (ht : 0 < t) (i : Label)
    (h : dirN (ω t i) = B) : i = (1,true) := by
  have he := identify ht 1 h
  have hz := congrArg (fun v : E => v 2) he
  have hp : 0 < ω t i 1 := by
    rw [he]
    simpa [ev] using norm_pos_iff.mpr (ne_zero ht.ne' i)
  rcases i with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [SquareModes.freq,base,A,B,C,ev,ht.ne'] at hz hp ⊢
  linarith

private lemma isolate {x : E} {i : Label} (hr : 0 < r) (hx : dirN (ω t i) = x)
    (h : ∀ k : Label, dirN (ω t k) = x → k = i) :
    ∃ f : Cut 4, tsupport f.fn ⊆ ball x r ∧
      (∀ y, f y ∈ Icc (0:ℝ) 1) ∧
      ∀ k : Label, f (dirN (ω t k)) = if k = i then 1 else 0 := by
  let bad := (fun k : Label => dirN (ω t k)) '' {k | k ≠ i}
  have hc : IsClosed bad := ((Set.toFinite _).image _).isClosed
  have hn : x ∉ bad := by
    rintro ⟨k,hk,hx'⟩
    exact hk (h k hx')
  obtain ⟨f,hf,hg,hb⟩ := plateau_in (isCompact_singleton (x := x))
    (isOpen_ball.sdiff hc) (singleton_subset_iff.mpr ⟨mem_ball_self hr,hn⟩)
  refine ⟨f,hf.trans sdiff_subset,hb,fun k => ?_⟩
  split
  · next hk =>
    rw [hk,hx]
    exact interior_subset (hg (mem_singleton _))
  · next hk =>
    by_contra hn'
    exact (hf (subset_tsupport _ hn')).2 ⟨k,hk,rfl⟩

/-- The two directions are selected by an arbitrarily small pair
of smooth, compactly supported, real cutoffs. -/
structure Isolates (t r : ℝ) (Ψ : AngularFn 4) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry Ψ.val)
  low : ∀ e n, Ψ.val e n ≠ 0 → e ∈ ball (ev 2) r
  high : ∀ e n, Ψ.val e n ≠ 0 → n ∈ ball B r
  range : ∀ e n, Ψ.val e n ∈ Icc (0 : ℝ) 1
  values : ∀ i k : Label, Ψ.val (dirN (ω t i)) (dirN (ω t k)) =
    if i = (0,true) ∧ k = (1,true) then 1 else 0

theorem test_exists (ht : 0 < t) (hr : 0 < r) : ∃ Ψ : AngularFn 4, Isolates t r Ψ := by
  obtain ⟨f,hf,rf,hA⟩ := isolate (t := t) (i := (0,true)) hr (dir_A ht) (identify_A ht)
  obtain ⟨g,hg,rg,hB⟩ := isolate (t := t) (i := (1,true)) hr dir_B (identify_B ht)
  have hs : ContDiff ℝ ∞ (fun p : E × E => f p.1 * g p.2) :=
    (f.smooth.comp contDiff_fst).mul (g.smooth.comp contDiff_snd)
  refine ⟨⟨fun e n => f e * g n,hs.contDiffOn⟩,hs,?_,?_,?_,?_⟩
  · exact fun _ _ h => hf (subset_tsupport _ (left_ne_zero_of_mul h))
  · exact fun _ _ h => hg (subset_tsupport _ (right_ne_zero_of_mul h))
  · intro e n
    exact ⟨mul_nonneg (rf e).1 (rg n).1, (mul_le_of_le_one_left (rg n).1 (rf e).2).trans (rg n).2⟩
  · intro i k
    simp only [hA,hB]
    split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto

end VacuumTransport.Beats.Exchange
