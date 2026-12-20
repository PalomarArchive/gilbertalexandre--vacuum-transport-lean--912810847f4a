module

public import VacuumTransport.HarmonicAnalysis.HighSlotTransfer

/-!
# Uniform derivative control for the high-slot exchange error

Composition with fixed smooth angular coordinates and multiplication by
fixed cutoffs preserve uniform finite-order bounds. Passing from joint
to spatial derivatives costs only restriction to an isometric subspace.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


namespace Transfer


variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {N : ℕ} {B D : ℝ} {x : X} {f : X → Y}

structure Controlled (N : ℕ) (B : ℝ) (f : X → Y) (x : X) : Prop where
  regular : ContDiffAt ℝ N f x
  bound : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f x‖ ≤ B

lemma Controlled.nonneg (h : Controlled N B f x) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _))

lemma neighborhood (hf : ContDiffAt ℝ N f x) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ N f s := by
  obtain ⟨u, hu, h⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp hu
  exact ⟨s,ho,hx,h.mono hs⟩

lemma compact_control {K : Set X} (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ N f x) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, Controlled N D f x := by
  have h (i : Fin (N+1)) : ∃ D, ∀ x ∈ K, ‖iteratedFDeriv ℝ i.val f x‖ ≤ D := by
    apply hK.exists_bound_of_continuousOn
    exact fun x hx => ((hf x hx).continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).continuousWithinAt
  choose D hD using h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range D
  refine ⟨max 1 C,le_max_left _ _,fun x hx => ⟨hf x hx,fun i hi => ?_⟩⟩
  let j : Fin (N+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (hD j x hx).trans ((hC (mem_range_self j)).trans (le_max_right _ _))

lemma Controlled.comp {g : Y → Z} (hg : Controlled N B g (f x))
    (hf : Controlled N D f x) (hD : 1 ≤ D) :
    Controlled N (N.factorial * D ^ N * B) (g ∘ f) x := by
  obtain ⟨u,hu,hx,h⟩ := neighborhood hf.regular
  obtain ⟨t,ht,hfx,h'⟩ := neighborhood hg.regular
  let s := u ∩ f ⁻¹' t
  have hs : IsOpen s := h.continuousOn.isOpen_inter_preimage hu ht
  have hx' : x ∈ s := ⟨hx,hfx⟩
  refine ⟨hg.regular.comp x hf.regular,fun i hi => ?_⟩
  have hbound := norm_iteratedFDerivWithin_comp_le h' (h.mono (show s ⊆ u from inter_subset_left))
    (n := i) (by exact_mod_cast hi) ht.uniqueDiffOn hs.uniqueDiffOn
    (fun _ hy => hy.2) hx' (C := B) (D := D)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j ht hfx]
      exact hg.bound j (hj.trans hi))
    (fun j hj hj' => by
      rw [iteratedFDerivWithin_of_isOpen j hs hx']
      exact (hf.bound j (hj'.trans hi)).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_of_isOpen i hs hx'] at hbound
  apply hbound.trans
  rw [mul_right_comm]
  have hB := hg.nonneg
  gcongr

lemma Controlled.sub {g : X → Y} (hf : Controlled N B f x) (hg : Controlled N D g x) :
    Controlled N (B+D) (f-g) x := by
  refine ⟨hf.regular.sub hg.regular,fun i hi => ?_⟩
  rw [iteratedFDeriv_sub_apply (hf.regular.of_le (by exact_mod_cast hi))
    (hg.regular.of_le (by exact_mod_cast hi))]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound i hi) (hg.bound i hi))

lemma Controlled.linear (hf : Controlled N B f x) (L : Y →L[ℝ] Z) :
    Controlled N (‖L‖ * B) (L ∘ f) x := by
  refine ⟨L.contDiff.contDiffAt.comp x hf.regular,fun i hi => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left hf.regular (by exact_mod_cast hi)).trans
    (mul_le_mul_of_nonneg_left (hf.bound i hi) (norm_nonneg _))

lemma Controlled.mul {f g : X → ℂ} (hf : Controlled N B f x) (hg : Controlled N D g x) :
    Controlled N ((2:ℝ) ^ N * B * D) (fun y => f y * g y) x := by
  obtain ⟨u,hu,hx,h⟩ := neighborhood hf.regular
  obtain ⟨v,hv,hx',h'⟩ := neighborhood hg.regular
  have hs := hu.inter hv
  have hmem : x ∈ u ∩ v := ⟨hx,hx'⟩
  refine ⟨hf.regular.mul hg.regular,fun i hi => ?_⟩
  have ht := norm_iteratedFDerivWithin_mul_le (h.mono inter_subset_left)
    (h'.mono inter_subset_right) hs.uniqueDiffOn hmem (n := i) (by exact_mod_cast hi)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hmem] at ht
  have hB := hf.nonneg
  have hD := hg.nonneg
  refine ht.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * B * D := by
      apply Finset.sum_le_sum
      intro j hj
      gcongr
      · exact hf.bound _ ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)
      · exact hg.bound _ ((Nat.sub_le _ _).trans hi)
    _ = (2:ℝ)^i * B * D := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      norm_cast
    _ ≤ _ := by gcongr; norm_num


lemma spatial {F : ℝ → X → Y} {t : ℝ}
    (h : ContDiffAt ℝ N (Function.uncurry F) (t,x)) (i : ℕ) (hi : i ≤ N) :
    iteratedFDeriv ℝ i (F t) x =
      (iteratedFDeriv ℝ i (Function.uncurry F) (t,x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ X) := by
  let L := ContinuousLinearMap.inr ℝ ℝ X
  let G := fun p : ℝ × X => Function.uncurry F ((t,0) + p)
  have he (y : X) : (t,0) + L y = (t,y) := by simp [L,Prod.mk_add_mk]
  have hG : ContDiffAt ℝ N G (L x) := by
    have h' : ContDiffAt ℝ N (Function.uncurry F) ((t,0) + L x) := by rwa [he]
    exact h'.comp (f := fun p => (t,0)+p) (L x) (by fun_prop)
  obtain ⟨s,hs,hx,hg⟩ := neighborhood hG
  have hs' := hs.preimage L.continuous
  have hd := L.iteratedFDerivWithin_comp_right hg hs.uniqueDiffOn
    hs'.uniqueDiffOn hx (i := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hs' (show x ∈ L ⁻¹' s from hx),
    iteratedFDerivWithin_of_isOpen i hs hx] at hd
  have heq : G ∘ L = F t := by
    funext y
    simp only [Function.comp_apply,G,he,Function.uncurry]
  rw [heq] at hd
  unfold G at hd
  rw [iteratedFDeriv_comp_add_left,he] at hd
  exact hd

lemma parameter_gain {F : ℝ → X → Y} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, Controlled (N+1) B (Function.uncurry F) (u,x))
    (h0 : F 0 = 0) (i : ℕ) (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (F t) x‖ ≤ B*t := by
  let K := Icc 0 t ×ˢ ({x} : Set X)
  have hK : Convex ℝ K := (convex_Icc (0:ℝ) t).prod (convex_singleton x)
  have hu (q : ℝ × X) (hq : q ∈ K) :
      Controlled (N+1) B (Function.uncurry F) q := by
    rcases q with ⟨u,y⟩
    have he : y = x := hq.2
    subst y
    exact h u hq.1
  have hdf (q : ℝ × X) (hq : q ∈ K) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ i (Function.uncurry F)) q :=
    (hu q hq).regular.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_of_le hi)
  have hb (q : ℝ × X) (hq : q ∈ K) :
      ‖fderiv ℝ (iteratedFDeriv ℝ i (Function.uncurry F)) q‖ ≤ B := by
    rw [norm_fderiv_iteratedFDeriv]
    exact (hu q hq).bound (i+1) (by omega)
  have hm := hK.norm_image_sub_le_of_norm_fderiv_le hdf hb
    (show ((0:ℝ),x) ∈ K from ⟨left_mem_Icc.mpr ht,rfl⟩)
    (show (t,x) ∈ K from ⟨right_mem_Icc.mpr ht,rfl⟩)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,
    max_eq_left (norm_nonneg _),Real.norm_of_nonneg ht] at hm
  have he : iteratedFDeriv ℝ i (F t) x - iteratedFDeriv ℝ i (F 0) x =
      (iteratedFDeriv ℝ i (Function.uncurry F) (t,x) -
        iteratedFDeriv ℝ i (Function.uncurry F) (0,x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ X) := by
    rw [spatial (h t (right_mem_Icc.mpr ht)).regular i (by omega),
      spatial (h 0 (left_mem_Icc.mpr ht)).regular i (by omega)]
    rfl
  rw [h0,iteratedFDeriv_zero,Pi.zero_apply,sub_zero] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply le_trans _ hm
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ X)

end Transfer

end VacuumTransport
