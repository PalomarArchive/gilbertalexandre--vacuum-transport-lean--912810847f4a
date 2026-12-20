module

public import VacuumTransport.Atlas.AngularField

/-!
# Joint test approximation on compact subsets of the cosphere

Products of smooth spatial functions and even continuous angular
functions approximate all continuous tests invariant under direction
reversal, uniformly over a compact base set.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

inductive Separated : (Xs m → ℝ) → Prop where
  | atom {f s : Rm m → ℝ} (hf : Smooth f) (hs : Continuous s) :
      Separated (fun z => f z.1 * s z.2)
  | add {F G : Xs m → ℝ} (hf : Separated F) (hg : Separated G) : Separated (fun z => F z + G z)

inductive EvenSep : (Xs m → ℝ) → Prop where
  | atom {f s : Rm m → ℝ} (hf : Smooth f) (hs : Continuous s) (hp : ∀ x, s (-x) = s x) :
      EvenSep (fun z => f z.1 * s z.2)
  | add {F G : Xs m → ℝ} (hf : EvenSep F) (hg : EvenSep G) : EvenSep (fun z => F z + G z)

variable {F G : Xs m → ℝ}

lemma EvenSep.continuous (h : EvenSep F) : Continuous F := by
  induction h with
  | atom hf hs =>
    exact (hf.continuous.comp continuous_fst).mul
      (hs.comp (continuous_subtype_val.comp continuous_snd))
  | add _ _ h₁ h₂ => exact h₁.add h₂

lemma Separated.even (h : Separated F) :
    EvenSep (fun z => F z + F (reverseDirection z)) := by
  induction h with
  | @atom f s hf hs =>
    simp only [reverseDirection_fst, reverseDirection_snd, ← mul_add]
    exact .atom hf (s := fun x => s x + s (-x)) (hs.add (hs.comp continuous_neg))
      (fun x => by rw [neg_neg, add_comm])
  | @add F G _ _ h₁ h₂ =>
    simp_rw [add_add_add_comm (F _) (G _) (F _) (G _)]
    exact .add h₁ h₂

lemma Separated.const (c : ℝ) : Separated (fun _ : Xs m => c) := by
  simpa using (Separated.atom (m := m) (f := fun _ => c) (s := fun _ => 1)
    contDiff_const continuous_const)

lemma Separated.mul_atom (h : Separated F) {f s : Rm m → ℝ} (hf : Smooth f)
    (hs : Continuous s) : Separated (fun z => F z * (f z.1 * s z.2)) := by
  induction h with
  | @atom g t hg ht =>
    simp_rw [mul_mul_mul_comm (g _) (t _) (f _) (s _)]
    exact .atom (hg.mul hf) (ht.mul hs)
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact .add h₁ h₂

lemma Separated.mul (h : Separated F) (g : Separated G) : Separated (fun z => F z * G z) := by
  induction g with
  | atom hf hs => exact h.mul_atom hf hs
  | add _ _ h₁ h₂ =>
    simp only [mul_add]
    exact .add h₁ h₂

def sepAlg (m : ℕ) : Subalgebra ℝ C(Xs m, ℝ) where
  carrier := {f | Separated (f : Xs m → ℝ)}
  zero_mem' := Separated.const 0
  one_mem' := Separated.const 1
  add_mem' hf hg := Separated.add hf hg
  mul_mem' hf hg := Separated.mul hf hg
  algebraMap_mem' c := Separated.const c

lemma sepAlg_separates (m : ℕ) : (sepAlg m).SeparatesPoints := by
  intro z w h
  by_cases hx : z.1 = w.1
  · have hn : ∃ i, (z.2 : Rm m) i ≠ (w.2 : Rm m) i := by
      by_contra! hz
      exact h (Prod.ext hx (Subtype.ext (by ext i; exact hz i)))
    obtain ⟨i,hi⟩ := hn
    let f : C(Xs m, ℝ) := ⟨fun z => lane i z.2,
      (lane_cont i).comp (continuous_subtype_val.comp continuous_snd)⟩
    have hm : f ∈ sepAlg m := by
      change Separated (fun z : Xs m => lane i z.2)
      simpa only [one_mul] using
        Separated.atom (f := fun _ => 1) contDiff_const (lane_cont i)
    exact ⟨_, ⟨f,hm,rfl⟩, hi⟩
  · have hn : ∃ i, z.1 i ≠ w.1 i := by
      by_contra! hz
      exact hx (by ext i; exact hz i)
    obtain ⟨i,hi⟩ := hn
    let f : C(Xs m, ℝ) := ⟨fun z => lane i z.1, (lane_cont i).comp continuous_fst⟩
    have hm : f ∈ sepAlg m := by
      change Separated (fun z : Xs m => lane i z.1)
      have hs : Smooth (lane i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      simpa only [mul_one] using Separated.atom (s := fun _ => 1) hs continuous_const
    exact ⟨_, ⟨f,hm,rfl⟩, hi⟩

theorem approx_even_sep {K : Set (Rm m)} (hK : IsCompact K) (hF : Continuous F)
    (hp : ∀ z, F (reverseDirection z) = F z) {ε : ℝ} (he : 0 < ε) :
    ∃ G, EvenSep G ∧ ∀ z : Xs m, z.1 ∈ K → |G z - F z| < ε := by
  let A := K ×ˢ (univ : Set (Sph m))
  have hA : IsCompact A := hK.prod isCompact_univ
  let H : C(Xs m, ℝ) := ⟨fun z => F z / 2, hF.div_const 2⟩
  obtain ⟨p,hm,hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (sepAlg_separates m) H hA (half_pos he)
  refine ⟨_, (show Separated (p : Xs m → ℝ) from hm).even, fun z hz => ?_⟩
  have h1 : |p z - F z / 2| < ε / 2 := hnear z ⟨hz,mem_univ _⟩
  have h2 : |p (reverseDirection z) - F (reverseDirection z) / 2| < ε / 2 :=
    hnear (reverseDirection z) ⟨hz,mem_univ _⟩
  rw [hp] at h2
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

lemma weighted_difference {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f g u : A → ℝ} (hu : Integrable u μ)
    (hf : Integrable (fun z => f z * u z) μ) (hg : Integrable (fun z => g z * u z) μ)
    {δ : ℝ} (he : ∀ z, u z ≠ 0 → |f z - g z| < δ) :
    |(∫ z, f z * u z ∂μ) - ∫ z, g z * u z ∂μ| ≤ δ * ∫ z, ‖u z‖ ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_sub hf hg, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.norm.const_mul δ) ?_
  filter_upwards with z
  by_cases hz : u z = 0
  · simp [hz]
  rw [← sub_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he z hz).le (norm_nonneg _)

lemma equal_of_even_sep {μ ν : Measure (Xs m)} {u v : Xs m → ℝ} {p : Xs m → Xs m}
    {K : Set (Rm m)} (hK : IsCompact K)
    (hu : Integrable u μ) (hv : Integrable v ν)
    (huK : ∀ z, u z ≠ 0 → z.1 ∈ K) (hvK : ∀ z, v z ≠ 0 → (p z).1 ∈ K)
    (huF : ∀ F : Xs m → ℝ, Continuous F → Integrable (fun z => F z * u z) μ)
    (hvF : ∀ F : Xs m → ℝ, Continuous F → Integrable (fun z => F (p z) * v z) ν)
    (he : ∀ G, EvenSep G → (∫ z, G z * u z ∂μ) = ∫ z, G (p z) * v z ∂ν)
    (hF : Continuous F) (hp : ∀ z, F (reverseDirection z) = F z) :
    (∫ z, F z * u z ∂μ) = ∫ z, F (p z) * v z ∂ν := by
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  let U := ∫ z, ‖u z‖ ∂μ
  let V := ∫ z, ‖v z‖ ∂ν
  have hb : Tendsto (fun n => δn n * U + δn n * V) atTop (𝓝 0) := by
    simpa using (tendsto_δn.mul_const U).add (tendsto_δn.mul_const V)
  obtain ⟨n,hδ⟩ := (hb.eventually (gt_mem_nhds hd)).exists
  obtain ⟨G,hG,hnear⟩ := approx_even_sep hK hF hp (δn_pos n)
  have h₁ := weighted_difference hu (huF G hG.continuous) (huF F hF)
    (fun z h => hnear z (huK z h))
  have h₂ := weighted_difference hv (hvF G hG.continuous) (hvF F hF)
    (fun z h => hnear (p z) (hvK z h))
  rw [abs_sub_comm, he G hG] at h₁
  exact hδ.not_ge ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))

end Transition

end VacuumTransport.Atlas
