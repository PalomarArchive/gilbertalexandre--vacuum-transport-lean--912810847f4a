module

public import VacuumTransport.Atlas.SourceLimit

/-!
# Separated symbols realized on a common chart

The atoms are smooth source fields with prescribed angular Fourier
multipliers, pulled back and multiplied by compact tests in the new
chart. Finite linear combinations are compared by their actual
equivalence in the limiting defect norm.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ComplexOrder ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable [NeZero m] {T : Transition m} {S : Source m}
  {F G : Xs m → ℝ} {u v : ℕ → L2 m} {P Q : FI m}

structure Supported (T : Transition m) (F : Xs m → ℝ) : Prop where
  cont : Continuous F
  compact : HasCompactSupport F
  sub : tsupport F ⊆ Prod.fst ⁻¹' T.e.target

namespace Supported

omit [NeZero m] in
lemma zero (T : Transition m) : T.Supported (fun _ => 0) :=
  ⟨continuous_const, by simp [HasCompactSupport], by simp⟩

omit [NeZero m] in
lemma mul (h : T.Supported F) (hg : ContinuousOn G (Prod.fst ⁻¹' T.e.target)) :
    T.Supported (fun z => F z * G z) := by
  refine ⟨supported_continuous (isClosed_tsupport F)
    (T.e.open_target.preimage continuous_fst) h.sub (h.cont.continuousOn.mul hg)
    ((subset_tsupport _).trans tsupport_mul_subset_left), h.compact.mul_right,
    tsupport_mul_subset_left.trans h.sub⟩

omit [NeZero m] in
lemma add (h : T.Supported F) (g : T.Supported G) :
    T.Supported (fun z => F z + G z) :=
  ⟨h.cont.add g.cont, h.compact.add g.compact,
    (tsupport_add _ _).trans (union_subset h.sub g.sub)⟩

omit [NeZero m] in
lemma scale (h : T.Supported F) (c : ℝ) :
    T.Supported (fun z => c * F z) := by
  simp_rw [mul_comm c]
  exact h.mul continuousOn_const

lemma int (h : T.Supported F) (S : Source m) (P Q : FI m) :
    Integrable (fun z => F z * S.D P Q z) S.τ := S.int_mul P Q h.cont h.compact

omit [NeZero m] in
lemma atom (a : Test T) {s : Rm m → ℝ} (hs : Continuous s) :
    T.Supported (fun z => a.weight z.1 * s z.2) := by
  let K := a.K ×ˢ (univ : Set (Sph m))
  have hc : IsCompact K := a.K_compact.prod isCompact_univ
  have h : Function.support (fun z : Xs m => a.weight z.1 * s z.2) ⊆ K := by
    intro z hz
    exact ⟨a.weight_supp (fun h => hz (by simp [h])), mem_univ _⟩
  exact ⟨(a.weight_continuous.comp continuous_fst).mul
    (hs.comp (continuous_subtype_val.comp continuous_snd)),
    .of_support_subset_isCompact hc h,
    (closure_minimal h hc.isClosed).trans (fun _ hz => a.K_sub hz.1)⟩

end Supported

/-- The symbol `F` and the actual sequence `u` are built in parallel.
The first argument records the component in the original chart. -/
inductive Generated (T : Transition m) (S : Source m) (P : FI m) :
    (Xs m → ℝ) → (ℕ → L2 m) → Prop where
  | zero : Generated T S P (fun _ => 0) (fun _ => 0)
  | atom (a : Test T) {s : Rm m → ℝ} (hs : Continuous s)
      {f : ℕ → Rm m → ℂ} (hf : ∀ k, Smooth (f k))
      (he : ∀ k, ⇑(ang s (S.u P k)) =ᵐ[volume] f k) :
      Generated T S P (fun z => a.weight z.1 * s z.2)
        (fun k => (a.pulled (hf k)).toLp 2)
  | add {F G : Xs m → ℝ} {u v : ℕ → L2 m} (hf : Generated T S P F u) (hg : Generated T S P G v) :
      Generated T S P (fun z => F z + G z) (fun k => u k + v k)
  | scale (c : ℝ) {F : Xs m → ℝ} {u : ℕ → L2 m} (hf : Generated T S P F u) :
      Generated T S P (fun z => c * F z) (fun k => (c : ℂ) • u k)

namespace Generated

theorem supported (h : T.Generated S P F u) : T.Supported F := by
  induction h with
  | zero => exact .zero _
  | atom a hs => exact .atom a hs
  | add _ _ hf hg => exact hf.add hg
  | scale c _ hf => exact hf.scale c

lemma sum {ι : Type*} (I : Finset ι) {f : ι → Xs m → ℝ} {w : ι → ℕ → L2 m}
    (h : ∀ i, T.Generated S P (f i) (w i)) :
    T.Generated S P (fun z => ∑ i ∈ I, f i z) (fun k => ∑ i ∈ I, w i k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma grad (a : Test T) (S : Source m) (P : FI m) (j : Fin m) :
    T.Generated S P (fun z => a.weight z.1 * lane j z.2)
      (fun k => (a.pulled ((dS (S.field P k) j).smooth ⊤)).toLp 2) := by
  refine Generated.atom a (lane_cont j) (fun k => (dS (S.field P k) j).smooth ⊤) fun k => ?_
  change ⇑(R j (S.u P k)) =ᵐ[volume] _
  rw [← S.grad_eq P j k]
  exact (dS (S.field P k) j).coeFn_toLp 2 volume

end Generated

def PairLimit (S : Source m) (P Q : FI m) (F G : Xs m → ℝ) (u v : ℕ → L2 m) : Prop :=
  Tendsto (fun k => ip (u k) (v k)) atTop
    (𝓝 (∫ z, F z * G z * S.D P Q z ∂S.τ))

namespace PairLimit

lemma atom (a b : Test T) {s t : Rm m → ℝ} (hs : Continuous s) (ht : Continuous t)
    {f g : ℕ → Rm m → ℂ} (hf : ∀ k, Smooth (f k)) (hg : ∀ k, Smooth (g k))
    (hx : ∀ k, ⇑(ang s (S.u P k)) =ᵐ[volume] f k)
    (hy : ∀ k, ⇑(ang t (S.u Q k)) =ᵐ[volume] g k) :
    PairLimit S P Q (fun z => a.weight z.1 * s z.2) (fun z => b.weight z.1 * t z.2)
      (fun k => (a.pulled (hf k)).toLp 2) (fun k => (b.pulled (hg k)).toLp 2) := by
  have hl := S.limit P Q (a.weight_continuous.mul b.weight_continuous)
    (a.weight_compact.mul_right) hs ht
  unfold PairLimit
  simp only [ip, a.inner_pulled b _ _ (hx _) (hy _)]
  simp only [Pi.mul_apply, ip] at hl
  simp_rw [mul_mul_mul_comm (a.weight _) (s _) (b.weight _)]
  exact hl

lemma flip (h : PairLimit S P Q F G u v) : PairLimit S Q P G F v u := by
  have he : (∫ z, G z * F z * S.D Q P z ∂S.τ) =
      ∫ z, F z * G z * S.D P Q z ∂S.τ := by
    apply integral_congr_ae
    filter_upwards [S.H.MD.psd] with z hz
    have hz' : conj (S.H.MD.D z Q P) = S.H.MD.D z P Q := congrFun (congrFun hz.isHermitian P) Q
    rw [mul_comm (G z), Source.D, Source.D, ← hz', Complex.conj_re]
  unfold PairLimit
  rw [he]
  apply h.congr'
  filter_upwards with k
  rw [ip, ip, ← inner_conj_symm (𝕜 := ℂ) (v k) (u k), Complex.conj_re]

lemma zero : PairLimit S P Q (fun _ => 0) G (fun _ => 0) v := by
  simp [PairLimit, ip]

lemma add {F' : Xs m → ℝ} {u' : ℕ → L2 m}
    (h : PairLimit S P Q F G u v) (h' : PairLimit S P Q F' G u' v)
    (hf : T.Supported F) (hf' : T.Supported F') (hg : T.Supported G) :
    PairLimit S P Q (fun z => F z + F' z) G (fun k => u k + u' k) v := by
  unfold PairLimit
  simp only [ip, inner_add_left, Complex.add_re, add_mul]
  rw [integral_add ((hf.mul hg.cont.continuousOn).int S P Q)
    ((hf'.mul hg.cont.continuousOn).int S P Q)]
  exact Tendsto.add h h'

lemma scale (h : PairLimit S P Q F G u v) (c : ℝ) :
    PairLimit S P Q (fun z => c * F z) G (fun k => (c : ℂ) • u k) v := by
  unfold PairLimit
  simp only [ip, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    mul_assoc c, integral_const_mul]
  exact h.const_mul c

end PairLimit

theorem Generated.limit (hu : T.Generated S P F u) (hv : T.Generated S Q G v) :
    PairLimit S P Q F G u v := by
  induction hu with
  | zero => exact .zero
  | @atom a s hs f hf he =>
    apply PairLimit.flip
    induction hv with
    | zero => exact .zero
    | atom b ht hg hx => exact .atom b a ht hs hg hf hx he
    | add h₁ h₂ ih₁ ih₂ => exact ih₁.add ih₂ h₁.supported h₂.supported (.atom a hs)
    | scale c _ ih => exact ih.scale c
  | add h₁ h₂ ih₁ ih₂ => exact ih₁.add ih₂ h₁.supported h₂.supported hv.supported
  | scale c _ ih => exact ih.scale c

theorem Generated.norm_sq (hu : T.Generated S P F u) :
    Tendsto (fun k => ‖u k‖ ^ 2) atTop (𝓝 (∫ z, F z * F z * S.D P P z ∂S.τ)) := by
  have h := hu.limit hu
  simpa [PairLimit, ip, inner_self_eq_norm_sq_to_K, sq, Complex.mul_re] using h

theorem Generated.norm_limit (hu : T.Generated S P F u) :
    Tendsto (fun k => ‖u k‖) atTop
      (𝓝 (Real.sqrt (∫ z, F z * F z * S.D P P z ∂S.τ))) := by
  simpa using hu.norm_sq.sqrt

lemma Generated.bounded (hu : T.Generated S P F u) : ∃ C, ∀ k, ‖u k‖ ≤ C := by
  obtain ⟨C,hC⟩ := hu.norm_limit.bddAbove_range
  exact ⟨C, fun k => hC ⟨k,rfl⟩⟩

lemma Generated.sub {w : ℕ → L2 m} (hu : T.Generated S P F u) (hw : T.Generated S P G w) :
    T.Generated S P (fun z => F z - G z) (fun k => u k - w k) := by
  simpa [sub_eq_add_neg] using hu.add (hw.scale (-1))

/-- Equality of symbols entails strong equivalence on this sequence.
No coefficient decomposition is chosen for a symbol. -/
lemma Generated.eqv (hu : T.Generated S P F u) (hv : T.Generated S P F v) :
    AsymEq u v := by
  simpa [AsymEq] using (hu.sub hv).norm_limit

lemma Generated.congr (hu : T.Generated S P F u) (he : ∀ z, F z = G z) :
    T.Generated S P G u := by
  rw [← funext he]
  exact hu

end Transition

end VacuumTransport.Atlas
