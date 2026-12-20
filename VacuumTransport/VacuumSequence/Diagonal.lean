module

public import VacuumTransport.VacuumSequence.Locality
public import VacuumTransport.VacuumSequence.CubeDifference

/-!
# One extraction for a countable chart cover

A new patch is processed on the subsequence retained at the preceding
step. The diagonal eventually lies in every selected subsequence. The
locality of the derivative pairings then identifies every matrix entry
on each overlap.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff
noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

/-- The indices of a subsequence. -/
structure Selection where
  seq : ℕ → ℕ
  mono : StrictMono seq

namespace Selection
def start : Selection := ⟨id, strictMono_id⟩

def after (r s : Selection) : Selection := ⟨r.seq ∘ s.seq, r.mono.comp s.mono⟩

/-- Dropping finitely many indices is immaterial in all limit statements. -/
def Refines (r s : Selection) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, s.seq (k n) = r.seq n

lemma refines_of_eventual (r s : Selection)
    (h : ∀ᶠ n in atTop, r.seq n ∈ range s.seq) : r.Refines s := by
  have he : ∀ n, ∃ k, r.seq n ∈ range s.seq → s.seq k = r.seq n := by
    intro n
    by_cases hm : r.seq n ∈ range s.seq
    · obtain ⟨k, hk⟩ := hm
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hs => (hm hs).elim⟩
  choose f hf using he
  refine ⟨f, tendsto_atTop.2 fun i => ?_, h.mono fun n hn => hf n hn⟩
  filter_upwards [h, r.mono.tendsto_atTop.eventually (eventually_ge_atTop (s.seq i))] with n hn hi
  exact s.mono.le_iff_le.mp ((hf n hn).symm ▸ hi : s.seq i ≤ s.seq (f n))

def chain (step : ℕ → Selection → Selection) : ℕ → Selection
  | 0 => start
  | n + 1 => let r := chain step n; r.after (step n r)

def diagonal (step : ℕ → Selection → Selection) : Selection where
  seq n := (chain step n).seq n
  mono := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [chain]
    exact (chain step n).mono (lt_of_lt_of_le (Nat.lt_succ_self n)
      ((step n (chain step n)).mono.id_le _))

lemma nested (step : ℕ → Selection → Selection) {i j : ℕ} (h : i ≤ j) :
    range (chain step j).seq ⊆ range (chain step i).seq := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    apply Subset.trans _ ih
    rw [chain]
    rintro _ ⟨n, rfl⟩
    exact ⟨_, rfl⟩

theorem diagonal_refines (step : ℕ → Selection → Selection) (i : ℕ) :
    (diagonal step).Refines ((chain step i).after (step i (chain step i))) := by
  apply refines_of_eventual
  filter_upwards [eventually_ge_atTop (i + 1)] with n hn
  have h := nested step hn (mem_range_self (f := (chain step n).seq) n)
  rw [chain] at h
  exact h

end Selection

variable [NeZero m] {p : ℝ}

def Family.reindex (S : Family m) (q : Selection) : Family m where
  dim := S.dim
  g := S.g
  G := S.G ∘ q.seq
  reg := S.reg
  regG k := S.regG (q.seq k)
  vacuum k := S.vacuum (q.seq k)
  local_uniform i j K hK v hv := q.mono.tendsto_atTop.eventually (S.local_uniform i j K hK v hv)
  gradient K hK := by
    obtain ⟨M, h⟩ := S.gradient K hK
    exact ⟨M, fun k => h (q.seq k)⟩

lemma Family.reindex_energy (S : Family m) (q : Selection) (h : S.EnergyBound p) :
    (S.reindex q).EnergyBound p := by
  intro K hK
  obtain ⟨L, hL, hb⟩ := h K hK
  exact ⟨L, hL, fun k => hb (q.seq k)⟩

variable (S : OpenChart m p)

/-- A local extension agrees with all original metrics on an open subset.
Even the cutoff used to construct the defect is fixed here. -/
structure Patch where
  U : Set (Rm m)
  isOpen : IsOpen U
  sub : U ⊆ S.dom
  full : Family m
  en : full.EnergyBound p
  eq : EqOn full.g S.g U
  eqG : ∀ k, EqOn (full.G k) (S.G k) U
  χ : Cut m
  inside : U ⊆ interior {y | χ y = 1}

namespace OpenChart

def HasLocalExtensions : Prop :=
  ∀ x ∈ S.dom, ∃ U ∈ 𝓝 x, IsOpen U ∧ U ⊆ S.dom ∧
    ∃ F : Family m, F.EnergyBound p ∧ EqOn F.g S.g U ∧ ∀ k, EqOn (F.G k) (S.G k) U

lemma patches (h : S.HasLocalExtensions) (hdom : S.dom.Nonempty) :
    ∃ W : ℕ → Patch S, S.dom ⊆ ⋃ i, (W i).U := by
  have h₀ : ∀ x : S.dom, ∃ W : Patch S, (x : Rm m) ∈ W.U := by
    intro x
    obtain ⟨U, hx, ho, hs, F, hen, hg, hG⟩ := h x x.property
    obtain ⟨χ, _, hi, _⟩ := plateau_in (isCompact_singleton (x := (x : Rm m))) ho
      (singleton_subset_iff.mpr (mem_of_mem_nhds hx))
    exact ⟨⟨U ∩ interior {y | χ y = 1}, ho.inter isOpen_interior, inter_subset_left.trans hs,
      F, hen, hg.mono inter_subset_left, fun k => (hG k).mono inter_subset_left, χ,
      inter_subset_right⟩, mem_of_mem_nhds hx, hi (mem_singleton _)⟩
  choose W hW using h₀
  let _ : Nonempty S.dom := hdom.to_subtype
  have hl : IsLindelof S.dom := HereditarilyLindelofSpace.isLindelof S.dom
  obtain ⟨f, hf⟩ := hl.indexed_countable_subcover (fun x => (W x).U) (fun x => (W x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hW _⟩)
  exact ⟨fun n => W (f n), hf⟩

end OpenChart

namespace Patch
variable {S} (W : Patch S)

/-- The chosen extraction on a subsequence of the actual metric family. -/
def data (q : Selection) := (W.full.reindex q).toSym W.χ

def keep (q : Selection) : Selection :=
  ⟨(W.data q).MD.φ, (W.data q).MD.mono⟩

def selected (q : Selection) := q.after (W.keep q)

def wave (q : Selection) (P : FI m) (k : ℕ) : Cut m :=
  W.full.comp W.χ ((W.selected q).seq k) P

lemma wave_weak (q : Selection) (P : FI m) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    LocalPair.WeakGradient (fun n => W.wave q P (f n)) := by
  intro a
  have h := LocalPair.weak W.full W.χ P (W.selected q).mono a
  exact ⟨⟨h.1.choose, fun n => h.1.choose_spec (f n)⟩, fun y => (h.2 y).comp hf⟩

lemma wave_eq (q : Selection) (P : FI m) (k : ℕ) {x : Rm m} (hx : x ∈ W.U) :
    W.wave q P k x = (S.G ((W.selected q).seq k) x).mat P.1 P.2 - (S.g x).mat P.1 P.2 := by
  have hχ : W.χ x = 1 := interior_subset (W.inside hx)
  simp only [wave, Family.comp, Cut.mul, Family.H, Pi.sub_apply, Matrix.sub_apply, chart_pull,
    W.eqG _ hx, W.eq hx, hχ, one_mul]

lemma limit (q : Selection) (P Q : FI m) {ψ σ : Rm m → ℂ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => LocalPair.sample (W.wave q P k) (W.wave q Q k) ψ σ) atTop
      (𝓝 (LocalPair.defect (W.data q) P Q ψ σ)) :=
  LocalPair.sample_limit (W.full.reindex q) W.χ P Q hψ hc hσ

/-- The matrix-valued defects obtained using two different extensions agree on
their overlap as long as the two extractions admit a common subsequence. -/
theorem overlap (V : Patch S) {a b r : Selection}
    (ha : r.Refines (W.selected a)) (hb : r.Refines (V.selected b))
    (P Q : FI m) (ψ σ : Rm m → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W.U ∩ V.U) (hσ : Continuous σ) :
    LocalPair.defect (W.data a) P Q ψ σ = LocalPair.defect (V.data b) P Q ψ σ := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hd⟩ := hb
  have hloc : ∀ᶠ n in atTop, ∀ x, ψ x ≠ 0 → ∀ A,
      (W.wave a A (f n)).fn =ᶠ[𝓝 x] (V.wave b A (g n)).fn := by
    filter_upwards [he, hd] with n hn hm
    intro x hx A
    filter_upwards [(W.isOpen.inter V.isOpen).mem_nhds (hs (subset_tsupport ψ hx))] with y hy
    rw [W.wave_eq _ _ _ hy.1, V.wave_eq _ _ _ hy.2, hn, hm]
  have hz := LocalPair.same_sample hψ hc hσ (V.wave_weak b P hg)
    (W.wave_weak a Q hf) (V.wave_weak b Q hg)
    (u := fun n => W.wave a P (f n)) (hloc.mono fun n hn x hx => ⟨hn x hx P, hn x hx Q⟩)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (((W.limit a P Q hψ hc hσ).comp hf).sub ((V.limit b P Q hψ hc hσ).comp hg)) hz)

theorem common (W : ℕ → Patch S) :
    ∃ (r : Selection) (q : ℕ → Selection), ∀ n, r.Refines ((W n).selected (q n)) :=
  let step := fun n => (W n).keep
  ⟨Selection.diagonal step, Selection.chain step, Selection.diagonal_refines step⟩

end Patch
end VacuumTransport.Microlocal.VacuumSequence
end
