module

public import VacuumTransport.VacuumSequence.Gluing
public import VacuumTransport.Microlocal.PhysicalOverlap

/-!
# The physical part of the quadratic defect on a chart

One subsequence works simultaneously on all compact patches. The
definition ties each local realization to the very same indices of the
given metric sequence. It is stable under further diagonal extraction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VacuumTransport.Microlocal.VacuumSequence

namespace Selection
variable {r s t : Selection}

lemma Refines.trans (hr : r.Refines s) (hs : s.Refines t) : r.Refines t := by
  obtain ⟨f, hf, he⟩ := hr
  obtain ⟨g, hg, hd⟩ := hs
  exact ⟨g ∘ f, hg.comp hf, (he.and (hf.eventually hd)).mono fun n hn => hn.2.trans hn.1⟩

lemma Refines.prepend (hr : r.Refines s) (t : Selection) :
    (t.after r).Refines (t.after s) := by
  obtain ⟨f, hf, he⟩ := hr
  exact ⟨f, hf, he.mono fun _ h => congrArg t.seq h⟩

lemma after_refines (r s : Selection) : (r.after s).Refines r :=
  ⟨s.seq, s.mono.tendsto_atTop, Eventually.of_forall fun _ => rfl⟩

end Selection

variable {m : ℕ} [NeZero m] {p : ℝ} {S : OpenChart m p} {r s : Selection}
open Gluing

namespace Patch
variable (W : Patch S)

def perturbation (r : Selection) (P : FI m) (k : ℕ) : Cut m :=
  W.full.comp W.χ (r.seq k) P

lemma perturbation_eq (r : Selection) (P : FI m) (k : ℕ) {x : Rm m} (hx : x ∈ W.U) :
    W.perturbation r P k x = (S.G (r.seq k) x).mat P.1 P.2 - (S.g x).mat P.1 P.2 := by
  have hχ : W.χ x = 1 := interior_subset (W.inside hx)
  simp only [perturbation, Family.comp, Cut.mul, Family.H, Pi.sub_apply, Matrix.sub_apply,
    chart_pull, W.eqG _ hx, W.eq hx, hχ, one_mul]

lemma perturbation_weak (r : Selection) (P : FI m) :
    LocalPair.WeakGradient (W.perturbation r P) :=
  LocalPair.weak W.full W.χ P r.mono

theorem perturbation_limit {a : Selection} (hr : r.Refines (W.selected a)) (P Q : FI m)
    {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hσ : Continuous σ) :
    Tendsto (fun k => LocalPair.sample (W.perturbation r P k) (W.perturbation r Q k) ψ σ)
      atTop (𝓝 (LocalPair.defect (W.data a) P Q ψ σ)) := by
  obtain ⟨f, hf, he⟩ := hr
  apply ((W.limit a P Q hψ hc hσ).comp hf).congr'
  filter_upwards [he] with k hk
  simp only [Function.comp_apply, perturbation, wave, hk]

theorem agree (V : Patch S) {a b : Selection}
    (ha : r.Refines (W.selected a)) (hb : r.Refines (V.selected b)) :
    (W.data a).muPhys.restrict (above (W.U ∩ V.U)) =
      (V.data b).muPhys.restrict (above (W.U ∩ V.U)) :=
  (W.data a).muPhys_overlap (V.data b) (W.isOpen.inter V.isOpen)
    (fun _ hx => (W.eq hx.1).trans (V.eq hx.2).symm) (W.overlap V ha hb)

theorem even (a : Selection) : (W.data a).muPhys.map reverseDirection = (W.data a).muPhys :=
  (W.data a).muPhys_reverseDirection ((W.full.reindex a).h_real W.χ)

theorem null (a : Selection) : ∀ᵐ z ∂(W.data a).muPhys,
    z.1 ∈ W.U → z.1 ∈ S.dom ∧ qb_g (S.g z.1) (cv (z.2 : Rm m)) = 0 := by
  have h : ∀ᵐ z ∂(W.data a).muPhys, z ∈ (W.data a).cone :=
    ae_iff.mpr ((W.full.reindex a).null_support W.χ)
  filter_upwards [h] with z hz hx
  rw [← W.eq hx]
  exact ⟨W.sub hx, hz⟩

/-- Each chart extraction may start from a prescribed subsequence. -/
theorem common_after (W : ℕ → Patch S) (s : Selection) :
    ∃ (r : Selection) (q : ℕ → Selection), ∀ n, (s.after r).Refines ((W n).selected (q n)) :=
  let step := fun n a => (W n).keep (s.after a)
  ⟨Selection.diagonal step, fun n => s.after (Selection.chain step n),
    fun n => (Selection.diagonal_refines step n).prepend s⟩

end Patch

namespace OpenChart

/-- A chart measure comes from one subsequence of the original metrics.
Each patch carries the actual matrix defect and its physical trace. -/
def Associated (S : OpenChart m p) (r : Selection) (μ : Measure (Xs m)) : Prop :=
  ∀ x ∈ S.dom, ∃ (W : Patch S) (a : Selection), x ∈ W.U ∧ r.Refines (W.selected a) ∧
    μ.restrict (above W.U) = (W.data a).muPhys.restrict (above W.U)

variable {μ : Measure (Xs m)}

lemma Associated.refine (h : S.Associated s μ) (hr : r.Refines s) : S.Associated r μ := by
  intro x hx
  obtain ⟨W,a,hx,ha,he⟩ := h x hx
  exact ⟨W,a,hx,hr.trans ha,he⟩

lemma Associated.locallyPhysical (h : S.Associated r μ) : S.LocallyPhysical μ := by
  intro x hx
  obtain ⟨W,a,hx,_,he⟩ := h x hx
  exact ⟨W.U, W.isOpen.mem_nhds hx, W.isOpen, W.sub, W.full.reindex a, W.χ,
    W.full.reindex_energy a W.en, W.eq, W.inside, he⟩

structure Physical (S : OpenChart m p) (r : Selection) (μ : Measure (Xs m)) : Prop where
  associated : S.Associated r μ
  finiteOn : S.FiniteOn μ
  even : μ.map reverseDirection = μ
  null : ∀ᵐ z ∂μ, z.1 ∈ S.dom ∧ qb_g (S.g z.1) (cv (z.2 : Rm m)) = 0

lemma Physical.refine (h : S.Physical s μ) (hr : r.Refines s) : S.Physical r μ :=
  ⟨h.associated.refine hr, h.finiteOn, h.even, h.null⟩

theorem extract (S : OpenChart m p) (h : S.HasLocalExtensions) (s : Selection) :
    ∃ (r : Selection) (μ : Measure (Xs m)), S.Physical (s.after r) μ := by
  by_cases hd : S.dom.Nonempty
  · obtain ⟨W, hw⟩ := S.patches h hd
    obtain ⟨r,q,hq⟩ := Patch.common_after W s
    let ν n := ((W n).data (q n)).muPhys
    let U n := (W n).U
    have ho : ∀ n, IsOpen (U n) := fun n => (W n).isOpen
    have he : ∀ i j, (ν i).restrict (above (U i ∩ U j)) = (ν j).restrict (above (U i ∩ U j)) :=
      fun i j => (W i).agree (W j) (hq i) (hq j)
    have ha : S.Associated (s.after r) (join U ν) := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hw hx)
      exact ⟨W n, q n, hn, hq n, join_restrict ho he n⟩
    exact ⟨r, join U ν, ha, ha.locallyPhysical.finiteOn,
      join_even ho (fun n => (W n).even (q n)), join_ae ho (fun n => (W n).null (q n))⟩
  · have ha : S.Associated (s.after .start) 0 := fun x hx => (hd ⟨x,hx⟩).elim
    exact ⟨.start, 0, ha, ha.locallyPhysical.finiteOn, by simp, by simp⟩

theorem extract_countable (A : ℕ → OpenChart m p) (h : ∀ i, (A i).HasLocalExtensions) :
    ∃ (r : Selection) (μ : ℕ → Measure (Xs m)), ∀ i, (A i).Physical r (μ i) := by
  choose step ν hν using fun i => (A i).extract (h i)
  exact ⟨Selection.diagonal step, fun i => ν i (Selection.chain step i),
    fun i => (hν i _).refine (Selection.diagonal_refines step i)⟩

end OpenChart
end VacuumTransport.Microlocal.VacuumSequence
end
