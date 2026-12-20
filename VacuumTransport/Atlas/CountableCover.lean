module

public import VacuumTransport.Atlas.CosphereCocycle

/-!
# A countable smooth atlas on a topological base

The domains and the transitions are obtained from chart maps.
On a triple overlap the transition and its derivative agree with
the two-step change of coordinates, without imposing a separate
compatibility condition on directions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


/-- A countable coordinate cover. The smoothness of each transition
holds on its actual common domain. -/
structure Cover (M : Type*) [TopologicalSpace M] (m : ℕ) where
  e : ℕ → OpenPartialHomeomorph M (Rm m)
  covers : ∀ x : M, ∃ i, x ∈ (e i).source
  smooth : ∀ i j, ContDiffOn ℝ ∞ ((e j).symm.trans (e i))
    ((e j).symm.trans (e i)).source

namespace Cover

variable {M : Type*} [TopologicalSpace M] (A : Cover M m)

/-- `change i j` sends chart `j` coordinates to chart `i` coordinates. -/
def change (i j : ℕ) : Transition m :=
  ⟨(A.e j).symm.trans (A.e i), A.smooth i j, A.smooth j i⟩

lemma source_iff {i j : ℕ} {y : Rm m} :
    y ∈ (A.change i j).e.source ↔
      y ∈ (A.e j).target ∧ (A.e j).symm y ∈ (A.e i).source := Iff.rfl

lemma target_iff {i j : ℕ} {x : Rm m} :
    x ∈ (A.change i j).e.target ↔
      x ∈ (A.e i).target ∧ (A.e i).symm x ∈ (A.e j).source := Iff.rfl

lemma source_subset (i j : ℕ) : (A.change i j).e.source ⊆ (A.e j).target :=
  fun _ h => h.1

lemma target_subset (i j : ℕ) : (A.change i j).e.target ⊆ (A.e i).target :=
  fun _ h => h.1

lemma change_eq (i j : ℕ) (y : Rm m) :
    (A.change i j).e y = (A.e i) ((A.e j).symm y) := rfl

lemma inverse_eq (i j : ℕ) (x : Rm m) :
    (A.change i j).e.symm x = (A.e j) ((A.e i).symm x) := rfl

lemma position {i j : ℕ} {x : Rm m} (h : x ∈ (A.change i j).e.target) :
    (A.e j).symm ((A.change i j).e.symm x) = (A.e i).symm x :=
  (A.e j).left_inv h.2

lemma image_source {i j : ℕ} {L : Set M}
    (hi : L ⊆ (A.e i).source) (hj : L ⊆ (A.e j).source) :
    A.e j '' L ⊆ (A.change i j).e.source := by
  rintro _ ⟨u,hu,rfl⟩
  refine (A.source_iff).mpr ⟨(A.e j).map_source (hj hu),?_⟩
  rw [(A.e j).left_inv (hj hu)]
  exact hi hu

lemma unchart_image {i : ℕ} {x : Rm m} (hx : x ∈ (A.e i).target) {L : Set M}
    (hl : (A.e i).symm x ∈ L) : x ∈ A.e i '' L :=
  ⟨_,hl,(A.e i).right_inv hx⟩

lemma chain_position {i j k : ℕ} {x : Rm m}
    (h : x ∈ ((A.change i j).comp (A.change j k)).e.source) :
    (A.change i j).e ((A.change j k).e x) = (A.change i k).e x := by
  rw [change_eq, change_eq, (A.e j).left_inv ((A.source_iff.mp h.1).2)]
  rfl

lemma chain_derivative {i j k : ℕ} {x : Rm m}
    (h : x ∈ ((A.change i j).comp (A.change j k)).e.source) :
    (A.change i k).J x = (A.change i j).J ((A.change j k).e x) * (A.change j k).J x := by
  let T := (A.change i j).comp (A.change j k)
  have he : (A.change i k).e =ᶠ[𝓝 x] T.e := by
    filter_upwards [T.e.open_source.eventually_mem h] with y hy
    exact (A.chain_position (i := i) (j := j) (k := k) hy).symm
  rw [← (A.change i j).comp_J (A.change j k) h]
  change (A.change i k).J x = T.J x
  unfold Transition.J
  rw [he.fderiv_eq]

variable [NeZero m] {p : ℝ}

/-- The atlas is fixed along the sequence. Only the metrics, their
domains and the chart maps enter this hypothesis. -/
structure Fixed (X : ℕ → OpenChart m p) : Prop where
  domains : ∀ i, (A.e i).target = (X i).dom
  metric : ∀ i j n, ∀ y ∈ (A.change i j).e.source,
    ((X j).G n y).mat = ((A.change i j).J y)ᵀ *
      ((X i).G n ((A.change i j).e y)).mat * (A.change i j).J y

variable {A} {X : ℕ → OpenChart m p}

lemma Fixed.compatible (h : A.Fixed X) (r : Selection) (i j : ℕ) :
    (A.change i j).Compatible (X i) (X j) r :=
  ⟨(A.target_subset i j).trans (h.domains i).subset,
    (A.source_subset i j).trans (h.domains j).subset,
    Eventually.of_forall fun k => h.metric i j (r.seq k)⟩

end Cover

end VacuumTransport.Atlas
