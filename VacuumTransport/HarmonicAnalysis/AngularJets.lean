module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import VacuumTransport.HarmonicAnalysis.AngularOperator

/-!
# Finite-order angular tests

The jet maps record all derivatives through the critical order on the two unit spheres.
Their closed range gives a separable Banach completion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Two-direction tests of finite order on the punctured product. -/
def finiteAngularSpace (n : ℕ) : Submodule ℝ
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {Ψ | ContDiffOn ℝ (triOrder n) (Function.uncurry Ψ) (angularDomain n)}
  zero_mem' := contDiffOn_const
  add_mem' := fun {_ _} hf hg => ContDiffOn.add hf hg
  smul_mem' := fun c _ hf => ContDiffOn.const_smul c hf

abbrev AngularN (n : ℕ) : Type := finiteAngularSpace n

lemma AngularN.regular (Ψ : AngularN m) :
    ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ.val) (angularDomain m) := Ψ.property

/-- Forget the derivatives above the critical order. -/
def smoothInclusion : AngularFn m →ₗ[ℝ] AngularN m :=
  Submodule.inclusion fun _ h => ContDiffOn.of_le
    (show ContDiffOn ℝ ∞ _ (angularDomain m) from h) (by simp)

/-- Compact sampling set for the jet seminorm. -/
def spherePair (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  sphere 0 1 ×ˢ sphere 0 1

instance : CompactSpace ↥(spherePair m) :=
  isCompact_iff_compactSpace.mp ((isCompact_sphere _ _).prod (isCompact_sphere _ _))

/-- Finite product with the supremum norm. -/
abbrev AngularValues (n : ℕ) :=
  ∀ i : Fin (triOrder n + 1), (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    [×i.val]→L[ℝ] ℝ

theorem angular_values_finite : FiniteDimensional ℝ (AngularValues m) := by
  have hd (n : ℕ) : FiniteDimensional ℝ ((E × E) [×n]→L[ℝ] ℝ) := by
    induction n with
    | zero => exact (continuousMultilinearCurryFin0 ℝ (E × E) ℝ).symm.toLinearEquiv.finiteDimensional
    | succ n ih => exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n+1) => E × E) ℝ).symm.toLinearEquiv.finiteDimensional
  let (i : Fin (triOrder m + 1)) : FiniteDimensional ℝ ((E × E) [×i.val]→L[ℝ] ℝ) := hd _
  unfold AngularValues
  infer_instance

abbrev AngularJets (n : ℕ) := C(↥(spherePair n), AngularValues n)

instance : SecondCountableTopology (AngularJets m) := by
  let := angular_values_finite (m := m)
  unfold AngularJets
  infer_instance

instance : CompleteSpace (AngularJets m) := by
  let := angular_values_finite (m := m)
  let := FiniteDimensional.completeSpace ℝ (AngularValues m)
  unfold AngularJets
  infer_instance

lemma spherePair_subset : spherePair m ⊆ angularDomain m := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact ⟨norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero),
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hy).trans_ne one_ne_zero)⟩

namespace AngularN

lemma at_spheres (Ψ : AngularN m) (z : ↥(spherePair m)) (i : Fin (triOrder m + 1)) :
    ContDiffAt ℝ (i.val : ℕ∞ω) (Function.uncurry Ψ.val) z.val :=
  (Ψ.regular.contDiffAt ((isOpen_angularDomain m).mem_nhds
    (spherePair_subset z.property))).of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)

/-- The jet seminorm is the ordinary supremum norm of this map. -/
def jet : AngularN m →ₗ[ℝ] AngularJets m where
  toFun Ψ := ⟨fun z i => iteratedFDeriv ℝ i.val (Function.uncurry Ψ.val) z.val,
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun z =>
      ((Ψ.at_spheres z i).continuousAt_iteratedFDeriv le_rfl).comp
        continuous_subtype_val.continuousAt⟩
  map_add' Ψ Φ := ContinuousMap.ext fun z => funext fun i =>
    iteratedFDeriv_add_apply (Ψ.at_spheres z i) (Φ.at_spheres z i)
  map_smul' c Ψ := ContinuousMap.ext fun z => funext fun i =>
    iteratedFDeriv_const_smul_apply (a := c) (Ψ.at_spheres z i)

lemma norm_jet_le (Ψ : AngularN m) {B : ℝ} (hB : 0 ≤ B) :
    ‖jet Ψ‖ ≤ B ↔ Transfer.AngularBound Ψ.val B := by
  rw [ContinuousMap.norm_le _ hB]
  simp only [pi_norm_le_iff_of_nonneg hB]
  constructor
  · intro h i hi e u he hu
    exact h ⟨(e,u),mem_sphere_zero_iff_norm.mpr he,mem_sphere_zero_iff_norm.mpr hu⟩
      ⟨i,Nat.lt_succ_of_le hi⟩
  · intro h z i
    exact h _ (Nat.le_of_lt_succ i.isLt) _ _
      (mem_sphere_zero_iff_norm.mp z.property.1) (mem_sphere_zero_iff_norm.mp z.property.2)

lemma bound (Ψ : AngularN m) : Transfer.AngularBound Ψ.val ‖jet Ψ‖ :=
  (Ψ.norm_jet_le (norm_nonneg (jet Ψ))).mp le_rfl

end AngularN

/-- Separable normed completion of the angular jets. -/
def AngularCompletion (n : ℕ) : Type :=
  (LinearMap.range (AngularN.jet (m := n))).topologicalClosure

instance : NormedAddCommGroup (AngularCompletion m) :=
  inferInstanceAs (NormedAddCommGroup ↥(LinearMap.range
    (AngularN.jet (m := m))).topologicalClosure)

instance : NormedSpace ℝ (AngularCompletion m) := by
  have H := Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) («E» := AngularJets m)
    (LinearMap.range (AngularN.jet (m := m))).topologicalClosure
  exact H

instance : CompleteSpace (AngularCompletion m) :=
  (Submodule.isClosed_topologicalClosure (LinearMap.range (AngularN.jet (m := m)))).completeSpace_coe

instance : SecondCountableTopology (AngularCompletion m) :=
  (Topology.IsInducing.subtypeVal (Y := AngularJets m)
    (t := (LinearMap.range (AngularN.jet (m := m))).topologicalClosure)).secondCountableTopology

namespace AngularN

/-- Passage from an actual finite-order test to its completed jet. -/
def embed : AngularN m →ₗ[ℝ] AngularCompletion m :=
  jet.codRestrict (LinearMap.range (AngularN.jet (m := m))).topologicalClosure fun Ψ => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ Ψ)

lemma norm_embed (Ψ : AngularN m) : ‖embed Ψ‖ = ‖jet Ψ‖ := rfl

lemma dense_embed : DenseRange (embed (m := m)) := by
  intro x
  apply closure_subtype.mpr
  let proj : AngularCompletion m → AngularJets m := @Subtype.val _ _
  change proj x ∈ closure (proj '' Set.range (embed (m := m)))
  rw [← Set.range_comp]
  exact Subtype.property x

end AngularN

end VacuumTransport
