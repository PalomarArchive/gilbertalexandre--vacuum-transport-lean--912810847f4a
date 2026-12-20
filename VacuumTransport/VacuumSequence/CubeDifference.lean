module

public import VacuumTransport.LocalizationAndCutoffs
public import VacuumTransport.VacuumSequence.Local

/-!
# The test-function reduction in Lemma M11

Both cube roots can be taken inside any prescribed open region containing
the test support. A surrounding chart cutoff can therefore be fixed before
the cube roots and retained throughout the lattice decomposition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => Rm m

theorem plateau_in {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ χ : Cut m, tsupport χ.fn ⊆ U ∧ K ⊆ interior {x | χ x = 1} ∧
      ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU h
  obtain ⟨M,hM,hLM,hMU⟩ := exists_compact_between hL hU hLU
  obtain ⟨f,hf,hf₀,hf₁,hf₂⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hL.isClosed hLM
  have hs : tsupport f ⊆ M :=
    closure_minimal (hf₁.symm ▸ interior_subset) hM.isClosed
  refine ⟨⟨f,hf,hM.of_isClosed_subset (isClosed_tsupport _) hs⟩,
    hs.trans hMU, hKL.trans (interior_mono ?_), fun x => hf₀ (Set.mem_range_self x)⟩
  exact fun x hx => (hf₂ x).mp hx

theorem exists_cube_diff_on {U : Set E} (hU : IsOpen U) (φ : Cut m)
    (hφ : tsupport φ.fn ⊆ U) :
    ∃ ζ₁ ζ₂ : Cut m, tsupport ζ₁.fn ⊆ U ∧ tsupport ζ₂.fn ⊆ U ∧
      ∀ x, φ x = ζ₁ x ^ 3 - ζ₂ x ^ 3 := by
  obtain ⟨χ,hχ,hone,_⟩ := plateau_in φ.compact hU hφ
  obtain ⟨A,hA⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
  have hb (x : E) : |φ x| < A + 1 := by
    rw [← Real.norm_eq_abs]
    exact (hA x).trans_lt (lt_add_one _)
  obtain ⟨_,hs₁,hs₂,hc₁,hc₂,he⟩ := lem_M11_cube_root φ.smooth χ.smooth χ.compact
    (fun _ hx => interior_subset (hone (subset_tsupport _ hx))) hb
  exact ⟨⟨_,hs₁,hc₁⟩, ⟨_,hs₂,hc₂⟩, tsupport_mul_subset_left.trans hχ,
    tsupport_mul_subset_left.trans hχ, fun x => (he x).symm⟩

theorem exists_cube_diff (φ : Cut m) :
    ∃ ζ₁ ζ₂ : Cut m, ∀ x, φ x = ζ₁ x ^ 3 - ζ₂ x ^ 3 := by
  obtain ⟨ζ₁,ζ₂,_,_,he⟩ := exists_cube_diff_on isOpen_univ φ (subset_univ _)
  exact ⟨ζ₁,ζ₂,he⟩

end VacuumTransport.Microlocal.VacuumSequence
