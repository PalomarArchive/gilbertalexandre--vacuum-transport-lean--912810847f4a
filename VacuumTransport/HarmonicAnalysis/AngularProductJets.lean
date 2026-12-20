module

public import VacuumTransport.HarmonicAnalysis.AngularSequential

/-!
# Multiplication on completed angular jets

The Leibniz rule controls multiplication at fixed order. Extending on the closed jet
space gives a continuous coefficient action on the finite-order angular distributions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

namespace AngularN

/-- Multiply two tests without changing the prescribed derivative order. -/
def mul (Ψ Φ : AngularN m) : AngularN m :=
  ⟨fun e n => Ψ.val e n * Φ.val e n, Ψ.regular.mul Φ.regular⟩

lemma mul_apply (Ψ Φ : AngularN m) (e n : E) :
    (Ψ.mul Φ).val e n = Ψ.val e n * Φ.val e n := rfl

/-- The finite-order multiplication bound, in the norm of the sampled jets. -/
theorem mul_bound (Ψ Φ : AngularN m) :
    ‖(Ψ.mul Φ).embed‖ ≤ (2:ℝ) ^ triOrder m * ‖Ψ.embed‖ * ‖Φ.embed‖ := by
  simp only [norm_embed]
  refine ((Ψ.mul Φ).norm_jet_le (by positivity)).mpr ?_
  intro i hi e n he hn
  have hmem : (e,n) ∈ angularDomain m :=
    spherePair_subset ⟨mem_sphere_zero_iff_norm.mpr he,mem_sphere_zero_iff_norm.mpr hn⟩
  have ht := norm_iteratedFDerivWithin_mul_le Ψ.regular Φ.regular
    (isOpen_angularDomain m).uniqueDiffOn hmem (n := i) (by exact_mod_cast hi)
  simp only [iteratedFDerivWithin_of_isOpen _ (isOpen_angularDomain m) hmem] at ht
  refine ht.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * ‖Ψ.jet‖ * ‖Φ.jet‖ := by
      apply Finset.sum_le_sum
      intro j hj
      gcongr
      · exact Ψ.bound _ ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) e n he hn
      · exact Φ.bound _ ((Nat.sub_le _ _).trans hi) e n he hn
    _ = (2:ℝ)^i * ‖Ψ.jet‖ * ‖Φ.jet‖ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      norm_cast
    _ ≤ _ := by gcongr; norm_num

/-- Multiplication by a fixed angular test, evaluated on the sampled jets. -/
def mulJet (Φ : AngularN m) : AngularN m →ₗ[ℝ] AngularCompletion m :=
  embed.comp
    ({ toFun := fun Ψ => Ψ.mul Φ
       map_add' := fun Ψ Ω => Subtype.ext (funext fun e => funext fun n =>
        add_mul (Ψ.val e n) (Ω.val e n) (Φ.val e n))
       map_smul' := fun c Ψ => Subtype.ext (funext fun e => funext fun n =>
        mul_assoc c (Ψ.val e n) (Φ.val e n)) } : AngularN m →ₗ[ℝ] AngularN m)

lemma mul_extension (Φ : AngularN m) :
    ∃ T : AngularCompletion m →L[ℝ] AngularCompletion m,
      ‖T‖ ≤ (2:ℝ) ^ triOrder m * ‖Φ.embed‖ ∧
      ∀ Ψ : AngularN m, T Ψ.embed = (Ψ.mul Φ).embed := by
  refine angular_extension (R := (2:ℝ) ^ triOrder m * ‖Φ.embed‖) (J := AngularN.embed) dense_embed (mulJet Φ) (by positivity) ?_
  intro Ψ
  rw [mul_right_comm]
  exact Ψ.mul_bound Φ

/-- Multiplication on the completed space, uniquely specified on actual tests. -/
def multiplier (Φ : AngularN m) : AngularCompletion m →L[ℝ] AngularCompletion m :=
  Φ.mul_extension.choose

theorem multiplier_bound (Φ : AngularN m) :
    ‖Φ.multiplier‖ ≤ (2:ℝ) ^ triOrder m * ‖Φ.embed‖ :=
  Φ.mul_extension.choose_spec.1

theorem multiplier_embed (Φ Ψ : AngularN m) :
    Φ.multiplier Ψ.embed = (Ψ.mul Φ).embed :=
  Φ.mul_extension.choose_spec.2 Ψ

end AngularN

/-- Smooth coefficient multiplication, extended to completed jets. -/
def AngularFn.multiplier (Φ : AngularFn m) : AngularCompletion m →L[ℝ] AngularCompletion m :=
  (smoothInclusion Φ).multiplier

lemma AngularFn.multiplier_smooth (Φ Ψ : AngularFn m) :
    Φ.multiplier (AngularN.embed (smoothInclusion Ψ)) =
      AngularN.embed (smoothInclusion (Ψ.mul Φ)) :=
  AngularN.multiplier_embed _ _

lemma AngularFn.multiplier_finite (Φ : AngularFn m) (Ψ : AngularN m) :
    Φ.multiplier Ψ.embed = (Ψ.mul (smoothInclusion Φ)).embed :=
  AngularN.multiplier_embed _ _

end VacuumTransport
