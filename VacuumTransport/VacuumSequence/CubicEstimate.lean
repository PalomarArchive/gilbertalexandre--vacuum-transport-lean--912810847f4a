module

public import VacuumTransport.VacuumSequence.Cubic
public import VacuumTransport.HarmonicAnalysis.MixedM19

/-!
# Commutator control of the two gradient slots of the cubic
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

local notation "E" => Rm m

open Mixed


lemma scaled_degreeOne {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) :
    ContDiffOn ℝ ∞ (fun ξ => a ((2 * Real.pi) • ξ)) {0}ᶜ ∧
    ∀ r : ℝ, 0 < r → ∀ ξ, a ((2 * Real.pi) • (r • ξ)) =
      r * a ((2 * Real.pi) • ξ) := by
  constructor
  · simp_rw [hh _ (by positivity : 0 < 2 * Real.pi)]
    exact contDiffOn_const.mul ha
  · intro r hr ξ
    rw [smul_comm, hh _ hr]

lemma Cut.diff_sch (u : Cut m) (α : Fin m) : (u.diff α).sch = dj α u.sch := by
  ext x
  exact (u.dS_apply α x).symm

lemma Cut.mul_sch (u v : Cut m) : (u.mul v.smooth).sch = smul2 u.sch v.sch := by
  ext x
  simp [Cut.sch_apply, Cut.mul, smul2_apply]

lemma Cut.continuous_A {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) (u : Cut m) :
    Continuous (u.A a) := by
  obtain ⟨hsm, hhom⟩ := scaled_degreeOne ha hh
  exact Complex.continuous_re.comp (continuous_opA hsm hhom u.sch)

lemma Cut.continuous_comm {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) (c v : Cut m) :
    Continuous (Cut.comm a c v) :=
  (Cut.continuous_A ha hh _).sub (c.smooth.continuous.mul (Cut.continuous_A ha hh _))

lemma Cut.sn_eq (u : Cut m) (p : ℝ) :
    sn p u.sch = eLpNorm u.fn (ENNReal.ofReal p) volume := by
  refine le_antisymm (eLpNorm_mono u.sch.continuous.aestronglyMeasurable ?_)
    (eLpNorm_mono u.smooth.continuous.aestronglyMeasurable ?_)
  · intro x; rw [Cut.sch_apply, Complex.norm_real]
  · intro x; rw [Cut.sch_apply, Complex.norm_real]

lemma Cut.comm_eq (a : E → ℝ) (c v : Cut m) (x : E) :
    Cut.comm a c v x = (bc (fun ξ => a ((2 * Real.pi) • ξ)) c.sch v.sch x).re := by
  rw [Cut.comm, Cut.A, Cut.mul_sch, Cut.A, physicalA, physicalA, bc, Complex.sub_re]
  simp only [Complex.mul_re, Cut.sch_apply, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

variable [NeZero m]

/-- Physical operator on real fields, at every finite exponent above one. -/
theorem Cut.A_Lp {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : Cut m,
      eLpNorm (u.A a) (ENNReal.ofReal p) volume ≤ C * grad p u.sch := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨C, _, h⟩ := physicalA_Lp hm ha hh hp
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun u => le_trans ?_ (h u.sch)⟩
  refine eLpNorm_mono (Cut.continuous_A ha hh u).aestronglyMeasurable fun x => ?_
  rw [Cut.A, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-- The physical real commutator at general Hölder exponents. -/
theorem Cut.M7 {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hh : ∀ r : ℝ, 0 < r → ∀ ξ, a (r • ξ) = r * a ξ)
    {p₁ p₂ p₃ : ℝ} (h1 : 1 < p₁) (h2 : 1 < p₂) (h3 : 1 < p₃)
    (hp : 1 / p₃ = 1 / p₁ + 1 / p₂) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c v : Cut m,
      eLpNorm (Cut.comm a c v) (ENNReal.ofReal p₃) volume ≤
        C * grad p₁ c.sch * sn p₂ v.sch := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hsm, hhom⟩ := scaled_degreeOne ha hh
  obtain ⟨C, hC, h⟩ := bony_commutator_M7_schwartz hm hsm hhom h1 h2 h3 hp
  refine ⟨C, hC, fun c v => le_trans ?_ (h c.sch v.sch)⟩
  refine eLpNorm_mono (Cut.continuous_comm ha hh c v).aestronglyMeasurable fun x => ?_
  rw [Cut.comm_eq, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

end VacuumTransport.Microlocal.VacuumSequence
