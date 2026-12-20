module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCollar
public import VacuumTransport.HarmonicAnalysis.AngularLeading

/-!
# The separated forms on their angular test space

The family here is a collection of continuous trilinear forms, uniquely determined
on all of cubic Lebesgue space by the absolutely convergent Fourier pairing. It
depends linearly over the reals on the smooth test. Derivative bounds are charged
only to the compact angular extension.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m

/-- Smooth real angular tests on the punctured product. Their restrictions to
the product of the two unit spheres determine every pairing below. -/
def angularSpace (n : ℕ) : Submodule ℝ
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {Ψ | ContDiffOn ℝ ∞ (Function.uncurry Ψ) (angularDomain n)}
  zero_mem' := contDiffOn_const
  add_mem' := fun {_ _} hf hg => ContDiffOn.add hf hg
  smul_mem' := fun c _ hf => ContDiffOn.const_smul c hf

/-- A two-direction test. -/
abbrev AngularFn (n : ℕ) : Type := angularSpace n

lemma AngularFn.smooth (Ψ : AngularFn m) :
    ContDiffOn ℝ ∞ (Function.uncurry Ψ.val) (angularDomain m) := Ψ.property

/-- The two smooth cutoffs defining the separated frequency sector. Neither
radiality nor a dyadic square partition is needed for the upper estimates. -/
structure SepBands (n : ℕ) where
  dim : 3 ≤ n
  low : EuclideanSpace ℝ (Fin n) → ℂ
  band : EuclideanSpace ℝ (Fin n) → ℂ
  lowCS : IsCS low
  bandCS : IsCS band
  lowSupport : ∀ ξ, low ξ ≠ 0 → ‖ξ‖ ≤ 2
  bandSupport : ∀ ξ, band ξ ≠ 0 → 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2

/-- Extend a global cubic Fourier estimate without a change in the bound. -/
theorem TriSymbol.complete {σ : E → E → ℂ} {A C : ℝ} (hσ : TriSymbol σ A) (hC : 0 ≤ C)
    (h : ∀ f g k : 𝓢(E, ℂ), ‖triForm σ f g k‖ₑ ≤ ENNReal.ofReal C *
      eLpNorm (⇑f) 3 volume * eLpNorm (⇑g) 3 volume * eLpNorm (⇑k) 3 volume) :
    ∃ T : L3Tri m, RealizesTri σ T ∧ ‖T‖ ≤ C := by
  refine exists_trilinear_completion hσ.integrable hC fun f g k => ?_
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp 3 volume).eLpNorm_ne_top)
    (g.memLp 3 volume).eLpNorm_ne_top) (k.memLp 3 volume).eLpNorm_ne_top) (h f g k)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm,
    SchwartzMap.norm_toLp] using ht

namespace SepBands

variable (D : SepBands m)

/-- The joint angular symbol including all the low-pass and band factors. -/
def symbol (K : ℤ) (Ψ : AngularFn m) : E → E → ℂ :=
  sepSym D.low D.band K (angularTest Ψ.val)

theorem symbol_bounds (Ψ : AngularFn m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, (∃ A : ℝ, TriSymbol (D.symbol K Ψ) A) ∧
      ∃ T : L3Tri m, RealizesTri (D.symbol K Ψ) T ∧ ‖T‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ :=
    sepAngular_bound D.dim D.lowCS D.bandCS D.lowSupport D.bandSupport Ψ.smooth
  refine ⟨C, hC, fun K => ?_⟩
  obtain ⟨⟨A, hσ⟩, hb⟩ := hc K
  exact ⟨⟨A, hσ⟩, hσ.complete hC hb⟩

theorem triSymbol (K : ℤ) (Ψ : AngularFn m) : ∃ A, TriSymbol (D.symbol K Ψ) A :=
  ((D.symbol_bounds Ψ).choose_spec.2 K).1

theorem operator_exists (K : ℤ) (Ψ : AngularFn m) :
    ∃ T : L3Tri m, RealizesTri (D.symbol K Ψ) T := by
  obtain ⟨T, hT, -⟩ := ((D.symbol_bounds Ψ).choose_spec.2 K).2
  exact ⟨T, hT⟩

lemma symbol_sub (K : ℤ) (Ψ Φ : AngularFn m) :
    D.symbol K (Ψ - Φ) = fun ξ η => D.symbol K Ψ ξ η - D.symbol K Φ ξ η := by
  funext ξ η
  unfold symbol
  rw [sepSym_eq_mul, sepSym_eq_mul D.low D.band K (angularTest Ψ.val),
    sepSym_eq_mul D.low D.band K (angularTest Φ.val), ← mul_sub]
  by_cases h : ξ ≠ 0 ∧ η ≠ 0 <;> simp [angularTest, h]

lemma symbol_smul (K : ℤ) (c : ℝ) (Ψ : AngularFn m) :
    D.symbol K (c • Ψ) = fun ξ η => (c:ℂ) * D.symbol K Ψ ξ η := by
  funext ξ η
  unfold symbol
  rw [sepSym_eq_mul, sepSym_eq_mul D.low D.band K (angularTest Ψ.val)]
  by_cases h : ξ ≠ 0 ∧ η ≠ 0 <;> simp [angularTest, h, mul_comm, mul_assoc]

/-- The completed separated form depends linearly on the joint real test. -/
def action (K : ℤ) : AngularFn m →ₗ[ℝ] L3Tri m where
  toFun := fun Ψ => (D.operator_exists K Ψ).choose
  map_add' Ψ Φ := by
    apply sub_eq_iff_eq_add.mp
    have hu := ((D.operator_exists K (Ψ+Φ)).choose_spec).sub ((D.operator_exists K Φ).choose_spec)
    rw [← D.symbol_sub, add_sub_cancel_right] at hu
    exact hu.unique (D.operator_exists K Ψ).choose_spec
  map_smul' c Ψ := by
    have hu := ((D.operator_exists K Ψ).choose_spec).smul (c:ℂ)
    have he (S : L3Tri m) : (c:ℂ) • S = c • S := by
      ext f g h
      simp only [smul_apply, Complex.coe_smul]
    rw [← D.symbol_smul, he] at hu
    exact (D.operator_exists K (c • Ψ)).choose_spec.unique hu

theorem realizes (K : ℤ) (Ψ : AngularFn m) :
    RealizesTri (D.symbol K Ψ) (D.action K Ψ) := (D.operator_exists K Ψ).choose_spec

theorem action_bound (Ψ : AngularFn m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℤ, ‖D.action K Ψ‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := D.symbol_bounds Ψ
  refine ⟨C, hC, fun K => ?_⟩
  obtain ⟨T, hT, ht⟩ := (hc K).2
  rwa [(D.realizes K Ψ).unique hT]

/-- The operator norm is controlled by the finite seminorm of a compact
extension. In particular, the order of the limiting distribution stays bounded. -/
theorem action_seminorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℤ) (Ψ : AngularFn m) (B : ℝ),
      JointProfile (angularExtension Ψ.val) (triOrder m) B → ‖D.action K Ψ‖ ≤ C * B := by
  obtain ⟨C, hC, hc⟩ :=
    sepAngular_joint D.dim D.lowCS D.bandCS D.lowSupport D.bandSupport
  refine ⟨C, hC, fun K Ψ B hB => ?_⟩
  have h := hc K _ B hB
  simp only [angularExtension_apply] at h
  obtain ⟨⟨_, hσ⟩, hb⟩ := h
  obtain ⟨T, hT, ht⟩ := hσ.complete (mul_nonneg hC hB.nonneg) hb
  rwa [(D.realizes K Ψ).unique hT]

end SepBands

/-- The scalar tensor component of (M15) as an angular test. -/
def m15Test [NeZero m] (b : LorentzMetric m) {a : Cov m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x ≠ 0})
    (hhom : ∀ (t : ℝ) (x : Cov m), 0 < t → a (t • x) = t * a x)
    (hodd : ∀ x, a (-x) = -a x) (H U W : Mat m) : AngularFn m :=
  ⟨psiAngular b a H U W, (psiAngular_bounds b ha hhom hodd H U W).1⟩

lemma angular_cut_smooth (δ : ℝ) : ContDiff ℝ ∞ (Function.uncurry (collarCut (m := m) δ)) :=
  (contDiff_bumpSq.comp ((contDiff_fst.sub contDiff_snd).const_smul _)).add
    (contDiff_bumpSq.comp ((contDiff_fst.add contDiff_snd).const_smul _))

/-- Multiplication of a test by the signed diagonal cutoff. -/
def AngularFn.collar (Ψ : AngularFn m) (δ : ℝ) : AngularFn m :=
  ⟨fun u v => collarCut δ u v * Ψ.val u v,
    (angular_cut_smooth δ).contDiffOn.mul Ψ.smooth⟩

/-- The complement of the signed collar. -/
def AngularFn.exterior (Ψ : AngularFn m) (δ : ℝ) : AngularFn m := Ψ - Ψ.collar δ

lemma AngularFn.exterior_zero (Ψ : AngularFn m) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100)
    {u v : E} (hu : ‖u‖ = 1) (h : ‖u - v‖ ≤ δ ∨ ‖u + v‖ ≤ δ) :
    (Ψ.exterior δ).val u v = 0 := by
  change Ψ.val u v - collarCut δ u v * Ψ.val u v = 0
  rw [collarCut_eq_one hδ hd hu h, one_mul, sub_self]

lemma angularTest_collar (Ψ : AngularFn m) (δ : ℝ) :
    angularTest (Ψ.collar δ).val = collarTest δ Ψ.val := rfl

theorem SepBands.collar_bound (D : SepBands m) {q : ℝ} (hq : 3 ≤ q)
    (Ψ : AngularFn m) {M : ℝ} (hM : 0 ≤ M)
    (hnear : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      (‖u - v‖ ≤ 2 * δ ∨ ‖u + v‖ ≤ 2 * δ) → |Ψ.val u v| ≤ M * δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1/100 →
      ∀ K : ℤ, (2 : ℝ) ^ (3 - K) ≤ δ →
        ‖D.action K (Ψ.collar δ)‖ ≤ C * δ ^ (1 - ((m:ℝ) - 1) / (q - 2)) := by
  obtain ⟨C, hC, hb⟩ :=
    homogeneous_collar D.dim hq D.lowCS D.bandCS D.lowSupport D.bandSupport Ψ.smooth hM hnear
  refine ⟨C, hC, fun δ hδ hd K hK => ?_⟩
  obtain ⟨T, hT, ht⟩ := hb δ hδ hd K hK
  rwa [(D.realizes K (Ψ.collar δ)).unique hT]

end VacuumTransport
