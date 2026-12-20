module

public import VacuumTransport.HarmonicAnalysis.AngularTransfer
public import VacuumTransport.HarmonicAnalysis.ProductApproximation

/-!
# Tensor tests determine the trilinear limit

The extracted limit only sees the product of unit spheres and has finite
order there. These properties persist under multiplication by a smooth
matrix of coefficients and summation over the two high slots. A product
approximation in the finite derivative seminorm therefore suffices to
pass from separated tests to arbitrary smooth angular functions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 700000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

/-- A product test with smooth factors on the punctured space. -/
def AngularFn.tensor {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ g {0}ᶜ) : AngularFn m :=
  ⟨fun x y => f x * g y,
    (hf.comp contDiff_fst.contDiffOn (fun x (h : x ∈ angularDomain m) => h.1)).mul
      (hg.comp contDiff_snd.contDiffOn (fun x (h : x ∈ angularDomain m) => h.2))⟩

def jointCombine : E × E →L[ℝ] E2 where
  toFun p := jn p.1 p.2
  map_add' p q := (splitJoint (m := m)).symm.map_add
    (WithLp.toLp 2 p) (WithLp.toLp 2 q)
  map_smul' c p := (splitJoint (m := m)).symm.map_smul c (WithLp.toLp 2 p)
  cont := continuous_jn

/-- Restriction of a smooth ambient function to a two-direction test. -/
def AngularFn.liftJoint {F : E2 → ℝ} (hf : ContDiff ℝ ∞ F) : AngularFn m :=
  ⟨fun x y => F (jn x y), (hf.comp jointCombine.contDiff).contDiffOn⟩

private def realShell (Ψ : AngularFn m) (z : E2) := (angularExtension Ψ.val z).re

private lemma realShell_smooth (Ψ : AngularFn m) : ContDiff ℝ ∞ (realShell Ψ) :=
  Complex.reCLM.contDiff.comp (angularExtension_smooth Ψ.smooth)

private lemma realShell_compact (Ψ : AngularFn m) : HasCompactSupport (realShell Ψ) :=
  (hasCompactSupport_of_support_subset_closedBall (angularExtension_support Ψ.val)).comp_left
    (g := Complex.re) rfl

private lemma realShell_unit (Ψ : AngularFn m) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    realShell Ψ (jn x y) = Ψ.val x y := by
  simp only [realShell, angularExtension, pr₁_jn, pr₂_jn, unitShell_one hx,
    unitShell_one hy, one_mul, Complex.ofReal_re]

/-- A finite-order bound on products with an ambient approximation error. -/
theorem AngularFn.liftJoint_profile (Ψ : AngularFn m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : E2 → ℝ} (hf : ContDiff ℝ ∞ F) {B : ℝ}, 0 ≤ B →
      (∀ i ≤ triOrder m, ∀ z, ‖iteratedFDeriv ℝ i F z‖ ≤ B) →
      JointProfile (angularExtension ((liftJoint hf).mul Ψ).val) (triOrder m) (C * B) := by
  obtain ⟨M, hM, hm⟩ := (realShell_compact Ψ).exists_bound_iteratedFDeriv
    (realShell_smooth Ψ) (triOrder m)
  refine ⟨2 ^ triOrder m * M, by positivity, fun {F} hf {B} hB hb =>
    ⟨(angularExtension_smooth ((liftJoint hf).mul Ψ).smooth).of_le (by simp),
      angularExtension_support _, fun i hi z => ?_, by unfold triOrder; omega⟩⟩
  have he : angularExtension ((liftJoint hf).mul Ψ).val =
      Complex.ofRealLI ∘ (fun z => realShell Ψ z * F z) := by
    funext z
    simp only [angularExtension, mul_apply, liftJoint, jn_pr, realShell, Function.comp_apply,
      Complex.ofReal_re]
    exact congrArg Complex.ofReal (by ring_nf; rfl)
  rw [he, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    ((realShell_smooth Ψ).mul hf).contDiffAt (by exact_mod_cast le_top)]
  refine (norm_iteratedFDeriv_mul_le_of_bounds (realShell_smooth Ψ) hf z
    (fun j hj => hm j (hj.trans hi) z) (fun j hj => hb j (hj.trans hi) z)).trans ?_
  rw [← mul_assoc]
  gcongr
  norm_num

theorem SepBands.action_congr (D : SepBands m) (K : ℤ) {Ψ Φ : AngularFn m}
    (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → Ψ.val x y = Φ.val x y) :
    D.action K Ψ = D.action K Φ := by
  have htest : angularTest Ψ.val = angularTest Φ.val := by
    funext x y
    rw [angularTest, angularTest]
    split
    next hxy => rw [h _ _ (norm_dirN hxy.1) (norm_dirN hxy.2)]
    rfl
  have hσ : D.symbol K Ψ = D.symbol K Φ := by rw [symbol, symbol, htest]
  have h' := D.realizes K Ψ
  rw [hσ] at h'
  exact h'.unique (D.realizes K Φ)

namespace AngularExtraction

variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ}
  {u : ℕ → ι → L3Field m} (X : AngularExtraction D u I G)

theorem outer_congr [I.NeBot] [G.NeBot] (A B C : ι) {Ψ Φ : AngularFn m}
    (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → Ψ.val x y = Φ.val x y) :
    X.outer A B C Ψ = X.outer A B C Φ := by
  have he : ∀ K, X.inner K A B C Ψ = X.inner K A B C Φ := by
    intro K
    have ht := X.first K A B C Ψ
    rw [D.action_congr K h] at ht
    exact tendsto_nhds_unique ht (X.first K A B C Φ)
  have ht := X.second A B C Ψ
  simp only [he] at ht
  exact tendsto_nhds_unique ht (X.second A B C Φ)

variable [Fintype ι]

/-- Sum over the high slots, weighted by a smooth matrix of tests. -/
def weighted (A : ι) (P : ι → ι → AngularFn m) : AngularFn m →ₗ[ℝ] ℂ where
  toFun Ψ := ∑ B, ∑ C, X.outer A B C (Ψ.mul (P B C))
  map_add' Ψ Φ := by
    have he : ∀ Z : AngularFn m, (Ψ + Φ).mul Z = Ψ.mul Z + Φ.mul Z := by
      intro Z
      apply Subtype.ext
      funext x y
      exact add_mul _ _ _
    simp only [he, map_add, Finset.sum_add_distrib]
  map_smul' c Ψ := by
    have he : ∀ Z : AngularFn m, (c • Ψ).mul Z = c • Ψ.mul Z := by
      intro Z
      apply Subtype.ext
      funext x y
      exact mul_assoc _ _ _
    simp only [he, map_smul, Finset.smul_sum, RingHom.id_apply]

lemma weighted_apply (A : ι) (P : ι → ι → AngularFn m) (Ψ : AngularFn m) :
    X.weighted A P Ψ = ∑ B, ∑ C, X.outer A B C (Ψ.mul (P B C)) := rfl

theorem weighted_congr [I.NeBot] [G.NeBot] (A : ι) (P : ι → ι → AngularFn m)
    {Ψ Φ : AngularFn m} (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → Ψ.val x y = Φ.val x y) :
    X.weighted A P Ψ = X.weighted A P Φ := by
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ =>
    X.outer_congr A B C fun x y hx hy => ?_
  rw [AngularFn.mul_apply, AngularFn.mul_apply, h x y hx hy]

/-- The weighted functional has finite order in the ambient variables. -/
theorem weighted_bound [I.NeBot] [G.NeBot] {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i A, ‖u i A‖ ≤ M) (A : ι) (P : ι → ι → AngularFn m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {F : E2 → ℝ} (hf : ContDiff ℝ ∞ F) {B : ℝ}, 0 ≤ B →
      (∀ i ≤ triOrder m, ∀ z, ‖iteratedFDeriv ℝ i F z‖ ≤ B) →
      ‖X.weighted A P (AngularFn.liftJoint hf)‖ ≤ R * B := by
  obtain ⟨R, hR, hr⟩ := X.order_bound hM hu
  choose S hS hs using fun B C => (P B C).liftJoint_profile
  refine ⟨∑ B, ∑ C, R * S B C,
    Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun C _ => mul_nonneg hR (hS B C),
    fun {F} hf {B} hB hb => ?_⟩
  rw [weighted_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc]
  exact hr A i j _ _ (hs i j hf hB hb)

/-- Testing a finite-order limit on smooth products determines it on all
smooth functions of both directions. -/
theorem weighted_zero_of_products [I.NeBot] [G.NeBot] {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i A, ‖u i A‖ ≤ M) (A : ι) (P : ι → ι → AngularFn m)
    (h : ∀ {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g),
      X.weighted A P (AngularFn.tensor hf.contDiffOn hg.contDiffOn) = 0)
    (Ψ : AngularFn m) : X.weighted A P Ψ = 0 := by
  obtain ⟨R, hR, hr⟩ := X.weighted_bound hM hu A P
  have hb : ∀ ε : ℝ, 0 < ε → ‖X.weighted A P Ψ‖ ≤ R * ε := by
    intro ε hε
    have hF := realShell_smooth Ψ
    obtain ⟨s, f, g, L, hf, hg, hL, hj, happrox⟩ :=
      smooth_products_dense hF (realShell_compact Ψ) (triOrder m) hε
    have hl : AngularFn.liftJoint hL =
        ∑ t ∈ s, AngularFn.tensor (hf t).contDiffOn (hg t).contDiffOn := by
      apply Subtype.ext
      funext x y
      simp only [AngularFn.liftJoint, Submodule.coe_sum, Finset.sum_apply,
        AngularFn.tensor, hj]
    have hzero : X.weighted A P (AngularFn.liftJoint hL) = 0 := by
      rw [hl, map_sum]
      exact Finset.sum_eq_zero fun t _ => h (hf t) (hg t)
    have he : X.weighted A P Ψ = X.weighted A P (AngularFn.liftJoint hF) :=
      X.weighted_congr A P fun x y hx hy => (realShell_unit Ψ x y hx hy).symm
    have he' : AngularFn.liftJoint (hF.sub hL) =
        AngularFn.liftJoint hF - AngularFn.liftJoint hL := rfl
    have h' := hr (hF.sub hL) hε.le happrox
    rwa [he', map_sub, hzero, sub_zero, ← he] at h'
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  have ht := tendsto_const_nhds (x := R) |>.mul
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  rw [mul_zero] at ht
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hb _ hε

end AngularExtraction
end VacuumTransport
