module

public import VacuumTransport.HarmonicAnalysis.AngularJets

/-!
# Continuous extension from sampled jets

A jet bound forces vanishing on the kernel of sampling. The resulting linear map on
the normed range extends to its closure, preserving its norm bound.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Factor through the range of a dense sampling map, then extend by continuity. -/
theorem angular_extension {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {J : V →ₗ[ℝ] W} (hJ : DenseRange J) (L : V →ₗ[ℝ] Z)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x, ‖L x‖ ≤ R * ‖J x‖) :
    ∃ T : W →L[ℝ] Z, ‖T‖ ≤ R ∧ ∀ x, T (J x) = L x := by
  have hk : LinearMap.ker J ≤ LinearMap.ker L := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (le_antisymm (by simpa [hx] using hb x) (norm_nonneg _))
  let F := ((LinearMap.ker J).liftQ L hk).comp J.quotKerEquivRange.symm.toLinearMap
  have he (x : V) : F (J.rangeRestrict x) = L x := by
    change (LinearMap.ker J).liftQ L hk (J.quotKerEquivRange.symm (J.rangeRestrict x)) = _
    rw [show J.quotKerEquivRange.symm (J.rangeRestrict x) = _ from
      J.quotKerEquivRange_symm_apply_image x (LinearMap.mem_range_self _ _)]
    rfl
  have hf (y : LinearMap.range J) : ‖F y‖ ≤ R * ‖y‖ := by
    obtain ⟨x,rfl⟩ := LinearMap.surjective_rangeRestrict J y
    rw [he]
    exact hb x
  let F' := F.mkContinuous R hf
  let e := (LinearMap.range J).subtypeL
  have hd : DenseRange e := DenseRange.of_comp (g := J.rangeRestrict) hJ
  have hu : IsUniformInducing e := (LinearMap.range J).subtypeₗᵢ.isometry.isUniformInducing
  have ha (x : V) : F'.extend e (J x) = L x :=
    (F'.extend_eq hd hu (J.rangeRestrict x)).trans (he x)
  refine ⟨F'.extend e, ContinuousLinearMap.opNorm_le_bound _ hR fun y => ?_, ha⟩
  refine hJ.induction_on y (p := fun x => ‖F'.extend e x‖ ≤ R * ‖x‖)
    (isClosed_le (F'.extend e).continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro x
  rw [ha]
  exact hb x

namespace SepBands

variable (D : SepBands m)

def finiteSymbol (K : ℤ) (Ψ : AngularN m) : E → E → ℂ :=
  sepSym D.low D.band K (angularTest Ψ.val)

theorem finite_operator (K : ℤ) (Ψ : AngularN m) :
    ∃ T : L3Tri m, RealizesTri (D.finiteSymbol K Ψ) T := by
  obtain ⟨R, -, h⟩ := D.finite_bound
  obtain ⟨T,hT,-⟩ := h Ψ.val _ Ψ.regular (norm_nonneg (AngularN.jet Ψ)) Ψ.bound K
  exact ⟨T,hT⟩

lemma finiteSymbol_sub (K : ℤ) (Ψ Φ : AngularN m) :
    D.finiteSymbol K (Ψ - Φ) = fun ξ η => D.finiteSymbol K Ψ ξ η - D.finiteSymbol K Φ ξ η := by
  funext ξ η
  unfold finiteSymbol
  rw [sepSym_eq_mul, sepSym_eq_mul D.low D.band K (angularTest Ψ.val),
    sepSym_eq_mul D.low D.band K (angularTest Φ.val), ← mul_sub]
  by_cases h : ξ ≠ 0 ∧ η ≠ 0 <;> simp [angularTest, h]

lemma finiteSymbol_smul (K : ℤ) (c : ℝ) (Ψ : AngularN m) :
    D.finiteSymbol K (c • Ψ) = fun ξ η => (c:ℂ) * D.finiteSymbol K Ψ ξ η := by
  funext ξ η
  unfold finiteSymbol
  rw [sepSym_eq_mul, sepSym_eq_mul D.low D.band K (angularTest Ψ.val)]
  by_cases h : ξ ≠ 0 ∧ η ≠ 0 <;> simp [angularTest, h, mul_comm, mul_assoc]

/-- Real linearity of the separated form for finite-order tests. -/
def finiteAction (K : ℤ) : AngularN m →ₗ[ℝ] L3Tri m where
  toFun := fun Ψ => (D.finite_operator K Ψ).choose
  map_add' Ψ Φ := by
    apply sub_eq_iff_eq_add.mp
    have hu := ((D.finite_operator K (Ψ+Φ)).choose_spec).sub ((D.finite_operator K Φ).choose_spec)
    rw [← D.finiteSymbol_sub, add_sub_cancel_right] at hu
    exact hu.unique (D.finite_operator K Ψ).choose_spec
  map_smul' c Ψ := by
    have hu := ((D.finite_operator K Ψ).choose_spec).smul (c:ℂ)
    have he (S : L3Tri m) : (c:ℂ) • S = c • S := by
      ext f g h
      simp only [smul_apply, Complex.coe_smul]
    rw [← D.finiteSymbol_smul, he] at hu
    exact (D.finite_operator K (c • Ψ)).choose_spec.unique hu

theorem finiteRealizes (K : ℤ) (Ψ : AngularN m) :
    RealizesTri (D.finiteSymbol K Ψ) (D.finiteAction K Ψ) := (D.finite_operator K Ψ).choose_spec

lemma finiteAction_smooth (K : ℤ) (Ψ : AngularFn m) :
    D.finiteAction K (smoothInclusion Ψ) = D.action K Ψ :=
  (D.finiteRealizes K _).unique (D.realizes K Ψ)

theorem finiteAction_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ K : ℤ, ∀ Ψ : AngularN m,
      ‖D.finiteAction K Ψ‖ ≤ R * ‖Ψ.embed‖ := by
  obtain ⟨R,hR,h⟩ := D.finite_bound
  refine ⟨R,hR,fun K Ψ => ?_⟩
  obtain ⟨T,hT,hb⟩ := h Ψ.val _ Ψ.regular (norm_nonneg (AngularN.jet Ψ)) Ψ.bound K
  rw [(D.finiteRealizes K _).unique hT]
  exact hb

scoped instance real_L3Tri : NormedSpace ℝ (L3Tri m) where
  toModule := inferInstance
  norm_smul_le c T := by
    have he : (c:ℂ) • T = c • T := by
      ext f g h
      simp only [smul_apply, Complex.coe_smul]
    rw [← he, norm_smul, Complex.norm_real]

/-- A continuous angular action with a common bound for all integer gaps.
For finite-order tests it realizes the given Fourier symbol. -/
theorem continuous_action :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ A : ℤ → AngularCompletion m →L[ℝ] L3Tri m,
      (∀ K, ‖A K‖ ≤ R) ∧ ∀ K Ψ, A K (AngularN.embed Ψ) = D.finiteAction K Ψ := by
  obtain ⟨R,hR,h⟩ := D.finiteAction_bound
  choose A hA hA' using fun K =>
    angular_extension (J := AngularN.embed) (AngularN.dense_embed (m := m)) (D.finiteAction K) hR (h K)
  exact ⟨R,hR,A,hA,hA'⟩

end SepBands

end VacuumTransport
