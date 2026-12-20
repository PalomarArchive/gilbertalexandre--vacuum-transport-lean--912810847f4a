module

public import VacuumTransport.HarmonicAnalysis.ChordCap
public import VacuumTransport.HarmonicAnalysis.AngularLimits
public import VacuumTransport.HarmonicAnalysis.SummedCaploc

/-!
# Testing an angular limit on a single shrinking cap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


local notation "E" => EuclideanSpace ℝ (Fin m)

def AngularFn.lowWindow (Ψ : AngularFn m) {W : E → ℝ} (hW : ContDiff ℝ ∞ W)
    (δ : ℝ) (ν : E) : AngularFn m :=
  ⟨fun e n => W (δ⁻¹ • (e-ν)) * Ψ.val e n,
    (hW.comp ((contDiff_fst.sub contDiff_const).const_smul δ⁻¹)).contDiffOn.mul Ψ.smooth⟩

theorem SepBands.lowWindow_bound (D : SepBands m) (Ψ : AngularFn m) {W : E → ℝ}
    (hW : ContDiff ℝ ∞ W) (hs : Function.support W ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : E}, ‖ν‖ = 1 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
      ∀ K : ℤ, ‖D.action K (Ψ.lowWindow hW δ ν)‖ ≤ C := by
  have hm : 1 ≤ m := le_trans (by norm_num) D.dim
  obtain ⟨A,hA,ha⟩ := sepAngular_bound D.dim D.lowCS D.bandCS D.lowSupport D.bandSupport Ψ.smooth
  obtain ⟨B,hB,hb⟩ := ChordCap.uniform hW hs
  obtain ⟨R,hR,hr⟩ := trilinear_insert hm
  have hL : 0 < lemma18Const hm 3 :=
    mul_pos (mikhlinConst_pos (by norm_num)) (capMikhlin_pos hm)
  refine ⟨R * A * (lemma18Const hm 3 * B),by positivity,fun {ν} hν {δ} hd hd' K => ?_⟩
  let ρ := fun u => (ChordCap.profile W δ ν u : ℂ)
  let Φ := Ψ.lowWindow hW δ ν
  have hp : CapProfile ρ B := hb hν hd hd'
  have he : D.symbol K Φ =
      fun ξ η => D.symbol K Ψ ξ η * triFactors (capSym δ ν ρ) (fun _ => 1) (fun _ => 1) ξ η := by
    funext ξ η
    rw [symbol,symbol,sepSym_eq_mul,sepSym_eq_mul D.low D.band K (angularTest Ψ.val)]
    by_cases h : ξ ≠ 0 ∧ η ≠ 0
    · have hc : capSym δ ν ρ ξ = (W (δ⁻¹ • (dirN ξ - ν)) : ℂ) :=
        ChordCap.realization hs hν hd hd' ξ
      simp only [angularTest,ite_eq_left h,triFactors,mul_one,hc,Φ,AngularFn.lowWindow,Complex.ofReal_mul]
      ring
    · simp [angularTest,h]
  obtain ⟨_,hσ⟩ := (ha K).1
  obtain ⟨_,hτ⟩ := D.triSymbol K Φ
  have hbound := hr hσ (ha K).2 (capProfile_slot hp hd ν) SlotSymbol.one SlotSymbol.one
  obtain ⟨T,hT,ht⟩ := hτ.complete (C := R * A * (lemma18Const hm 3 * B)) (by positivity)
    (fun f g h => by
      rw [he]
      have h₁ := hbound f g h
      rw [symbolOp_one_schwartz,symbolOp_one_schwartz] at h₁
      have h₂ := lemma18_uniform_cap_multiplier hm hd hν hB hp (by norm_num : (1:ℝ) < 3) f
      rw [ENNReal.ofReal_ofNat] at h₂
      refine h₁.trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hR hA),mul_assoc (ENNReal.ofReal (R*A)) (ENNReal.ofReal (lemma18Const hm 3 * B))]
      gcongr)
  rwa [(D.realizes K Φ).unique hT]

/-- Shrinking the low-direction test in a bounded extraction produces
a bounded family, uniformly in both width and centre. -/
theorem AngularExtraction.lowWindow_bound {ι : Type*} {D : SepBands m}
    {u : ℕ → ι → L3Field m} {I : Filter ℕ} {G : Filter ℤ} [I.NeBot] [G.NeBot]
    (X : AngularExtraction D u I G) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖u i A‖ ≤ M)
    (Ψ : AngularFn m) {W : E → ℝ} (hW : ContDiff ℝ ∞ W)
    (hs : Function.support W ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B C' {ν : E}, ‖ν‖ = 1 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
      ‖X.outer A B C' (Ψ.lowWindow hW δ ν)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := D.lowWindow_bound Ψ hW hs
  exact ⟨C * M ^ 3, by positivity, fun A B C' {_} hν {_} hd hd' =>
    X.bound hu A B C' _ (Eventually.of_forall (h hν hd hd'))⟩

end VacuumTransport
