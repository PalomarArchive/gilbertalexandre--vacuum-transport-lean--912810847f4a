module

public import VacuumTransport.HarmonicAnalysis.MultiplierCompletion
public import VacuumTransport.HarmonicAnalysis.DyadicPackets

/-!
# Completion of trilinear Fourier pairings in all three slots

A trilinear estimate on Schwartz triples gives a unique continuous trilinear form on
the three completed Lebesgue spaces. Its restriction has an absolutely integrable
Fourier formula, and stronger estimates in terms of localized norms pass to the
completion by density.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

/-- Complex-valued fields with the completed cubic norm. -/
abbrev L3Field (n : ℕ) : Type := Lp ℂ 3 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-- Operator-space instances on the bilinear target, factored here to keep
typeclass search on the third iterated operator space finite. -/
scoped instance l3BiGroup {n : ℕ} :
    NormedAddCommGroup (L3Field n →L[ℂ] L3Field n →L[ℂ] ℂ) := inferInstance

scoped instance l3BiSpace {n : ℕ} :
    NormedSpace ℂ (L3Field n →L[ℂ] L3Field n →L[ℂ] ℂ) := inferInstance

/-- A jointly continuous trilinear form, curried. -/
abbrev L3Tri (n : ℕ) := L3Field n →L[ℂ] L3Field n →L[ℂ] L3Field n →L[ℂ] ℂ

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(E, ℂ)
local notation "L" => L3Field m

/-- The extension agrees with the absolutely convergent Fourier pairing on the
dense class. The input to `T` may have no pointwise Fourier transform. -/
def RealizesTri (σ : E → E → ℂ) (T : L3Tri m) : Prop :=
  ∀ f g h : S, Integrable (fun p : E × E => σ p.1 p.2 * triDens f g h p) ∧
    T (f.toLp 3 volume) (g.toLp 3 volume) (h.toLp 3 volume) = triForm σ f g h

private lemma ext_of_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : L →L[ℂ] F} (h : ∀ f : S, A (f.toLp 3 volume) = B (f.toLp 3 volume)) : A = B := by
  apply DFunLike.coe_injective
  exact (dense_schwartz_complex (m := m) (p := 3) ENNReal.ofNat_ne_top).equalizer A.continuous B.continuous
    (funext h)

private theorem lift_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (φ : S → F) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ f, ‖φ f‖ ≤ C * ‖f.toLp 3 volume‖)
    (ha : ∀ f g, φ (f + g) = φ f + φ g)
    (hs : ∀ (c : ℂ) f, φ (c • f) = c • φ f) :
    ∃ T : L →L[ℂ] F, ‖T‖ ≤ C ∧ ∀ f : S, T (f.toLp 3 volume) = φ f := by
  let e : S →ₗ[ℂ] L := (SchwartzMap.toLpCLM ℂ ℂ 3 volume).toLinearMap
  let A : S →ₗ[ℂ] F := { toFun := φ, map_add' := ha, map_smul' := hs }
  have hd : DenseRange e := dense_schwartz_complex (m := m) (p := 3) ENNReal.ofNat_ne_top
  exact ⟨A.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd hC hφ,
    LinearMap.extendOfNorm_eq hd ⟨C, hφ⟩⟩

/-- A norm bound for the Fourier pairing on the dense class supplies its genuine
extension, preserving the constant. -/
theorem exists_trilinear_completion {σ : E → E → ℂ}
    (hi : ∀ f g h : S, Integrable (fun p : E × E => σ p.1 p.2 * triDens f g h p))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f g h : S,
      ‖triForm σ f g h‖ ≤ C * ‖f.toLp 3 volume‖ * ‖g.toLp 3 volume‖ * ‖h.toLp 3 volume‖) :
    ∃ T : L3Tri m, RealizesTri σ T ∧ ‖T‖ ≤ C := by
  have h₃ (f g : S) : ∃ T : L →L[ℂ] ℂ, ‖T‖ ≤ C * ‖f.toLp 3 volume‖ * ‖g.toLp 3 volume‖ ∧
      ∀ h : S, T (h.toLp 3 volume) = triForm σ f g h := by
    refine lift_schwartz (fun h : S => triForm σ f g h) (by positivity) (hb f g) ?_ ?_
    · intro h h'
      rw [triForm_eq, triForm_eq, triForm_eq, ← integral_add (hi f g h) (hi f g h')]
      simp only [triDens, fourier_coe_add, mul_add]
    · intro c h
      rw [triForm_eq, triForm_eq, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [triDens, fourier_coe_smul]
      ring
  choose T₃ hn₃ he₃ using h₃
  have h₂ (f : S) : ∃ T : L →L[ℂ] L →L[ℂ] ℂ, ‖T‖ ≤ C * ‖f.toLp 3 volume‖ ∧
      ∀ g : S, T (g.toLp 3 volume) = T₃ f g := by
    refine lift_schwartz (T₃ f) (by positivity) (hn₃ f) ?_ ?_
    · intro g g'
      refine ext_of_schwartz fun h => ?_
      rw [add_apply, he₃, he₃, he₃,
        triForm_eq, triForm_eq, triForm_eq, ← integral_add (hi f g h) (hi f g' h)]
      simp only [triDens, fourier_coe_add, mul_add, add_mul]
    · intro c g
      refine ext_of_schwartz fun h => ?_
      rw [smul_apply, he₃, he₃, triForm_eq, triForm_eq, smul_eq_mul,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [triDens, fourier_coe_smul]
      ring
  choose T₂ hn₂ he₂ using h₂
  have h₁ : ∃ T : L3Tri m, ‖T‖ ≤ C ∧ ∀ f : S, T (f.toLp 3 volume) = T₂ f := by
    refine lift_schwartz T₂ hC hn₂ ?_ ?_
    · intro f f'
      refine ext_of_schwartz fun g => ext_of_schwartz fun h => ?_
      rw [add_apply, add_apply, he₂, he₂, he₂,
        he₃, he₃, he₃, triForm_eq, triForm_eq, triForm_eq,
        ← integral_add (hi f g h) (hi f' g h)]
      simp only [triDens, fourier_coe_add, mul_add, add_mul]
    · intro c f
      refine ext_of_schwartz fun g => ext_of_schwartz fun h => ?_
      rw [smul_apply, smul_apply, he₂, he₂,
        he₃, he₃, triForm_eq, triForm_eq, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [triDens, fourier_coe_smul]
      ring
  obtain ⟨T, hn, he⟩ := h₁
  exact ⟨T, fun f g h => ⟨hi f g h, by rw [he, he₂, he₃]⟩, hn⟩

namespace RealizesTri

/-- There is at most one completed form for a given symbol. -/
theorem unique {σ : E → E → ℂ} {T U : L3Tri m}
    (hT : RealizesTri σ T) (hU : RealizesTri σ U) : T = U := by
  refine ext_of_schwartz fun f => ext_of_schwartz fun g => ext_of_schwartz fun h => ?_
  exact (hT f g h).2.trans (hU f g h).2.symm

theorem sub {σ τ : E → E → ℂ} {T U : L3Tri m}
    (hT : RealizesTri σ T) (hU : RealizesTri τ U) :
    RealizesTri (fun ξ η => σ ξ η - τ ξ η) (T - U) := by
  intro f g h
  obtain ⟨ht, ht'⟩ := hT f g h
  obtain ⟨hu, hu'⟩ := hU f g h
  simp only [sub_apply, ht', hu', triForm_eq, sub_mul]
  exact ⟨ht.sub hu, (integral_sub ht hu).symm⟩

theorem smul {σ : E → E → ℂ} {T : L3Tri m} (hT : RealizesTri σ T) (c : ℂ) :
    RealizesTri (fun ξ η => c * σ ξ η) (c • T) := by
  intro f g h
  obtain ⟨ht, ht'⟩ := hT f g h
  refine ⟨?_, ?_⟩
  · simp only [mul_assoc]
    exact ht.const_mul c
  · simp only [smul_apply, smul_eq_mul, ht', triForm_const_mul]

/-- Synthesis of finitely many forms checks the summed integrand as well. -/
theorem sum {ι : Type*} {s : Finset ι} {φ : ι → E → E → ℂ} {A : ι → L3Tri m}
    (h : ∀ i ∈ s, RealizesTri (φ i) (A i)) :
    RealizesTri (fun ξ η => ∑ i ∈ s, φ i ξ η) (∑ i ∈ s, A i) := by
  intro f g l
  have hi := fun i h' => (h i h' f g l).1
  simp only [sum_apply, Finset.sum_mul, triForm_eq]
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi]
  exact Finset.sum_congr rfl fun i hi => ((h i hi f g l).2.trans (triForm_eq _ _ _ _))

end RealizesTri

/-- Localized bounds survive passage to the completion. In particular the bound
retains the localized norms and is independent of the norms of the multipliers. -/
theorem exists_localized_trilinear_completion {σ : E → E → ℂ} {A : ℝ}
    (hσ : TriSymbol σ A) {χ₁ χ₂ χ₃ : E → ℂ} {P Q R : L →L[ℂ] L}
    (hP : RealizesMultiplier χ₁ P) (hQ : RealizesMultiplier χ₂ Q) (hR : RealizesMultiplier χ₃ R)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f g h : S,
      ‖triForm σ f g h‖ₑ ≤ ENNReal.ofReal C * eLpNorm (symbolOp χ₁ f) 3 volume *
        eLpNorm (symbolOp χ₂ g) 3 volume * eLpNorm (symbolOp χ₃ h) 3 volume) :
    ∃ T : L3Tri m, RealizesTri σ T ∧
      ∀ f g h : L, ‖T f g h‖ ≤ C * ‖P f‖ * ‖Q g‖ * ‖R h‖ := by
  have hb' (f g h : S) : ‖triForm σ f g h‖ ≤
      C * ‖P (f.toLp 3 volume)‖ * ‖Q (g.toLp 3 volume)‖ * ‖R (h.toLp 3 volume)‖ := by
    rw [hP.norm_apply, hQ.norm_apply, hR.norm_apply]
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hP.memLp f).eLpNorm_ne_top)
      (hQ.memLp g).eLpNorm_ne_top) (hR.memLp h).eLpNorm_ne_top) (hb f g h)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm] using ht
  obtain ⟨T, hT, _⟩ := exists_trilinear_completion hσ.integrable
    (show 0 ≤ C * ‖P‖ * ‖Q‖ * ‖R‖ by positivity) (fun f g h => (hb' f g h).trans <| by
      refine le_trans (b := C * (‖P‖ * ‖f.toLp 3 volume‖) * (‖Q‖ * ‖g.toLp 3 volume‖) *
        (‖R‖ * ‖h.toLp 3 volume‖)) ?_ (le_of_eq (by ring))
      gcongr
      · exact P.le_opNorm _
      · exact Q.le_opNorm _
      · exact R.le_opNorm _)
  have hd := dense_schwartz_complex (m := m) (p := 3) ENNReal.ofNat_ne_top
  have hc : IsClosed {v : L × L × L |
      ‖T v.1 v.2.1 v.2.2‖ ≤ C * ‖P v.1‖ * ‖Q v.2.1‖ * ‖R v.2.2‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine ⟨T, hT, fun f g h => (hd.prodMap (hd.prodMap hd)).induction_on
    (p := fun v => ‖T v.1 v.2.1 v.2.2‖ ≤ C * ‖P v.1‖ * ‖Q v.2.1‖ * ‖R v.2.2‖)
    (f, g, h) hc ?_⟩
  rintro ⟨x,y,z⟩
  simp only [Prod.map_apply, (hT x y z).2]
  exact hb' x y z

end VacuumTransport
