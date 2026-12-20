module

public import VacuumTransport.HarmonicAnalysis.TransportSymbol

/-!
# Spatial convolution of a transport symbol

At a frozen base point the angular factor is a separated test. Integration
by parts in that point moves the derivative of the translated cutoff to
the original symbol. All directional derivatives are actual Fréchet
derivatives, and the compact spatial product has zero total derivative.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport
variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))

namespace Microlocal
open VacuumSequence


namespace TransportSymbolOn

/-- Freeze the angular test at the spatial point `y`. -/
def tensor (φ : Cut m) (a : Rm m × Rm m → ℝ) (y : Rm m) (p : Rm m × Rm m) : ℝ :=
  φ (p.1-y) * a (y,p.2)

def spatialProduct (φ : Cut m) (a : Rm m × Rm m → ℝ) (x ξ y : Rm m) : ℝ :=
  φ (x-y) * a (y,ξ)

variable {U : Set (Rm m)} {a : Rm m × Rm m → ℝ}

lemma derivative_integral (φ : Cut m) (v : Rm m) :
    ∫ x, fderiv ℝ φ.fn x v = 0 := by
  have h := φ.smooth.continuous_fderiv (by simp)
  have hd : Integrable (fun x => fderiv ℝ φ.fn x v) :=
    (h.clm_apply continuous_const).integrable_of_hasCompactSupport (φ.compact.fderiv_apply ℝ v)
  have hi : Integrable φ.fn := φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1:ℝ)) (g := φ.fn) (v := v) (μ := volume)
    (by simp) (by simpa) (by simpa)
    (fun _ _ => differentiableAt_const _) (fun x _ => φ.smooth.differentiable (by simp) x)
  simpa using he

lemma product_cut (ha : TransportSymbolOn U a) (φ : Cut m) (x : Rm m)
    {ξ : Rm m} (hξ : ξ ≠ 0) :
    ∃ u : Cut m, u.fn = spatialProduct φ a x ξ := by
  have hs : ContDiff ℝ ∞ (fun y : Rm m => a (y,ξ)) := by
    rw [← contDiffOn_univ]
    exact ha.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => hξ)
  have hp : ContDiff ℝ ∞ (fun y => φ (x-y)) :=
    φ.smooth.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport (fun y => φ (x-y)) :=
    φ.compact.comp_homeomorph (Homeomorph.subLeft x)
  exact ⟨⟨_,hp.mul hs,hc.mul_right⟩,rfl⟩

variable [NeZero m]

lemma tensor_derivative (ha : TransportSymbolOn U a) (φ : Cut m)
    (x y : Rm m) {ξ : Rm m} (hξ : ξ ≠ 0) (v : Rm m × Rm m) :
    fderiv ℝ (tensor φ a y) (x,ξ) v =
      φ (x-y) * fderiv ℝ a (y,ξ) (0,v.2) + a (y,ξ) * fderiv ℝ φ.fn (x-y) v.1 := by
  let p := (x,ξ)
  have ha' := (ha.smooth.contDiffAt (isOpen_cot.mem_nhds
    (show (y,ξ) ∈ _ from hξ))).differentiableAt (by simp)
  have h₁ := ((φ.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp p
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_sub (hasFDerivAt_const y p)))
  have h₂ := ha'.hasFDerivAt.comp p ((hasFDerivAt_const (𝕜 := ℝ) y p).prodMk (hasFDerivAt_snd (p := p)))
  have hd := (h₁.fun_mul h₂).fderiv
  change fderiv ℝ (fun q : Rm m × Rm m => φ (q.1-y) * a (y,q.2)) p v = _
  simp only [Function.comp_def] at hd
  rw [hd]
  simp [p]

lemma product_derivative (ha : TransportSymbolOn U a) (φ : Cut m)
    (x y : Rm m) {ξ : Rm m} (hξ : ξ ≠ 0) (v : Rm m) :
    fderiv ℝ (spatialProduct φ a x ξ) y v =
      φ (x-y) * fderiv ℝ a (y,ξ) (v,0) - a (y,ξ) * fderiv ℝ φ.fn (x-y) v := by
  have ha' := (ha.smooth.contDiffAt (isOpen_cot.mem_nhds
    (show (y,ξ) ∈ _ from hξ))).differentiableAt (by simp)
  have h₁ := ((φ.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id y)))
  have h₂ := ha'.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const ξ y))
  have hd := (h₁.fun_mul h₂).fderiv
  change fderiv ℝ (fun q : Rm m => φ (x-q) * a (q,ξ)) y v = _
  simp only [Function.comp_def,id_eq] at hd
  rw [hd]
  simp [sub_eq_add_neg]

lemma tensor_product_derivative (ha : TransportSymbolOn U a) (φ : Cut m)
    (x y : Rm m) {ξ : Rm m} (hξ : ξ ≠ 0) (v : Rm m × Rm m) :
    fderiv ℝ (tensor φ a y) (x,ξ) v =
      φ (x-y) * fderiv ℝ a (y,ξ) v - fderiv ℝ (spatialProduct φ a x ξ) y v.1 := by
  rw [ha.tensor_derivative φ x y hξ, ha.product_derivative φ x y hξ]
  have h := (fderiv ℝ a (y,ξ)).map_add (v.1,0) (0,v.2)
  rw [show (v.1,0) + (0,v.2) = v by simp] at h
  rw [h]
  ring

variable {g : Rm m → LorentzMetric m}

/-- Convolution in the base variable. The total spatial derivative of the
compact product has zero integral, transferring the derivative from the
mollifier to the symbol. The metric is held fixed throughout. -/
theorem tensor_integral (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) (φ : Cut m) (z : Xs m) :
    ∫ y, exactBracket g (tensor φ a y) z =
      ∫ t, φ t * shiftedBracket g a t z := by
  let v := hamiltonDirection g z
  let F := fun t => φ t * shiftedBracket g a t z
  have hξ : (z.2 : Rm m) ≠ 0 := cotPt_mem z
  obtain ⟨u,hu⟩ := ha.product_cut φ z.1 hξ
  have he (y : Rm m) :
      exactBracket g (tensor φ a y) z = F (z.1-y) - fderiv ℝ u.fn y v.1 := by
    rw [exactBracket_apply, ha.tensor_product_derivative φ z.1 y hξ, hu]
    simp only [F,shiftedBracket, sub_sub_cancel, v]
  have hcont : Continuous fun t => shiftedBracket g a t z :=
    (ha.continuous_shifted hinv hg).comp (continuous_id.prodMk continuous_const)
  have hF : Integrable F :=
    (φ.smooth.continuous.mul hcont).integrable_of_hasCompactSupport φ.compact.mul_right
  have hf : Integrable (fun y => F (z.1-y)) :=
    (Measure.measurePreserving_sub_left volume z.1).integrable_comp_of_integrable hF
  have hd : Integrable (fun y => fderiv ℝ u.fn y v.1) :=
    ((u.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (u.compact.fderiv_apply ℝ v.1)
  simp_rw [he]
  rw [integral_sub hf hd, derivative_integral, sub_zero, integral_sub_left_eq_self]

lemma tensor_formula (ha : TransportSymbolOn U a) (φ : Cut m) (y : Rm m) (z : Xs m) :
    exactBracket g (tensor φ a y) z =
      φ (z.1-y) * fderiv ℝ a (y,(z.2 : Rm m)) (0,(hamiltonDirection g z).2) +
      a (y,(z.2 : Rm m)) * fderiv ℝ φ.fn (z.1-y) (hamiltonDirection g z).1 := by
  rw [exactBracket_apply]
  exact ha.tensor_derivative φ _ y (cotPt_mem z) _

lemma continuous_tensor (ha : TransportSymbolOn U a)
    (hinv : Continuous fun x => (g x).inv)
    (hg : ∀ i j, ContDiff ℝ 1 fun x => (g x).mat i j) (φ : Cut m) :
    Continuous fun p : Rm m × Xs m => exactBracket g (tensor φ a p.1) p.2 := by
  have hP : Continuous fun p : Rm m × Xs m => (p.1,(p.2.2 : Rm m)) := by fun_prop
  have hs := (ha.smooth.continuousOn_fderiv_of_isOpen isOpen_cot (by simp)).comp_continuous
    hP (fun p => cotPt_mem p.2)
  have ha' := ha.smooth.continuousOn.comp_continuous hP (fun p => cotPt_mem p.2)
  have hv := (continuous_hamiltonDirection hinv hg).comp
    (continuous_snd (X := Rm m) (Y := Xs m))
  have ht : Continuous fun p : Rm m × Xs m => p.2.1 - p.1 := by fun_prop
  simp_rw [ha.tensor_formula]
  exact ((φ.smooth.continuous.comp ht).mul
    (hs.clm_apply (continuous_const.prodMk hv.snd))).add
      (ha'.mul (((φ.smooth.continuous_fderiv (by simp)).comp ht).clm_apply hv.fst))

end TransportSymbolOn

end Microlocal

end VacuumTransport
end
