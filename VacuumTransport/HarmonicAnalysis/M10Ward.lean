module

public import VacuumTransport.HarmonicAnalysis.M10Residual
public import VacuumTransport.HarmonicAnalysis.FarCaps

/-!
# Ward reduction away from the joint characteristic set

The quadratic Ward identity is applied on the conservation plane before
taking the limit. Summing its three cyclic versions gives cancellation
after multiplication by the sum of squares of all three wave symbols.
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

namespace FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence

local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

open Principal

/-- The inverse powers of scale that accompany the quadratic symbols in
the Ward contraction. Keeping the positive powers on the left allows the
identities to hold without restrictions on values off the regular plane. -/
structure InverseDegree (n : ℕ) (F : E × E → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ F regularPlane
  dil : ∀ r : ℝ, 0 < r → ∀ p ∈ regularPlane, F (r • p) * (r : ℂ) ^ n = F p

lemma InverseDegree.turn {n : ℕ} {F : E × E → ℂ} (h : InverseDegree n F) :
    InverseDegree n (F ∘ turn) where
  smooth := h.smooth.comp turn_smooth.contDiffOn (fun _ hp => turn_regular.mpr hp)
  dil r hr p hp := by
    rw [Function.comp_apply, Function.comp_apply, turn_smul]
    exact h.dil r hr _ (turn_regular.mpr hp)

def projected (F : E × E → ℂ) (X : E × E → E) (D : E → E → E → ℝ) (p : E × E) : ℂ :=
  F p * (‖X p‖ : ℂ) ^ 2 * (D p.1 p.2 (third p) : ℂ)

lemma InverseDegree.projected {F : E × E → ℂ} (h : InverseDegree 4 F)
    {X : E × E → E} (hX : ContDiff ℝ ∞ X) (hX' : ∀ p ∈ regularPlane, X p ≠ 0)
    (hX'' : ∀ (r : ℝ) p, X (r • p) = r • X p) {D : E → E → E → ℝ}
    (hD : ContDiff ℝ ∞ (fun p : E × E × E => D p.1 p.2.1 p.2.2))
    (hD' : ∀ (r : ℝ) ξ η ζ, D (r • ξ) (r • η) (r • ζ) = r ^ 2 * D ξ η ζ) :
    PlaneSymbol (FlatCubic.projected F X D) where
  smooth := by
    have h₁ := Complex.ofRealCLM.contDiff.comp_contDiffOn (hX.contDiffOn.norm ℝ hX')
    have ht : ContDiff ℝ ∞ (fun p : E × E => (p.1,p.2,third p)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk third_smooth)
    have h₂ := Complex.ofRealCLM.contDiff (n := ∞) |>.comp (hD.comp ht)
    exact (h.smooth.mul (h₁.pow 2)).mul h₂.contDiffOn
  scale r hr p hp := by
    rw [FlatCubic.projected, FlatCubic.projected, hX'', norm_smul, Real.norm_of_nonneg hr.le,
      Prod.smul_fst, Prod.smul_snd, third_dil, hD', Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, ← h.dil r hr p hp]
    ring

variable [NeZero m] (b : LorentzMetric m)

lemma InverseDegree.wave {F : E × E → ℂ} (h : InverseDegree 6 F) :
    InverseDegree 4 (fun p => F p * (Q b p.1 : ℂ)) where
  smooth := h.smooth.mul
    (Complex.ofRealCLM.contDiff.comp ((Q_smooth b).comp contDiff_fst)).contDiffOn
  dil r hr p hp := by
    rw [Prod.smul_fst, Q_smul, Complex.ofReal_mul, Complex.ofReal_pow, ← h.dil r hr p hp]
    ring

def weighted (K : ℤ) (F : E × E → ℂ) : TriFamily m :=
  fun A B C => cut K (fun p => F p * (vertex b A B C p.1 p.2 (third p) : ℂ))

omit [NeZero m] in
lemma cut_as_mul (K : ℤ) (F : E × E → ℂ) (ξ η : E) :
    cut K F ξ η = cut K (fun _ => 1) ξ η * F (ξ,η) := by
  rw [cut, cut]
  split <;> simp

lemma ward_complex (hm : (m : ℝ) ≠ 2) (A B C : FI m) (p : E × E) :
    (Q b p.1 : ℂ) * (vertex b A B C p.1 p.2 (third p) : ℂ) =
      (∑ P : FI m, coeff b P A p.1 * (‖p.1‖ : ℂ) ^ 2 *
        (vertexD₁ b P B C p.1 p.2 (third p) : ℂ)) +
      (∑ P : FI m, coeff b P B p.2 * (‖p.2‖ : ℂ) ^ 2 *
        (vertexD₂ b A P C p.1 p.2 (third p) : ℂ)) +
      (∑ P : FI m, coeff b P C (third p) * (‖third p‖ : ℂ) ^ 2 *
        (vertexD₃ b A B P p.1 p.2 (third p) : ℂ)) := by
  have h := congrArg Complex.ofReal (vertex_Pop b hm A B C (third_sum p))
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,coeff_scale] at h
  simpa only [Q,vertex,mul_comm (coeff _ _ _ _)] using h

def ward₁ (K : ℤ) (F : E × E → ℂ) (P : FI m) : TriFamily m :=
  fun A B C ξ η => coeff b P A ξ * cut K (projected F Prod.fst (vertexD₁ b P B C)) ξ η

def ward₂ (K : ℤ) (F : E × E → ℂ) (P : FI m) : TriFamily m :=
  fun A B C ξ η => coeff b P B η * cut K (projected F Prod.snd (vertexD₂ b A P C)) ξ η

def ward₃ (K : ℤ) (F : E × E → ℂ) (P : FI m) : TriFamily m :=
  fun A B C ξ η => coeff b P C (third (ξ,η)) * cut K (projected F third (vertexD₃ b A B P)) ξ η

lemma weighted_ward (hm : (m : ℝ) ≠ 2) (K : ℤ) (F : E × E → ℂ) :
    weighted b K (fun p => F p * (Q b p.1 : ℂ)) =
      (∑ P, ward₁ b K F P) + (∑ P, ward₂ b K F P) + (∑ P, ward₃ b K F P) := by
  funext A B C ξ η
  simp only [weighted, Pi.add_apply, Finset.sum_apply, ward₁, ward₂, ward₃]
  have hc := cut_as_mul K (m := m)
  rw [hc,mul_assoc (F _), ward_complex b hm A B C (ξ,η), mul_add, mul_add, mul_add, mul_add]
  repeat' rw [Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    refine Finset.sum_congr rfl fun P _ => ?_
    conv_rhs => rw [hc,projected]
    ring

theorem weighted_wave_vanish (hm : (m : ℝ) ≠ 2)
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K)
    {F : E × E → ℂ} (hF : InverseDegree 4 F) :
    Vanishes w (weighted b K (fun q => F q * (Q b q.1 : ℂ))) := by
  rw [weighted_ward b hm]
  refine Vanishes.add (Vanishes.add (Vanishes.sum fun P _ => ?_)
    (Vanishes.sum fun P _ => ?_)) (Vanishes.sum fun P _ => ?_)
  · exact principal_vanish b H hK P (σ := fun B C =>
      projected F Prod.fst (vertexD₁ b P B C)) fun B C =>
      hF.projected contDiff_fst (fun _ h => h.1) (fun _ _ => rfl)
        (vertexD₁_smooth b P B C) (vertexD₁_smul b P B C)
  · exact principal_vanish_second b H hK P (σ := fun A C =>
      projected F Prod.snd (vertexD₂ b A P C)) fun A C =>
      hF.projected contDiff_snd (fun _ h => h.2.1) (fun _ _ => rfl)
        (vertexD₂_smooth b A P C) (vertexD₂_smul b A P C)
  · exact principal_vanish_third b H hK P (σ := fun A B =>
      projected F third (vertexD₃ b A B P)) fun A B =>
      hF.projected third_smooth (fun _ h => h.2.2) third_dil
        (vertexD₃_smooth b A B P) (vertexD₃_smul b A B P)

lemma weighted_add (K : ℤ) (F G : E × E → ℂ) :
    weighted b K (fun p => F p + G p) = weighted b K F + weighted b K G := by
  funext A B C ξ η
  simp only [weighted,Pi.add_apply]
  rw [cut,cut,cut]
  split <;> ring

lemma weighted_cycle (K : ℤ) (F : E × E → ℂ) :
    cyclic (weighted b K F) = weighted b K (F ∘ turn) := by
  funext A B C ξ η
  let p := (ξ,η)
  let G := fun q : E × E => F q * (vertex b B C A q.1 q.2 (third q) : ℂ)
  change cut K G (turn p).1 (turn p).2 = _
  rw [← cut_turn]
  change cut K (G ∘ turn) ξ η =
    cut K (fun q => F (turn q) * (vertex b A B C q.1 q.2 (third q) : ℂ)) ξ η
  congr 1
  funext q
  change F (turn q) * (vertex b B C A q.2 (third q) (third (q.2,third q)) : ℂ) = _
  rw [third_rot,vertex_cycle b A B C]

/-- Divide the nonresonant amplitude among all three principal symbols.
No choice of a dominant slot is needed. -/
theorem weighted_Qsum_vanish (hm : (m : ℝ) ≠ 2)
    {w : ℕ → FI m → S} (H : M12Sequence b w) {K : ℤ} (hK : 8 ≤ K)
    {F : E × E → ℂ} (hF : InverseDegree 6 F) :
    Vanishes w (weighted b K (fun q => F q * (Qsum b q : ℂ))) := by
  have hsq {G : E × E → ℂ} (hG : InverseDegree 6 G) :
      Vanishes w (weighted b K (fun q => G q * (Q b q.1 : ℂ) ^ 2)) := by
    simpa only [sq,mul_assoc] using
      weighted_wave_vanish b hm H hK (hG.wave b)
  have h₂ := (hsq hF.turn.turn).cycle
  have h₃ := (hsq hF.turn).cycle.cycle
  rw [weighted_cycle] at h₂
  rw [weighted_cycle, weighted_cycle] at h₃
  simp only [Function.comp_def, turn_cube] at h₂ h₃
  have h := ((hsq hF).add h₂).add h₃
  rw [← weighted_add, ← weighted_add] at h
  convert h using 2
  funext q
  simp only [Qsum,Complex.ofReal_add,Complex.ofReal_pow,mul_add,turn]

end FlatCubic

end VacuumTransport
end
