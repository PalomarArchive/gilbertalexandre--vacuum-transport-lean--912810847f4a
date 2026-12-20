module

public import VacuumTransport.Atlas.AngularField
public import VacuumTransport.Atlas.TransportWeight

/-!
# Actual subsequences and the real defect pairing

Each source names an extracted matrix density and a further cofinal
sequence of its indices. The spatially weighted pairings below therefore
come from the very same Fourier limits as the stress measure.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

variable [NeZero m]

/-- A further cofinal extraction of the sequence which realizes the
matrix defect. -/
structure Source (m : ℕ) [NeZero m] where
  H : SymGaugeFreeData m
  seq : ℕ → ℕ
  cofinal : Tendsto seq atTop atTop

/-- Real part of the complex Hilbert pairing. -/
def ip (u v : L2 m) : ℝ := (inner ℂ u v).re

namespace Source

variable (S : Source m)

def field (P : FI m) (k : ℕ) : 𝓢(Rm m, ℂ) := S.H.h (S.H.MD.φ (S.seq k)) P

def u (P : FI m) (k : ℕ) := potential (S.field P k)

def D (P Q : FI m) (z : Xs m) : ℝ := (S.H.MD.D z P Q).re

abbrev τ := S.H.MD.τ

lemma vanishes (P : FI m) :
    Tendsto (fun k => ((S.field P k).toLp 2 : L2 m)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (S.H.h_L2 P).comp (S.H.MD.mono.tendsto_atTop.comp S.cofinal)

lemma weak (P : FI m) : WeaklyNull (S.u P) := by
  have h := ((S.H.weaklyNull_w P).comp S.H.MD.mono).smul Complex.I
  exact ⟨⟨h.1.choose, fun k => h.1.choose_spec (S.seq k)⟩, fun v => (h.2 v).comp S.cofinal⟩

lemma int (P Q : FI m) : Integrable (S.D P Q) S.τ :=
  (S.H.MD.integrable P Q).re

lemma int_mul (P Q : FI m) {f : Xs m → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z => f z * S.D P Q z) S.τ := by
  obtain ⟨C,hC⟩ := hf.bounded_above_of_compact_support hc
  exact (S.int P Q).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hC)

lemma limit (P Q : FI m) {ψ s t : Rm m → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : Continuous s) (ht : Continuous t) :
    Tendsto (fun k => ip (ang s (S.u P k))
      (mulOp (fun x => (ψ x : ℂ)) (ang t (S.u Q k)))) atTop
      (𝓝 (∫ z, (ψ z.1 * (s z.2 * t z.2)) * S.D P Q z ∂S.τ)) := by
  let W : Bool → Rm m → ℂ := fun b w => if b then (s w : ℂ) else (t w : ℂ)
  have hW : ∀ b, Continuous (W b) := by
    rintro (_|_) <;> simp only [W, Bool.false_eq_true, ↓reduceIte]
    · exact Complex.continuous_ofReal.comp ht
    · exact Complex.continuous_ofReal.comp hs
  let I : Bool → FI m := fun b => if b then P else Q
  have hM := (S.H.MD.tendsto_sf_fmult S.H.weaklyNull_w W hW I true false
    (continuous_ofReal_comp hψ) (hasCompactSupport_ofReal_comp hc)
    (continuous_const (y := (1 : ℂ)))).comp S.cofinal
  simp only [W, I, Bool.false_eq_true, ↓reduceIte, Complex.conj_ofReal, mul_one] at hM
  have hlim := (Complex.continuous_re.tendsto _).comp hM
  have he : fmult (homExt (fun _ : Rm m => (1 : ℂ))) = ContinuousLinearMap.id ℂ (L2 m) := by
    simpa [ang] using ang_one (m := m)
  let f := fun z : Xs m => (ψ z.1 : ℂ) * ((s z.2 : ℂ) * (t z.2 : ℂ))
  have hf : Integrable (fun z => f z * S.H.MD.D z P Q) S.τ := by
    refine S.H.integrable_mul_D ?_ (hasCompactSupport_fst (hasCompactSupport_ofReal_comp hc) _) P Q
    exact (continuous_ofReal_comp hψ |>.comp continuous_fst).mul
      (((continuous_ofReal_comp hs).mul (continuous_ofReal_comp ht)).comp
        (continuous_subtype_val.comp continuous_snd))
  have heq : (∫ z, f z * S.H.MD.D z P Q ∂S.τ).re =
      ∫ z, (ψ z.1 * (s z.2 * t z.2)) * S.D P Q z ∂S.τ := by
    refine (integral_re hf).symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change (f z * S.H.MD.D z P Q).re = _
    rw [show f z = (↑(ψ z.1 * (s z.2 * t z.2)) : ℂ) by simp [f], Complex.re_ofReal_mul]
    rfl
  rw [← heq]
  apply hlim.congr'
  filter_upwards with k
  simp only [Function.comp_apply, sf, he, ContinuousLinearMap.id_apply, ip, u, potential,
    map_smul, inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc,
    neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rfl

/-- First derivatives in the extracted sequence. -/
def grad (P : FI m) (j : Fin m) (k : ℕ) : L2 m := (dS (S.field P k) j).toLp 2

lemma grad_eq (P : FI m) (j : Fin m) (k : ℕ) :
    S.grad P j k = R j (S.u P k) :=
  (R_potential (S.field P k) j).symm

lemma grad_weak (P : FI m) (j : Fin m) : WeaklyNull (S.grad P j) := by
  rw [funext (S.grad_eq P j)]
  exact (S.weak P).map (R j)

lemma grad_limit (P Q : FI m) (i j : Fin m) {ψ s : Rm m → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : Continuous s) :
    Tendsto (fun k => ip (ang s (S.grad P i k))
      (mulOp (fun x => (ψ x : ℂ)) (S.grad Q j k))) atTop
      (𝓝 (∫ z, (ψ z.1 * (s z.2 * lane i z.2 * lane j z.2)) * S.D P Q z ∂S.τ)) := by
  simp_rw [S.grad_eq]
  have h := S.limit P Q hψ hc (show Continuous (fun w => s w * lane i w) from hs.mul (lane_cont i)) (lane_cont j)
  rw [ang_mul hs (lane_cont i)] at h
  exact h

end Source

end Transition

end VacuumTransport.Atlas
