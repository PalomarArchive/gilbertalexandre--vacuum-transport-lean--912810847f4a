module

public import VacuumTransport.HarmonicAnalysis.M10Vertex

/-!
# The radial extension of the symmetrized cubic symbol

The divided difference from the mixed test also removes the apparent pole
of the cubic at zero low frequency. Its value there is precisely (M15).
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

open Mixed Principal
variable [NeZero m] (b : LorentzMetric m) (a : Angular m) (A B C : FI m)

local notation "P" => (ℝ × E × E)

/-- The smooth divided-difference extension at zero low frequency. -/
def amp (ρ : ℝ) (e n : E) : ℝ :=
  (a e - radialSlope a.fn ρ e n) *
    vertex b A B C (ρ • e) n (-(n + ρ • e)) / ‖n + ρ • e‖

def ampDir (ρ : ℝ) (u v : E) : ℂ :=
  (amp b a A B C ρ (dirN u) (dirN v) : ℂ)

lemma amp_limit (e : E) {n : E} (hn : ‖n‖ = 1) :
    amp b a A B C 0 e n = (leadingTest b a A B C).val e n := by
  have hn' := norm_ne_zero_iff.mp (hn ▸ one_ne_zero : ‖n‖ ≠ 0)
  rw [amp, radialSlope_zero, zero_smul, add_zero, vertex_limit, hn, div_one,
    leadingTest_eq _ _ _ _ _ _ hn']

lemma ampDir_limit {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ampDir b a A B C 0 u v = angularTest (leadingTest b a A B C).val u v := by
  rw [ampDir, amp_limit _ _ _ _ _ _ (norm_dirN hv), angularTest, ite_eq_left ⟨hu,hv⟩]


lemma ampDir_smooth :
    ContDiffOn ℝ ∞ (fun p : P => ampDir b a A B C p.1 p.2.1 p.2.2) (variationDomain m) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have he : p.2.1 ≠ 0 := hp.2.1
  have hn : p.2.2 ≠ 0 := hp.2.2
  have hρ : |p.1| < 1/4 := abs_lt.mpr hp.1
  have hE : ContDiffAt ℝ ∞ (fun q : P => dirN q.2.1) p :=
    (dirN_contDiffAt he).comp (f := fun q : P => q.2.1) p (by fun_prop)
  have hN : ContDiffAt ℝ ∞ (fun q : P => dirN q.2.2) p :=
    (dirN_contDiffAt hn).comp (f := fun q : P => q.2.2) p (by fun_prop)
  have hR : ContDiffAt ℝ ∞ (@Prod.fst ℝ (E × E)) p := contDiffAt_fst
  have hnz : dirN p.2.2 + p.1 • dirN p.2.1 ≠ 0 := by
    simpa only [one_smul] using displaced_ne_zero hρ (norm_dirN he) (norm_dirN hn)
      (right_mem_Icc.mpr zero_le_one)
  have hL := hN.add (hR.smul hE)
  have hT := (hR.smul hE).prodMk (hN.prodMk hL.neg)
  have hV := (vertex_smooth b A B C).contDiffAt.comp p hT
  have ha := (a.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (dirN_ne_zero he))).comp p hE
  have ho : IsOpen (variationDomain m) :=
    isOpen_Ioo.prod (isOpen_compl_singleton.prod isOpen_compl_singleton)
  have hd := (radialSlope_smooth a.smooth).contDiffAt (ho.mem_nhds hp)
  have h := ((ha.sub hd).mul hV).div (hL.norm ℝ hnz) (norm_ne_zero_iff.mpr hnz)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p h


lemma amp_exact {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/4) {e n : E}
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    (amp b a A B C ρ e n : ℂ) = m14 b a A B C (ρ • e) n := by
  have hs := radialSlope_eq a.smooth (show |ρ| < 1/4 by rwa [abs_of_pos hρ]) he hn
  have ht : a (ρ • e) + a n + a (-(n + ρ • e)) =
      ρ * (a e - radialSlope a.fn ρ e n) := by
    rw [a.hom _ hρ, a.odd, mul_sub, hs]
    ring
  rw [m14, show third (ρ • e,n) = -(n + ρ • e) by simp [third,add_comm],
    ht, norm_neg, norm_smul, Real.norm_of_nonneg hρ.le, he, hn, mul_one, mul_one, mul_assoc,
    mul_div_mul_left _ _ hρ.ne']
  rfl

lemma ampDir_exact {ξ η : E} (hξ : ξ ≠ 0) (hη : η ≠ 0) (hsmall : ‖ξ‖ / ‖η‖ < 1/4) :
    ampDir b a A B C (‖ξ‖ / ‖η‖) ξ η = m14 b a A B C ξ η := by
  have hξ' := norm_pos_iff.mpr hξ
  have hη' := norm_pos_iff.mpr hη
  let ρ := ‖ξ‖ / ‖η‖
  have hρ : 0 < ρ := div_pos hξ' hη'
  let p := (ρ • dirN ξ, dirN η)
  have hp : p ∈ regularPlane := by
    refine ⟨smul_ne_zero hρ.ne' (dirN_ne_zero hξ),dirN_ne_zero hη,?_⟩
    have hz := displaced_ne_zero (show |ρ| < 1/4 by rw [abs_of_pos hρ]; exact hsmall)
      (norm_dirN hξ) (norm_dirN hη) (right_mem_Icc.mpr zero_le_one)
    simpa only [p, third, neg_ne_zero, one_smul, add_comm] using hz
  have h := (m14_plane b a A B C).scale ‖η‖ hη' p hp
  change m14 b a A B C (‖η‖ • (ρ • dirN ξ)) (‖η‖ • dirN η) =
    m14 b a A B C (ρ • dirN ξ) (dirN η) at h
  rw [smul_smul, show ‖η‖ * ρ = ‖ξ‖ from mul_div_cancel₀ _ hη'.ne',
    norm_dirN_recover, norm_dirN_recover] at h
  rw [ampDir, amp_exact _ _ _ _ _ hρ hsmall (norm_dirN hξ) (norm_dirN hη)]
  exact h.symm

end FlatCubic

end VacuumTransport
end
