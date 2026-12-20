module

public import VacuumTransport.HarmonicAnalysis.MixedM19

/-!
# Compactly supported paths for the mixed divergence system

Scaling the wave and the coefficient perturbation by the same small
amplitude makes the physical forcing a sum of one linear and one quadratic
term. A uniform bound follows directly, including the variable coefficients.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Module Complex
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport.Mixed

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)


open LineDeriv

variable {ι : Type*} [Fintype ι]

local notation "J" => (Fin m × ι)
local notation "S" => 𝓢(E, ℂ)

lemma sn_scale {z : ℂ} (hz : ‖z‖ₑ ≤ 1) (p : ℝ) (f : S) : sn p (z • f) ≤ sn p f := by
  unfold sn
  change eLpNorm (z • ⇑f) _ _ ≤ _
  rw [eLpNorm_const_smul]
  exact mul_le_of_le_one_left zero_le hz

lemma grad_scale {z : ℂ} (hz : ‖z‖ₑ ≤ 1) (p : ℝ) (f : S) : grad p (z • f) ≤ grad p f := by
  unfold grad
  refine Finset.sum_le_sum fun i _ => ?_
  rw [dj, lineDerivOp_smul]
  exact sn_scale hz _ _

lemma forcing_scale (C : J → J → ℂ) (B : J → J → S) (w : ι → S) (A : ι) (z : ℂ) :
    forcing C (fun i j => z • B i j) (fun i => z • w i) A =
      z • forcing C 0 w A + z • z • forcing 0 B w A := by
  have h (i j : J) :
      flux C (fun i j => z • B i j) (fun i => z • w i) i j =
        z • flux C 0 w i j + z • z • flux 0 B w i j := by
    ext1 x
    simp only [flux, slope, dj, lineDerivOp_smul, Pi.zero_apply, smul2_apply,
      smul_apply, add_apply, zero_apply, smul_eq_mul]
    ring
  simp only [forcing, h, Finset.sum_add_distrib, ← Finset.smul_sum, dj, lineDerivOp_add,
    lineDerivOp_smul]

lemma forcing_scale_bound {p : ℝ} (hp : 2 ≤ p) (C : J → J → ℂ) (B : J → J → S) (w : ι → S)
    (A : ι) {z : ℂ} (hz : ‖z‖ₑ ≤ 1) :
    sn (p/2) (forcing C (fun i j => z • B i j) (fun i => z • w i) A) ≤
      sn (p/2) (forcing C 0 w A) + sn (p/2) (forcing 0 B w A) := by
  have h (f g : S) : sn (p/2) (f + g) ≤ sn (p/2) f + sn (p/2) g :=
    eLpNorm_add_le (f := ⇑f) (g := ⇑g) (ENNReal.one_le_ofReal.mpr (by linarith))
  rw [forcing_scale]
  exact (h _ _).trans (add_le_add (sn_scale hz _ _) ((sn_scale hz _ _).trans (sn_scale hz _ _)))

lemma family_bound {α : Type*} [Fintype α] (F : α → ℝ≥0∞) (hf : ∀ i, F i ≠ ⊤) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ i, F i ≤ M :=
  ⟨∑ i, F i, ENNReal.sum_ne_top.mpr fun i _ => hf i,
    fun i => Finset.single_le_sum (f := F) (fun _ _ => zero_le) (Finset.mem_univ i)⟩

lemma family_sup {α : Type*} [Fintype α] (u : α → S) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ i x, ‖u i x‖ₑ ≤ M := by
  obtain ⟨M, hM, hu⟩ := family_bound
    (fun i => ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 (u i))) (fun _ => ENNReal.ofReal_ne_top)
  refine ⟨M, hM, fun i x => ?_⟩
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ _ _)).trans (hu i)

/-- Scaled compact waves with their genuine nonlinear divergence forcing
satisfy (M9) along every bounded amplitude path tending to zero. -/
theorem scaled_M9 {p : ℝ} (hp : 2 ≤ p) (C : J → J → ℂ)
    {B : J → J → S} (hb : ∀ i j, B i j = B j i) {w : ι → S}
    (hw : ∀ i, HasCompactSupport (⇑(w i))) {z : ℕ → ℂ}
    (hz : ∀ i, ‖z i‖ₑ ≤ 1) (hlim : Tendsto z atTop (𝓝 0)) :
    Nonempty (M9Sequence p C (fun n i j => z n • B i j) (fun n i => z n • w i)) := by
  obtain ⟨U, hU, hB⟩ := family_sup (fun ij : J × J => B ij.1 ij.2)
  obtain ⟨V, hV, hv⟩ := family_sup w
  obtain ⟨M, hM, hm⟩ := family_bound (fun ij : J × J => grad p (B ij.1 ij.2))
    (fun _ => grad_ne_top _ _)
  obtain ⟨G, hG, hg⟩ := family_bound (fun i => grad p (w i)) (fun _ => grad_ne_top _ _)
  obtain ⟨R, hR, hr⟩ := family_bound (fun A => sn (p/2) (forcing C 0 w A) +
    sn (p/2) (forcing 0 B w A)) (fun _ => ENNReal.add_ne_top.mpr ⟨sn_ne_top _ _, sn_ne_top _ _⟩)
  refine ⟨⟨⋃ i, tsupport (⇑(w i)), (isCompact_iUnion hw).measure_lt_top.ne,
    fun n i => (tsupport_smul_subset_right (fun _ => z n) (⇑(w i))).trans (subset_iUnion (fun a => tsupport (⇑(w a))) i),
    M + G + R, ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hM, hG⟩, hR⟩,
    fun n => ‖z n‖ₑ * U, fun _ => ENNReal.mul_ne_top (by finiteness) hU, ?_,
    fun n => ‖z n‖ₑ * V, fun n i x => ?_, ?_, fun n => ?_⟩⟩
  · simpa using ENNReal.Tendsto.mul_const hlim.eNorm (Or.inr hU)
  · rw [smul_apply, smul_eq_mul, eNorm_mul]
    exact mul_le_mul_right (hv i x) _
  · simpa using ENNReal.Tendsto.mul_const hlim.eNorm (Or.inr hV)
  refine ⟨fun i j => by rw [hb i j], fun i j x => ?_, fun i j => ?_, fun i => ?_, fun A => ?_⟩
  · rw [smul_apply, smul_eq_mul, eNorm_mul]
    exact mul_le_mul_right (hB (i,j) x) _
  · exact (grad_scale (hz n) p _).trans ((hm (i,j)).trans (le_add_right (le_add_right le_rfl)))
  · exact (grad_scale (hz n) p _).trans ((hg i).trans (le_add_right (le_add_left le_rfl)))
  · exact (forcing_scale_bound hp C B w A (hz n)).trans ((hr A).trans (le_add_left le_rfl))

end VacuumTransport.Mixed
