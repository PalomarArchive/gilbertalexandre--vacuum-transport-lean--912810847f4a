module

public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13
public import VacuumTransport.LpAndDiagonalCollar.FourierPDE

/-!
# Projected Ricci for a constant Lorentzian metric

Proposition 22, Step 2. Factor the normalized symbol on the Euclidean sphere
through the actual Hessian of the chosen background, including the density factor.
This gives a uniform estimate even when the frequencies approach the null cone.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

local notation "E" => EuclideanSpace ℝ (Fin m)

open SchwartzPDE

/-- The normalized projected symbol for the *same* metric as in the Hessian. -/
def qRL_g (g : LorentzMetric m) (ζ : Cov m) : Mat m →ₗ[ℝ] Mat m :=
  qb_g g ζ • RprojL ζ

/-- The transfer symbol. Only the fixed trace reversal and density depend on the metric.
The Euclidean projection has no division by the Lorentzian null form. -/
def Qdir_g (g : LorentzMetric m) (ζ : Cov m) : Mat m →ₗ[ℝ] Mat m :=
  QL_g g (RprojL ζ)

lemma contDiffAt_Qdir_g (g : LorentzMetric m) (X : Mat m) (a b : Fin m)
    {ζ : Cov m} (hζ : nsq ζ ≠ 0) : ContDiffAt ℝ ∞ (fun z => Qdir_g g z X a b) ζ := by
  let U := trRevInvLowerL g X
  change ContDiffAt ℝ ∞ (fun z => (-2 * g.jb⁻¹) *
    (U a b - (z a * vRec z U b + vRec z U a * z b))) ζ
  have ha : ContDiff ℝ ∞ (fun z : Cov m => z a) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun z : Cov m => z b) := by fun_prop
  exact contDiffAt_const.mul (contDiffAt_const.sub ((ha.contDiffAt.mul
    (contDiffAt_vRec_apply _ b hζ)).add ((contDiffAt_vRec_apply _ a hζ).mul hb.contDiffAt)))

/-- Smooth entries on the Euclidean unit sphere yield degree-zero Mikhlin multipliers. -/
lemma mikhlinSymbol_matEntry {S : Cov m → Mat m →ₗ[ℝ] Mat m} (a b c d : Fin m)
    (hS : ∀ ζ, nsq ζ = 1 → ContDiffAt ℝ ∞ (fun z => S z (Matrix.single c d 1) a b) ζ) :
    ∃ A, 0 < A ∧ MikhlinSymbol (matEntry S a b c d) (m + 2) A := by
  have hsm : ContDiffOn ℝ ∞ (matEntry S a b c d) {0}ᶜ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((hS _ (nsq_dirCov hξ0)).comp ξ (contDiffAt_dirCov hξ0))).contDiffWithinAt
  have hhom : ∀ c' : ℝ, 0 < c' → ∀ ξ : E, ξ ≠ 0 →
      matEntry S a b c d (c' • ξ) = matEntry S a b c d ξ :=
    fun c' hc ξ _ => by simp only [matEntry, dirCov_smul hc]
  obtain ⟨A, hA⟩ := mikhlinSymbol_of_homogeneous_zero hsm hhom (m + 2)
  exact ⟨A + 1, by linarith [hA.nonneg], hA.mono (by linarith)⟩

lemma mikhlinSymbol_Qdir_g (g : LorentzMetric m) (a b e f : Fin m) :
    ∃ A, 0 < A ∧ MikhlinSymbol (matEntry (Qdir_g g) a b e f) (m + 2) A :=
  mikhlinSymbol_matEntry _ _ _ _ fun _ h =>
    contDiffAt_Qdir_g g _ a b (by rw [h]; exact one_ne_zero)

lemma contDiff_PopLin_entry (g : LorentzMetric m) (a b c d : Fin m) :
    ContDiff ℝ ∞ (fun ζ => PopLin g ζ (Matrix.single c d 1) a b) := by
  change ContDiff ℝ ∞ (fun ζ => PopEnt g ζ (Matrix.single c d 1) a b)
  simp_rw [Pop_g_single_eq_sum]
  fun_prop

lemma mikhlinSymbol_PopLin (g : LorentzMetric m) (a b c d : Fin m) :
    ∃ A, 0 < A ∧ MikhlinSymbol (matEntry (PopLin g) a b c d) (m + 2) A :=
  mikhlinSymbol_matEntry _ _ _ _ fun _ _ => (contDiff_PopLin_entry g a b c d).contDiffAt

lemma exists_bound_PopLin_entry (g : LorentzMetric m) (e f c d : Fin m) :
    ∃ B, ∀ ξ : E, ‖matEntry (PopLin g) e f c d ξ‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Cov m) 1).exists_bound_of_continuousOn
    (contDiff_PopLin_entry g e f c d).continuous.continuousOn
  refine ⟨B, fun ξ => ?_⟩
  have h := hB (dirCov ξ) (by rw [mem_closedBall, dist_zero_right]; exact norm_dirCov_le ξ)
  simpa [matEntry, Complex.norm_real] using h

lemma measurable_matEntry_PopLin (g : LorentzMetric m) (e f c d : Fin m) :
    Measurable (matEntry (PopLin g) e f c d) :=
  Complex.measurable_ofReal.comp
    ((contDiff_PopLin_entry g e f c d).continuous.measurable.comp measurable_dirCov)

/-- The no-division factorization for each matrix entry, including null directions. -/
lemma matEntry_qR_eq_g (g : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2)
    (a b c d : Fin m) {ξ : E} (hξ : ξ ≠ 0) :
    matEntry (qRL_g g) a b c d ξ =
      ∑ e, ∑ f, matEntry (Qdir_g g) a b e f ξ * matEntry (PopLin g) e f c d ξ := by
  let ζ := dirCov ξ
  have hz : ζ ≠ 0 := fun h => by
    have : nsq ζ = 1 := nsq_dirCov hξ
    rw [h] at this
    simp [nsq, edot] at this
  have hq : qRL_g g ζ (Matrix.single c d 1) =
      Qdir_g g ζ (PopLin g ζ (Matrix.single c d 1)) :=
    q_R_eq_QL_Pop_g g hm2 (RprojL ζ) (fun v => Rproj_gauge hz v) _
  simp only [matEntry]
  rw [hq]
  set U := PopLin g ζ (Matrix.single c d 1)
  conv_lhs => rw [Matrix.matrix_eq_sum_single U]
  simp only [map_sum, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [show Matrix.single e f (U e f) = U e f • Matrix.single e f (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_comm]

/-- **Proposition 22, Step 2, for arbitrary constant Lorentzian metrics.**
The input may have a singularity at frequency zero, e.g. the density `2π|ξ| 𝓕w`
of `Λw`. No strictly positive lower bound for `|q_b|` is assumed. -/
theorem projected_ricci_fourierInv_Lp_g (g : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → E → ℂ), (∀ c d, Integrable (u c d)) →
      ∀ (a b : Fin m), eLpNorm (matInvOp (qRL_g g) u a b) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * ∑ e, ∑ f,
          eLpNorm (matInvOp (PopLin g) u e f) (ENNReal.ofReal p) volume :=
  matInvOp_le_of_factor (matEntry_qR_eq_g g hm2) (mikhlinSymbol_Qdir_g g)
    (exists_bound_PopLin_entry g) (measurable_matEntry_PopLin g) hp

/-- **Projected Ricci on Schwartz fields** for any constant Lorentzian background. -/
theorem projected_ricci_operator_Lp_g (g : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → 𝓢(E, ℂ)) (a b : Fin m),
      eLpNorm (matSymbolOp (qRL_g g) u a b) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * ∑ e, ∑ f,
          eLpNorm (matSymbolOp (PopLin g) u e f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := projected_ricci_fourierInv_Lp_g g hm2 hp
  exact ⟨C, hC, fun u a b => h _ (integrable_fourier_array u) a b⟩

/-- The right side of the Schwartz estimate really is finite. -/
lemma memLp_matSymbolOp_PopLin (g : LorentzMetric m) {p : ℝ} (hp : 1 < p)
    (u : Fin m → Fin m → 𝓢(E, ℂ)) (e f : Fin m) :
    MemLp (matSymbolOp (PopLin g) u e f) (ENNReal.ofReal p) volume := by
  unfold matSymbolOp
  refine memLp_finsetSum _ fun c _ => memLp_finsetSum _ fun d _ => ?_
  obtain ⟨A, hA, hσ⟩ := mikhlinSymbol_PopLin g e f c d
  exact lt_of_le_of_lt (mikhlin_multiplier_Lp one_le_m hA hσ hp (u c d))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((u c d).memLp _ _))

/-- If (M12) holds componentwise then the projected part is small in the same
norm. The limit is taken *after* the uniform multiplier estimate. -/
theorem tendsto_qR_of_M12 (g : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2) {p : ℝ} (hp : 1 < p)
    {ι : Type*} {l : Filter ι} (u : ι → Fin m → Fin m → E → ℂ)
    (hu : ∀ i c d, Integrable (u i c d))
    (hP : ∀ e f, Tendsto (fun i => eLpNorm (matInvOp (PopLin g) (u i) e f)
      (ENNReal.ofReal p) volume) l (𝓝 0)) (a b : Fin m) :
    Tendsto (fun i => eLpNorm (matInvOp (qRL_g g) (u i) a b) (ENNReal.ofReal p) volume)
      l (𝓝 0) := by
  obtain ⟨C, _, h⟩ := projected_ricci_fourierInv_Lp_g g hm2 hp
  have ht : Tendsto (fun i => ∑ e, ∑ f, eLpNorm (matInvOp (PopLin g) (u i) e f)
      (ENNReal.ofReal p) volume) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun e _ =>
      tendsto_finsetSum Finset.univ fun f _ => hP e f
    simpa only [Finset.sum_const_zero] using this
  have ht' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ht (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun i => zero_le) (fun i => h _ (hu i) a b)

/-- The Schwartz estimate with finiteness of both sides, so the bound cannot
be discharged by an infinite right hand side. -/
theorem projected_ricci_operator_finite_g (g : LorentzMetric m) (hm2 : (m : ℝ) ≠ 2)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin m → Fin m → 𝓢(E, ℂ)) (a b : Fin m),
      MemLp (matSymbolOp (PopLin g) u a b) (ENNReal.ofReal p) volume ∧
      MemLp (matSymbolOp (qRL_g g) u a b) (ENNReal.ofReal p) volume ∧
      eLpNorm (matSymbolOp (qRL_g g) u a b) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * ∑ e, ∑ f,
          eLpNorm (matSymbolOp (PopLin g) u e f) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, h⟩ := projected_ricci_operator_Lp_g g hm2 hp
  refine ⟨C, hC, fun u a b => ⟨memLp_matSymbolOp_PopLin g hp u a b, ?_, h u a b⟩⟩
  exact lt_of_le_of_lt (h u a b) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.2 fun e _ => ENNReal.sum_lt_top.2 fun f _ =>
      memLp_matSymbolOp_PopLin g hp u e f))

end VacuumTransport

end
