module

public import VacuumTransport.HarmonicAnalysis.AngularLimits
public import VacuumTransport.HarmonicAnalysis.LambdaL3
public import VacuumTransport.HarmonicAnalysis.PrincipalLimit

/-!
# The first two principal ideals for the actual fields of (M9)

The angular forms act on the normalized sequence `Λw`. Inserting a matrix
coefficient of `P_b` in the low or the first high direction, then summing the
contracted index, gives exactly the projected physical field in (M12).
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section
namespace VacuumTransport

open Microlocal SchwartzPDE

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m
local notation "S" => 𝓢(E, ℂ)
local notation "J" => (Fin m × FI m)

/-- Products of smooth coefficients of the two angular directions. -/
def AngularFn.mul (Ψ Φ : AngularFn m) : AngularFn m :=
  ⟨fun e n => Ψ.val e n * Φ.val e n, Ψ.smooth.mul Φ.smooth⟩

lemma AngularFn.mul_apply (Ψ Φ : AngularFn m) (e n : E) :
    (Ψ.mul Φ).val e n = Ψ.val e n * Φ.val e n := rfl

/-- Reflect the direction of the high slot. -/
def AngularFn.flipHigh (Ψ : AngularFn m) : AngularFn m :=
  ⟨fun e n => Ψ.val e (-n), Ψ.smooth.comp
    (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
    (fun _ hx => ⟨hx.1, neg_ne_zero.mpr hx.2⟩)⟩

lemma AngularFn.flipHigh_apply (Ψ : AngularFn m) (e n : E) :
    Ψ.flipHigh.val e n = Ψ.val e (-n) := rfl

lemma SepBands.symbol_mul (D : SepBands m) (K : ℤ) (Ψ Φ : AngularFn m) (ξ η : E) :
    D.symbol K (Ψ.mul Φ) ξ η = D.symbol K Ψ ξ η * Φ.val (dirN ξ) (dirN η) := by
  unfold symbol
  rw [sepSym_eq_mul, sepSym_eq_mul D.low D.band K (angularTest Ψ.val)]
  by_cases h : ξ ≠ 0 ∧ η ≠ 0 <;> simp [angularTest, h, mul_assoc, AngularFn.mul_apply]

lemma FourierData.mul_bounded {F σ : E → ℂ} (hF : FourierData F)
    (hσ : ContDiffOn ℝ ∞ σ {0}ᶜ) (hm : Measurable σ) (hb : ∃ C : ℝ, ∀ ξ, ‖σ ξ‖ ≤ C) :
    FourierData (fun ξ => σ ξ * F ξ) := by
  obtain ⟨C, hc⟩ := hb
  obtain ⟨B, hB⟩ := hF.bdd
  have hC := (norm_nonneg _).trans (hc 0)
  have hme := hm.mul hF.measurable
  refine ⟨hσ.mul hF.smooth, by rw [hF.zero, mul_zero], hme, ⟨C * B, fun ξ => ?_⟩,
    hF.integrable.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hc), ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hc ξ) (hB ξ) (norm_nonneg _) hC
  · refine (hF.square.norm.const_mul C).mono' hme.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc ξ) (norm_nonneg _)

lemma FourierData.fintype_sum {ι : Type*} [Fintype ι] {F : ι → E → ℂ}
    (h : ∀ i, FourierData (F i)) : FourierData (fun ξ => ∑ i, F i ξ) := by
  choose C hc using fun i => (h i).bdd
  refine ⟨ContDiffOn.sum fun i _ => (h i).smooth, by simp [fun i => (h i).zero],
    Finset.measurable_fun_sum _ (fun i _ => (h i).measurable), ⟨∑ i, C i, fun ξ => ?_⟩,
    integrable_finsetSum _ (fun i _ => (h i).integrable),
    memLp_finsetSum _ (fun i _ => (h i).square)⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc i ξ)

variable [NeZero m]

namespace Principal

/-- The symmetrized matrix unit paired with the tensor component `P`. -/
def unit (P : FI m) := symPart (Eu P)

omit [NeZero m] in
lemma unit_symm (P : FI m) : IsSymmM (unit P) := symPart_isSymm _

def coefficient (b : LorentzMetric m) (P Q : FI m) (e : E) :=
  Pform_g b (toCov e) (unit P) (unit Q)

lemma coefficient_pop (b : LorentzMetric m) (P Q : FI m) (e : E) :
    coefficient b P Q e = Pop_g b (toCov e) (unit Q) P.1 P.2 :=
  Pform_g_symPart_Eu b _ (unit_symm _) _

lemma coefficient_smooth (b : LorentzMetric m) (P Q : FI m) :
    ContDiff ℝ ∞ (coefficient b P Q) := by
  have h : ContDiff ℝ ∞ (fun x : Cov m => Pform_g b x (unit P) (unit Q)) := by
    simp_rw [Pform_g_eq_sum_BformI]
    fun_prop
  exact h.comp contDiff_toCov

lemma coefficient_even (b : LorentzMetric m) (P Q : FI m) (e : E) :
    coefficient b P Q (-e) = coefficient b P Q e :=
  Pform_g_neg b _ _ _

def lowDir (b : LorentzMetric m) (P Q : FI m) : AngularFn m :=
  ⟨fun e _ => coefficient b P Q e, ((coefficient_smooth _ _ _).comp contDiff_fst).contDiffOn⟩

def highDir (b : LorentzMetric m) (P Q : FI m) : AngularFn m :=
  ⟨fun _ n => coefficient b P Q n, ((coefficient_smooth _ _ _).comp contDiff_snd).contDiffOn⟩

lemma density_fourierData (b : LorentzMetric m) (w : FI m → S) (P : FI m) :
    FourierData (density b w P) := by
  refine FourierData.fintype_sum (F := fun Q ξ =>
    matEntry (PopLin b) P.1 P.2 Q.1 Q.2 ξ * lamDensity (w Q) ξ) fun Q => ?_
  refine (lamDensity_fourierData (w Q)).mul_bounded ?_
    (measurable_matEntry_PopLin _ _ _ _ _) (exists_bound_PopLin_entry _ _ _ _ _)
  intro ξ hξ
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    ((contDiff_PopLin_entry b P.1 P.2 Q.1 Q.2).contDiffAt.comp ξ
      (contDiffAt_dirCov hξ))).contDiffWithinAt

lemma density_angular (b : LorentzMetric m) {w : FI m → S}
    (hw : ∀ a c, w (a,c) = w (c,a)) (P : FI m) (ξ : E) :
    density b w P ξ = ∑ Q : FI m, (coefficient b P Q (dirN ξ) : ℂ) * lamDensity (w Q) ξ := by
  rw [density_eq b w hw P ξ, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  change radius ξ * ((coefficient b P Q (dirN ξ) : ℂ) * 𝓕 (⇑(w Q)) ξ) = _
  rw [radius, lamDensity]
  ring

lemma action_low (D : SepBands m) (b : LorentzMetric m) {w : FI m → S}
    (hw : ∀ a c, w (a,c) = w (c,a)) (K : ℤ) (Ψ : AngularFn m) (P : FI m) (f g : S) :
    ∑ Q, D.action K (Ψ.mul (lowDir b P Q)) (LambdaL3 (w Q)) (LambdaL3 f) (LambdaL3 g) =
      D.action K Ψ (density_fourierData b w P).field (LambdaL3 f) (LambdaL3 g) := by
  choose A hσ using fun Q => D.triSymbol K (Ψ.mul (lowDir b P Q))
  have h := fun Q => (D.realizes K _).apply_LambdaL3 (hσ Q) (w Q) f g
  obtain ⟨_, hs⟩ := D.triSymbol K Ψ
  have he := ((D.realizes K _).apply_FourierData hs (density_fourierData b w P)
    (lamDensity_fourierData f) (lamDensity_fourierData g)).2
  change _ = D.action K Ψ (density_fourierData b w P).field (lamDensity_fourierData f).field
    (lamDensity_fourierData g).field
  rw [he, Finset.sum_congr rfl (fun Q _ => (h Q).2), ← integral_finsetSum _ (fun Q _ => (h Q).1)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [density_angular b hw, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [D.symbol_mul]
  simp only [lowDir, mul_assoc]

lemma action_high (D : SepBands m) (b : LorentzMetric m) {w : FI m → S}
    (hw : ∀ a c, w (a,c) = w (c,a)) (K : ℤ) (Ψ : AngularFn m) (P : FI m) (f g : S) :
    ∑ Q, D.action K (Ψ.mul (highDir b P Q)) (LambdaL3 f) (LambdaL3 (w Q)) (LambdaL3 g) =
      D.action K Ψ (LambdaL3 f) (density_fourierData b w P).field (LambdaL3 g) := by
  choose A hσ using fun Q => D.triSymbol K (Ψ.mul (highDir b P Q))
  have h := fun Q => (D.realizes K _).apply_LambdaL3 (hσ Q) f (w Q) g
  obtain ⟨_, hs⟩ := D.triSymbol K Ψ
  have he := ((D.realizes K _).apply_FourierData hs (lamDensity_fourierData f)
    (density_fourierData b w P) (lamDensity_fourierData g)).2
  change _ = D.action K Ψ (lamDensity_fourierData f).field (density_fourierData b w P).field
    (lamDensity_fourierData g).field
  rw [he, Finset.sum_congr rfl (fun Q _ => (h Q).2), ← integral_finsetSum _ (fun Q _ => (h Q).1)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [density_angular b hw, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [D.symbol_mul]
  simp only [highDir]
  ring

/-- The normalized residual in completed cubic space has exactly the (M12) norm. -/
lemma residual_norm (b : LorentzMetric m) (w : FI m → S) (P : FI m) :
    ‖(density_fourierData b w P).field‖ =
      (eLpNorm (residual b w P) 3 volume).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (density_fourierData b w P).coe_field, residual_eq_inverse]

theorem normalized_residual_zero (b : LorentzMetric m) {p : ℝ} (hp : 3 < p)
    {B : ℕ → J → J → S} {w : ℕ → FI m → S} (H : Mixed.M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P : FI m) :
    Tendsto (fun i => ‖(density_fourierData b (w i) P).field‖) atTop (𝓝 0) := by
  simp_rw [residual_norm]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (M12 b hp H hs P)

end Principal

theorem Mixed.M9Sequence.lambda_bound_norm {ι : Type*} [Fintype ι] {p : ℝ}
    {C : (Fin m × ι) → (Fin m × ι) → ℂ}
    {B : ℕ → (Fin m × ι) → (Fin m × ι) → S} {w : ℕ → ι → S}
    (hp : 3 ≤ p) (H : M9Sequence p C B w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i A, ‖LambdaL3 (w i A)‖ ≤ M := by
  obtain ⟨U, hU, hu⟩ := LambdaL3_bound (m := m) (Nat.pos_of_ne_zero (NeZero.ne m))
  obtain ⟨V, hV, hv⟩ := H.grad_bound (by norm_num) hp
  refine ⟨(U * V).toReal, ENNReal.toReal_nonneg, fun i A => ?_⟩
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hU hV)
    ((hu _).trans (mul_le_mul_of_nonneg_left (hv i A) zero_le))

/-- The sequence in (M12), (M16) and (M21), indexed by the actual field components. -/
def normalized {ι : Type*} (w : ℕ → ι → S) (i : ℕ) (A : ι) : L := LambdaL3 (w i A)

namespace AngularExtraction

open Principal Mixed

variable {D : SepBands m} {I : Filter ℕ} {G : Filter ℤ}
  {w : ℕ → FI m → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)} {p : ℝ}

theorem principal_first [I.NeBot] [G.NeBot] (X : AngularExtraction D (normalized w) I G)
    (hI : I ≤ atTop) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → S} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P R S' : FI m) (Ψ : AngularFn m) :
    ∑ Q, X.outer Q R S' (Ψ.mul (lowDir b P Q)) = 0 := by
  obtain ⟨M, hM, hu⟩ := H.lambda_bound_norm hp.le
  have hres := (normalized_residual_zero b hp H hs P).mono_left hI
  have hsub (K : ℤ) : ∑ Q, X.inner K Q R S' (Ψ.mul (lowDir b P Q)) = 0 := by
    have ht := tendsto_finsetSum Finset.univ fun Q _ => X.first K Q R S' (Ψ.mul (lowDir b P Q))
    simp only [normalized, action_low D b (hs _)] at ht
    have h0 := ((hres.const_mul ‖D.action K Ψ‖).mul_const M).mul_const M
    rw [mul_zero, zero_mul, zero_mul] at h0
    refine tendsto_nhds_unique ht (squeeze_zero_norm (fun i => ?_) h0)
    refine (norm_tri_apply_le _ _ _ _).trans ?_
    gcongr <;> exact hu i _
  have ht := tendsto_finsetSum Finset.univ fun Q _ => X.second Q R S' (Ψ.mul (lowDir b P Q))
  simp only [hsub] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem principal_second [I.NeBot] [G.NeBot] (X : AngularExtraction D (normalized w) I G)
    (hI : I ≤ atTop) (b : LorentzMetric m) (hp : 3 < p)
    {B : ℕ → J → J → S} (H : M9Sequence p (frozen b) B w)
    (hs : ∀ i a c, w i (a,c) = w i (c,a)) (P R S' : FI m) (Ψ : AngularFn m) :
    ∑ Q, X.outer R Q S' (Ψ.mul (highDir b P Q)) = 0 := by
  obtain ⟨M, hM, hu⟩ := H.lambda_bound_norm hp.le
  have hres := (normalized_residual_zero b hp H hs P).mono_left hI
  have hsub (K : ℤ) : ∑ Q, X.inner K R Q S' (Ψ.mul (highDir b P Q)) = 0 := by
    have ht := tendsto_finsetSum Finset.univ fun Q _ => X.first K R Q S' (Ψ.mul (highDir b P Q))
    simp only [normalized, action_high D b (hs _)] at ht
    have h0 := (hres.const_mul (‖D.action K Ψ‖ * M)).mul_const M
    rw [mul_zero, zero_mul] at h0
    refine tendsto_nhds_unique ht (squeeze_zero_norm (fun i => ?_) h0)
    refine (norm_tri_apply_le _ _ _ _).trans ?_
    gcongr <;> exact hu i _
  have ht := tendsto_finsetSum Finset.univ fun Q _ => X.second R Q S' (Ψ.mul (highDir b P Q))
  simp only [hsub] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end AngularExtraction

end VacuumTransport
