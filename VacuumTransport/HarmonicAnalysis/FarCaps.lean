module

public import VacuumTransport.HarmonicAnalysis.NearCaps
public import VacuumTransport.HarmonicAnalysis.M10Vertex
public import VacuumTransport.HarmonicAnalysis.AngularIdealPartition

/-!
# Noncharacteristic geometry on far cap triples

The topological support is used so that division by the sum of the
three squared symbols is legitimate on a neighbourhood of every
regular point where the cap product can be nonzero.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport.FlatCubic

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m
local notation "Triple" => (E × E × E)

def capTriple (δ : ℝ) (s : Finset E) (t : Triple) : E → E → ℂ :=
  triFactors (baseCap δ s t.1) (baseCap δ s t.2.1) (baseCap δ s t.2.2)

lemma baseCap_smooth {δ C : ℝ} {s : Finset E} {H S F : E → L →L[ℂ] L}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hc : CollarCaps δ C s H S F)
    {ν : E} (hν : ν ∈ s) : ContDiffOn ℝ ∞ (baseCap δ s ν) {0}ᶜ := by
  obtain ⟨_, _, hb⟩ := capProfR_bounds (m := m) (m + 2)
  obtain ⟨hsm, hs, hbd⟩ := hb hδ (by linarith) hc.net hc.cover (hc.net.1 ν hν)
  exact (capProfile_slot (capProfile_capProf hsm hs hbd) hδ ν).smooth

lemma capTriple_smooth {δ C : ℝ} {s : Finset E} {H S F : E → L →L[ℂ] L}
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hc : CollarCaps δ C s H S F)
    {t : Triple} (ht : t ∈ s ×ˢ s ×ˢ s) :
    ContDiffOn ℝ ∞ (Function.uncurry (capTriple δ s t)) regularPlane := by
  simp only [Finset.mem_product] at ht
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have h₁ := (baseCap_smooth hδ hd hc ht.1).contDiffAt
    (isOpen_compl_singleton.mem_nhds hp.1)
  have h₂ := (baseCap_smooth hδ hd hc ht.2.1).contDiffAt
    (isOpen_compl_singleton.mem_nhds hp.2.1)
  have h₃ := (baseCap_smooth hδ hd hc ht.2.2).contDiffAt
    (isOpen_compl_singleton.mem_nhds hp.2.2)
  exact ((h₁.comp p contDiffAt_fst).mul (h₂.comp p contDiffAt_snd)).mul
    (h₃.comp p third_smooth.contDiffAt)

lemma capTriple_smul (δ : ℝ) (s : Finset E) (t : Triple) (r : ℝ) (hr : 0 < r) (ξ η : E) :
    capTriple δ s t (r • ξ) (r • η) = capTriple δ s t ξ η := by
  simp only [capTriple, triFactors, baseCap, ← smul_add, ← smul_neg, capSym_smul _ _ _ hr]

variable [NeZero m]

def Q (b : LorentzMetric m) (ξ : E) := qb_g b (toCov ξ)

def Qsum (b : LorentzMetric m) (p : E × E) :=
  Q b p.1 ^ 2 + Q b p.2 ^ 2 + Q b (third p) ^ 2

lemma Q_smooth (b : LorentzMetric m) : ContDiff ℝ ∞ (Q b) := by
  have h : ContDiff ℝ ∞ (fun x : Cov m => qb_g b x) := by
    simp only [qb_g, qbI, bdotI]
    fun_prop
  exact h.comp contDiff_toCov

lemma Q_smul (b : LorentzMetric m) (r : ℝ) (ξ : E) :
    Q b (r • ξ) = r ^ 2 * Q b ξ := by
  change qb_g b (r • toCov ξ) = r ^ 2 * qb_g b (toCov ξ)
  simp only [qb_g, qbI, bdotI_smul_left, bdotI_smul_right]
  ring

lemma Qsum_smooth (b : LorentzMetric m) : ContDiff ℝ ∞ (Qsum b) :=
  (((Q_smooth b).comp contDiff_fst).pow 2 |>.add
    (((Q_smooth b).comp contDiff_snd).pow 2)).add
    (((Q_smooth b).comp third_smooth).pow 2)

lemma Qsum_smul (b : LorentzMetric m) (r : ℝ) (p : E × E) :
    Qsum b (r • p) = r ^ 4 * Qsum b p := by
  simp only [Qsum, third_dil, Prod.smul_fst, Prod.smul_snd, Q_smul]
  ring

private lemma null_pair_aligned (b : LorentzMetric m) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (h₁ : Q b x = 0) (h₂ : Q b y = 0) (h₃ : Q b (-(x+y)) = 0) :
    dirN x = dirN y ∨ dirN x = -dirN y := by
  have hq : bdot_g b (toCov x) (toCov y) = 0 := by
    change qb_g b (-(toCov x + toCov y)) = 0 at h₃
    rw [qb_g_neg, qb_g_add] at h₃
    unfold Q at h₁ h₂
    linarith
  have h₁' : Q b (dirN x) = 0 := by rw [dirN, Q_smul, h₁, mul_zero]
  have h₂' : Q b (dirN y) = 0 := by rw [dirN, Q_smul, h₂, mul_zero]
  have hq' : bdot_g b (toCov (dirN x)) (toCov (dirN y)) = 0 := by
    change bdot_g b (‖x‖⁻¹ • toCov x) (‖y‖⁻¹ • toCov y) = 0
    simp only [bdot_g, bdotI_smul_left, bdotI_smul_right] at hq ⊢
    rw [hq, mul_zero, mul_zero]
  have hu (z : E) (hz : z ≠ 0) : toCov (dirN z) ⬝ᵥ toCov (dirN z) = 1 := by
    rw [AngularIdeal.dot_toCov, norm_dirN hz, one_pow]
  rcases ((unit_pair_mem_Δ₀_iff b (hu x hx) (hu y hy)).mp ⟨hq', h₂', h₁'⟩).2 with h | h
  · exact Or.inl (PiLp.ext fun i => congrFun h i)
  · exact Or.inr (PiLp.ext fun i => congrFun h i)

omit [NeZero m] in
private lemma signed_chord {ν μ x y : E} {δ : ℝ}
    (hx : ‖x - ν‖ ≤ 2 * δ) (hy : ‖y - μ‖ ≤ 2 * δ) (he : x = y ∨ x = -y) :
    ‖ν - μ‖ ≤ 4 * δ ∨ ‖ν + μ‖ ≤ 4 * δ := by
  rcases he with rfl | rfl
  · left
    rw [show ν - μ = (x - μ) - (x - ν) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  · right
    rw [show ν + μ = -((-y - ν) + (y - μ)) by abel, norm_neg]
    exact (norm_add_le _ _).trans (by linarith)

omit [NeZero m] in
private lemma closed_chord {δ C : ℝ} {s : Finset E} {H S F : E → L →L[ℂ] L}
    (hc : CollarCaps δ C s H S F) {t : Triple} {p : E × E}
    (hts : p ∈ tsupport (Function.uncurry (capTriple δ s t))) (f : E × E → E)
    (hf : Continuous f) (hp : f p ≠ 0) {ν : E} (hν : ν ∈ s)
    (h : ∀ q : E × E, capTriple δ s t q.1 q.2 ≠ 0 → baseCap δ s ν (f q) ≠ 0) :
    ‖dirN (f p) - ν‖ ≤ 2 * δ := by
  by_contra! hl
  have hd : ContinuousAt dirN (f p) :=
    contDiffOn_phaseDirection.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hp)
  have hu : ∀ᶠ q in 𝓝 p, 2 * δ < ‖dirN (f q) - ν‖ :=
    continuousAt_const.eventually_lt
      ((hd.comp hf.continuousAt).sub continuousAt_const).norm hl
  obtain ⟨q, hq, hq'⟩ := ((mem_closure_iff_frequently.mp hts).and_eventually hu).exists
  exact (hc.localized ν hν (f q) (h q hq)).asymm hq'

/-- A regular triple in the closed support of a far sector cannot be
simultaneously characteristic. -/
lemma far_Qsum (b : LorentzMetric m) {δ C : ℝ} {s : Finset E} {H S F : E → L →L[ℂ] L}
    (_hδ : 0 < δ) (_hd : δ ≤ 1/100) (hc : CollarCaps δ C s H S F)
    {t : Triple} (ht : t ∈ s ×ˢ s ×ˢ s) (hfar : t ∉ nearTriples δ s)
    {p : E × E} (hp : p ∈ regularPlane)
    (hts : p ∈ tsupport (Function.uncurry (capTriple δ s t))) : Qsum b p ≠ 0 := by
  intro hz
  apply hfar
  refine Finset.mem_filter.mpr ⟨ht, ?_⟩
  simp only [Finset.mem_product] at ht
  have h₁ := closed_chord hc hts Prod.fst continuous_fst hp.1 ht.1
    (fun _ h => left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₂ := closed_chord hc hts Prod.snd continuous_snd hp.2.1 ht.2.1
    (fun _ h => right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h₃ := closed_chord hc hts third third_smooth.continuous hp.2.2 ht.2.2
    (fun _ h => right_ne_zero_of_mul h)
  unfold Qsum at hz
  have ha : Q b p.1 = 0 := by nlinarith [sq_nonneg (Q b p.2), sq_nonneg (Q b (third p))]
  have hb : Q b p.2 = 0 := by nlinarith [sq_nonneg (Q b (third p))]
  have hd : Q b (third p) = 0 := by nlinarith
  refine ⟨signed_chord h₁ h₂ (null_pair_aligned b hp.1 hp.2.1 ha hb hd),
    signed_chord h₁ h₃ (null_pair_aligned b hp.1 hp.2.2 ha hd ?_)⟩
  rwa [show -(p.1 + third p) = p.2 by unfold third; abel]

end VacuumTransport.FlatCubic
