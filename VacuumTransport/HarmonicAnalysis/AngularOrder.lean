module

public import VacuumTransport.HarmonicAnalysis.TransferUniform
public import VacuumTransport.HarmonicAnalysis.AngularM17

/-!
# Angular order of the iterated limits

A radial extension on a fixed pair of annuli converts derivative bounds
on the product of the unit spheres to compact test bounds. This gives
a single norm bound on all angular components and on the physical trace.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m + m))
local notation "N" => triOrder m

namespace Transfer

def directions (z : E2) : E × E := (dirN (pr₁ z),dirN (pr₂ z))

lemma directions_regular {z : E2} (hz : z ∈ shell) :
    ContDiffAt ℝ ∞ directions z ∧ ‖(directions z).1‖ = 1 ∧ ‖(directions z).2‖ = 1 := by
  have he : pr₁ z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1.1)
  have hn : pr₂ z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.2.1)
  exact ⟨((dirN_contDiffAt he).comp z pr₁_contDiff.contDiffAt).prodMk
    ((dirN_contDiffAt hn).comp z pr₂_contDiff.contDiffAt), norm_dirN he,norm_dirN hn⟩

lemma unitShell_support {x : E} (h : unitShell x ≠ 0) : x ∈ coreAnnulus := by
  have h₁ : 1/2 < ‖x‖ ^ 2 := lt_of_not_ge fun h' => h (unitShell_zero (Or.inl h'))
  have h₂ : ‖x‖ ^ 2 < 3/2 := lt_of_not_ge fun h' => h (unitShell_zero (Or.inr h'))
  constructor <;> nlinarith [norm_nonneg x]

lemma angular_support (Ψ : E → E → ℝ) :
    Function.support (angularExtension Ψ) ⊆ shell := by
  intro z hz
  change angularExtension Ψ z ≠ 0 at hz
  exact ⟨unitShell_support (fun h => hz (by simp [angularExtension,h])),
    unitShell_support (fun h => hz (by simp [angularExtension,h]))⟩

def pull (Ψ : E → E → ℝ) (x y : E) := Ψ (dirN x) (dirN y)

lemma pull_regular {k : ℕ∞ω} (hk : k ≤ (∞:ℕ∞ω)) {Ψ : E → E → ℝ}
    (hΨ : ContDiffOn ℝ k (Function.uncurry Ψ) (angularDomain m)) :
    ContDiffOn ℝ k (Function.uncurry (pull Ψ)) (angularDomain m) := by
  let κ := fun p : E × E => (dirN p.1,dirN p.2)
  have hc : ContDiffOn ℝ k κ (angularDomain m) := by
    intro p hp
    have hp₁ : p.1 ≠ 0 := hp.1
    have hp₂ : p.2 ≠ 0 := hp.2
    exact (((dirN_contDiffAt hp₁).comp (f := Prod.fst) p contDiffAt_fst).prodMk
      ((dirN_contDiffAt hp₂).comp (f := Prod.snd) p contDiffAt_snd)).contDiffWithinAt.of_le hk
  have hκ : MapsTo κ (angularDomain m) (angularDomain m) := fun p hp =>
    ⟨norm_ne_zero_iff.mp ((norm_dirN (show p.1 ≠ 0 from hp.1)).trans_ne one_ne_zero),
      norm_ne_zero_iff.mp ((norm_dirN (show p.2 ≠ 0 from hp.2)).trans_ne one_ne_zero)⟩
  exact hΨ.comp hc hκ

def pulledWeight (z : E2) : ℂ := (unitShell (pr₁ z) * unitShell (pr₂ z) : ℝ)

lemma pull_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ N (Function.uncurry Ψ) (angularDomain m) →
      0 ≤ B → AngularBound Ψ B →
      JointProfile (angularExtension (pull Ψ)) N (C * B) := by
  have hw : ContDiff ℝ ∞ (pulledWeight (m := m)) := Complex.ofRealCLM.contDiff.comp
    ((unitShell_smooth.comp pr₁_contDiff).mul (unitShell_smooth.comp pr₂_contDiff))
  obtain ⟨D,hD,hd⟩ := compact_control shell_compact (f := directions) («N» := N)
    (fun _ hq => (directions_regular hq).1.of_le (by simp))
  obtain ⟨W,hW,hw'⟩ := compact_control shell_compact (f := pulledWeight) («N» := N)
    (fun _ _ => hw.contDiffAt.of_le (by simp))
  refine ⟨(2 : ℝ)^N * W * (‖Complex.ofRealCLM‖ * (Nat.factorial N * D^N)),by positivity,
    fun Ψ B hΨ hB hb => ⟨angularExtension_regular (by simp) (pull_regular (by simp) hΨ),
      angularExtension_support _,fun i hi z => ?_, by unfold triOrder; omega⟩⟩
  by_cases hz : iteratedFDeriv ℝ i (angularExtension (pull Ψ)) z = 0
  · rw [hz,norm_zero]
    positivity
  have hz' : z ∈ shell := closure_minimal (angular_support _) shell_closed
    (support_iteratedFDeriv_subset (𝕜 := ℝ) i hz)
  obtain ⟨_,he,hn⟩ := directions_regular hz'
  have ho : IsOpen (angularDomain m) := isOpen_compl_singleton.prod isOpen_compl_singleton
  have hmem : directions z ∈ angularDomain m :=
    ⟨norm_ne_zero_iff.mp (he.trans_ne one_ne_zero),norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)⟩
  have hc : Controlled N B (Function.uncurry Ψ) (directions z) :=
    ⟨hΨ.contDiffAt (ho.mem_nhds hmem), fun i hi => hb i hi _ _ he hn⟩
  have hf := (hw' z hz').mul ((hc.comp (hd z hz') hD).linear Complex.ofRealCLM)
  have hfun : angularExtension (pull Ψ) =
      fun v => pulledWeight v * (Complex.ofRealCLM ∘ Function.uncurry Ψ ∘ directions) v := by
    funext v
    simp only [angularExtension, pull, Complex.ofReal_mul, pulledWeight,Function.comp_apply,
      Complex.ofRealCLM_apply, Function.uncurry, directions]
  rw [hfun]
  exact (hf.bound i hi).trans_eq (by ring)

end Transfer

open Transfer

def AngularFn.radial (Ψ : AngularFn m) : AngularFn m :=
  ⟨pull Ψ.val,pull_regular le_rfl Ψ.smooth⟩

lemma AngularFn.radial_unit (Ψ : AngularFn m) {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    Ψ.radial.val e n = Ψ.val e n := by
  simp only [radial,pull,dirN,he,hn,inv_one,one_smul]

theorem SepBands.action_uniform (D : SepBands m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ K (Ψ : AngularFn m) (r : ℝ),
      0 ≤ r → AngularBound Ψ.val r → ‖D.action K Ψ‖ ≤ R * r := by
  obtain ⟨R,hR,h⟩ := D.action_seminorm
  obtain ⟨C,hC,hc⟩ := pull_bound (m := m)
  refine ⟨R*C,by positivity,fun K Ψ r hr hb => ?_⟩
  rw [← D.action_congr K (Ψ := Ψ.radial) (fun _ _ => Ψ.radial_unit),mul_assoc]
  exact h K Ψ.radial _ (hc _ _ (Ψ.smooth.of_le (by simp)) hr hb)

namespace AngularExtraction

variable {D : SepBands m} {ι : Type*} {I : Filter ℕ} {G : Filter ℤ}
  [I.NeBot] [G.NeBot] {u : ℕ → ι → L3Field m}

theorem order_uniform (X : AngularExtraction D u I G)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖u i A‖ ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (A B C : ι) (Ψ : AngularFn m) (r : ℝ),
      0 ≤ r → AngularBound Ψ.val r → ‖X.outer A B C Ψ‖ ≤ R * r := by
  obtain ⟨R,hR,h⟩ := D.action_uniform
  refine ⟨R * M^3,by positivity,fun A B C Ψ r hr hb => ?_⟩
  exact (X.bound hu A B C Ψ (Eventually.of_forall (fun K => h K Ψ r hr hb))).trans_eq (by ring)

theorem weighted_uniform [Fintype ι] (X : AngularExtraction D u I G)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖u i A‖ ≤ M) (A : ι) (P : ι → ι → AngularFn m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (Ψ : AngularFn m) (r : ℝ),
      0 ≤ r → AngularBound Ψ.val r → ‖X.weighted A P Ψ‖ ≤ R * r := by
  obtain ⟨R,hR,h⟩ := X.weighted_bound hM hu A P
  obtain ⟨C,hC,hc⟩ := pull_bound (m := m)
  refine ⟨R * (‖Complex.reCLM‖ * C),by positivity,fun Ψ r hr hb => ?_⟩
  have hp := hc _ _ (Ψ.smooth.of_le (by simp)) hr hb
  let F := angularExtension Ψ.radial.val
  have hf : ContDiff ℝ ∞ F := angularExtension_smooth Ψ.radial.smooth
  have hs := Complex.reCLM.contDiff.comp hf
  have he : X.weighted A P (AngularFn.liftJoint hs) = X.weighted A P Ψ := by
    apply X.weighted_congr
    intro x y hx hy
    simp only [AngularFn.liftJoint,Function.comp_apply,Complex.reCLM_apply,F,
      angularExtension,pr₁_jn,pr₂_jn,unitShell_one hx,unitShell_one hy,
      one_mul,Complex.ofReal_re,Ψ.radial_unit hx hy]
  rw [← he,mul_assoc,mul_assoc]
  refine h hs (by positivity) (fun i hi z => ?_)
  have hc' : Controlled N (C*r) F z := ⟨hp.smooth.contDiffAt, fun j hj => hp.bound j hj z⟩
  exact (hc'.linear Complex.reCLM).bound i hi

open Microlocal AngularTrace

/-- The two linear functionals used in (M17) have common finite order
on the product of the unit spheres. -/
theorem physical_order [NeZero m] {w : ℕ → FI m → 𝓢(E,ℂ)}
    (X : AngularExtraction D (normalized w) I G) (b : LorentzMetric m)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖normalized w i A‖ ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (A B C : FI m) (Ψ : AngularFn m) (r : ℝ),
      0 ≤ r → AngularBound Ψ.val r → ‖X.outer A B C Ψ‖ + ‖X.tau b A Ψ‖ ≤ R * r := by
  obtain ⟨R,hR,h⟩ := X.order_uniform hM hu
  choose S hS hs using fun A =>
    X.weighted_uniform hM hu A (derivative b (smooth_transversal b))
  refine ⟨R + ∑ A, S A, add_nonneg hR (Finset.sum_nonneg fun A _ => hS A),
    fun A B C Ψ r hr hb => ?_⟩
  rw [add_mul,tau,LinearMap.neg_apply,norm_neg]
  exact add_le_add (h A B C Ψ r hr hb) ((hs A Ψ r hr hb).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := S) (fun Y _ => hS Y) (Finset.mem_univ A)) hr))

end AngularExtraction

end VacuumTransport
