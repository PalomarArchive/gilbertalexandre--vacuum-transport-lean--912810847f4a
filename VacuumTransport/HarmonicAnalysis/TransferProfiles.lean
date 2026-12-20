module

public import VacuumTransport.HarmonicAnalysis.TransferSeminorm

/-!
# Uniform profiles for high-slot exchange

On a common compact cylinder the two direction maps are smooth and
their images lie on the product of the unit spheres. The angular norm
need only bound ambient derivatives at pairs of unit vectors.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}


namespace Transfer

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "E2" => EuclideanSpace ℝ (Fin (m+m))
local notation "N" => m + 1 + (m + 1) + 1

def shell : Set E2 := {z | pr₁ z ∈ coreAnnulus ∧ pr₂ z ∈ coreAnnulus}

lemma shell_closed : IsClosed (shell (m := m)) :=
  (coreAnnulus_closed.preimage pr₁_contDiff.continuous).inter
    (coreAnnulus_closed.preimage pr₂_contDiff.continuous)

lemma shell_compact : IsCompact (shell (m := m)) := by
  apply (isCompact_closedBall (0:E2) 3).of_isClosed_subset shell_closed
  intro z hz
  have he := norm_jn_sq (pr₁ z) (pr₂ z)
  rw [jn_pr] at he
  rw [mem_closedBall_zero_iff]
  nlinarith [hz.1.2,hz.2.2,norm_nonneg (pr₁ z),norm_nonneg (pr₂ z)]

def cylinder : Set (ℝ × E2) := Icc 0 ((2:ℝ)^(-(7:ℤ))) ×ˢ shell

lemma cylinder_compact : IsCompact (cylinder (m := m)) :=
  isCompact_Icc.prod shell_compact

lemma small {t : ℝ} (ht : t ∈ Icc 0 ((2:ℝ)^(-(7:ℤ)))) :
    t ∈ Ioo (-(1/32)) (1/32) := by
  norm_num at ht ⊢
  constructor <;> linarith

def geom (q : ℝ × E2) : ℝ × E × E :=
  (q.1 * ‖pr₁ q.2‖ / ‖pr₂ q.2‖,dirN (pr₁ q.2),dirN (pr₂ q.2))

def angles (s : ℝ) (p : ℝ × E × E) : E × E :=
  (dirN p.2.1, -dirN (dirN p.2.2 + (s * p.1) • dirN p.2.1))

def coords (s : ℝ) (q : ℝ × E2) := angles s (geom q)

lemma coordinates {s : ℝ} (hs : |s| ≤ 1) {q : ℝ × E2} (hq : q ∈ cylinder) :
    ContDiffAt ℝ ∞ (coords s) q ∧ ‖(coords s q).1‖ = 1 ∧ ‖(coords s q).2‖ = 1 := by
  have hu : ContDiff ℝ ∞ (fun q : ℝ × E2 => pr₁ q.2) := pr₁_contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun q : ℝ × E2 => pr₂ q.2) := pr₂_contDiff.comp contDiff_snd
  have hu' : pr₁ q.2 ≠ 0 := coreAnnulus_ne_zero hq.2.1
  have hv' : pr₂ q.2 ≠ 0 := coreAnnulus_ne_zero hq.2.2
  have hg : ContDiffAt ℝ ∞ geom q :=
    (((contDiffAt_fst.mul (hu.contDiffAt.norm ℝ hu')).div (hv.contDiffAt.norm ℝ hv')
      (norm_ne_zero_iff.mpr hv')).prodMk (((dirN_contDiffAt hu').comp (f := fun p : ℝ × E2 => pr₁ p.2) q hu.contDiffAt).prodMk
        ((dirN_contDiffAt hv').comp (f := fun p : ℝ × E2 => pr₂ p.2) q hv.contDiffAt)))
  let p := geom q
  have he : p.2.1 ≠ 0 := dirN_ne_zero hu'
  have hn : p.2.2 ≠ 0 := dirN_ne_zero hv'
  have hr : |p.1| < 1 / 4 := abs_lt.mpr (small_ratio (small hq.1) hq.2.1 hq.2.2)
  have hz : dirN p.2.2 + (s * p.1) • dirN p.2.1 ≠ 0 := by
    intro h
    have h' := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, norm_dirN he, norm_dirN hn, mul_one] at h'
    nlinarith [abs_nonneg p.1]
  have hu₁ : ContDiffAt ℝ ∞ (fun p : ℝ × E × E => dirN p.2.1) p :=
    (dirN_contDiffAt he).comp (f := fun p : ℝ × E × E => p.2.1) p (by fun_prop)
  have hv₁ : ContDiffAt ℝ ∞ (fun p : ℝ × E × E => dirN p.2.2) p :=
    (dirN_contDiffAt hn).comp (f := fun p : ℝ × E × E => p.2.2) p (by fun_prop)
  have hw := (dirN_contDiffAt hz).comp p (hv₁.add ((contDiffAt_const.mul contDiffAt_fst).smul hu₁))
  have ha : ContDiffAt ℝ ∞ (angles s) p := hu₁.prodMk hw.neg
  exact ⟨ha.comp q hg, norm_dirN he, (norm_neg _).trans (norm_dirN hz)⟩

def weight (d : E → ℂ) (q : ℝ × E2) : ℂ :=
  lpPsiC (pr₁ q.2) * d (pr₂ q.2) * d (-(q.1 • pr₁ q.2 + pr₂ q.2))

lemma weight_smooth {d : E → ℂ} (hd : IsCS d) : ContDiff ℝ ∞ (weight d) := by
  have hu : ContDiff ℝ ∞ (fun q : ℝ × E2 => pr₁ q.2) := pr₁_contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun q : ℝ × E2 => pr₂ q.2) := pr₂_contDiff.comp contDiff_snd
  exact ((isCS_lpPsiC.smooth.comp hu).mul (hd.smooth.comp hv)).mul
    (hd.smooth.comp (((contDiff_fst.smul hu).add hv).neg))

lemma profile_eq (d : E → ℂ) (Ψ : E → E → ℝ) :
    Function.uncurry (radialBand d (transferDiff Ψ)) =
      fun q => weight d q *
        (Complex.ofRealCLM ∘ ((Function.uncurry Ψ ∘ coords 1) - (Function.uncurry Ψ ∘ coords 0))) q := by
  funext q
  simp only [Function.uncurry,radialBand,transferDiff,weight,Function.comp_apply,Pi.sub_apply,
    coords,angles,geom,one_mul,zero_mul,zero_smul,add_zero,dirN_idem,Complex.ofRealCLM_apply]


/-- Ambient derivatives evaluated only on pairs of unit vectors. -/
def AngularBound (Ψ : E → E → ℝ) (B : ℝ) : Prop :=
  ∀ i ≤ triOrder m, ∀ e n : E, ‖e‖ = 1 → ‖n‖ = 1 →
    ‖iteratedFDeriv ℝ i (Function.uncurry Ψ) (e,n)‖ ≤ B

lemma profile_order : N ≤ triOrder m := by unfold triOrder; omega

lemma coord_control {s : ℝ} (hs : |s| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      AngularBound Ψ B → ∀ q ∈ cylinder, Controlled N (C * B) (Function.uncurry Ψ ∘ coords s) q := by
  obtain ⟨D,hD,hd⟩ := compact_control cylinder_compact (f := coords s) («N» := N)
    (fun _ hq => (coordinates hs hq).1.of_le (by simp))
  refine ⟨Nat.factorial N * D ^ N,by positivity,fun Ψ B hΨ hb q hq => ?_⟩
  obtain ⟨_,he,hn⟩ := coordinates hs hq
  have ho : IsOpen (({0}ᶜ ×ˢ {0}ᶜ) : Set (E × E)) :=
    isOpen_compl_singleton.prod isOpen_compl_singleton
  have hmem : coords s q ∈ (({0}ᶜ ×ˢ {0}ᶜ) : Set (E × E)) :=
    ⟨norm_ne_zero_iff.mp (he.trans_ne one_ne_zero),norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)⟩
  have hw : Controlled N B (Function.uncurry Ψ) (coords s q) :=
    ⟨(hΨ.contDiffAt (ho.mem_nhds hmem)).of_le (by exact_mod_cast profile_order (m := m)),
      fun i hi => hb i (hi.trans profile_order) _ _ he hn⟩
  exact hw.comp (hd q hq) hD

lemma profile_control {d : E → ℂ} (hd : IsCS d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      AngularBound Ψ B → ∀ q ∈ cylinder,
        Controlled N (C * B) (Function.uncurry (radialBand d (transferDiff Ψ))) q := by
  obtain ⟨D,hD,h⟩ := compact_control cylinder_compact (f := weight d) («N» := N)
    (fun _ _ => (weight_smooth hd).contDiffAt.of_le (by simp))
  obtain ⟨C₁,h₁,hc₁⟩ := coord_control (m := m) (s := 1) (by norm_num)
  obtain ⟨C₀,h₀,hc₀⟩ := coord_control (m := m) (s := 0) (by norm_num)
  refine ⟨(2:ℝ)^N * D * (‖Complex.ofRealCLM‖ * (C₁+C₀)),by positivity,
    fun Ψ B hΨ hb q hq => ?_⟩
  have ht := ((hc₁ Ψ B hΨ hb q hq).sub (hc₀ Ψ B hΨ hb q hq)).linear Complex.ofRealCLM
  rw [profile_eq,mul_assoc ((2:ℝ)^N * D),mul_assoc ‖Complex.ofRealCLM‖, add_mul]
  exact (h q hq).mul ht


theorem normalized_profiles {d : E → ℂ} (hd : IsCS d)
    (ha : ∀ ξ, d ξ ≠ 0 → 1/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ψ : E → E → ℝ) (B : ℝ),
      ContDiffOn ℝ (triOrder m) (Function.uncurry Ψ) ({0}ᶜ ×ˢ {0}ᶜ) →
      0 ≤ B → AngularBound Ψ B → ∀ t ∈ Ioc 0 ((2:ℝ) ^ (-(7:ℤ))),
        DoubleAnnulus (normalizeFamily (radialBand d (transferDiff Ψ)) t) (C * B) := by
  obtain ⟨C,hC,h⟩ := profile_control hd
  refine ⟨C,hC,fun Ψ B hΨ hB hb t ht => ?_⟩
  let F := radialBand d (transferDiff Ψ)
  have ht' : t ∈ Icc 0 ((2:ℝ)^(-(7:ℤ))) := ⟨ht.1.le,ht.2⟩
  have hc : ContDiff ℝ N (F t) := by
    have hF := radialBand_regular hd ha (transferDiff_regular hΨ)
    exact (hF.of_le (by exact_mod_cast profile_order (m := m) : (N:ℕ∞ω) ≤ triOrder m)).comp_contDiff
      (f := fun z => (t,z)) (by fun_prop) (fun _ => ⟨small ht', mem_univ _⟩)
  have hzero : F 0 = 0 := by
    ext1 z
    simp only [F,radialBand,zero_mul,zero_div,transferDiff_zero,mul_zero,Pi.zero_apply]
  refine ⟨(hc.const_smul t⁻¹).of_le (by exact_mod_cast Nat.le_succ _),
    fun u v hne => ?_,fun i hi z => ?_⟩
  · have hs := radialBand_support ha (t := t) (H := transferDiff Ψ) (z := jn u v)
      (fun hz => hne (by rw [normalizeFamily,Pi.smul_apply,hz,smul_zero]))
    rw [pr₁_jn,pr₂_jn] at hs
    exact hs
  · change ‖iteratedFDeriv ℝ i (normalizeFamily F t) z‖ ≤ _
    rw [normalizeFamily,iteratedFDeriv_const_smul_apply
      (hc.of_le (by exact_mod_cast hi.trans (Nat.le_succ _))).contDiffAt,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.1), inv_mul_le_iff₀ ht.1,mul_comm t]
    by_cases hz : iteratedFDeriv ℝ i (F t) z = 0
    · rw [hz,norm_zero]
      exact mul_nonneg (mul_nonneg hC hB) ht'.1
    have hz' : z ∈ shell :=
      (closure_minimal (show Function.support (F t) ⊆ shell from fun _ h' =>
        radialBand_support ha h') shell_closed)
        (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := F t) i hz)
    exact parameter_gain ht'.1 (fun u hu => h Ψ B hΨ hb (u,z) ⟨⟨hu.1,hu.2.trans ht'.2⟩,hz'⟩)
      hzero i hi

end Transfer

end VacuumTransport
