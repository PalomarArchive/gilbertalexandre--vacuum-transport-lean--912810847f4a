module

public import VacuumTransport.HarmonicAnalysis.M10Separated
public import VacuumTransport.HarmonicAnalysis.FarCaps
public import VacuumTransport.HarmonicAnalysis.NearCaps

/-!
# The near-collinear comparable contribution

On the conservation plane the three linear corrections with a common
centre sum to zero. The three remaining terms have one small cap factor
each. We apply the summed comparable estimate before summing the
near-collinear triples, retaining the aperture gain on all three slots.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace

noncomputable section
namespace VacuumTransport

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "L" => L3Field m
local notation "Triple" => (E × E × E)

theorem RealizesTri.add {σ τ : E → E → ℂ} {T U : L3Tri m}
    (hT : RealizesTri σ T) (hU : RealizesTri τ U) :
    RealizesTri (fun ξ η => σ ξ η + τ ξ η) (T + U) := by
  intro f g h
  obtain ⟨ht, ht'⟩ := hT f g h
  obtain ⟨hu, hu'⟩ := hU f g h
  simp only [add_apply, ht', hu', triForm_eq, add_mul]
  exact ⟨ht.add hu, (integral_add ht hu).symm⟩

namespace FlatCubic

open Microlocal Microlocal.VacuumSequence

private def wardRemainder (a : Angular m) (l x : E) := a (dirN x) - a l * ⟪l, dirN x⟫

private lemma wardRemainder_mul (a : Angular m) (l : E) {x : E} (hx : x ≠ 0) :
    ‖x‖ * wardRemainder a l x = a x - a l * ⟪l,x⟫ := by
  have h := norm_pos_iff.mpr hx
  simp only [wardRemainder, dirN, a.hom _ (inv_pos.mpr h), real_inner_smul_right]
  field_simp

private lemma ward_sum (a : Angular m) (l : E) {p : E × E} (hp : p ∈ regularPlane) :
    ‖p.1‖ * wardRemainder a l p.1 + ‖p.2‖ * wardRemainder a l p.2 +
      ‖third p‖ * wardRemainder a l (third p) = testSum a p := by
  rw [wardRemainder_mul a l hp.1, wardRemainder_mul a l hp.2.1,
    wardRemainder_mul a l hp.2.2, testSum, third, inner_neg_right, inner_add_right]
  ring

variable [NeZero m]
variable (b : LorentzMetric m) (A B C : FI m)

private def vertexFactor (f : E × E → E) (p : E × E) : ℂ :=
  ((‖f p‖ * vertex b A B C p.1 p.2 (third p) / mass p : ℝ) : ℂ)

private lemma vertexFactor_plane {f : E × E → E} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ (r : ℝ) p, f (r • p) = r • f p) (hn : ∀ p ∈ regularPlane, f p ≠ 0) :
    PlaneSymbol (vertexFactor b A B C f) where
  smooth := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (((hf.contDiffOn.norm ℝ hn).mul (vertex_plane b A B C).contDiffOn).div mass_smooth
      (fun _ hp => mass_ne_zero hp))
  scale r hr p _ := by
    rw [vertexFactor, vertexFactor, hd, norm_smul, Real.norm_of_nonneg hr.le, mass_dil hr,
      Prod.smul_fst, Prod.smul_snd, third_dil, vertex_smul]
    rw [show r * ‖f p‖ * (r ^ 2 * vertex b A B C p.1 p.2 (third p)) =
      r ^ 3 * (‖f p‖ * vertex b A B C p.1 p.2 (third p)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]

private lemma ward_symbol (a : Angular m) (K : ℤ) (l ξ η : E) :
    regular b a A B C K ξ η =
      cut K (vertexFactor b A B C Prod.fst) ξ η * wardRemainder a l ξ +
      cut K (vertexFactor b A B C Prod.snd) ξ η * wardRemainder a l η +
      cut K (vertexFactor b A B C third) ξ η * wardRemainder a l (third (ξ,η)) := by
  by_cases hp : (ξ,η) ∈ regularPlane
  · simp only [regular, cut, ite_eq_left hp, vertexFactor, Function.uncurry_apply_pair]
    rw [m14_eq b a A B C (ξ,η), ← ward_sum a l hp]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div]
    ring
  · simp only [regular, cut, ite_eq_right hp, zero_mul, add_zero]

private lemma ward_cap_symbol (a : Angular m) (K : ℤ) (δ : ℝ) (s : Finset E)
    (t : Triple) :
    (fun ξ η => regular b a A B C K ξ η * capTriple δ s t ξ η) =
    fun ξ η =>
      cut K (vertexFactor b A B C Prod.fst) ξ η *
        triFactors (gainCap a δ s t.1 t.1) (baseCap δ s t.2.1) (baseCap δ s t.2.2) ξ η +
      cut K (vertexFactor b A B C Prod.snd) ξ η *
        triFactors (baseCap δ s t.1) (gainCap a δ s t.1 t.2.1) (baseCap δ s t.2.2) ξ η +
      cut K (vertexFactor b A B C third) ξ η *
        triFactors (baseCap δ s t.1) (baseCap δ s t.2.1) (gainCap a δ s t.1 t.2.2) ξ η := by
  funext ξ η
  rw [ward_symbol b A B C a K t.1]
  simp only [capTriple, triFactors, gainCap, wardRemainder, third]
  ring

/-- The near-collinear symbol admits an absolutely convergent realization
on Schwartz data, extending to all cubic Lebesgue inputs with one factor
of the aperture times the enlarged-cap cube-sum bound. -/
theorem near_action (hm : 3 ≤ m) (b : LorentzMetric m) (a : Angular m)
    (A B C : FI m) {K : ℤ} (hK : 8 ≤ K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {δ R : ℝ} {s : Finset E} {H S F : E → L →L[ℂ] L},
      0 < δ → δ ≤ 1/100 → 0 ≤ R → CollarCaps δ R s H S F →
      ∃ T : L3Tri m, RealizesTri (fun ξ η => ∑ t ∈ nearTriples δ s,
        regular b a A B C K ξ η * capTriple δ s t ξ η) T ∧ ‖T‖ ≤ D * δ * R := by
  have h₁ := vertexFactor_plane b A B C (f := Prod.fst)
    contDiff_fst (fun _ _ => rfl) (fun _ h => h.1)
  have h₂ := vertexFactor_plane b A B C (f := Prod.snd)
    contDiff_snd (fun _ _ => rfl) (fun _ h => h.2.1)
  have h₃ := vertexFactor_plane b A B C third_smooth third_dil (fun _ h => h.2.2)
  obtain ⟨P, hP, hp⟩ := h₁.comparable hK
  obtain ⟨Q, hQ, hq⟩ := h₂.comparable hK
  obtain ⟨U, hU, hu⟩ := h₃.comparable hK
  obtain ⟨V, hV, hv⟩ := comparable_caploc_completion hm
  obtain ⟨M, hM, hcap⟩ := gainCap_localized a
  let N := (2*K+2).toNat
  let D := V * (2 * (N:ℝ) + 5) * (P + Q + U) * M ^ 3
  let Z := ((2 * 13 ^ m : ℕ) : ℝ) ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  have hZ : 0 ≤ Z := sq_nonneg _
  refine ⟨D * Z, mul_nonneg hD hZ, ?_⟩
  intro δ R s H S F hδ hd hR hc
  have hx (t : Triple) (ht : t ∈ nearTriples δ s) :
      ∃ T : L3Tri m, RealizesTri (fun ξ η =>
        regular b a A B C K ξ η * capTriple δ s t ξ η) T ∧
        ∀ f g h : L, ‖T f g h‖ ≤ D * δ * ‖S t.1 f‖ * ‖S t.2.1 g‖ * ‖S t.2.2 h‖ := by
    obtain ⟨hs, ht₂, ht₃⟩ := Finset.mem_filter.mp ht
    simp only [Finset.mem_product] at hs
    obtain ⟨hb₁, ha₁⟩ := hcap hδ hd hc t.1 hs.1
    obtain ⟨hb₂, ha₂⟩ := hcap hδ hd hc t.2.1 hs.2.1
    obtain ⟨hb₃, ha₃⟩ := hcap hδ hd hc t.2.2 hs.2.2
    have hs₁ := hc.sharp.1 _ hs.1
    have hs₂ := hc.sharp.1 _ hs.2.1
    have hs₃ := hc.sharp.1 _ hs.2.2
    have h₁' := ha₁ t.1 hs.1 (Or.inl (by simp only [sub_self, norm_zero]; positivity))
    obtain ⟨T₁, ht₁, hT₁⟩ := hv hp h₁' hb₂ hb₃ hs₁ hs₂ hs₃
    obtain ⟨T₂, ht₂', hT₂⟩ := hv hq hb₁ (ha₂ _ hs.1 ht₂) hb₃ hs₁ hs₂ hs₃
    obtain ⟨T₃, ht₃', hT₃⟩ := hv hu hb₁ hb₂ (ha₃ _ hs.1 ht₃) hs₁ hs₂ hs₃
    refine ⟨T₁ + T₂ + T₃, ?_, fun f g h => ?_⟩
    · rw [ward_cap_symbol]
      exact (ht₁.add ht₂').add ht₃'
    · simp only [add_apply]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add (hT₁ f g h) (hT₂ f g h))) (hT₃ f g h)).trans_eq ?_)
      unfold D N
      ring
  choose! T hT using hx
  refine ⟨∑ t ∈ nearTriples δ s, T t, RealizesTri.sum
    (φ := fun t ξ η => regular b a A B C K ξ η * capTriple δ s t ξ η)
    (fun t ht => (hT t ht).1), ?_⟩
  refine (near_net_opNorm_le hδ hR (mul_nonneg hD hδ.le) hc
    (T := T) (fun t ht => (hT t ht).2)).trans_eq ?_
  unfold Z
  ring

end FlatCubic

end VacuumTransport
