module

public import VacuumTransport.Controls.BeatPullbackKernel
public import VacuumTransport.HarmonicAnalysis.AngularPrincipal
public import VacuumTransport.Controls.BeatPullbackSeparator

/-!
# Fixed-gap pullback action on the leading six modes

The remainder from the true metric contributes zero to every fixed
continuous trilinear form on the completed field space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

open Microlocal Microlocal.VacuumSequence FlatCubic

local notation "E" => Rm 4
local notation "S" => 𝓢(E, ℂ)

variable {t : ℝ} (χ : Cut 4)


open SquareModes

/-- A cosine packet splits into two equal-weight modulated waves. -/
lemma packet_modes (v : E) (P : FI 4) (j : ℕ) :
    packet χ v P j = ((polar v P : ℂ) / 2) • (slow v).wave χ.sch j +
      ((polar v P : ℂ) / 2) • (slow (-v)).wave χ.sch j := by
  simp only [packet,cosWave,slow,Carrier.wave,SquareModes.cyclic,low,N,smul_neg,smul_add,smul_smul]
  push_cast
  congr 2 <;> ring

def modeWeight (t : ℝ) (P : FI 4) (i : Label) := (polar (base t i.1) P : ℂ) / 2

lemma lead_modes (t : ℝ) (P : FI 4) (j : ℕ) :
    lead χ t j P = ∑ i, modeWeight t P i • (slow (SquareModes.freq t i)).wave χ.sch j := by
  rw [lead_eq]
  simp only [packet_modes,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.sum_bool,
    modeWeight,SquareModes.freq,base,Bool.false_eq_true,ite_true,ite_false]
  rfl

lemma lead_bound (t : ℝ) (P : FI 4) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j, ‖LambdaL3 (lead χ t j P)‖ ≤ R := by
  obtain ⟨M,hM,hu⟩ := (mixed χ t minkowskiMetric (by norm_num : (0:ℝ) < 4)).lambda_bound_norm
    (by norm_num)
  obtain ⟨R,hR⟩ := (lambda_error_norm χ t P).bddAbove_range
  have hp : 0 ≤ R := (norm_nonneg _).trans (hR (mem_range_self 0))
  refine ⟨M+R,by positivity,fun i => ?_⟩
  have hr := hR (mem_range_self i)
  change ‖LambdaL3 (wave χ t i P) - LambdaL3 (lead χ t i P)‖ ≤ _ at hr
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hu i P) hr)

theorem lead_transfer (t : ℝ) (T : L3Tri 4) (P Q R : FI 4) :
    Tendsto (fun j => T (LambdaL3 (wave χ t j P)) (LambdaL3 (wave χ t j Q))
      (LambdaL3 (wave χ t j R)) - T (LambdaL3 (lead χ t j P)) (LambdaL3 (lead χ t j Q))
      (LambdaL3 (lead χ t j R))) atTop (𝓝 0) := by
  let f := normalized (wave χ t)
  let g := normalized (lead χ t)
  obtain ⟨M,hM,hu⟩ := (mixed χ t minkowskiMetric (by norm_num : (0:ℝ) < 4)).lambda_bound_norm
    (by norm_num)
  obtain ⟨M₁,hM₁,hp⟩ := lead_bound χ t P
  obtain ⟨M₂,hM₂,hq⟩ := lead_bound χ t Q
  have h₁ : Tendsto (fun j => T (f j P - g j P) (f j Q) (f j R)) atTop (𝓝 0) := by
    have h := (((lambda_error_norm χ t P).const_mul ‖T‖).mul_const M).mul_const M
    rw [mul_zero,zero_mul,zero_mul] at h
    refine squeeze_zero_norm (fun j => (norm_tri_apply_le _ _ _ _).trans ?_) h
    dsimp only [f,g,normalized]
    gcongr <;> exact hu _ _
  have h₂ : Tendsto (fun j => T (g j P) (f j Q - g j Q) (f j R)) atTop (𝓝 0) := by
    have h := ((lambda_error_norm χ t Q).const_mul (‖T‖ * M₁)).mul_const M
    rw [mul_zero,zero_mul] at h
    refine squeeze_zero_norm (fun j => (norm_tri_apply_le _ _ _ _).trans ?_) h
    dsimp only [f,g,normalized]
    gcongr
    · exact hp _
    · exact hu _ _
  have h₃ : Tendsto (fun j => T (g j P) (g j Q) (f j R - g j R)) atTop (𝓝 0) := by
    have h := (lambda_error_norm χ t R).const_mul (‖T‖ * M₁ * M₂)
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun j => (norm_tri_apply_le _ _ _ _).trans ?_) h
    dsimp only [f,g,normalized]
    gcongr
    · exact hp _
    · exact hq _
  have ht := (h₁.add h₂).add h₃
  rw [zero_add,zero_add] at ht
  refine ht.congr fun j => ?_
  simp only [f,g,normalized,map_sub,_root_.sub_apply]
  abel

variable (D : SepBands 4) (K : ℤ) (Ψ : AngularFn 4) (P Q R : FI 4)

local notation "ω" => SquareModes.freq

/-- The part of the limiting cubic belonging to one triple of modes. -/
def contribution (t : ℝ) (i k l : Label) : ℂ :=
  if ω t i + ω t k + ω t l = 0 then
    D.symbol K Ψ (ω t i) (ω t k) * weightsL t P i * weightsL t Q k * weightsL t R l *
      (∫ x, χ.sch x ^ 3) else 0

/-- The complete fixed-gap pairing. Off-resonant terms vanish before
any limit in the gap is taken. -/
def pairing (t : ℝ) : ℂ := ∑ i, ∑ k, ∑ l, contribution χ D K Ψ P Q R t i k l

lemma coeff_scaled (t : ℝ) (P : FI 4) (i : Label) :
    weightsL t P i = modeWeight t P i * (‖ω t i‖ : ℂ) := by
  simp only [modeWeight,weightsL,coeffL,SquareModes.freq]
  split
  · ring
  · rw [norm_neg]; ring

lemma contribution_limit (ht : t ≠ 0) (i k l : Label) :
    Tendsto (fun j => modeWeight t P i * modeWeight t Q k * modeWeight t R l *
      act (D.symbol K Ψ) ((slow (ω t i)).wave χ.sch j)
        ((slow (ω t k)).wave χ.sch j) ((slow (ω t l)).wave χ.sch j))
      atTop (𝓝 (contribution χ D K Ψ P Q R t i k l)) := by
  convert (fixed_gap_packet D K Ψ χ.sch (ne_zero ht i) (ne_zero ht k)
    (ω t l)).const_mul (modeWeight t P i * modeWeight t Q k * modeWeight t R l) using 2
  simp only [contribution,coeff_scaled]
  split <;> ring

lemma lead_limit (ht : t ≠ 0) :
    Tendsto (fun j => act (D.symbol K Ψ)
      (lead χ t j P) (lead χ t j Q) (lead χ t j R)) atTop
      (𝓝 (pairing χ D K Ψ P Q R t)) := by
  have h (j : ℕ) := act_expand (D.triSymbol K Ψ) (D.realizes K Ψ)
    (fun i : Label => (slow (ω t i)).wave χ.sch j)
    (modeWeight t P) (modeWeight t Q) (modeWeight t R)
  simp only [lead_modes,h,pairing]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun l _ => contribution_limit χ D K Ψ P Q R ht i k l

/-- Limit of the actual pullback metric, including its quadratic and
cutoff-derivative terms, on the full angular test space. -/
theorem fixed_gap (ht : t ≠ 0) :
    Tendsto (fun j => D.action K Ψ
      (normalized (wave χ t) j P) (normalized (wave χ t) j Q) (normalized (wave χ t) j R))
      atTop (𝓝 (pairing χ D K Ψ P Q R t)) := by
  have h := lead_limit χ D K Ψ P Q R ht
  simp only [act_eq (D.triSymbol K Ψ) (D.realizes K Ψ)] at h
  simpa only [sub_add_cancel,zero_add,normalized] using
    (lead_transfer χ t (D.action K Ψ) P Q R).add h

theorem fixed_gap_integral (ht : t ≠ 0) :
    Tendsto (fun j => act (D.symbol K Ψ)
      (wave χ t j P) (wave χ t j Q) (wave χ t j R)) atTop
      (𝓝 (pairing χ D K Ψ P Q R t)) := by
  simp only [act_eq (D.triSymbol K Ψ) (D.realizes K Ψ)]
  exact fixed_gap χ D K Ψ P Q R ht

/-- For every nonzero beat parameter even the inner limit vanishes
identically once the gap is sufficiently large. -/
theorem pairing_eventually_zero (ht : t ≠ 0) :
    ∀ᶠ K : ℤ in atTop, pairing χ D K Ψ P Q R t = 0 := by
  have h : ∀ᶠ K : ℤ in atTop, ∀ i k : Label, D.symbol K Ψ (ω t i) (ω t k) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      D.symbol_eventually_zero Ψ (ne_zero ht i) (ω t k)
  filter_upwards [h] with K hK
  simp [pairing,contribution,hK]

def innerPairing (ht : t ≠ 0) : AngularFn 4 →ₗ[ℝ] ℂ where
  toFun Φ := pairing χ D K Φ P Q R t
  map_add' Φ Θ := by
    refine tendsto_nhds_unique (fixed_gap χ D K (Φ+Θ) P Q R ht) ?_
    simpa only [map_add,add_apply] using
      (fixed_gap χ D K Φ P Q R ht).add (fixed_gap χ D K Θ P Q R ht)
  map_smul' c Φ := by
    refine tendsto_nhds_unique (fixed_gap χ D K (c • Φ) P Q R ht) ?_
    simpa only [map_smul,smul_apply,RingHom.id_apply] using
      (fixed_gap χ D K Φ P Q R ht).const_smul c

variable {χ}

/-- Both successive limits exist along the ordinary filters on the
entire tail of smooth flat metrics. -/
def Tail.extraction (T : Tail χ t) (ht : t ≠ 0) :
    AngularExtraction D (normalized (fun j => wave χ t (T.start+j))) atTop atTop where
  inner k a b c := innerPairing χ D k a b c ht
  outer _ _ _ := 0
  first k a b c Φ := (fixed_gap χ D k Φ a b c ht).comp T.large
  second a b c Φ := tendsto_const_nhds.congr'
    ((pairing_eventually_zero χ D Φ a b c ht).mono fun _ h => h.symm)

end VacuumTransport.Beats.Exchange
