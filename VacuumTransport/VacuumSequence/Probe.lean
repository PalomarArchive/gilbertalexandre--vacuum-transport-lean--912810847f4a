module

public import VacuumTransport.VacuumSequence.Pairing
public import VacuumTransport.Microlocal.FourierNormalization
public import VacuumTransport.HarmonicAnalysis.ConcreteM12M19

/-!
# Probing the localized vacuum equation in L²

Plancherel moves the differentiated probe onto the flux. A homogeneous
order-zero multiplier on L² agrees almost everywhere with the operator of
the Mikhlin theorem. This controls the probe in L³, dual to the quadratic
forcing in L^(3/2).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


lemma fmult_ibp [NeZero m] (f g : 𝓢(Rm m, ℂ)) (a : Fin m) {σ : Rm m → ℂ} (hσ : Bdd σ) :
    inner ℂ (f.toLp 2 : L2 m) (fmult σ ((dS g a).toLp 2)) =
      -inner ℂ ((dS f a).toLp 2 : L2 m) (fmult σ (g.toLp 2)) := by
  conv_rhs => arg 1; rw [← inner_FTL_FTL]
  rw [← inner_FTL_FTL, FTL_fmult, FTL_fmult,
    inner_mulOp_right hσ.memLp, inner_mulOp_right hσ.memLp, ← integral_neg]
  simp only [FTL_toLp]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 f).coeFn_toLp 2 (volume : Measure (Rm m)),
    (𝓕 g).coeFn_toLp 2 (volume : Measure (Rm m)),
    (𝓕 (dS f a)).coeFn_toLp 2 (volume : Measure (Rm m)),
    (𝓕 (dS g a)).coeFn_toLp 2 (volume : Measure (Rm m))] with ξ hf hg hf' hg'
  simp only [hf, hg, hf', hg', fourier_dS, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma fmult_eq_symbolOp {σ : Rm m → ℂ} (hσ : Bdd σ) (f : 𝓢(Rm m, ℂ)) :
    ⇑(fmult σ (f.toLp 2)) =ᵐ[volume] symbolOp σ f := by
  refine fmult_eq_fourierInv_of_ae hσ ?_ ?_
  · rw [FTL_toLp]
    exact (𝓕 f).coeFn_toLp 2 volume
  · exact (𝓕 f).integrable

lemma smooth_homExt {σ : Rm m → ℂ} (hσ : Smooth σ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (homExt σ) {0}ᶜ := by
  have h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ : Rm m => σ (‖ξ‖⁻¹ • ξ)) {0}ᶜ := by
    intro ξ hξ
    have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η : Rm m => ‖η‖) ξ :=
      contDiffAt_norm ℝ hξ
    exact (hσ.contDiffAt.comp ξ ((hn.inv (norm_ne_zero_iff.mpr hξ)).smul
      contDiffAt_id)).contDiffWithinAt
  exact h.congr fun _ hξ => homExt_of_ne hξ

lemma lp_real {p : ℝ} (hp : 0 < p) {f : Rm m → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal =
    (∫ x, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity), one_div]

lemma inner_holder {f : 𝓢(Rm m, ℂ)} {g : L2 m} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hg : MemLp (⇑g) (ENNReal.ofReal q) volume) :
    ‖inner ℂ (f.toLp 2 : L2 m) g‖ ≤
      (eLpNorm (⇑f) (ENNReal.ofReal p) volume).toReal *
      (eLpNorm (⇑g) (ENNReal.ofReal q) volume).toReal := by
  rw [lp_real hpq.pos (f.memLp _), lp_real hpq.symm.pos hg, L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (integral_mul_norm_le_Lp_mul_Lq hpq (f.memLp _) hg))
  apply le_of_eq
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 (volume : Measure (Rm m))] with x hx
  simp only [hx, RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]

variable [NeZero m]

lemma hom_multiplier_Lp {σ : Rm m → ℂ} (hσ : Smooth σ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(Rm m, ℂ),
      MemLp (⇑(fmult (homExt σ) (f.toLp 2))) (ENNReal.ofReal p) volume ∧
      (eLpNorm (⇑(fmult (homExt σ) (f.toLp 2))) (ENNReal.ofReal p) volume).toReal ≤
        C * (eLpNorm (⇑f) (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C,hC,h⟩ := homogeneous_zero_Lp (m := m) (NeZero.one_le)
    (smooth_homExt hσ) (fun _ hc x _ => homExt_smul hc x) hp
  refine ⟨C,hC,fun f => ?_⟩
  have h1 := h f
  rw [← eLpNorm_congr_ae (fmult_eq_symbolOp (bdd_homExt hσ.continuous) f)] at h1
  have ht := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C))
    (f.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top
  refine ⟨h1.trans_lt ht, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ht.ne h1

namespace Family

variable {S : Family m} {K : Set (Rm m)} {d : ℕ} {u : ℕ → Rm m → ℝ}

lemma Small.abs (h : S.Small K d u) : S.Small K d (fun k x => |u k x|) := by
  obtain ⟨δ,hδ,hδ0,h⟩ := h
  exact ⟨δ,hδ,hδ0, fun k x hx => by simpa only [abs_abs] using h k x hx⟩

lemma Bound.three_halves (h : S.Bound K 2 u) :
    S.Bound K 3 (fun k x => |u k x| ^ (3/2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C ^ (3/2 : ℝ), by positivity, fun k x hx => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow (abs_nonneg _) (h k x hx) (by norm_num : 0 ≤ (3/2 : ℝ))).trans_eq ?_
  rw [Real.mul_rpow hC (sq_nonneg _),
    ← Real.rpow_natCast_mul (S.weight_pos k x).le 2 (3/2),
    show (↑(2 : ℕ) : ℝ) * (3/2) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]

lemma Bound.dual (hK : IsCompact K) {f : ℕ → Cut m} (h : S.Bound K 2 fun k => (f k).fn)
    (hs : ∀ k, ∀ x ∉ K, f k x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, (eLpNorm (⇑(f k).sch) (ENNReal.ofReal (3/2)) volume).toReal ≤ M := by
  obtain ⟨M,hM⟩ := h.three_halves.integral_bound le_rfl hK
    (fun k => ((f k).smooth.continuous.abs).rpow_const (fun _ => Or.inr (by norm_num)))
    (fun k x hx => by rw [hs k x hx, abs_zero, Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)])
  refine ⟨|M| ^ (1 / (3/2) : ℝ), by positivity, fun k => ?_⟩
  rw [lp_real (by norm_num) ((f k).sch.memLp _)]
  simp only [Cut.sch_apply, Complex.norm_real, Real.norm_eq_abs]
  exact Real.rpow_le_rpow (by positivity) ((hM k).trans (le_abs_self M)) (by norm_num)

variable (S)

lemma h_L3 (χ : Cut m) (P : FI m) :
    Tendsto (fun k => (eLpNorm (⇑(S.h χ k P)) (ENNReal.ofReal 3) volume).toReal)
      atTop (𝓝 0) := by
  have hb := (S.bound_comp χ χ.compact P).abs
  have hs := ((S.small_comp χ χ.compact P).abs.mul hb).mul hb
  have h0 : Tendsto (fun k => ∫ x, |S.comp χ k P x| * |S.comp χ k P x| * |S.comp χ k P x|)
      atTop (𝓝 0) :=
    hs.integral_zero (by decide) χ.compact
      (fun k => (((S.comp χ k P).smooth.continuous.abs).mul
        (S.comp χ k P).smooth.continuous.abs).mul (S.comp χ k P).smooth.continuous.abs)
      (fun k _ hx => by simp [S.comp_zero χ k P hx])
  have ht := h0.rpow_const (p := (1/3 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1/3 : ℝ) ≠ 0)] at ht
  refine ht.congr fun k => ?_
  rw [lp_real (by norm_num) ((S.h χ k P).memLp _)]
  simp only [h, Cut.sch_apply, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← show ((↑(3 : ℕ)) : ℝ) = 3 by norm_num, Real.rpow_natCast]
  ring

theorem probe_pair {σ : Rm m → ℂ} (hσ : Smooth σ) (χ : Cut m) (P : FI m)
    (hK : IsCompact K) {f : ℕ → Cut m} (h : S.Bound K 2 fun k => (f k).fn)
    (hs : ∀ k, ∀ x ∉ K, f k x = 0) :
    Tendsto (fun k => inner ℂ ((f k).sch.toLp 2 : L2 m)
      (fmult (homExt σ) ((S.h χ k P).toLp 2))) atTop (𝓝 0) := by
  obtain ⟨M,hM0,hM⟩ := h.dual hK hs
  obtain ⟨C,_,hC⟩ := hom_multiplier_Lp hσ (p := 3) (by norm_num)
  have hpq : Real.HolderConjugate (3/2) 3 := Real.holderConjugate_iff.mpr (by norm_num)
  have ht := ((S.h_L3 χ P).const_mul C).const_mul M
  rw [mul_zero, mul_zero] at ht
  refine squeeze_zero_norm (fun k => ?_) ht
  exact (inner_holder hpq (hC _).1).trans (mul_le_mul (hM k) (hC _).2
    ENNReal.toReal_nonneg hM0)

end Family
end VacuumTransport.Microlocal.VacuumSequence
