module

public import VacuumTransport.VacuumSequence.Defect
public import VacuumTransport.VacuumSequence.OpenChart
public import VacuumTransport.VacuumSequence.TileEnergy

/-!
# Locality of the defect on overlapping chart neighborhoods

Spatial localization commutes with an angular multiplier up to a compact
operator. Therefore only the restrictions of both differentiated factors
to the support of the spatial test enter its limiting pairing.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff
noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace LocalPair

lemma swap {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) {x y : ℕ → L2 m} (hx : WeaklyNull x) (hy : WeaklyNull y) :
    Tendsto (fun k => inner ℂ (x k) (fmult (homExt σ) (mulOp ψ (y k))) -
      sf (x k) (y k) ψ σ) atTop (𝓝 0) := by
  let K := fmult (homExt σ) ∘L mulOp ψ - mulOp ψ ∘L fmult (homExt σ)
  have hlim := isCC_fmult_mulOp_comm hσ hψ hψs y hy
  have h : Tendsto (fun k => inner ℂ (x k) (K (y k))) atTop (𝓝 0) := by
    obtain ⟨C, _, hc⟩ := hx.norm_le
    refine squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _))) ?_
    simpa [K] using (tendsto_norm_zero.comp hlim).const_mul C
  simpa only [K, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
    sf] using h

lemma same_limit {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) {x y x' y' : ℕ → L2 m} (hx' : WeaklyNull x')
    (hy : WeaklyNull y) (hy' : WeaklyNull y')
    (h₁ : ∀ᶠ k in atTop, mulOp (fun z => conj (ψ z)) (x k) = mulOp (fun z => conj (ψ z)) (x' k))
    (h₂ : ∀ᶠ k in atTop, mulOp ψ (y k) = mulOp ψ (y' k)) :
    Tendsto (fun k => sf (x k) (y k) ψ σ - sf (x' k) (y' k) ψ σ) atTop (𝓝 0) := by
  have hb : Bdd ψ := ⟨hψ.aestronglyMeasurable, hψ.bounded_above_of_compact_support hψs⟩
  have hlim := (swap hψ hψs hσ hx' hy').sub (swap hψ hψs hσ hx' hy)
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [h₁, h₂] with k hk hk'
  have he : sf (x k) (y k) ψ σ = sf (x' k) (y k) ψ σ := by
    unfold sf
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_mulOp hb, hk,
      ← adjoint_mulOp hb, ContinuousLinearMap.adjoint_inner_left]
  rw [he, hk']
  ring

lemma mulOp_local {ψ : Rm m → ℂ} (hb : Bdd ψ) {u v : Cut m} {a : Fin m}
    (he : ∀ x, ψ x ≠ 0 → u.fn =ᶠ[𝓝 x] v.fn) :
    mulOp ψ ((dS u.sch a).toLp 2) = mulOp ψ ((dS v.sch a).toLp 2) := by
  apply Lp.ext
  filter_upwards [coeFn_mulOp hb.memLp ((dS u.sch a).toLp 2),
    coeFn_mulOp hb.memLp ((dS v.sch a).toLp 2),
    (dS u.sch a).coeFn_toLp 2 (volume : Measure (Rm m)),
    (dS v.sch a).coeFn_toLp 2 (volume : Measure (Rm m))] with x h₁ h₂ hu hv
  rw [h₁, h₂, hu, hv, Cut.dS_apply, Cut.dS_apply]
  by_cases hx : ψ x = 0
  · rw [hx, zero_mul, zero_mul]
  rw [D, D, (he x hx).fderiv_eq]


def sample (u v : Cut m) (ψ σ : Rm m → ℂ) :=
  ∑ a, sf ((dS u.sch a).toLp 2) ((dS v.sch a).toLp 2) ψ σ

def WeakGradient (u : ℕ → Cut m) : Prop :=
  ∀ a, WeaklyNull fun k => ((dS (u k).sch a).toLp 2 : L2 m)

lemma same_sample {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) {u v u' v' : ℕ → Cut m} (hu' : WeakGradient u')
    (hv : WeakGradient v) (hv' : WeakGradient v')
    (he : ∀ᶠ k in atTop, ∀ x, ψ x ≠ 0 →
      (u k).fn =ᶠ[𝓝 x] (u' k).fn ∧ (v k).fn =ᶠ[𝓝 x] (v' k).fn) :
    Tendsto (fun k => sample (u k) (v k) ψ σ - sample (u' k) (v' k) ψ σ)
      atTop (𝓝 0) := by
  have hb : Bdd ψ := ⟨hψ.aestronglyMeasurable, hψ.bounded_above_of_compact_support hψs⟩
  have h := tendsto_finsetSum Finset.univ fun a _ =>
    same_limit (x := fun k => ((dS (u k).sch a).toLp 2 : L2 m)) hψ hψs hσ
      (hu' a) (hv a) (hv' a)
      (he.mono fun _ hk => mulOp_local hb.cconj fun x hx =>
        (hk x (fun hz => hx (by rw [hz, map_zero]))).1)
      (he.mono fun _ hk => mulOp_local hb fun x hx => (hk x hx).2)
  simpa only [sample, Finset.sum_sub_distrib, Finset.sum_const_zero] using h

variable [NeZero m]

lemma weak (S : Family m) (χ : Cut m) (P : FI m) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakGradient (fun k => S.comp χ (φ k) P) :=
  fun a => (weaklyNull_dS (S.h_L2 χ P) a (S.dh_bdd χ P a)).comp hφ

def defect (H : SymGaugeFreeData m) (P Q : FI m) (ψ σ : Rm m → ℂ) :=
  ∫ z, ψ z.1 * σ z.2 * H.MD.D z P Q ∂H.MD.τ

/-- Summing the differentiated pairings recovers the undifferentiated
angular defect, since the Euclidean covector has squared norm one. -/
lemma sample_limit (S : Family m) (χ : Cut m) (P Q : FI m)
    {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) :
    Tendsto (fun k => sample (S.comp χ ((S.toSym χ).MD.φ k) P)
      (S.comp χ ((S.toSym χ).MD.φ k) Q) ψ σ) atTop
      (𝓝 (defect (S.toSym χ) P Q ψ σ)) := by
  let H := S.toSym χ
  let f : Fin m → Xs m → ℂ := fun a z =>
    ψ z.1 * (((cv (z.2 : Rm m) a * cv (z.2 : Rm m) a : ℝ) : ℂ) * σ z.2)
  have hi : ∀ a, Integrable (fun z => f a z * H.MD.D z P Q) H.MD.τ := by
    intro a
    refine H.integrable_mul_D ?_ (hasCompactSupport_fst hψs _) P Q
    have hc := GaugeFreeData.continuous_coord (m := m) a
    exact (hψ.comp continuous_fst).mul ((Complex.continuous_ofReal.comp (hc.mul hc)).mul
      (hσ.comp (continuous_subtype_val.comp continuous_snd)))
  have he : ∑ a, (∫ z, f a z * H.MD.D z P Q ∂H.MD.τ) = defect H P Q ψ σ := by
    rw [← integral_finsetSum _ (fun a _ => hi a), defect]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [f, ← Finset.sum_mul, ← Finset.mul_sum, ← sq, ← Complex.ofReal_sum,
      sum_sq_cv, Complex.ofReal_one, one_mul]
  rw [← he]
  exact tendsto_finsetSum _ fun a _ => H.tendsto_sf_dS P Q a a hψ hψs hσ

end LocalPair
end VacuumTransport.Microlocal.VacuumSequence
end
