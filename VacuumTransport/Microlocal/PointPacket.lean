module

public import VacuumTransport.Microlocal.PrincipalCalculus
public import VacuumTransport.Microlocal.PlaneWaveWitness

/-!
# Concentrated unit packets

A normalized physical cutoff supported near x can be modulated so that
the angular multiplier localizing near a prescribed direction almost
fixes it. A sequence of shrinking cutoffs gives a point defect.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace PointPacket

def size (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

lemma pos (k : ℕ) : 0 < size k := by unfold size; positivity

lemma small : Tendsto size atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def cap (x : E) (k : ℕ) : ContDiffBump x :=
  ⟨size k / 2,size k,half_pos (pos k),half_lt_self (pos k)⟩

def cut (x : E) (k : ℕ) (y : E) := ((cap x k y : ℝ) : ℂ)

lemma bound (x : E) (k : ℕ) (y : E) : ‖cut x k y‖ ≤ 1 := by
  rw [cut,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cap x k).nonneg]
  exact (cap x k).le_one

lemma smooth (x : E) (k : ℕ) : Continuous (cut x k) :=
  Complex.continuous_ofReal.comp (cap x k).continuous

lemma bdd (x : E) (k : ℕ) : Bdd (cut x k) :=
  ⟨(smooth x k).aestronglyMeasurable,1,bound x k⟩

lemma inside {x y : E} {k : ℕ} (h : cut x k y ≠ 0) : dist y x < size k := by
  have hh : y ∈ Function.support (⇑(cap x k)) := fun e => h (by simp [cut,e])
  rw [(cap x k).support_eq] at hh
  exact hh

lemma one (x : E) (k : ℕ) : cut x k x = 1 := by
  rw [cut,(cap x k).one_of_mem_closedBall (mem_closedBall_self (cap x k).rIn_pos.le),Complex.ofReal_one]

lemma norm_modulate (ξ : E) (v : L2 m) : ‖mulOp (ewave ξ) v‖ = ‖v‖ := by
  have h : ∀ᵐ x ∂volume, ‖mulOp (ewave ξ) v x‖ = ‖v x‖ := by
    filter_upwards [coeFn_mulOp (bdd_ewave ξ).memLp v] with x hx
    rw [hx,norm_mul,norm_ewave,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hh => hh.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hh => hh.ge))

lemma local_unit (x : E) (k : ℕ) :
    ∃ v : L2 m, ‖v‖ = 1 ∧ mulOp (cut x k) v = v := by
  let s := ball x (size k/2)
  have hs : MeasurableSet s := measurableSet_ball
  have hp : 0 < volume s := measure_ball_pos volume x (half_pos (pos k))
  have hf : volume s ≠ ⊤ := measure_ball_lt_top.ne
  let w : L2 m := indicatorConstLp 2 hs hf (1:ℂ)
  have hn : 0 < ‖w‖ := by
    have hh : 0 < volume.real s := ENNReal.toReal_pos hp.ne' hf
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,norm_one]
    positivity
  have he : mulOp (cut x k) w = w := by
    apply Lp.ext
    filter_upwards [coeFn_mulOp (bdd x k).memLp w,
      indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hf) (c:=(1:ℂ))] with y hy hy'
    change w y = s.indicator (fun _ => (1:ℂ)) y at hy'
    rw [hy,hy']
    by_cases h : y ∈ s
    · rw [cut,(cap x k).one_of_mem_closedBall (ball_subset_closedBall h),
        Complex.ofReal_one,one_mul]
    · rw [Set.indicator_of_notMem h,mul_zero]
  refine ⟨(‖w‖:ℂ)⁻¹ • w,?_,by rw [map_smul,he]⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,inv_mul_cancel₀ hn.ne']

lemma local_modulation {x n : E} (hn : ‖n‖ = 1) (k : ℕ) :
    ∃ v : L2 m, ‖v‖ = 1 ∧ mulOp (cut x k) v = v ∧
      ‖fmult (homExt (cut n k)) v - v‖ ≤ size k := by
  obtain ⟨v,hv,he⟩ := local_unit x k
  have h := tendsto_fmult_modulated (smooth n k)
    (norm_ne_zero_iff.mp (by rw [hn]; norm_num) : n ≠ 0) tendsto_natCast_atTop_atTop v
  simp only [hn,inv_one,one_smul,one] at h
  obtain ⟨j,hj⟩ := (h.eventually (ge_mem_nhds (pos k))).exists
  refine ⟨_,(norm_modulate _ v).trans hv,?_,hj⟩
  rw [← ContinuousLinearMap.comp_apply,← mulOp_mul (bdd x k) (bdd_ewave _)]
  simp_rw [mul_comm (cut x k _)]
  rw [mulOp_mul (bdd_ewave _) (bdd x k),ContinuousLinearMap.comp_apply,he]

lemma uniform_near {a : E → ℂ} {x : E} (ha : ContinuousAt a x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : E, ‖(a y - a x) * cut x k y‖ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ha ε hε
  filter_upwards [small.eventually (gt_mem_nhds hδ)] with k hk y
  by_cases hy : cut x k y = 0
  · simpa [hy] using hε.le
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (bound _ _ _)).trans ?_
  rw [← dist_eq_norm]
  exact (hd ((inside hy).trans hk)).le

variable {u : ℕ → L2 m}

lemma weak [NeZero m] {x : E} (hu : ∀ k, ‖u k‖ = 1)
    (hx : ∀ k, mulOp (cut x k) (u k) = u k) : WeaklyNull u := by
  refine ⟨⟨1,fun k => (hu k).le⟩,fun v => ?_⟩
  have h : ∀ᵐ y ∂volume, Tendsto (fun k => cut x k y) atTop (𝓝 0) := by
    have h₀ : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]
    filter_upwards [h₀] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [small.eventually (gt_mem_nhds (dist_pos.mpr hy))] with k hk
    exact Eq.symm (Classical.byContradiction fun h => (inside h).not_ge hk.le)
  refine squeeze_zero_norm (fun k => ?_) (tendsto_norm_mulOp_zero (bdd x) (bound x) h v)
  erw [← hx k,inner_mulOp_real_swap (g := cap x k) (bdd x k)]
  simpa only [hu,mul_one] using! norm_inner_le_norm (𝕜:=ℂ) (mulOp (cut x k) v) (u k)

lemma approximate {a : E → ℂ} {c : ℂ} (ha : Bdd a)
    (hu : ∀ k, ‖u k‖ = 1) {b : ℕ → E → ℂ} (hb : ∀ k, Bdd (b k))
    (hf : Tendsto (fun k => ‖mulOp (b k) (u k) - u k‖) atTop (𝓝 0))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y, ‖(a y - c) * b k y‖ ≤ ε) :
    AsymEq (fun k => mulOp a (u k)) (fun k => c • u k) := by
  let g := fun y => a y - c
  have hg : Bdd g := ha.sub (Bdd.const _)
  have ht : Tendsto (fun k => ‖mulOp g (mulOp (b k) (u k))‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc _ (half_pos hε)] with k hk
    rw [dist_zero_right,norm_norm,← ContinuousLinearMap.comp_apply,← mulOp_mul hg (hb k)]
    refine lt_of_le_of_lt (norm_mulOp_apply_le (hg.mul (hb k)) hk _) ?_
    rw [hu,mul_one]
    exact half_lt_self hε
  have hd := (mulOp g).continuous.continuousAt.tendsto.comp
    (tendsto_zero_iff_norm_tendsto_zero.mpr hf)
  rw [map_zero] at hd
  have hs := (tendsto_zero_iff_norm_tendsto_zero.mpr ht).sub hd
  simp only [g,Function.comp_def,map_sub,sub_sub_cancel,mulOp_sub ha (Bdd.const c),
    mulOp_const,sub_apply,smul_apply,ContinuousLinearMap.id_apply,sub_zero] at hs
  exact tendsto_zero_iff_norm_tendsto_zero.mp hs

lemma physical {x : E} (hu : ∀ k, ‖u k‖ = 1)
    (hx : ∀ k, mulOp (cut x k) (u k) = u k)
    {ψ : E → ℂ} (hp : Continuous ψ) (hc : HasCompactSupport ψ) :
    AsymEq (fun k => mulOp ψ (u k)) (fun k => ψ x • u k) := by
  refine approximate (bdd_of_compactSupport hp hc) hu (bdd x) ?_ (fun _ h => uniform_near hp.continuousAt h)
  simp only [hx,sub_self,norm_zero]
  exact tendsto_const_nhds

lemma angular {n : E} (hu : ∀ k, ‖u k‖ = 1)
    (hn : ∀ k, ‖fmult (homExt (cut n k)) (u k) - u k‖ ≤ size k)
    {σ : E → ℂ} (hs : Continuous σ) :
    AsymEq (fun k => fmult (homExt σ) (u k)) (fun k => σ n • u k) := by
  have h₀ : Tendsto (fun k => ‖mulOp (homExt (cut n k)) (FTL m (u k)) - FTL m (u k)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) small
    rw [← FTL_fmult,← map_sub,norm_FTL]
    exact hn k
  have h := approximate (bdd_homExt hs) (u := fun k => FTL m (u k))
    (fun k => by rw [norm_FTL,hu]) (fun k => bdd_homExt (smooth n k)) h₀ (c:=σ n)
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y,
      ‖(homExt σ y - σ n) * homExt (cut n k) y‖ ≤ ε := by
    intro ε hε
    filter_upwards [uniform_near (x:=n) hs.continuousAt hε] with k hk y
    by_cases hy : y = 0
    · simp [hy,homExt_zero,hε.le]
    rw [homExt_of_ne hy,homExt_of_ne hy]
    exact hk _
  specialize h he
  unfold AsymEq at h ⊢
  exact h.congr fun k => by dsimp only; rw [← FTL_fmult,← map_smul,← map_sub,norm_FTL]

/-- Point defects are attainable with norm-one, weakly null packets.
Both spatial and angular localization are performed on a single sequence. -/
theorem exists_point [NeZero m] (z : Xs m) :
    ∃ u : ℕ → L2 m, (∀ k, ‖u k‖ = 1) ∧
      CrossDefect u u (Measure.dirac z) (fun _ => 1) := by
  have hn := mem_sphere_zero_iff_norm.mp z.2.property
  choose u hu hx hv using fun k => local_modulation (x := z.1) hn k
  have hw := weak hu hx
  refine ⟨u,hu,hw,hw,integrable_const _,fun ψ σ hp hc hs => ?_⟩
  let n : E := z.2
  have hm := (angular hu hv hs).map (mulOp ψ)
  have ht := (physical hu hx hp hc).smul (σ n)
  simp only [map_smul] at hm
  have he := hm.trans ht
  simp only [integral_dirac,mul_one]
  have heq (k : ℕ) : sf (u k) (u k) ψ σ - ψ z.1 * σ n =
      inner ℂ (u k) (mulOp ψ (fmult (homExt σ) (u k)) - σ n • (ψ z.1 • u k)) := by
    rw [sf, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one, mul_comm (σ n)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) he
  rw [heq]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hu,one_mul])

end PointPacket

namespace HasPrincipalSymbol

variable [NeZero m] {T U : L2 m →L[ℂ] L2 m} {p q : Xs m → ℂ}

/-- A point evaluation is a genuine weak matrix element, with no
continuity hypothesis on the principal representative. -/
theorem point (z : Xs m) :
    ∃ u : ℕ → L2 m, WeaklyNull u ∧ (∀ k, ‖u k‖ = 1) ∧
      ∀ (A : L2 m →L[ℂ] L2 m) (a : Xs m → ℂ), HasPrincipalSymbol A a →
        Tendsto (fun k => inner ℂ (u k) (A (u k))) atTop (𝓝 (a z)) := by
  obtain ⟨u,hu,h⟩ := PointPacket.exists_point z
  refine ⟨u,h.left,hu,fun A a ha => ?_⟩
  simpa only [integral_dirac,mul_one] using (ha h).2

theorem norm_le (hT : HasPrincipalSymbol T p) (z : Xs m) : ‖p z‖ ≤ ‖T‖ := by
  obtain ⟨u,_,hu,h⟩ := point z
  refine le_of_tendsto' (h T p hT).norm fun k => (norm_inner_le_norm _ _).trans ?_
  rw [hu,one_mul]
  simpa only [hu,mul_one] using T.le_opNorm (u k)

theorem unique (hT : HasPrincipalSymbol T p) (hU : HasPrincipalSymbol T q) : p = q := by
  funext z
  obtain ⟨_,_,_,h⟩ := point z
  exact tendsto_nhds_unique (h _ _ hT) (h _ _ hU)

theorem compact_iff (hT : HasPrincipalSymbol T p) : IsCC T ↔ p = 0 := by
  refine ⟨fun h => hT.unique (zero_iff_compact.mpr h),fun h => ?_⟩
  subst p
  exact zero_iff_compact.mp hT

theorem difference_iff (hT : HasPrincipalSymbol T p) (hU : HasPrincipalSymbol U q) :
    IsCC (T-U) ↔ p = q := by
  have h : HasPrincipalSymbol (T-U) (p-q) := sub hT hU
  exact (compact_iff h).trans sub_eq_zero

end HasPrincipalSymbol

end VacuumTransport.Microlocal
