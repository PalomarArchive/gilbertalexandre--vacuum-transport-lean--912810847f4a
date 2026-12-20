module

public import VacuumTransport.Controls.EndpointIntegral
public import VacuumTransport.VacuumSequence.OpenChart
public import VacuumTransport.VacuumSequence.TileEnergy

/-!
# A vacuum sequence at the critical exponent

The sequence is an open chart on the full Euclidean coordinate domain.
Its metric derivatives converge strongly in every integral power from
one through three. The same uniform bounds supply the extraction family.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

def scale (B : ℝ) (k : ℕ) := threshold B / ((k : ℝ) + 1)

lemma scale_limit (B : ℝ) : Tendsto (scale B) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

variable [NeZero m] {B : ℝ} {a : Fin m}

namespace Bounds

omit [NeZero m] in
lemma scale_pos (h : Bounds m B) (k : ℕ) : 0 < scale B k :=
  div_pos h.threshold_pos (by positivity)

omit [NeZero m] in
lemma scale_le (h : Bounds m B) (k : ℕ) : scale B k ≤ threshold B :=
  div_le_self h.threshold_pos.le (by simp)

omit [NeZero m] in
lemma scaled_small (h : Bounds m B) (k : ℕ) : Small (displacement m (scale B k)) :=
  h.small (h.scale_pos k) (h.scale_le k)

def sequence (h : Bounds m B) (a : Fin m) (k : ℕ) :=
  metric a (displacement m (scale B k)) (h.scaled_small k)

lemma derivative_strong (h : Bounds m B) (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) (hm : q < m) :
    Tendsto (fun k => ∫ x, arrAbs (dgF (chart (h.sequence a k)) (coord m x)) ^ q)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => pow_nonneg (arrAbs_nonneg _) q)
    (fun k => h.power_estimate (h.scale_pos k) (h.scaled_small k) ha hq hm) ?_
  simpa only [mul_zero,zero_pow hq.ne',zero_mul] using
    (((scale_limit B).const_mul (budget m B)).pow q).mul_const
      (∫ x : E, major x ^ q)

lemma derivative_L3 (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (arrAbs
      (dgF (chart (h.sequence a k)) (coord m x))) ^ (3:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) (fun k => h.cubic (h.scale_pos k) (h.scaled_small k) ha hm)
  simpa using ENNReal.tendsto_ofReal
    ((((scale_limit B).const_mul (budget m B)).pow 3).mul_const
      (∫ x : E, major x ^ 3))

lemma uniform (h : Bounds m B) (ha : a ≠ 0) (i j : Fin m) :
    TendstoUniformly (fun k x => (h.sequence a k x).mat i j)
      (fun _ => bmat i j) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun η hη => ?_
  have ht : Tendsto (fun k => 10 * B * scale B k) atTop (𝓝 0) := by
    simpa using (scale_limit B).const_mul (10*B)
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with k hk x
  rw [dist_comm,Real.dist_eq]
  exact (h.metric_component (h.scale_pos k) (h.scaled_small k) ha x i j).trans_lt hk

lemma uniform_cubic (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    ∃ M : ℝ, ∀ k, (∫ x, size a (h.scaled_small k) x ^ 3) ≤ M := by
  have ht := h.derivative_strong ha (by norm_num : (0:ℕ) < 3) hm
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  exact ⟨M,fun k => hM (mem_range_self k)⟩

lemma gradient (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) (K : Set E) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
      (∫⁻ x in K, ENNReal.ofReal (arrAbs (dgF (chart (h.sequence a k)) (coord m x))) ^
        (3:ℝ)) ≤ L := by
  obtain ⟨M,hM⟩ := h.uniform_cubic ha hm
  refine ⟨ENNReal.ofReal M,ENNReal.ofReal_ne_top,fun k => ?_⟩
  change (∫⁻ x in K, ENNReal.ofReal (size a (h.scaled_small k) x) ^ (3:ℝ)) ≤ _
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have hi := h.integrable_power (h.scale_pos k) (h.scaled_small k) ha
    (by norm_num : (0:ℕ) < 3) hm
  simp_rw [ENNReal.rpow_ofNat,← ENNReal.ofReal_pow (size_nonneg a (h.scaled_small k) _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => pow_nonneg (size_nonneg _ _ _) _)]
  exact ENNReal.ofReal_le_ofReal (hM k)

def openSequence (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) : OpenChart m 3 where
  dom := univ
  isOpen_dom := isOpen_univ
  dim := hm
  g _ := minkowskiMetric
  G := h.sequence a
  reg _ _ := contDiffOn_const
  regG k i j := (metric_smooth ha (h.scaled_small k) i j).contDiffOn
  vacuum k x _ := vacuum ha (h.scaled_small k) (coord m x)
  local_uniform i j _ _ _ := (h.uniform ha i j).tendstoUniformlyOn
  gradient K _ _ := h.gradient ha hm K

lemma difference (h : Bounds m B) (ha : a ≠ 0) (k : ℕ) (x : E) :
    arrAbs (dgF (chart (h.sequence a k) - chart (fun _ => minkowskiMetric)) (coord m x)) =
      size a (h.scaled_small k) x := by
  have hr : Reg (chart (fun _ => (minkowskiMetric : LorentzMetric m))) :=
    fun _ _ => contDiff_const
  unfold sequence
  rw [(metric_reg ha (h.scaled_small k)).dg_sub hr,show dgF
    (chart (fun _ => (minkowskiMetric : LorentzMetric m))) (coord m x) = 0 from dgF_const _ _,
    sub_zero]
  rfl

lemma local_weight (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m)
    (K : Set E) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ k, (∫ x in K, (1 + size a (h.scaled_small k) x)^3) ≤ M := by
  obtain ⟨M,hM⟩ := h.uniform_cubic ha hm
  refine ⟨4 * (volume.real K + M),fun k => ?_⟩
  let f := size a (h.scaled_small k)
  have hf : Integrable (fun x => f x ^ 3) :=
    h.integrable_power (h.scale_pos k) (h.scaled_small k) ha (by norm_num) hm
  have hn (x) : 0 ≤ f x := size_nonneg _ _ _
  have hi : IntegrableOn (fun _ : E => (1:ℝ)) K := integrableOn_const hK.measure_lt_top.ne
  have hi' : IntegrableOn (fun x => (1+f x)^3) K :=
    ((continuous_const.add (size_continuous ha (h.scaled_small k))).pow 3).continuousOn
      |>.integrableOn_compact hK
  calc
    _ ≤ ∫ x in K, 4 * (1 + f x ^ 3) := by
      apply integral_mono hi' ((hi.add hf.integrableOn).const_mul 4)
      intro x
      change (1+f x)^3 ≤ 4 * (1+f x^3)
      nlinarith [mul_nonneg (sq_nonneg (f x - 1)) (show 0 ≤ f x + 1 by linarith [hn x])]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hf.integrableOn,setIntegral_const,
        smul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((setIntegral_le_integral hf (Eventually.of_forall fun x => pow_nonneg (hn x) _)).trans
          (hM k))) (by norm_num)

def family (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) : Family m where
  dim := hm
  g _ := minkowskiMetric
  G := h.sequence a
  reg _ _ := contDiff_const
  regG k := metric_reg ha (h.scaled_small k)
  vacuum k := vacuum ha (h.scaled_small k)
  local_uniform i j _ _ := (h.uniform ha i j).tendstoUniformlyOn
  gradient K hK := by
    simp_rw [h.difference ha]
    exact h.local_weight ha hm K hK

end Bounds

lemma critical_energy (S : Family m) : S.EnergyBound 3 := by
  intro K hK
  obtain ⟨M,hM⟩ := S.gradient K hK
  refine ⟨ENNReal.ofReal M,ENNReal.ofReal_ne_top,fun k => ?_⟩
  simp_rw [ENNReal.rpow_ofNat,← ENNReal.ofReal_pow (S.weight_pos k _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal (S.integrable_weight hK k 3)
    (Eventually.of_forall fun x => pow_nonneg (S.weight_pos k x).le _)]
  exact ENNReal.ofReal_le_ofReal (hM k)

end VacuumTransport.Endpoint
